//! Storage key comparisons, checked against the hash assumptions final queries make:
//! `slot_eq(a, b)` must be equivalent to `a == b` under `keccak_axioms` and the path, so
//! the negated equivalence is Unsat in Bitwuzla. Needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_evm::alias::{PathFacts, decided, slot_eq};
use ouroboros_expr::{BinOp, ExprId, ExprPool, HASH_FLOOR, Interpretation, Node, Sort, Width};
use ouroboros_smt::{Solver, Verdict, keccak_axioms, print};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);

fn word(pool: &mut ExprPool, value: u64) -> ExprId {
    pool.word(U256::from(value))
}

/// `keccak256` of the 32-byte words `words`, as memory hands it the bytes.
fn hash(pool: &mut ExprPool, words: &[ExprId]) -> ExprId {
    let mut bytes = Vec::new();
    for &word in words {
        for byte in (0..32u16).rev() {
            bytes.push(pool.extract(byte * 8 + 7, byte * 8, word).unwrap());
        }
    }
    pool.keccak(&bytes).unwrap()
}

fn add(pool: &mut ExprPool, a: ExprId, b: ExprId) -> ExprId {
    pool.bin(BinOp::Add, a, b).unwrap()
}

fn var(pool: &mut ExprPool, name: &str, bits: u16) -> ExprId {
    let var = pool.fresh_var(name, Sort::BitVec(Width::new(bits).unwrap()));
    if bits == 256 {
        var
    } else {
        pool.zero_extend(256 - bits, var).unwrap()
    }
}

/// `slot_eq(a, b)` under `path`, checked to be equivalent to `a == b` under the axioms
/// and `path`: the negated equivalence is Unsat.
fn compare(pool: &mut ExprPool, a: ExprId, b: ExprId, path: &[ExprId]) -> ExprId {
    let formula = slot_eq(pool, a, b, &mut PathFacts::new(path)).unwrap();
    let equal = pool.eq(a, b).unwrap();
    let both = pool.and(formula, equal).unwrap();
    let (not_formula, not_equal) = (pool.not(formula).unwrap(), pool.not(equal).unwrap());
    let neither = pool.and(not_formula, not_equal).unwrap();
    let agree = pool.or(both, neither).unwrap();
    let mut query = pool.not(agree).unwrap();
    for &conjunct in path {
        query = pool.and(query, conjunct).unwrap();
    }
    let axioms = keccak_axioms(pool, query).unwrap();
    let query = pool.and(query, axioms).unwrap();
    let script = print(pool, query).unwrap();
    // These queries take under a second unloaded; the limit only keeps a pathological
    // shape from hanging the run, and an Unknown still fails it.
    let verdict = Solver::default()
        .with_time_limit_ms(120_000)
        .check(pool, &script)
        .unwrap();
    assert!(
        matches!(verdict, Verdict::Unsat),
        "slot_eq differs from the equality under the axioms: {verdict:?}"
    );
    formula
}

fn decide(pool: &mut ExprPool, a: ExprId, b: ExprId) -> Option<bool> {
    let formula = compare(pool, a, b, &[]);
    pool.bool_value(formula)
}

/// Whether `formula` applies a Keccak function anywhere.
fn has_hash(pool: &ExprPool, formula: ExprId) -> bool {
    pool.reachable(formula).into_iter().any(|term| {
        matches!(pool.node(term), Node::Apply { fun, .. }
            if pool.fun(*fun).interpretation == Some(Interpretation::Keccak))
    })
}

#[test]
fn mappings_at_different_slots_never_alias() {
    let mut pool = ExprPool::new();
    let (k1, k2) = (var(&mut pool, "k1", 256), var(&mut pool, "k2", 256));
    let (zero, one) = (word(&mut pool, 0), word(&mut pool, 1));
    let a = hash(&mut pool, &[k1, zero]);
    let b = hash(&mut pool, &[k2, one]);
    assert_eq!(decide(&mut pool, a, b), Some(false));
    let same_mapping = hash(&mut pool, &[k2, zero]);
    assert_eq!(decide(&mut pool, a, same_mapping), None, "k1 may equal k2");
}

#[test]
fn fields_of_one_entry_differ_by_their_offsets() {
    let mut pool = ExprPool::new();
    let k = var(&mut pool, "k", 256);
    let zero = word(&mut pool, 0);
    let base = hash(&mut pool, &[k, zero]);
    let one = word(&mut pool, 1);
    let field = add(&mut pool, base, one);
    assert_eq!(decide(&mut pool, base, field), Some(false));
    let one_more = add(&mut pool, base, one);
    assert_eq!(decide(&mut pool, field, one_more), Some(true));
}

#[test]
fn a_hash_slot_is_above_every_small_constant_slot() {
    let mut pool = ExprPool::new();
    let k = var(&mut pool, "k", 256);
    let zero = word(&mut pool, 0);
    let slot = hash(&mut pool, &[k, zero]);
    // Solady's `_TOTAL_SUPPLY_SLOT`, above 2^64: its balances once aliased it (Test96).
    let total_supply = pool.word(U256::from(0x0005_345c_df77_eb68_f44c_u128));
    assert_eq!(decide(&mut pool, slot, total_supply), Some(false));
    let small = pool.word(HASH_FLOOR - U256::from(1u8));
    assert_eq!(decide(&mut pool, slot, small), Some(false));
    let large = pool.word(HASH_FLOOR);
    assert_eq!(decide(&mut pool, slot, large), None);
}

#[test]
fn nested_mappings_compare_their_inner_hashes() {
    let mut pool = ExprPool::new();
    let (k1, k2, l1, l2) = (
        var(&mut pool, "k1", 256),
        var(&mut pool, "k2", 256),
        var(&mut pool, "l1", 256),
        var(&mut pool, "l2", 256),
    );
    let (three, four) = (word(&mut pool, 3), word(&mut pool, 4));
    let inner_a = hash(&mut pool, &[k1, three]);
    let inner_b = hash(&mut pool, &[k2, four]);
    let inner_c = hash(&mut pool, &[k2, three]);
    let a = hash(&mut pool, &[l1, inner_a]);
    let b = hash(&mut pool, &[l2, inner_b]);
    let c = hash(&mut pool, &[l2, inner_c]);
    assert_eq!(decide(&mut pool, a, b), Some(false));
    assert_eq!(
        decide(&mut pool, a, c),
        None,
        "the same mapping of mappings"
    );
}

#[test]
fn inputs_of_different_lengths_differ() {
    let mut pool = ExprPool::new();
    let k = var(&mut pool, "k", 256);
    let zero = word(&mut pool, 0);
    let short = hash(&mut pool, &[k]);
    let long = hash(&mut pool, &[k, zero]);
    assert_eq!(decide(&mut pool, short, long), Some(false));
}

#[test]
fn a_known_constant_hash_compares_by_its_input() {
    let mut pool = ExprPool::new();
    let (zero, one) = (word(&mut pool, 0), word(&mut pool, 1));
    let known = hash(&mut pool, &[zero, zero]);
    assert!(pool.const_value(known).is_some(), "folded to a constant");
    let k = var(&mut pool, "k", 256);
    let other_slot = hash(&mut pool, &[k, one]);
    assert_eq!(decide(&mut pool, known, other_slot), Some(false));
    let same_slot_base = hash(&mut pool, &[k, zero]);
    assert_eq!(decide(&mut pool, known, same_slot_base), None, "k may be 0");
}

#[test]
fn array_offsets_need_a_bound_below_two_to_the_64() {
    let mut pool = ExprPool::new();
    let (five, six) = (word(&mut pool, 5), word(&mut pool, 6));
    let (a_base, b_base) = (hash(&mut pool, &[five]), hash(&mut pool, &[six]));
    let small = var(&mut pool, "i", 32);
    let two = word(&mut pool, 2);
    let scaled = pool.bin(BinOp::Mul, small, two).unwrap();
    let a = add(&mut pool, a_base, scaled);
    assert_eq!(decide(&mut pool, a, b_base), Some(false));
    let wide = var(&mut pool, "j", 256);
    let b = add(&mut pool, b_base, wide);
    assert_eq!(decide(&mut pool, a, b), None, "j is unbounded");
    // The path's `j < 10` bounds it.
    let ten = word(&mut pool, 10);
    let below = pool.ult(wide, ten).unwrap();
    let path = [below];
    let formula = compare(&mut pool, a, b, &path);
    assert_eq!(pool.bool_value(formula), Some(false));
}

#[test]
fn offsets_reaching_two_to_the_64_are_undecided() {
    let mut pool = ExprPool::new();
    let (zero, one) = (word(&mut pool, 0), word(&mut pool, 1));
    let k = var(&mut pool, "k", 256);
    let x = var(&mut pool, "x", 64);
    let c1 = hash(&mut pool, &[k, zero]);
    let c2 = hash(&mut pool, &[k, one]);
    let largest = add(&mut pool, c1, x);
    assert_eq!(decide(&mut pool, largest, c2), Some(false), "x < 2^64");
    let one_more = add(&mut pool, largest, one);
    assert_eq!(
        decide(&mut pool, one_more, c2),
        None,
        "x + 1 may reach 2^64"
    );
}

#[test]
fn a_sum_of_two_hashes_is_undecided() {
    let mut pool = ExprPool::new();
    let (k, zero, one) = (
        var(&mut pool, "k", 256),
        word(&mut pool, 0),
        word(&mut pool, 1),
    );
    let (a, b) = (hash(&mut pool, &[k, zero]), hash(&mut pool, &[k, one]));
    let both = add(&mut pool, a, b);
    assert_eq!(decide(&mut pool, both, a), None);
}

#[test]
fn keys_of_one_mapping_compare_without_hashes() {
    let mut pool = ExprPool::new();
    let (k1, k2) = (var(&mut pool, "k1", 160), var(&mut pool, "k2", 160));
    let three = word(&mut pool, 3);
    let (a, b) = (hash(&mut pool, &[k1, three]), hash(&mut pool, &[k2, three]));
    let formula = compare(&mut pool, a, b, &[]);
    assert_eq!(formula, pool.eq(k1, k2).unwrap());
    assert!(!has_hash(&pool, formula));
}

#[test]
fn nested_keys_compare_word_by_word() {
    let mut pool = ExprPool::new();
    let (k1, k2, l1, l2) = (
        var(&mut pool, "k1", 256),
        var(&mut pool, "k2", 256),
        var(&mut pool, "l1", 256),
        var(&mut pool, "l2", 256),
    );
    let three = word(&mut pool, 3);
    let (inner_a, inner_b) = (hash(&mut pool, &[k1, three]), hash(&mut pool, &[k2, three]));
    let a = hash(&mut pool, &[l1, inner_a]);
    let b = hash(&mut pool, &[l2, inner_b]);
    let formula = compare(&mut pool, a, b, &[]);
    assert!(!has_hash(&pool, formula));
    assert!(pool.bool_value(formula).is_none());
}

#[test]
fn array_elements_compare_their_indices() {
    let mut pool = ExprPool::new();
    let five = word(&mut pool, 5);
    let base = hash(&mut pool, &[five]);
    let (i, j) = (var(&mut pool, "i", 32), var(&mut pool, "j", 32));
    let (a, b) = (add(&mut pool, base, i), add(&mut pool, base, j));
    let formula = compare(&mut pool, a, b, &[]);
    assert!(pool.bool_value(formula).is_none());
    assert!(!has_hash(&pool, formula));
}

#[test]
fn an_unbounded_offset_keeps_the_equality_of_the_slots() {
    let mut pool = ExprPool::new();
    let k = var(&mut pool, "k", 256);
    let zero = word(&mut pool, 0);
    let entry = hash(&mut pool, &[k, zero]);
    let wide = var(&mut pool, "j", 256);
    let a = add(&mut pool, entry, wide);
    let l = var(&mut pool, "l", 256);
    let b = hash(&mut pool, &[l, zero]);
    let formula = compare(&mut pool, a, b, &[]);
    assert_eq!(formula, pool.eq(a, b).unwrap());
}

#[test]
fn a_known_hash_plus_an_offset_decodes() {
    let mut pool = ExprPool::new();
    let (two, gold) = (word(&mut pool, 2), word(&mut pool, 0x676f_6c64));
    let known = hash(&mut pool, &[gold, two]);
    let one = word(&mut pool, 1);
    let field = add(&mut pool, known, one);
    assert!(pool.const_value(field).is_some(), "folded to a constant");
    let ilk = var(&mut pool, "ilk", 256);
    let entry = hash(&mut pool, &[ilk, two]);
    let rate = add(&mut pool, entry, one);
    let formula = compare(&mut pool, field, rate, &[]);
    assert_eq!(formula, pool.eq(gold, ilk).unwrap());
    // The entry's first field is another slot.
    assert_eq!(decide(&mut pool, field, entry), Some(false));
}

#[test]
fn a_known_hash_plus_an_offset_and_a_term_stays_a_slot() {
    let mut pool = ExprPool::new();
    let (two, three, gold) = (
        word(&mut pool, 2),
        word(&mut pool, 3),
        word(&mut pool, 0x676f_6c64),
    );
    let known = hash(&mut pool, &[gold, two]);
    let one = word(&mut pool, 1);
    let field = add(&mut pool, known, one);
    let ilk = var(&mut pool, "ilk", 256);
    let other_mapping = hash(&mut pool, &[ilk, three]);
    // 1 + x stays below 2^64: a slot of the known entry, in another mapping.
    let x = var(&mut pool, "x", 8);
    let near = add(&mut pool, field, x);
    assert_eq!(decide(&mut pool, near, other_mapping), Some(false));
    // 1 + y may reach 2^64.
    let y = var(&mut pool, "y", 64);
    let far = add(&mut pool, field, y);
    assert_eq!(decide(&mut pool, far, other_mapping), None);
}

#[test]
fn a_signature_is_no_hash() {
    let mut pool = ExprPool::new();
    let (key, digest) = (var(&mut pool, "key", 256), var(&mut pool, "digest", 256));
    let [_, r, _] = pool.vm_sign(key, digest).unwrap();
    let k = var(&mut pool, "k", 256);
    let one = word(&mut pool, 1);
    let slot = hash(&mut pool, &[k, one]);
    let formula = compare(&mut pool, r, slot, &[]);
    assert_eq!(formula, pool.eq(r, slot).unwrap());
}

#[test]
fn a_nested_mapping_compares_an_inner_hash_folded_to_a_constant() {
    let mut pool = ExprPool::new();
    let (zero, three, four) = (word(&mut pool, 0), word(&mut pool, 3), word(&mut pool, 4));
    let (k, l1, l2) = (
        var(&mut pool, "k", 256),
        var(&mut pool, "l1", 256),
        var(&mut pool, "l2", 256),
    );
    let inner_known = hash(&mut pool, &[zero, three]);
    assert!(
        pool.const_value(inner_known).is_some(),
        "folded to a constant"
    );
    let inner = hash(&mut pool, &[k, four]);
    let a = hash(&mut pool, &[l1, inner_known]);
    let b = hash(&mut pool, &[l2, inner]);
    assert_eq!(decide(&mut pool, a, b), Some(false), "mappings 3 and 4");
}

#[test]
fn a_constant_far_above_every_known_hash_is_plain() {
    let mut pool = ExprPool::new();
    let (two, gold) = (word(&mut pool, 2), word(&mut pool, 0x676f_6c64));
    let known = hash(&mut pool, &[gold, two]);
    let gap = pool.word(U256::from(1u8) << 64);
    let far = add(&mut pool, known, gap);
    let ilk = var(&mut pool, "ilk", 256);
    let entry = hash(&mut pool, &[ilk, two]);
    let formula = compare(&mut pool, far, entry, &[]);
    assert_eq!(formula, pool.eq(far, entry).unwrap());
}

/// A random slot: a hash of a key and a base (or of a nested slot), plus an offset.
#[derive(Clone, Debug)]
enum Shape {
    Mapping {
        key: u8,
        base: u8,
        offset: u64,
        nested: bool,
    },
    Array {
        base: u8,
        index_bits: u16,
        /// A path constraint `index < 2^bound`, which a wide index may need to decode.
        bound: Option<u16>,
        scale: u64,
        offset: u64,
    },
    Constant(u64),
}

/// A 256-bit index bounded below `2^32` and scaled by 3. Against a mapping, about half of
/// these queries took Bitwuzla 5 to 15 s each (12 of 23 in a search of 3,004 cases,
/// 2026-11-09), where every other shape took under 2 s: it bit-blasts the multiply against
/// the hash-distance axioms. One in a 64-case run slowed the suite past its 300 s limit under
/// load, so the generator leaves the family out and
/// [`a_wide_index_bounded_below_2_32_times_3_is_compared_as_equality`] checks one of them.
fn hard_for_bitwuzla(index_bits: u16, bound: Option<u16>, scale: u64) -> bool {
    index_bits == 256 && bound == Some(32) && scale == 3
}

fn shape() -> impl Strategy<Value = Shape> {
    let near = prop_oneof![0u64..4, (u64::MAX - 4)..=u64::MAX];
    prop_oneof![
        (0u8..3, 0u8..3, near.clone(), any::<bool>()).prop_map(|(key, base, offset, nested)| {
            Shape::Mapping {
                key,
                base,
                offset,
                nested,
            }
        }),
        (
            0u8..3,
            prop_oneof![Just(8u16), Just(32), Just(62), Just(64), Just(256)],
            prop_oneof![Just(None), Just(Some(32u16)), Just(Some(64))],
            1u64..4,
            near.clone()
        )
            .prop_filter(
                "a wide index below 2^32 times 3 is hard for Bitwuzla: a fixed test covers it",
                |&(_, index_bits, bound, scale, _)| !hard_for_bitwuzla(index_bits, bound, scale)
            )
            .prop_map(|(base, index_bits, bound, scale, offset)| Shape::Array {
                base,
                index_bits,
                bound,
                scale,
                offset
            }),
        near.prop_map(Shape::Constant),
    ]
}

/// The slot `shape` describes, adding any path constraint it needs to `path`.
fn build(pool: &mut ExprPool, shape: &Shape, keys: &[ExprId], path: &mut Vec<ExprId>) -> ExprId {
    match *shape {
        Shape::Mapping {
            key,
            base,
            offset,
            nested,
        } => {
            let base = word(pool, u64::from(base));
            let base = if nested {
                hash(pool, &[keys[2], base])
            } else {
                base
            };
            let slot = hash(pool, &[keys[usize::from(key)], base]);
            let offset = word(pool, offset);
            add(pool, slot, offset)
        }
        Shape::Array {
            base,
            index_bits,
            bound,
            scale,
            offset,
        } => {
            let base = word(pool, u64::from(base) + 10);
            let slot = hash(pool, &[base]);
            let index = var(pool, "i", index_bits);
            if let Some(bound) = bound {
                let limit = pool.word(U256::from(1u8) << bound);
                path.push(pool.ult(index, limit).unwrap());
            }
            let scale = word(pool, scale);
            let scaled = pool.bin(BinOp::Mul, index, scale).unwrap();
            let offset = word(pool, offset);
            let element = add(pool, slot, scaled);
            add(pool, element, offset)
        }
        Shape::Constant(value) => word(pool, value),
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, ..ProptestConfig::default() })]

    #[test]
    fn every_comparison_is_the_equality_under_the_axioms(a in shape(), b in shape()) {
        compare_shapes(&a, &b);
    }
}

/// Checks `slot_eq` on the slots `a` and `b` describe against Bitwuzla.
fn compare_shapes(a: &Shape, b: &Shape) {
    let mut pool = ExprPool::new();
    let keys: Vec<ExprId> = (0..3)
        .map(|i| pool.fresh_var(&format!("k{i}"), WORD))
        .collect();
    let mut path = Vec::new();
    let (x, y) = (
        build(&mut pool, a, &keys, &mut path),
        build(&mut pool, b, &keys, &mut path),
    );
    compare(&mut pool, x, y, &path);
}

/// The case of [`hard_for_bitwuzla`]'s family the search found cheapest to solve (4.7 s).
#[test]
fn a_wide_index_bounded_below_2_32_times_3_is_compared_as_equality() {
    let a = Shape::Array {
        base: 0,
        index_bits: 256,
        bound: Some(32),
        scale: 3,
        offset: 1,
    };
    let b = Shape::Mapping {
        key: 2,
        base: 1,
        offset: 3,
        nested: false,
    };
    compare_shapes(&a, &b);
}

/// Solady's ownership slot of `id`: `mstore(0x00, id)`, `mstore(0x1c, seed)`, then `id +
/// id + keccak256(0x00, 0x20)`. The seed's top bytes overwrite `id`'s low four, so the
/// hash's input is `id[255:32] ‖ 0x7d882553`, as memory hands it the bytes, and `low`
/// bytes of `id` are overwritten in general.
fn solady_slot(pool: &mut ExprPool, id: ExprId, low: u16) -> ExprId {
    let seed: U256 = U256::from(0x7d88_2553_0a5a_2e7a_u64) << 192usize;
    let mut bytes = Vec::new();
    for byte in (low..32u16).rev() {
        bytes.push(pool.extract(byte * 8 + 7, byte * 8, id).unwrap());
    }
    for &byte in &seed.to_be_bytes::<32>()[..usize::from(low)] {
        bytes.push(pool.bv_const(U256::from(byte), Width::BYTE).unwrap());
    }
    let hash = pool.keccak(&bytes).unwrap();
    let sum = add(pool, id, hash);
    add(pool, id, sum)
}

/// Whether Bitwuzla finds the Bools `a` and `b` equivalent, with no axioms: both must be
/// free of hashes.
fn equivalent(pool: &mut ExprPool, a: ExprId, b: ExprId) -> bool {
    assert!(!has_hash(pool, a) && !has_hash(pool, b));
    let same = pool.eq(a, b).unwrap();
    let query = pool.not(same).unwrap();
    let script = print(pool, query).unwrap();
    matches!(
        Solver::default().check(pool, &script).unwrap(),
        Verdict::Unsat
    )
}

#[test]
fn slots_offset_by_their_own_hash_input_compare_by_that_input() {
    let mut pool = ExprPool::new();
    let id = pool.fresh_var("id", WORD);
    let slot = solady_slot(&mut pool, id, 4);
    // Token 1's slot is a constant: a known hash plus 2.
    let one = pool.word(U256::from(1u8));
    let token_one = solady_slot(&mut pool, one, 4);
    assert!(pool.const_value(token_one).is_some());
    let formula = slot_eq(&mut pool, slot, token_one, &mut PathFacts::new(&[])).unwrap();
    let is_one = pool.eq(id, one).unwrap();
    assert!(equivalent(&mut pool, formula, is_one));
    // Two symbolic ids share a slot exactly when they are equal.
    let other = pool.fresh_var("other", WORD);
    let other_slot = solady_slot(&mut pool, other, 4);
    let formula = slot_eq(&mut pool, slot, other_slot, &mut PathFacts::new(&[])).unwrap();
    let same = pool.eq(id, other).unwrap();
    assert!(equivalent(&mut pool, formula, same));
}

#[test]
fn an_offset_with_many_bits_its_hash_input_leaves_free_keeps_the_equality() {
    let mut pool = ExprPool::new();
    let id = pool.fresh_var("id", WORD);
    // Sixteen bytes of `id` overwritten: `2 * id` has 2^129 values for one hash input.
    let slot = solady_slot(&mut pool, id, 16);
    let zero = pool.word(U256::ZERO);
    let formula = slot_eq(&mut pool, slot, zero, &mut PathFacts::new(&[])).unwrap();
    assert!(has_hash(&pool, formula));
}

#[test]
fn a_free_term_beside_a_determined_offset_needs_its_own_bound() {
    let mut pool = ExprPool::new();
    let id = pool.fresh_var("id", WORD);
    let free = pool.fresh_var("free", WORD);
    let slot = solady_slot(&mut pool, id, 4);
    let shifted = add(&mut pool, slot, free);
    let one = pool.word(U256::from(1u8));
    let token_one = solady_slot(&mut pool, one, 4);
    // Unbounded: `free` can make the slot any word, so the words are compared.
    let formula = slot_eq(&mut pool, shifted, token_one, &mut PathFacts::new(&[])).unwrap();
    assert!(has_hash(&pool, formula));
    // Bounded by the path below 2^32, it is part of the offset.
    let limit = pool.word(U256::from(1u64 << 32));
    let small = pool.ult(free, limit).unwrap();
    let formula = slot_eq(&mut pool, shifted, token_one, &mut PathFacts::new(&[small])).unwrap();
    assert!(!has_hash(&pool, formula));
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 256, ..ProptestConfig::default() })]

    /// The decoded comparison of Solady slots agrees with the real Keccak-256 slots at
    /// concrete ids, some sharing the hash input and differing only in the low bytes.
    #[test]
    fn decoded_solady_slots_agree_with_real_keccak(
        a in any::<[u8; 32]>(),
        low in any::<u32>(),
        kind in 0..3u8,
    ) {
        let a = U256::from_be_bytes(a);
        let b = match kind {
            0 => a,
            1 => (a & !U256::from(u32::MAX)) | U256::from(low),
            _ => U256::from(low),
        };
        let mut pool = ExprPool::new();
        let id = pool.fresh_var("id", WORD);
        let slot = solady_slot(&mut pool, id, 4);
        let b_word = pool.word(b);
        let b_slot = solady_slot(&mut pool, b_word, 4);
        let formula = slot_eq(&mut pool, slot, b_slot, &mut PathFacts::new(&[])).unwrap();
        // A constant slot decodes only within 2^64 above its hash, so up to token 2^63.
        if b < U256::from(1u64 << 63) {
            prop_assert!(!has_hash(&pool, formula));
        }
        let a_word = pool.word(a);
        let a_slot = solady_slot(&mut pool, a_word, 4);
        let real = pool.const_value(a_slot).unwrap() == pool.const_value(b_slot).unwrap();
        let Node::Var(var) = *pool.node(id) else { panic!("a variable") };
        let mut model = ouroboros_expr::Model::new();
        model.assign(&pool, var, ouroboros_expr::Value::Bv { value: a, width: Width::WORD }).unwrap();
        let decoded = ouroboros_expr::eval(&pool, &model, formula);
        prop_assert_eq!(decoded, ouroboros_expr::Value::Bool(real));
    }
}

/// A condition is decided by a constraint that holds it whole or as one of its conjuncts,
/// as on the forks a merged `a && b` saved; a disjunction decides none of its parts.
#[test]
fn a_conjunct_of_a_constraint_is_decided() {
    let mut pool = ExprPool::new();
    let [a, b, c] = ["a", "b", "c"].map(|name| pool.var(name, Sort::Bool).unwrap());
    let a_and_b = pool.and(a, b).unwrap();
    let both = pool.and(a_and_b, c).unwrap();
    let not_a = pool.not(a).unwrap();
    let not_c = pool.not(c).unwrap();
    assert_eq!(decided(&pool, &[both], a), Some(true));
    assert_eq!(decided(&pool, &[both], not_c), Some(false));
    let b_or_c = pool.or(b, c).unwrap();
    let neither = pool.not(b_or_c).unwrap();
    assert_eq!(decided(&pool, &[neither], c), Some(false));
    assert_eq!(decided(&pool, &[neither], not_c), Some(true));
    let not_both = pool.not(a_and_b).unwrap();
    assert_eq!(decided(&pool, &[not_both], a), None);
    assert_eq!(decided(&pool, &[b_or_c], b), None);
    assert_eq!(decided(&pool, &[not_a, b], not_a), Some(true));
}
