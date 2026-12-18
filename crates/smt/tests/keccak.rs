//! The Keccak-256 assumptions final queries carry, checked by Bitwuzla: each rules out
//! what real hashes can't do, and none rules out what they can. Needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Value, Width, eval};
use ouroboros_smt::{Solver, Verdict, keccak_axioms, print};

const WORD: Sort = Sort::BitVec(Width::WORD);

fn check(pool: &mut ExprPool, query: ExprId, with_axioms: bool) -> Verdict {
    let query = if with_axioms {
        let axioms = keccak_axioms(pool, query).unwrap();
        pool.and(query, axioms).unwrap()
    } else {
        query
    };
    let script = print(pool, query).unwrap();
    Solver::default().check(pool, &script).unwrap()
}

/// Unsat only with the axioms: without them the solver is free to collide.
fn ruled_out_by_the_axioms(pool: &mut ExprPool, query: ExprId) {
    assert!(matches!(check(pool, query, false), Verdict::Sat(_)));
    let verdict = check(pool, query, true);
    assert!(matches!(verdict, Verdict::Unsat), "{verdict:?}");
}

/// Bytes of a variable word, most significant first.
fn bytes(pool: &mut ExprPool, word: ExprId, len: u16) -> Vec<ExprId> {
    (0..len)
        .rev()
        .map(|byte| pool.extract(byte * 8 + 7, byte * 8, word).unwrap())
        .collect()
}

fn hash_of_var(pool: &mut ExprPool, name: &str, len: u16) -> (ExprId, ExprId) {
    let var = pool.var(name, WORD).unwrap();
    let input = bytes(pool, var, len);
    (var, pool.keccak(&input).unwrap())
}

/// `a` and `b` equal to one word `h`: two hashes colliding, stated so the pool, which
/// folds `a == b` between Keccak applications to their inputs' equality, keeps it for the
/// axioms to rule out.
fn collide(pool: &mut ExprPool, a: ExprId, b: ExprId) -> ExprId {
    let h = pool.var("h", WORD).unwrap();
    let (a_is_h, b_is_h) = (pool.eq(a, h).unwrap(), pool.eq(b, h).unwrap());
    pool.and(a_is_h, b_is_h).unwrap()
}

fn differ(pool: &mut ExprPool, a: ExprId, b: ExprId) -> ExprId {
    let same = pool.eq(a, b).unwrap();
    pool.not(same).unwrap()
}

#[test]
fn distinct_inputs_of_one_length_hash_differently() {
    let mut pool = ExprPool::new();
    let (x, hx) = hash_of_var(&mut pool, "x", 32);
    let (y, hy) = hash_of_var(&mut pool, "y", 32);
    let inputs_differ = differ(&mut pool, x, y);
    let collision = collide(&mut pool, hx, hy);
    let query = pool.and(inputs_differ, collision).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

#[test]
fn inputs_of_different_lengths_hash_differently() {
    let mut pool = ExprPool::new();
    let (_, one) = hash_of_var(&mut pool, "x", 1);
    let (_, two) = hash_of_var(&mut pool, "y", 2);
    let query = collide(&mut pool, one, two);
    ruled_out_by_the_axioms(&mut pool, query);
}

#[test]
fn addresses_from_distinct_inputs_differ() {
    let mut pool = ExprPool::new();
    let (x, hx) = hash_of_var(&mut pool, "x", 32);
    let (y, hy) = hash_of_var(&mut pool, "y", 32);
    let inputs_differ = differ(&mut pool, x, y);
    let (ax, ay) = (
        pool.extract(159, 0, hx).unwrap(),
        pool.extract(159, 0, hy).unwrap(),
    );
    let collide = pool.eq(ax, ay).unwrap();
    let query = pool.and(inputs_differ, collide).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

#[test]
fn a_known_hash_has_only_its_own_input() {
    let mut pool = ExprPool::new();
    let seven: Vec<ExprId> = U256::from(7u8)
        .to_be_bytes::<32>()
        .iter()
        .map(|&byte| pool.bv_const(U256::from(byte), Width::BYTE).unwrap())
        .collect();
    let known = pool.keccak(&seven).unwrap();
    assert!(pool.const_value(known).is_some(), "a constant input folds");
    let (x, hx) = hash_of_var(&mut pool, "x", 32);
    let hits = pool.eq(hx, known).unwrap();
    let seven_word = pool.word(U256::from(7u8));
    let other = differ(&mut pool, x, seven_word);
    let query = pool.and(hits, other).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
    // The input itself still hashes to it.
    match check(&mut pool, hits, true) {
        Verdict::Sat(model) => {
            assert_eq!(
                eval(&pool, &model, x),
                Value::Bv {
                    value: U256::from(7u8),
                    width: Width::WORD
                }
            );
        }
        verdict @ (Verdict::SatAbstracted(_) | Verdict::Unsat | Verdict::Unknown { .. }) => {
            panic!("x = 7 hashes to the known hash: {verdict:?}")
        }
    }
}

fn const_bytes(pool: &mut ExprPool, words: &[U256]) -> Vec<ExprId> {
    words
        .iter()
        .flat_map(|word| word.to_be_bytes::<32>())
        .map(|byte| pool.bv_const(U256::from(byte), Width::BYTE).unwrap())
        .collect()
}

#[test]
fn a_known_input_hashes_only_to_its_known_hash() {
    let mut pool = ExprPool::new();
    let seven = const_bytes(&mut pool, &[U256::from(7u8)]);
    let known = pool.keccak(&seven).unwrap();
    let (x, hx) = hash_of_var(&mut pool, "x", 32);
    let seven_word = pool.word(U256::from(7u8));
    let is_seven = pool.eq(x, seven_word).unwrap();
    let other = differ(&mut pool, hx, known);
    let query = pool.and(is_seven, other).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

/// A mapping slot, `keccak(key . slot)`: the shape of `_balances[ownerOf(id)]`, where the
/// key is symbolic and setUp wrote the slot of a concrete key.
#[test]
fn a_known_two_word_input_hashes_only_to_its_known_hash() {
    let mut pool = ExprPool::new();
    let (key, slot) = (U256::from(0x1002u16), U256::from(3u8));
    let concrete = const_bytes(&mut pool, &[key, slot]);
    let known = pool.keccak(&concrete).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let slot_word = pool.word(slot);
    let mut input = bytes(&mut pool, x, 32);
    input.extend(bytes(&mut pool, slot_word, 32));
    let hx = pool.keccak(&input).unwrap();
    let key_word = pool.word(key);
    let is_key = pool.eq(x, key_word).unwrap();
    let other = differ(&mut pool, hx, known);
    let query = pool.and(is_key, other).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

/// A Merkle root setUp computed: the query holds only the root, and the inner node is a
/// word of the root's input. Without the inner node's own axioms the solver may give
/// `keccak(x)` that node's value for any `x`, a preimage no replay can reproduce.
#[test]
fn a_known_hash_inside_a_known_input_has_only_its_own_input() {
    let mut pool = ExprPool::new();
    let seven = const_bytes(&mut pool, &[U256::from(7u8)]);
    let inner = pool.keccak(&seven).unwrap();
    let inner_value = pool.const_value(inner).unwrap();
    let outer = const_bytes(&mut pool, &[inner_value, U256::from(9u8)]);
    let root = pool.keccak(&outer).unwrap();
    let (x, hx) = hash_of_var(&mut pool, "x", 32);
    let nine = pool.word(U256::from(9u8));
    let mut input = bytes(&mut pool, hx, 32);
    input.extend(bytes(&mut pool, nine, 32));
    let node = pool.keccak(&input).unwrap();
    let hits = pool.eq(node, root).unwrap();
    let seven_word = pool.word(U256::from(7u8));
    let other = differ(&mut pool, x, seven_word);
    let query = pool.and(hits, other).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
    assert!(matches!(check(&mut pool, hits, true), Verdict::Sat(_)));
}

/// A storage base an ERC-1967-style contract picks, `keccak(name) - 1024`, below a known hash:
/// a mapping entry's slot, a hash plus a field offset, never lands on it.
#[test]
fn a_hash_stays_far_from_a_constant_just_below_a_known_hash() {
    let mut pool = ExprPool::new();
    let known = pool.keccak_bytes(b"eip1967.splits.storage");
    let base = pool.word(known - U256::from(1024u16));
    let x = pool.var("x", WORD).unwrap();
    let mut input = bytes(&mut pool, x, 32);
    input.extend(bytes(&mut pool, base, 32));
    let entry = pool.keccak(&input).unwrap();
    let one = pool.word(U256::from(1u8));
    let field = pool.bin(BinOp::Add, entry, one).unwrap();
    let query = pool.eq(field, base).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

#[test]
fn no_nonempty_input_hashes_to_the_empty_hash() {
    let mut pool = ExprPool::new();
    let (_, hx) = hash_of_var(&mut pool, "x", 1);
    let empty = pool.word(U256::from_be_bytes(alloy_primitives::KECCAK256_EMPTY.0));
    let query = pool.eq(hx, empty).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

#[test]
fn a_hash_is_never_a_small_slot_and_a_small_offset_never_wraps_it() {
    let mut pool = ExprPool::new();
    let (_, hx) = hash_of_var(&mut pool, "x", 32);
    let offset = pool.var("offset", WORD).unwrap();
    let limit = pool.word(U256::from(1u8) << 64usize);
    let small = pool.ult(offset, limit).unwrap();
    let slot = pool.bin(BinOp::Add, hx, offset).unwrap();
    let wraps = pool.ult(slot, hx).unwrap();
    let query = pool.and(small, wraps).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
    // A plain state variable's slot: below 2^64.
    let slot = pool.var("slot", WORD).unwrap();
    let low = pool.ult(slot, limit).unwrap();
    let aliases = pool.eq(hx, slot).unwrap();
    let query = pool.and(low, aliases).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

#[test]
fn equal_inputs_still_hash_equally() {
    let mut pool = ExprPool::new();
    let (x, hx) = hash_of_var(&mut pool, "x", 32);
    let (y, hy) = hash_of_var(&mut pool, "y", 32);
    let collide = pool.eq(hx, hy).unwrap();
    match check(&mut pool, collide, true) {
        Verdict::Sat(model) => assert_eq!(eval(&pool, &model, x), eval(&pool, &model, y)),
        verdict @ (Verdict::SatAbstracted(_) | Verdict::Unsat | Verdict::Unknown { .. }) => {
            panic!("x = y collides: {verdict:?}")
        }
    }
}

#[test]
fn a_query_without_hashes_gets_no_axioms() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(U256::from(1u8));
    let query = pool.eq(x, one).unwrap();
    let axioms = keccak_axioms(&mut pool, query).unwrap();
    assert_eq!(pool.bool_value(axioms), Some(true));
}

#[test]
fn distinct_hashes_are_far_apart() {
    // The slot right after one array's slots, or a few after, is never another's.
    let mut pool = ExprPool::new();
    let (_, hx) = hash_of_var(&mut pool, "x", 32);
    let (_, hy) = hash_of_var(&mut pool, "y", 32);
    let inputs_differ = differ(&mut pool, hx, hy);
    let offset = pool.var("offset", WORD).unwrap();
    let limit = pool.word(U256::from(1u8) << 64usize);
    let small = pool.ult(offset, limit).unwrap();
    let next = pool.bin(BinOp::Add, hx, offset).unwrap();
    let lands = pool.eq(next, hy).unwrap();
    let query = pool.and(inputs_differ, small).unwrap();
    let query = pool.and(query, lands).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
}

/// A CREATE2 address from a hash of `salt`, and the address word a test compares it with.
fn create2_address(pool: &mut ExprPool) -> ExprId {
    let (_, hash) = hash_of_var(pool, "salt", 32);
    pool.created_address(hash).unwrap()
}

#[test]
fn a_create2_address_is_no_concrete_address() {
    let mut pool = ExprPool::new();
    let address = create2_address(&mut pool);
    // Folded at once, so exploration never sees the other side.
    let target = pool.word(U256::from(0x1234u16));
    assert_eq!(pool.eq(address, target).unwrap(), pool.bool_const(false));
    // Through a variable equal to a constant, only the axioms rule it out.
    let other = pool.var("other", WORD).unwrap();
    let at = pool.eq(address, other).unwrap();
    let concrete = pool.eq(other, target).unwrap();
    let query = pool.and(at, concrete).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
    // Nor an account id: the low 160 bits of an id have the reserved prefix on top.
    let id = pool.word(ouroboros_expr::ACCOUNT_ID_PREFIX << 64usize);
    let mask = pool.word((U256::from(1u8) << 64usize) - U256::from(1u8));
    let low = pool.bin(BinOp::And, other, mask).unwrap();
    let high = pool.bin(BinOp::Sub, other, low).unwrap();
    let is_id = pool.eq(high, id).unwrap();
    let query = pool.and(at, is_id).unwrap();
    ruled_out_by_the_axioms(&mut pool, query);
    // A symbolic input may still be the address.
    assert!(matches!(check(&mut pool, at, true), Verdict::Sat(_)));
}
