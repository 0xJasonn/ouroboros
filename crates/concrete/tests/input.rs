//! Typed fuzzer inputs: every call drawn, mutated or shrunk decodes with alloy's decoder and
//! re-encodes to the same bytes (canonical), and each leaf stays within its type.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_dyn_abi::{DynSolType, DynSolValue, Specifier};
use alloy_json_abi::Function;
use alloy_primitives::{Address, U256, address};
use ouroboros_concrete::input::{
    Domain, MAX_ARRAY, MAX_BYTES, MAX_LEARNED, MAX_TUPLES, Rng, calldata, draw, draw_call,
    holdings, leaf_words, leaves, magnitude, mutate_call, round, set_leaf, shrink_call, shrinks,
    uint_leaves, value, word_within,
};
use ouroboros_evm::abi::{ArgValue, Scalar, Type};
use ouroboros_expr::Width;
use proptest::prelude::*;

const KNOWN: Address = address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496");
const FRESH: Address = address!("0x00000000000000000000000000000000DeaDBeef");

fn domain() -> Domain {
    Domain::new(vec![Address::ZERO, KNOWN, FRESH])
}

/// A function's argument types, ours and alloy's.
fn signature(text: &str) -> (Vec<Type>, DynSolType) {
    let function = Function::parse(text).unwrap();
    let ours = function
        .inputs
        .iter()
        .map(|p| Type::of(p).unwrap())
        .collect();
    let alloys = function
        .inputs
        .iter()
        .map(|p| p.resolve().unwrap())
        .collect();
    (ours, DynSolType::Tuple(alloys))
}

/// Signatures covering every kind of type, nested.
const SIGNATURES: [&str; 6] = [
    "f(uint8,int8,int256,uint256,bool,address,bytes1,bytes32,bytes4)",
    "f(uint64[],bytes,string)",
    "f(int16[3],(uint8,bytes)[],address[2][])",
    "f((bool,(int24,string[])),bytes32[])",
    "f(uint256[][],string)",
    "f()",
];

/// That `args` decode as `alloys`, re-encode to the same bytes, and hold no word with bits
/// outside its type: alloy keeps a `uintN`, `intN` or `bytesN` word whole when decoding, so
/// re-encoding alone wouldn't show those.
fn assert_canonical(args: &[ArgValue<U256>], alloys: &DynSolType) {
    let data = calldata([1, 2, 3, 4], args);
    let decoded = alloys.abi_decode_params(&data[4..]).unwrap();
    assert_eq!(decoded.abi_encode_params(), data[4..], "{args:?}");
    assert!(fits(&decoded), "{args:?}");
}

/// Whether every `uintN`, `intN` and `bytesN` in `value` is within its type.
fn fits(value: &DynSolValue) -> bool {
    if let Some((value, bits)) = value.as_uint() {
        return bits == 256 || value >> bits == U256::ZERO;
    }
    if let Some((value, bits)) = value.as_int() {
        let raw = value.into_raw();
        let mask = if bits == 256 {
            U256::MAX
        } else {
            (U256::from(1u8) << bits) - U256::from(1u8)
        };
        let low = raw & mask;
        let extended = if low.bit(bits - 1) { low | !mask } else { low };
        return extended == raw;
    }
    if let Some((word, size)) = value.as_fixed_bytes() {
        return word[size..].iter().all(|&byte| byte == 0);
    }
    value
        .as_array()
        .or_else(|| value.as_fixed_array())
        .or_else(|| value.as_tuple())
        .is_none_or(|items| items.iter().all(fits))
}

/// That every leaf is within its type and every address in the domain.
fn assert_in_type(value: &ArgValue<U256>, domain: &Domain) {
    match value {
        ArgValue::Scalar(scalar, leaf) => {
            assert!(*leaf <= scalar.width().mask(), "{scalar:?} {leaf:#x}");
            match scalar {
                Scalar::Bool => assert!(*leaf <= U256::from(1u8)),
                Scalar::Address => {
                    let address = Address::from_word((*leaf).into());
                    assert!(domain.addresses.contains(&address), "{address}");
                }
                Scalar::Uint(_) | Scalar::Int(_) | Scalar::FixedBytes(_) => {}
            }
        }
        ArgValue::Bytes { chunks, .. } => {
            let len: usize = chunks.iter().map(|&(_, size)| size).sum();
            assert!(len <= MAX_BYTES);
            for &(leaf, size) in chunks {
                assert!((1..=32).contains(&size));
                assert!(leaf < U256::from(1u8) << (size * 8) || size == 32);
            }
        }
        ArgValue::Array { dynamic, items } => {
            assert!(!dynamic || items.len() <= MAX_ARRAY);
            for item in items {
                assert_in_type(item, domain);
            }
        }
        ArgValue::Tuple(items) => {
            for item in items {
                assert_in_type(item, domain);
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn drawn_mutated_and_shrunk_calls_are_canonical(seed in any::<u64>()) {
        let domain = domain();
        let mut rng = Rng::new(seed);
        for text in SIGNATURES {
            let (inputs, alloys) = signature(text);
            let mut args = draw_call(&inputs, &[], &domain, &mut rng);
            for _ in 0..16 {
                assert_canonical(&args, &alloys);
                for arg in &args {
                    assert_in_type(arg, &domain);
                }
                for simpler in shrink_call(&args, &domain) {
                    assert_canonical(&simpler, &alloys);
                    prop_assert_ne!(&simpler, &args);
                }
                mutate_call(&mut args, &inputs, &domain, &mut rng);
            }
        }
    }
}

#[test]
fn the_same_seed_draws_the_same_calls() {
    let (inputs, _) = signature(SIGNATURES[2]);
    let calls = |seed| {
        let mut rng = Rng::new(seed);
        (0..20)
            .map(|_| draw_call(&inputs, &[], &domain(), &mut rng))
            .collect::<Vec<_>>()
    };
    assert_eq!(calls(7), calls(7));
    assert_ne!(calls(7), calls(8));
}

#[test]
fn a_zero_seed_still_moves() {
    let mut rng = Rng::new(0);
    let first = rng.next_u64();
    assert_ne!(first, 0);
    assert_ne!(rng.next_u64(), first);
    assert_eq!(rng.below(0), 0);
}

#[test]
fn signed_leaves_reach_both_ends_and_unsigned_ones_stay_masked() {
    let ty = Type::Scalar(Scalar::parse("int8").unwrap());
    let mut rng = Rng::new(3);
    let leaves: Vec<U256> = (0..2000)
        .map(|_| leaf(&draw(&ty, &domain(), &mut rng)).unwrap())
        .collect();
    // -128 is 0x80 and 127 is 0x7f within 8 bits; -1 is 0xff.
    for edge in [0x80u8, 0x7f, 0xff, 0] {
        assert!(leaves.contains(&U256::from(edge)), "{edge:#x}");
    }
    assert!(leaves.iter().all(|leaf| *leaf <= U256::from(0xffu8)));
}

#[test]
fn dynamic_lengths_favour_the_defaults_and_the_ends() {
    let mut rng = Rng::new(5);
    let array = Type::Array {
        element: Box::new(Type::Scalar(Scalar::Bool)),
        length: None,
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut bytes_seen = std::collections::BTreeSet::new();
    for _ in 0..400 {
        seen.insert(length(&draw(&array, &domain(), &mut rng)));
        bytes_seen.insert(length(&draw(
            &Type::Bytes { text: false },
            &domain(),
            &mut rng,
        )));
    }
    for len in [0, 1, 2, MAX_ARRAY] {
        assert!(seen.contains(&len), "array length {len}: {seen:?}");
    }
    assert!(seen.iter().all(|&len| len <= MAX_ARRAY));
    for len in [0, 65, MAX_BYTES] {
        assert!(bytes_seen.contains(&len), "bytes length {len}");
    }
    assert!(
        bytes_seen.len() > 10,
        "lengths between the favoured ones too"
    );
}

#[test]
fn every_address_in_the_domain_is_drawn_the_fresh_one_too() {
    let mut rng = Rng::new(13);
    let domain = domain();
    let drawn: std::collections::BTreeSet<U256> = (0..200)
        .map(|_| leaf(&draw(&Type::Scalar(Scalar::Address), &domain, &mut rng)).unwrap())
        .collect();
    let all: std::collections::BTreeSet<U256> = domain
        .addresses
        .iter()
        .map(|address| U256::from_be_slice(address.as_slice()))
        .collect();
    assert_eq!(drawn, all);
}

/// A learned address joins the pool once, after those the run started with; past
/// `MAX_LEARNED` the newest takes a learned one's place, never a starting one's, in an order
/// the seed repeats; and a learned one is drawn.
#[test]
fn learned_addresses_join_the_pool_bounded_and_seeded() {
    let learned = |n: u16| Address::left_padding_from(&(0x1000 + n).to_be_bytes());
    let fill = |seed: u64| {
        let mut rng = Rng::new(seed);
        let mut domain = domain();
        domain.learn_address(KNOWN, &mut rng);
        domain.learn_address(learned(0), &mut rng);
        domain.learn_address(learned(0), &mut rng);
        assert_eq!(domain.addresses, [Address::ZERO, KNOWN, FRESH, learned(0)]);
        for n in 1..=u16::try_from(MAX_LEARNED).unwrap() + 4 {
            domain.learn_address(learned(n), &mut rng);
        }
        domain
    };
    let domain = fill(5);
    assert_eq!(domain.addresses.len(), 3 + MAX_LEARNED);
    assert_eq!(domain.addresses[..3], [Address::ZERO, KNOWN, FRESH]);
    let last = learned(u16::try_from(MAX_LEARNED).unwrap() + 4);
    assert!(domain.addresses.contains(&last));
    assert_eq!(fill(5).addresses, domain.addresses);
    let mut rng = Rng::new(9);
    let leaf_of = |address: Address| U256::from_be_slice(address.as_slice());
    assert!((0..2000).any(
        |_| leaf(&draw(&Type::Scalar(Scalar::Address), &domain, &mut rng)) == Some(leaf_of(last))
    ));
}

/// A learned `bytesN` is drawn for that N only, a learned `string` for `string` arguments
/// only and a learned `bytes` for `bytes` ones only; each pool keeps a value once, at most
/// `MAX_LEARNED`, and no `bytes` longer than `MAX_BYTES`.
#[test]
fn learned_fixed_bytes_and_strings_are_drawn_for_their_own_type() {
    let mut rng = Rng::new(3);
    let mut domain = domain();
    domain.words = vec![U256::from(5u8)];
    let tag = U256::from(0xdead_beef_u32);
    domain.learn_fixed(4, tag, &mut rng);
    domain.learn_fixed(4, tag, &mut rng);
    domain.learn_fixed(0, tag, &mut rng);
    domain.learn_fixed(33, tag, &mut rng);
    assert_eq!(domain.fixed[3], [tag]);
    assert_eq!(domain.fixed.iter().map(Vec::len).sum::<usize>(), 1);
    domain.learn_bytes(true, b"hello".to_vec(), &mut rng);
    domain.learn_bytes(false, vec![0xab; 3], &mut rng);
    domain.learn_bytes(false, vec![0; MAX_BYTES + 1], &mut rng);
    assert_eq!(
        domain.learned_bytes,
        [vec![vec![0xab; 3]], vec![b"hello".to_vec()]]
    );
    for n in 0..MAX_LEARNED + 3 {
        domain.learn_fixed(2, U256::from(n), &mut rng);
    }
    assert_eq!(domain.fixed[1].len(), MAX_LEARNED);
    let drawn = |ty: &Type, rng: &mut Rng| -> Vec<ArgValue<U256>> {
        (0..600).map(|_| draw(ty, &domain, rng)).collect()
    };
    let scalar = |ty: &str| Type::Scalar(Scalar::parse(ty).unwrap());
    assert!(
        drawn(&scalar("bytes4"), &mut rng)
            .iter()
            .any(|v| leaf(v) == Some(tag))
    );
    assert!(
        !drawn(&scalar("bytes8"), &mut rng)
            .iter()
            .any(|v| leaf(v) == Some(tag))
    );
    let data = |value: &ArgValue<U256>| match value {
        ArgValue::Bytes { chunks, .. } => chunks.clone(),
        ArgValue::Scalar(..) | ArgValue::Array { .. } | ArgValue::Tuple(_) => Vec::new(),
    };
    let hello = vec![(U256::from_be_slice(b"hello"), 5)];
    let bytes = vec![(U256::from_be_slice(&[0xab; 3]), 3)];
    let strings = drawn(&Type::Bytes { text: true }, &mut rng);
    assert!(strings.iter().any(|v| data(v) == hello));
    assert!(!strings.iter().any(|v| data(v) == bytes));
    let raw = drawn(&Type::Bytes { text: false }, &mut rng);
    assert!(raw.iter().any(|v| data(v) == bytes));
    assert!(!raw.iter().any(|v| data(v) == hello));
}

#[test]
fn the_top_of_a_length_range_is_favoured_with_nothing_else_favoured() {
    let mut domain = domain();
    domain.array_lengths.clear();
    domain.bytes_lengths.clear();
    let mut rng = Rng::new(17);
    let array = Type::Array {
        element: Box::new(Type::Scalar(Scalar::Bool)),
        length: None,
    };
    let (mut longest_arrays, mut longest_bytes) = (0, 0);
    for _ in 0..400 {
        longest_arrays += usize::from(length(&draw(&array, &domain, &mut rng)) == MAX_ARRAY);
        longest_bytes +=
            usize::from(length(&draw(&Type::Bytes { text: true }, &domain, &mut rng)) == MAX_BYTES);
    }
    // Half the draws pick an end, half of those the top: about 100 of 400, against about 6
    // and 0.2 from uniform draws alone.
    assert!(longest_arrays > 60, "{longest_arrays}");
    assert!(longest_bytes > 60, "{longest_bytes}");
}

#[test]
fn signed_edges_reach_the_top_of_a_wide_range() {
    let ty = Type::Scalar(Scalar::parse("int256").unwrap());
    let mut rng = Rng::new(19);
    let leaves: Vec<U256> = (0..400)
        .map(|_| leaf(&draw(&ty, &domain(), &mut rng)).unwrap())
        .collect();
    // Only the edge draws make these: int256's maximum and -1.
    assert!(leaves.contains(&(U256::MAX >> 1)));
    assert!(leaves.contains(&U256::MAX));
}

#[test]
fn fixed_arrays_keep_their_length_under_mutation() {
    let (inputs, _) = signature("f(uint8[3])");
    let mut rng = Rng::new(9);
    let mut args = draw_call(&inputs, &[], &domain(), &mut rng);
    for _ in 0..200 {
        mutate_call(&mut args, &inputs, &domain(), &mut rng);
        assert_eq!(length(&args[0]), 3);
    }
}

/// A changed integer can carry: from 0x13fffffff, adding 32 sets bit 30 and keeps the low
/// bits, which no bit flip, step of at most 16 or likely redraw gives; taking 2^31 away
/// borrows from bit 32, where a flip would set bit 31.
#[test]
fn a_changed_integer_moves_by_a_power_of_two_either_way() {
    let changed = changed("uint64", U256::from(0x1_3fff_ffffu64), 23);
    assert!(changed.contains(&U256::from(0x1_4000_001fu64)));
    assert!(changed.contains(&U256::from(0xbfff_ffffu64)));
    assert!(changed.iter().all(|leaf| *leaf <= U256::from(u64::MAX)));
}

/// The values an argument of type `ty` starting at `start` changes to, over 4000 changes.
fn changed(ty: &str, start: U256, seed: u64) -> std::collections::BTreeSet<U256> {
    let (inputs, _) = signature(&format!("f({ty})"));
    let mut rng = Rng::new(seed);
    (0..4000)
        .map(|_| {
            let mut args = vec![ArgValue::Scalar(Scalar::parse(ty).unwrap(), start)];
            mutate_call(&mut args, &inputs, &domain(), &mut rng);
            leaf(&args[0]).unwrap()
        })
        .collect()
}

/// An unsigned power-of-two step stops at 0 and at the largest value instead of wrapping:
/// from 0 no change lands at 2^64 - 2^k past the small steps' reach, and from the largest
/// none at 2^k - 1. Fresh draws make some such words as they are (numbers under 1000, 2^63,
/// the largest value of a narrower type), so the checks skip those k. A signed one still
/// wraps: from 0, -2^k is a small change.
#[test]
fn an_unsigned_power_of_two_step_saturates_and_a_signed_one_wraps() {
    let max = U256::from(u64::MAX);
    let wraps_down = |k: u32| (U256::ONE << 64) - (U256::ONE << k);
    let wraps_up = |k: u32| (U256::ONE << k) - U256::ONE;
    let ks = || (10..60).filter(|k| k % 8 != 0);
    let from_zero = changed("uint64", U256::ZERO, 29);
    assert!(from_zero.contains(&(U256::ONE << 40)));
    let hit: Vec<u32> = ks()
        .filter(|&k| from_zero.contains(&wraps_down(k)))
        .collect();
    assert!(hit.is_empty(), "{hit:?}");
    let from_max = changed("uint64", max, 31);
    assert!(from_max.contains(&(max - (U256::ONE << 40))));
    let hit: Vec<u32> = ks().filter(|&k| from_max.contains(&wraps_up(k))).collect();
    assert!(hit.is_empty(), "{hit:?}");
    let signed = changed("int64", U256::ZERO, 37);
    assert!(ks().any(|k| signed.contains(&wraps_down(k))));
}

/// Shrinks greedily, taking the first simpler call every time, until there is none or
/// 10,000 steps have gone by (then the caller's comparison fails).
fn shrink_fully(mut args: Vec<ArgValue<U256>>, domain: &Domain) -> Vec<ArgValue<U256>> {
    for _ in 0..10_000 {
        match shrink_call(&args, domain).into_iter().next() {
            Some(simpler) => args = simpler,
            None => break,
        }
    }
    args
}

/// A scalar's leaf.
fn leaf(value: &ArgValue<U256>) -> Option<U256> {
    match value {
        ArgValue::Scalar(_, leaf) => Some(*leaf),
        ArgValue::Bytes { .. } | ArgValue::Array { .. } | ArgValue::Tuple(_) => None,
    }
}

/// The items in an array or tuple, or the bytes in `bytes`; 0 for a scalar.
fn length(value: &ArgValue<U256>) -> usize {
    match value {
        ArgValue::Scalar(..) => 0,
        ArgValue::Bytes { chunks, .. } => chunks.iter().map(|&(_, size)| size).sum(),
        ArgValue::Array { items, .. } | ArgValue::Tuple(items) => items.len(),
    }
}

#[test]
fn shrinking_ends_at_zeros_and_empties() {
    let (inputs, _) = signature("f(uint256[],string,int8,address,(bool,bytes4)[2])");
    let domain = domain();
    let mut rng = Rng::new(11);
    for _ in 0..20 {
        let args = draw_call(&inputs, &[], &domain, &mut rng);
        let simplest = shrink_fully(args, &domain);
        let zero_pair = ArgValue::Tuple(vec![
            ArgValue::Scalar(Scalar::Bool, U256::ZERO),
            ArgValue::Scalar(Scalar::FixedBytes(4), U256::ZERO),
        ]);
        assert_eq!(
            simplest,
            vec![
                ArgValue::Array {
                    dynamic: true,
                    items: Vec::new()
                },
                ArgValue::Bytes {
                    text: true,
                    chunks: Vec::new()
                },
                ArgValue::Scalar(Scalar::parse("int8").unwrap(), U256::ZERO),
                ArgValue::Scalar(Scalar::Address, U256::ZERO),
                ArgValue::Array {
                    dynamic: false,
                    items: vec![zero_pair.clone(), zero_pair]
                },
            ]
        );
    }
}

#[test]
fn a_negative_leaf_shrinks_to_zero_one_or_toward_zero() {
    let int8 = Scalar::parse("int8").unwrap();
    // -100 within 8 bits is 0x9c; halved toward zero it is -50, 0xce.
    let shrunk = shrinks(&ArgValue::Scalar(int8, U256::from(0x9cu8)), &domain());
    assert_eq!(
        shrunk,
        vec![
            ArgValue::Scalar(int8, U256::ZERO),
            ArgValue::Scalar(int8, U256::ONE),
            ArgValue::Scalar(int8, U256::from(0xceu8)),
        ]
    );
    // 0 is simplest, 1 shrinks only to 0, and 2 to 0 and 1, its half.
    let uint8 = Scalar::parse("uint8").unwrap();
    for (leaf, simpler) in [(0u8, vec![]), (1, vec![0u8]), (2, vec![0, 1])] {
        let shrunk = shrinks(&ArgValue::Scalar(uint8, U256::from(leaf)), &domain());
        let expected: Vec<ArgValue<U256>> = simpler
            .into_iter()
            .map(|leaf| ArgValue::Scalar(uint8, U256::from(leaf)))
            .collect();
        assert_eq!(shrunk, expected);
    }
}

#[test]
fn each_leaf_names_its_word_and_a_hint_there_changes_only_it() {
    let (_, alloys) = signature("f(uint8,bytes,uint16[2])");
    let args = vec![
        ArgValue::Scalar(Scalar::parse("uint8").unwrap(), U256::from(7u8)),
        ArgValue::Bytes {
            text: false,
            chunks: vec![(U256::from(0xaau8), 1)],
        },
        ArgValue::Array {
            dynamic: false,
            items: vec![
                ArgValue::Scalar(Scalar::parse("uint16").unwrap(), U256::from(1u8)),
                ArgValue::Scalar(Scalar::parse("uint16").unwrap(), U256::from(2u8)),
            ],
        },
    ];
    // Heads: uint8, the bytes offset, uint16, uint16; then the length and its one chunk.
    assert_eq!(leaf_words(&args), vec![0, 5, 2, 3]);
    let before = calldata([0; 4], &args);
    for (leaf, word) in leaf_words(&args).into_iter().enumerate() {
        // A word wider than every type: cut to the leaf's width.
        let hinted = set_leaf(&args, leaf, U256::MAX);
        assert_canonical(&hinted, &alloys);
        for arg in &hinted {
            assert_in_type(arg, &domain());
        }
        let after = calldata([0; 4], &hinted);
        assert_eq!(before.len(), after.len());
        for at in 0..before.len() / 32 {
            let range = 4 + 32 * at..4 + 32 * (at + 1);
            assert_eq!(
                before[range.clone()] == after[range],
                at != word,
                "leaf {leaf}, word {at}"
            );
        }
    }
}

fn list(element: Type) -> Type {
    Type::Array {
        element: Box::new(element),
        length: None,
    }
}

/// How many of the draws' values `of` picks have length `wanted`; a missing part
/// doesn't count.
fn with_length(
    draws: &[Vec<ArgValue<U256>>],
    of: impl Fn(&[ArgValue<U256>]) -> Option<&ArgValue<U256>>,
    wanted: usize,
) -> usize {
    draws
        .iter()
        .filter(|args| of(args).is_some_and(|value| length(value) == wanted))
        .count()
}

fn item(value: &ArgValue<U256>, at: usize) -> Option<&ArgValue<U256>> {
    match value {
        ArgValue::Array { items, .. } | ArgValue::Tuple(items) => items.get(at),
        ArgValue::Scalar(..) | ArgValue::Bytes { .. } => None,
    }
}

// A favoured length is drawn about 1 time in 6 (half the draws favour, among it and the two
// ends of the range): about 67 of 400, against 6 from the uniform draws alone.
#[test]
fn lengths_named_by_path_are_favoured_at_that_path_only() {
    let mut domain = domain();
    domain.named = [("xs", 7), ("s.items", 5), ("ys[0]", 6), ("b", 3)]
        .into_iter()
        .map(|(path, length)| (String::from(path), vec![length]))
        .collect();
    let inputs = [
        list(Type::Scalar(Scalar::parse("uint256").unwrap())),
        Type::Tuple(vec![(
            String::from("items"),
            list(Type::Scalar(Scalar::Bool)),
        )]),
        list(list(Type::Scalar(Scalar::parse("uint256").unwrap()))),
        Type::Bytes { text: false },
    ];
    let names = ["xs", "s", "ys", "b"].map(String::from);
    let mut rng = Rng::new(23);
    let draws: Vec<_> = (0..400)
        .map(|_| draw_call(&inputs, &names, &domain, &mut rng))
        .collect();
    let favoured = [
        with_length(&draws, |args| args.first(), 7),
        with_length(&draws, |args| item(&args[1], 0), 5),
        with_length(&draws, |args| item(&args[2], 0), 6),
        with_length(&draws, |args| args.get(3), 3),
    ];
    assert!(favoured.iter().all(|&count| count > 40), "{favoured:?}");
    // The second inner list isn't named, so 6 is no likelier there than any length.
    let second = with_length(&draws, |args| item(&args[2], 1), 6);
    assert!(second < 25, "{second}");
}

#[test]
fn lengths_in_order_go_to_paths_not_named_and_unnamed_arguments_are_arg_and_index() {
    let mut domain = domain();
    domain.named = std::iter::once((String::from("arg1"), vec![11])).collect();
    domain.positional = vec![9, 4];
    let inputs = [
        list(Type::Scalar(Scalar::parse("uint8").unwrap())),
        Type::Bytes { text: true },
        list(Type::Scalar(Scalar::parse("uint8").unwrap())),
    ];
    // The second name is empty and the third missing.
    let names = [String::from("a"), String::new()];
    let mut rng = Rng::new(29);
    let draws: Vec<_> = (0..400)
        .map(|_| draw_call(&inputs, &names, &domain, &mut rng))
        .collect();
    let favoured = [
        with_length(&draws, |args| args.first(), 9),
        with_length(&draws, |args| args.get(1), 11),
        with_length(&draws, |args| args.get(2), 4),
    ];
    assert!(favoured.iter().all(|&count| count > 40), "{favoured:?}");
    // A lone value has no path: it takes the domain's lists, not the lengths in order.
    let lone = (0..400)
        .filter(|_| length(&draw(&inputs[0], &domain, &mut rng)) == 9)
        .count();
    assert!(lone < 25, "{lone}");
}

#[test]
fn a_value_stays_within_its_maximum_and_takes_both_ends() {
    let mut rng = Rng::new(31);
    let thousand = U256::from(1000);
    let values: Vec<U256> = (0..400).map(|_| value(&mut rng, thousand)).collect();
    assert!(values.iter().all(|&value| value <= thousand));
    for wanted in [U256::ZERO, thousand] {
        assert!(values.contains(&wanted), "{wanted}");
    }
    assert!(
        values
            .iter()
            .any(|&value| !value.is_zero() && value != thousand)
    );
    assert!((0..20).all(|_| value(&mut rng, U256::ZERO).is_zero()));
    // With no limit, any word: some past 64 bits, some below.
    let wide: Vec<U256> = (0..400).map(|_| value(&mut rng, U256::MAX)).collect();
    assert!(wide.contains(&U256::MAX));
    assert!(
        wide.iter()
            .any(|&value| value > U256::from(u64::MAX) && value != U256::MAX)
    );
    assert!(
        wide.iter()
            .any(|&value| !value.is_zero() && value <= U256::from(u64::MAX))
    );
}

/// Whether `amount` is a digit from 1 to 9 times a power of ten.
fn is_round(amount: U256) -> bool {
    let ten = U256::from(10u8);
    let mut rest = amount;
    while !rest.is_zero() && (rest % ten).is_zero() {
        rest /= ten;
    }
    (U256::from(1u8)..=U256::from(9u8)).contains(&rest)
}

/// A round amount is a digit times a power of ten no more than its maximum, at every
/// magnitude that fits, and 0 only when the maximum is.
#[test]
fn a_round_amount_is_a_digit_times_a_power_of_ten_within_its_maximum() {
    let mut rng = Rng::new(41);
    assert!((0..20).all(|_| round(&mut rng, U256::ZERO, U256::ZERO).is_zero()));
    assert!((0..20).all(|_| round(&mut rng, U256::from(1u8), U256::ZERO) == U256::from(1u8)));
    for max in [
        U256::from(5u8),
        U256::from(250u16),
        U256::from(200u128 * 10u128.pow(18)),
        U256::MAX,
    ] {
        let amounts: Vec<U256> = (0..2000)
            .map(|_| round(&mut rng, max, U256::ZERO))
            .collect();
        assert!(
            amounts
                .iter()
                .all(|&amount| amount <= max && is_round(amount)),
            "{max}"
        );
    }
    let ether = U256::from(10u128.pow(18));
    let wide: Vec<U256> = (0..4000)
        .map(|_| round(&mut rng, U256::MAX, U256::ZERO))
        .collect();
    // 10^0 to 10^77: the largest fits a word, and an ether's worth comes up.
    assert!(
        wide.iter()
            .any(|&amount| amount >= U256::from(10u8).pow(U256::from(77u8)))
    );
    assert!(
        wide.iter()
            .any(|&amount| amount / ether >= U256::from(1u8) && amount / ether < U256::from(10u8))
    );
    assert!(
        wide.contains(&U256::from(1u8)) || wide.iter().any(|&amount| amount < U256::from(10u8))
    );
}

/// Half of the round amounts near an amount are within its power of ten and the three below;
/// with nothing to be near, few are.
#[test]
fn a_round_amount_near_a_holding_keeps_to_its_scale() {
    let mut rng = Rng::new(53);
    let near = U256::from(200u128 * 10u128.pow(18));
    let scale = |amount: &U256| {
        *amount >= U256::from(10u128.pow(17)) && *amount < U256::from(10u128.pow(21))
    };
    let close = (0..2000)
        .map(|_| round(&mut rng, U256::MAX, near))
        .filter(scale)
        .count();
    assert!(close > 900, "{close}");
    let anywhere = (0..2000)
        .map(|_| round(&mut rng, U256::MAX, U256::ZERO))
        .filter(scale)
        .count();
    assert!(anywhere < 200, "{anywhere}");
}

/// What a sender holds is cut into all of it, a half, a tenth, a hundredth and all but one,
/// none zero and each once.
#[test]
fn a_balance_is_cut_into_its_whole_half_tenth_hundredth_and_all_but_one() {
    let n = U256::from;
    assert_eq!(
        holdings(n(1000u64)),
        [n(10), n(100), n(500), n(999), n(1000)]
    );
    assert_eq!(holdings(n(1u64)), [n(1)]);
    assert_eq!(holdings(n(2u64)), [n(1), n(2)]);
    assert_eq!(holdings(U256::ZERO), Vec::<U256>::new());
}

/// A `msg.value` takes the cuts of its maximum and round amounts within it.
#[test]
fn a_value_takes_cuts_of_its_maximum_and_round_amounts() {
    let mut rng = Rng::new(43);
    let most = U256::from(200u128 * 10u128.pow(18));
    let values: Vec<U256> = (0..1200).map(|_| value(&mut rng, most)).collect();
    assert!(values.iter().all(|&value| value <= most));
    for cut in holdings(most) {
        assert!(values.contains(&cut), "{cut}");
    }
    let round = values
        .iter()
        .filter(|&&value| !value.is_zero() && value != most && is_round(value))
        .count();
    assert!(round > 120, "{round}");
}

/// A `uintN` argument's fresh draw takes the sender's cuts that fit it and round amounts
/// within its width; a `bytesN` takes neither.
#[test]
fn a_uint_argument_draws_what_its_sender_holds_and_round_amounts() {
    let mut domain = domain();
    let most = U256::from(200u128 * 10u128.pow(18));
    domain.holdings = holdings(most);
    let mut rng = Rng::new(47);
    let (inputs, _) = signature("f(uint256,uint8,bytes32)");
    let draws: Vec<Vec<ArgValue<U256>>> = (0..3000)
        .map(|_| draw_call(&inputs, &[], &domain, &mut rng))
        .collect();
    let at = |at: usize| draws.iter().filter_map(move |args| leaf(&args[at]));
    for cut in holdings(most) {
        assert!(at(0).any(|leaf| leaf == cut), "{cut}");
    }
    // Round amounts past the small numbers' range, none of them a cut.
    let round = at(0)
        .filter(|&leaf| {
            leaf >= U256::from(1000u16) && is_round(leaf) && !holdings(most).contains(&leaf)
        })
        .count();
    assert!(round > 100, "{round}");
    assert!(at(1).all(|leaf| leaf <= U256::from(255u8)));
    assert!(!at(2).any(|leaf| holdings(most).contains(&leaf)));
}

/// A word from the domain reaches a number argument only if its type holds it: an `intN`
/// takes the negative words its width holds, as its leaf.
#[test]
fn a_dictionary_word_is_drawn_where_it_fits_its_type() {
    let mut domain = domain();
    let minus = |n: u8| U256::ZERO.wrapping_sub(U256::from(n));
    domain.words = vec![U256::from(3u8), U256::from(0x1ffu16), minus(128), minus(1)];
    let mut rng = Rng::new(37);
    let mut leaves = |text: &str| -> Vec<U256> {
        let ty = Type::Scalar(Scalar::parse(text).unwrap());
        (0..600)
            .map(|_| leaf(&draw(&ty, &domain, &mut rng)).unwrap())
            .collect()
    };
    let count = |leaves: &[U256], wanted: u64| {
        leaves
            .iter()
            .filter(|&&leaf| leaf == U256::from(wanted))
            .count()
    };
    // A third of the draws take a word: about 200 of 600 when one fits, 100 when two do; 3
    // alone fits a uint8, and would come about 50 times if the others were drawn too.
    let uint8 = leaves("uint8");
    assert!(count(&uint8, 3) > 120, "{}", count(&uint8, 3));
    let uint16 = leaves("uint16");
    assert!(count(&uint16, 0x1ff) > 60, "{}", count(&uint16, 0x1ff));
    let int8 = leaves("int8");
    for (wanted, leaf) in [(3, 3), (-128, 0x80), (-1, 0xff)] {
        assert!(count(&int8, leaf) > 40, "{wanted}: {}", count(&int8, leaf));
    }
    let bytes2 = leaves("bytes2");
    assert!(count(&bytes2, 0x1ff) > 60, "{}", count(&bytes2, 0x1ff));
}

/// The struct types favoured are the static tuples among a function's argument types, nested
/// ones and those in arrays too, each once; a tuple with `bytes` in it, alone or in a fixed
/// array, is left out.
#[test]
fn the_static_tuples_of_the_arguments_are_favoured_each_once() {
    let (types, _) = signature(
        "f((address,(uint16,bool))[],(uint8,bool),(uint8,bool),(uint8,bytes),(uint8,bytes[2]),uint256)",
    );
    let mut domain = domain();
    domain.favour_tuples(&types);
    domain.favour_tuples(&types);
    let favoured: Vec<&Type> = domain.tuples.iter().map(|(ty, _)| ty).collect();
    let (expected, _) = signature("f((address,(uint16,bool)),(uint16,bool),(uint8,bool))");
    assert_eq!(favoured, expected.iter().collect::<Vec<_>>());
    assert!(domain.tuples.iter().all(|(_, values)| values.is_empty()));
}

/// A call's structs, nested ones too, go to their types' values, each once and at most
/// [`MAX_TUPLES`]; a struct of a type not favoured goes nowhere.
#[test]
fn the_structs_of_a_call_are_added_each_once_up_to_the_limit() {
    let (types, _) = signature("f((address,(uint8,bool))[],uint256)");
    let mut bare = domain();
    let mut domain = domain();
    domain.favour_tuples(&types[..1]);
    let pair = |n: u8| {
        ArgValue::Tuple(vec![
            ArgValue::Scalar(Scalar::parse("uint8").unwrap(), U256::from(n)),
            ArgValue::Scalar(Scalar::Bool, U256::from(1u8)),
        ])
    };
    let outer = |n: u8| {
        ArgValue::Tuple(vec![
            ArgValue::Scalar(Scalar::Address, U256::from(n)),
            pair(n),
        ])
    };
    let args = |ns: &[u8]| {
        vec![
            ArgValue::Array {
                dynamic: true,
                items: ns.iter().map(|&n| outer(n)).collect(),
            },
            ArgValue::Scalar(Scalar::parse("uint256").unwrap(), U256::from(9u8)),
        ]
    };
    domain.add_tuples(&types, &args(&[1, 2, 1]));
    let values = |domain: &Domain, at: usize| domain.tuples[at].1.clone();
    assert_eq!(values(&domain, 0), [outer(1), outer(2)]);
    assert_eq!(values(&domain, 1), [pair(1), pair(2)]);
    let many: Vec<u8> = (0..40).collect();
    domain.add_tuples(&types, &args(&many));
    assert_eq!(values(&domain, 0).len(), MAX_TUPLES);
    assert_eq!(values(&domain, 0)[..2], [outer(1), outer(2)]);
    // Not favoured: the type's own entry is what lets a struct in.
    bare.add_tuples(&types, &args(&[1]));
    assert_eq!(bare.tuples.len(), 0, "{:?}", bare.tuples);
}

/// A tuple argument of a favoured type takes one of its values whole about a third of the
/// time, and the call stays canonical.
#[test]
fn a_favoured_struct_is_drawn_whole() {
    let (types, alloys) = signature("f((address,address,uint256))");
    let mut domain = domain();
    domain.favour_tuples(&types);
    let market = ArgValue::Tuple(vec![
        ArgValue::Scalar(Scalar::Address, U256::from(0xaau8)),
        ArgValue::Scalar(Scalar::Address, U256::from(0xbbu8)),
        ArgValue::Scalar(Scalar::parse("uint256").unwrap(), U256::from(77u8)),
    ]);
    let mut rng = Rng::new(11);
    let drawn = |domain: &Domain, rng: &mut Rng| {
        (0..600)
            .filter(|_| {
                let args = draw_call(&types, &[String::new()], domain, rng);
                assert_canonical(&args, &alloys);
                args[0] == market
            })
            .count()
    };
    assert_eq!(drawn(&domain, &mut rng), 0);
    domain.add_tuple(&types[0], market.clone());
    let hits = drawn(&domain, &mut rng);
    assert!((150..250).contains(&hits), "{hits}");
}

#[test]
fn a_word_within_is_drawn_only_between_its_bounds_and_none_when_none_is() {
    let words: Vec<U256> = [2u64, 5, 9, 40, 1000].map(U256::from).to_vec();
    let mut rng = Rng::new(17);
    let drawn: Vec<U256> = (0..300)
        .map(|_| word_within(&words, U256::from(5u8), U256::from(40u8), &mut rng).unwrap())
        .collect();
    for wanted in [5u64, 9, 40] {
        assert!(drawn.contains(&U256::from(wanted)), "{wanted}");
    }
    assert!(
        drawn
            .iter()
            .all(|&word| (5..=40).contains(&word.to::<u64>()))
    );
    assert_eq!(
        word_within(&words, U256::from(10u8), U256::from(39u8), &mut rng),
        None
    );
    assert_eq!(
        word_within(&words, U256::from(41u8), U256::from(5u8), &mut rng),
        None
    );
    assert_eq!(word_within(&[], U256::ZERO, U256::MAX, &mut rng), None);
}

#[test]
fn uint_leaves_are_the_unsigned_numbers_at_any_depth_in_order() {
    let uint = |bits: u16, x: u64| {
        ArgValue::Scalar(Scalar::Uint(Width::new(bits).unwrap()), U256::from(x))
    };
    let args = vec![
        uint(8, 1),
        ArgValue::Scalar(Scalar::Int(Width::WORD), U256::from(2u8)),
        ArgValue::Scalar(Scalar::Address, U256::from(3u8)),
        ArgValue::Array {
            dynamic: true,
            items: vec![
                ArgValue::Tuple(vec![
                    uint(256, 4),
                    ArgValue::Scalar(Scalar::Bool, U256::from(1u8)),
                ]),
                ArgValue::Tuple(vec![
                    uint(256, 5),
                    ArgValue::Scalar(Scalar::Bool, U256::ZERO),
                ]),
            ],
        },
        ArgValue::Bytes {
            text: false,
            chunks: vec![(U256::from(6u8), 1)],
        },
        uint(64, 7),
    ];
    assert_eq!(uint_leaves(&args), [1u64, 4, 5, 7].map(U256::from));
    assert_eq!(uint_leaves(&[]), Vec::<U256>::new());
}

/// A leaf's type is its scalar's, inside arrays and structs too, and none for `bytes`.
#[test]
fn leaves_come_with_their_types() {
    let uint = |bits| Scalar::parse(&format!("uint{bits}")).unwrap();
    let address = Scalar::parse("address").unwrap();
    let word = |scalar| ArgValue::Scalar(scalar, U256::ZERO);
    let args = [
        word(address),
        ArgValue::Tuple(vec![word(uint(8)), word(uint(256))]),
        word(address),
    ];
    assert_eq!(
        leaves(&args),
        [address, uint(8), uint(256), address].map(|scalar| (Some(scalar), U256::ZERO))
    );
    let (inputs, _) = signature("f(bytes,uint8)");
    let mut rng = Rng::new(1);
    let args: Vec<_> = inputs
        .iter()
        .map(|ty| draw(ty, &domain(), &mut rng))
        .collect();
    let types: Vec<_> = leaves(&args)
        .into_iter()
        .map(|(scalar, _)| scalar)
        .collect();
    assert_eq!(types.len(), leaf_words(&args).len());
    assert_eq!(types.last(), Some(&Some(uint(8))));
    assert!(types.iter().rev().skip(1).all(Option::is_none), "{types:?}");
}

/// A draw at a shared scale takes no amount from what the sender holds, which has a scale of
/// its own.
#[test]
fn magnitudes_leave_out_the_senders_holdings() {
    let held = U256::from(123_456_789u64);
    let (inputs, _) = signature("f(uint256)");
    let draws = |magnitudes| {
        let mut domain = domain();
        domain.words.clear();
        domain.holdings = vec![held];
        domain.magnitudes = magnitudes;
        let mut rng = Rng::new(11);
        (0..2000)
            .filter(|_| leaf(&draw(&inputs[0], &domain, &mut rng)) == Some(held))
            .count()
    };
    assert!(draws(None) > 0);
    assert_eq!(draws(Some(9)), 0);
}

/// A magnitude is a digit times a power of ten up to the top, never past the type's range;
/// each digit and each power up to the top comes up, and an `intN` takes both signs.
#[test]
fn magnitudes_are_digits_times_powers_of_ten_up_to_the_top() {
    let mut rng = Rng::new(7);
    let ten = U256::from(10u8);
    let mut powers = [false; 4];
    let mut digits = [false; 10];
    for _ in 0..2000 {
        let value = magnitude(Scalar::Uint(Width::WORD), 3, &mut rng);
        let (mut digit, mut power) = (value, 0);
        while digit % ten == U256::ZERO {
            digit /= ten;
            power += 1;
        }
        assert!(
            digit >= U256::from(1u8) && digit <= U256::from(9u8),
            "{value}"
        );
        assert!(power <= 3, "{value} past 10^3");
        powers[power] = true;
        digits[digit.to::<usize>()] = true;
    }
    assert!(powers.iter().all(|&seen| seen), "{powers:?}");
    assert!(digits[1..].iter().all(|&seen| seen), "{digits:?}");
    // 10^2 is the largest power a uint8 holds; 9 * 10^2 is clamped to 255.
    for _ in 0..500 {
        assert!(magnitude(Scalar::Uint(Width::BYTE), 77, &mut rng) <= U256::from(255u8));
    }
    let signed: Vec<U256> = (0..500)
        .map(|_| magnitude(Scalar::Int(Width::BYTE), 77, &mut rng))
        .collect();
    assert!(
        signed.iter().all(|&word| word <= U256::from(255u8)),
        "{signed:?}"
    );
    assert!(
        signed.iter().any(|&word| word > U256::from(127u8)),
        "a negative"
    );
    assert!(
        signed.iter().any(|&word| word <= U256::from(127u8)),
        "a positive"
    );
    assert_eq!(magnitude(Scalar::Address, 5, &mut rng), U256::ZERO);
}
