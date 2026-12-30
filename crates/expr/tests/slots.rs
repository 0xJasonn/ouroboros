//! Recovering the inputs of storage slots the compiler folded into constants.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::{U256, keccak256};
use ouroboros_expr::{ExprPool, slot_inputs};

fn word(value: U256) -> [u8; 32] {
    value.to_be_bytes::<32>()
}

/// `keccak256(key . slot)`, as solc places a mapping entry.
fn entry(key: U256, slot: U256) -> U256 {
    let mut input = word(key).to_vec();
    input.extend(word(slot));
    U256::from_be_bytes(keccak256(input).0)
}

/// `keccak256(slot)`, where solc places a dynamic array's elements.
fn elements(slot: U256) -> U256 {
    U256::from_be_bytes(keccak256(word(slot)).0)
}

/// A pool given the inputs recovered from `literals`.
fn recovered(literals: impl IntoIterator<Item = U256>) -> ExprPool {
    let mut pool = ExprPool::new();
    for input in slot_inputs(literals) {
        pool.keccak_bytes(&input);
    }
    pool
}

fn input(pool: &ExprPool, slot: U256) -> Option<(U256, Vec<u8>)> {
    pool.keccak_base(slot)
        .map(|(hash, input)| (slot - hash, input.to_vec()))
}

fn pair(key: U256, slot: U256) -> Vec<u8> {
    let mut input = word(key).to_vec();
    input.extend(word(slot));
    input
}

#[test]
fn a_folded_slot_gets_its_input() {
    let n = U256::from;
    let mapping = entry(n(3), n(0));
    let field = entry(n(7), n(2)) + n(1);
    let element = elements(n(9)) + n(3);
    let pool = recovered([mapping, field, element]);
    assert_eq!(input(&pool, mapping), Some((n(0), pair(n(3), n(0)))));
    assert_eq!(input(&pool, field), Some((n(1), pair(n(7), n(2)))));
    assert_eq!(input(&pool, element), Some((n(3), word(n(9)).to_vec())));
}

#[test]
fn a_nested_slot_gets_each_level() {
    let n = U256::from;
    // `m[1][5]` with `m` at slot 4, where `m[1]` is a literal too, and an element of the
    // array `lists[2]` at slot 6.
    let outer = entry(n(1), n(4));
    let nested = entry(n(5), outer);
    let list = elements(entry(n(2), n(6))) + n(1);
    let pool = recovered([outer, nested, list]);
    assert_eq!(input(&pool, nested), Some((n(0), pair(n(5), outer))));
    assert_eq!(input(&pool, outer), Some((n(0), pair(n(1), n(4)))));
    let parent = entry(n(2), n(6));
    assert_eq!(input(&pool, list), Some((n(1), word(parent).to_vec())));
    assert_eq!(input(&pool, parent), Some((n(0), pair(n(2), n(6)))));
}

#[test]
fn a_large_key_among_the_literals_is_tried() {
    let n = U256::from;
    let owner = U256::from_be_slice(&[0xde, 0xad, 0xbe, 0xef]) << 128usize;
    let slot = entry(owner, n(1));
    let pool = recovered([owner, slot]);
    assert_eq!(input(&pool, slot), Some((n(0), pair(owner, n(1)))));
}

#[test]
fn a_constant_that_is_no_slot_gets_nothing() {
    let constant = U256::from(0x1234_5678u32) << 200usize;
    assert_eq!(
        slot_inputs([constant, U256::from(7u8)]),
        Vec::<Vec<u8>>::new()
    );
}

#[test]
fn the_search_waits_for_a_storage_key_it_could_decode() {
    let n = U256::from;
    let mapping = entry(n(3), n(0));
    let field = entry(n(7), n(2)) + n(1);
    let mut pool = ExprPool::new();
    pool.search_slots_later(vec![mapping, field]);
    // A small slot, and a hash the pool knows, need no search.
    pool.storage_key(n(5));
    let known = pool.keccak_bytes(&pair(n(1), n(1)));
    pool.storage_key(known);
    assert_eq!(input(&pool, mapping), None);
    // The first key it can't decode searches every literal, not only that key.
    pool.storage_key(field);
    assert_eq!(input(&pool, field), Some((n(1), pair(n(7), n(2)))));
    assert_eq!(input(&pool, mapping), Some((n(0), pair(n(3), n(0)))));
}

/// `m[bytes4(0x23b872dd)]` folded: the selector keys the mapping from the top of its word, and
/// stands in the code as a number.
#[test]
fn a_selector_keying_a_mapping_is_recovered_past_a_crowd_of_other_literals() {
    let selector = U256::from(0x23b8_72ddu32);
    let slot = entry(selector << 224usize, U256::from(2u8));
    let crowd = (0..2000u64).map(|i| U256::from(1u8) << 100usize | U256::from(i));
    let pool = recovered(crowd.chain([selector, slot]));
    assert_eq!(
        input(&pool, slot),
        Some((U256::ZERO, pair(selector << 224usize, U256::from(2u8))))
    );
}
