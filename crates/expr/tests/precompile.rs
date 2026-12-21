//! `ouroboros_expr::precompile` runs evm2's precompiles, the ones forge runs. Each fork's set
//! must hold the addresses evm2's own table holds, and every call must end as revm's
//! precompiles end it, with the same output and gas: revm is the second reference.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::{Address, B256, U256, keccak256};
use evm2::SpecId;
use evm2::precompiles::Precompiles as Evm2Precompiles;
use ouroboros_expr::crypto::sign;
use ouroboros_expr::precompile::{
    Called, GAS_LIMIT, P256VERIFY, Set, call, cost, kzg_versioned_hash, run,
};
use proptest::prelude::*;
use revm::precompile::{PrecompileStatus, Precompiles as RevmPrecompiles};

const SETS: [Set; 7] = [
    Set::Frontier,
    Set::Byzantium,
    Set::Istanbul,
    Set::Berlin,
    Set::Cancun,
    Set::Prague,
    Set::Osaka,
];

/// Every address a precompile has in some set.
const ADDRESSES: [u16; 18] = [
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10,
    0x11, P256VERIFY,
];

fn at(address: u16) -> Address {
    Address::from_word(B256::from(U256::from(address)))
}

fn spec(set: Set) -> SpecId {
    match set {
        Set::Frontier => SpecId::FRONTIER,
        Set::Byzantium => SpecId::BYZANTIUM,
        Set::Istanbul => SpecId::ISTANBUL,
        Set::Berlin => SpecId::BERLIN,
        Set::Cancun => SpecId::CANCUN,
        Set::Prague => SpecId::PRAGUE,
        Set::Osaka => SpecId::OSAKA,
    }
}

fn revm_precompiles(set: Set) -> &'static RevmPrecompiles {
    match set {
        Set::Frontier => RevmPrecompiles::homestead(),
        Set::Byzantium => RevmPrecompiles::byzantium(),
        Set::Istanbul => RevmPrecompiles::istanbul(),
        Set::Berlin => RevmPrecompiles::berlin(),
        Set::Cancun => RevmPrecompiles::cancun(),
        Set::Prague => RevmPrecompiles::prague(),
        Set::Osaka => RevmPrecompiles::osaka(),
    }
}

/// The call as revm's handler ends it (`precompile_output_to_interpreter_result`), with a
/// halt on a rejected input taken as running out of gas: both spend all the gas and return
/// nothing, and the two differ in which they report where an input's lengths cost more gas
/// than any call has (`modexp`'s, which evm2 runs out of gas on and revm rejects). The
/// concrete interpreter follows evm2.
fn revm_call(set: Set, address: u16, input: &[u8], gas: u64) -> Option<Called> {
    let Ok(output) = revm_precompiles(set)
        .get(&at(address))?
        .execute(input, gas, 0)
    else {
        return Some(Called::Failed);
    };
    if output.gas_used > gas {
        return Some(Called::OutOfGas);
    }
    let gas_used = output.gas_used;
    Some(match output.status {
        PrecompileStatus::Success => Called::Returned {
            gas_used,
            output: output.bytes.to_vec(),
        },
        PrecompileStatus::Revert => Called::Reverted {
            gas_used,
            output: output.bytes.to_vec(),
        },
        PrecompileStatus::Halt(reason) if reason.is_oog() => Called::OutOfGas,
        PrecompileStatus::Halt(_) => Called::Failed,
    })
}

/// `call` as revm ends it, up to the name of an all-gas halt.
fn ends_as_revm(set: Set, address: u16, input: &[u8], gas: u64) -> bool {
    let halt = |called: &Option<Called>| matches!(called, Some(Called::OutOfGas | Called::Failed));
    let ours = call(set, at(address), input, gas);
    let revm = revm_call(set, address, input, gas);
    ours == revm || (halt(&ours) && halt(&revm))
}

fn word(value: U256) -> [u8; 32] {
    value.to_be_bytes()
}

/// A modexp input: the three lengths, then that many bytes of base, exponent and modulus.
fn modexp_input(base: &[u8], exponent: &[u8], modulus: &[u8]) -> Vec<u8> {
    let mut input = Vec::new();
    for part in [base, exponent, modulus] {
        input.extend(word(U256::from(part.len())));
    }
    for part in [base, exponent, modulus] {
        input.extend(part);
    }
    input
}

/// An ecrecover input that recovers: a digest and forge's signature of it by key 0x42.
fn ecrecover_input() -> Vec<u8> {
    let digest = U256::from_be_bytes(keccak256("digest").0);
    let signed = sign(U256::from(0x42u8), digest).unwrap();
    [word(digest), word(signed.v), word(signed.r), word(signed.s)].concat()
}

/// The generator of bn254's G1, (1, 2), as two words.
fn bn254_generator() -> Vec<u8> {
    [word(U256::from(1u8)), word(U256::from(2u8))].concat()
}

/// A BLAKE2b compression input (EIP-152): 12 rounds, a zero state, "abc" as the message
/// block, its length as the offset, and the final-block flag.
fn blake2_input() -> Vec<u8> {
    let mut input = 12u32.to_be_bytes().to_vec();
    input.extend([0; 64]);
    let mut block = [0; 128];
    block[..3].copy_from_slice(b"abc");
    input.extend(block);
    let mut offset = [0; 16];
    offset[0] = 3;
    input.extend(offset);
    input.push(1);
    input
}

/// Inputs each precompile accepts, so the comparison covers success and its gas, besides the
/// random inputs most precompiles reject.
fn valid_inputs() -> Vec<(u16, Vec<u8>)> {
    vec![
        (0x01, ecrecover_input()),
        (0x02, b"abc".to_vec()),
        (0x03, b"abc".to_vec()),
        (0x04, b"abc".to_vec()),
        (
            0x05,
            modexp_input(&[3], &[0xff, 0xff], &[0x7f, 0xff, 0xff, 0xff]),
        ),
        (0x05, modexp_input(&[2; 40], &[0xff; 33], &[0xfe; 64])),
        (0x06, [bn254_generator(), bn254_generator()].concat()),
        (
            0x07,
            [bn254_generator(), word(U256::from(7u8)).to_vec()].concat(),
        ),
        (0x08, Vec::new()),
        (0x09, blake2_input()),
        // The points at infinity, all zeros.
        (0x0b, vec![0; 256]),
        (0x0c, vec![0; 160]),
        (0x0d, vec![0; 512]),
        (0x0e, vec![0; 288]),
        (0x0f, vec![0; 384]),
        (0x10, vec![0; 64]),
        (0x11, vec![0; 128]),
        (P256VERIFY, vec![0; 160]),
    ]
}

#[test]
fn each_set_holds_the_precompiles_evm2s_table_holds() {
    for set in SETS {
        let table: Evm2Precompiles = Evm2Precompiles::base(spec(set));
        for address in 0..=0x200u16 {
            assert_eq!(
                call(set, at(address), &[], GAS_LIMIT).is_some(),
                table.as_map().contains(&at(address)),
                "{set:?} at {address:#x}"
            );
        }
    }
}

#[test]
fn an_address_whose_low_bytes_name_a_precompile_is_none_past_them() {
    for address in ADDRESSES {
        let mut far = at(address);
        far.0[0] = 1;
        for set in SETS {
            assert_eq!(call(set, far, &[], GAS_LIMIT), None, "{set:?} at {far}");
            assert_eq!(cost(set, far, &[]), None);
        }
    }
}

#[test]
fn a_modexp_no_call_can_pay_for_fails() {
    let unpayable = [
        // Base and modulus lengths past 2^248.
        vec![1],
        // A 2^40-byte modulus with no base or exponent, whose cost a `u64` can't hold.
        modexp_input(&[], &[], &[])
            .into_iter()
            .take(64)
            .chain(word(U256::from(1u64 << 40)))
            .collect(),
        // 2^28-byte operands, which cost about 2^48.
        [
            word(U256::from(1u64 << 28)),
            word(U256::from(1u8)),
            word(U256::from(1u64 << 28)),
        ]
        .concat(),
    ];
    for input in unpayable {
        // Frontier has no modexp.
        for set in SETS.into_iter().filter(|set| *set != Set::Frontier) {
            assert_eq!(cost(set, at(0x05), &input), None, "{set:?}");
            assert_eq!(
                call(set, at(0x05), &input, GAS_LIMIT),
                Some(Called::OutOfGas)
            );
        }
        assert_eq!(run(0x05, &input), None);
    }
}

#[test]
fn valid_inputs_succeed_as_in_revm() {
    for set in SETS {
        for (address, input) in valid_inputs() {
            let ours = call(set, at(address), &input, GAS_LIMIT);
            assert_eq!(
                ours,
                revm_call(set, address, &input, GAS_LIMIT),
                "{set:?} at {address:#x}"
            );
            if ours.is_some() && address != P256VERIFY {
                assert!(
                    matches!(ours, Some(Called::Returned { .. })),
                    "{set:?} at {address:#x} rejects its valid input: {ours:?}"
                );
            }
        }
    }
}

#[test]
fn a_call_given_one_gas_less_than_its_cost_runs_out() {
    for set in SETS {
        for (address, input) in valid_inputs() {
            let Some(needed) = cost(set, at(address), &input) else {
                continue;
            };
            let Some(gas) = needed.checked_sub(1) else {
                continue;
            };
            assert_eq!(
                call(set, at(address), &input, gas),
                Some(Called::OutOfGas),
                "{set:?} at {address:#x}"
            );
            assert!(matches!(
                call(set, at(address), &input, needed),
                Some(Called::Returned { gas_used, .. }) if gas_used == needed
            ));
        }
    }
}

#[test]
fn osaka_outputs_are_revms() {
    for (address, input) in valid_inputs() {
        let expected = revm_precompiles(Set::Osaka)
            .get(&at(address))
            .unwrap()
            .execute(&input, GAS_LIMIT, 0)
            .unwrap();
        assert!(expected.status.is_success());
        assert_eq!(
            run(address, &input),
            Some(expected.bytes.to_vec()),
            "at {address:#x}"
        );
    }
    assert_eq!(run(0x12, &[]), None);
}

fn input_for(address: u16) -> impl Strategy<Value = Vec<u8>> {
    let valid: Vec<Vec<u8>> = valid_inputs()
        .into_iter()
        .filter(|(at, _)| *at == address)
        .map(|(_, input)| input)
        .collect();
    let random = prop::collection::vec(any::<u8>(), 0..600);
    let modexp = (
        prop::collection::vec(any::<u8>(), 0..40),
        prop::collection::vec(any::<u8>(), 0..40),
        prop::collection::vec(any::<u8>(), 0..40),
    )
        .prop_map(|(b, e, m)| modexp_input(&b, &e, &m));
    let mutated = if valid.is_empty() {
        Just(Vec::new()).boxed()
    } else {
        (
            prop::sample::select(valid),
            any::<prop::sample::Index>(),
            any::<u8>(),
        )
            .prop_map(|(mut input, at, byte)| {
                if !input.is_empty() {
                    let i = at.index(input.len());
                    input[i] ^= byte;
                }
                input
            })
            .boxed()
    };
    if address == 0x05 {
        prop_oneof![random, modexp, mutated].boxed()
    } else {
        prop_oneof![random, mutated].boxed()
    }
}

/// The gas a call gets: at most forge's gas limit, as no call carries more.
fn gas() -> impl Strategy<Value = u64> {
    prop_oneof![0..200_000u64, Just(GAS_LIMIT), 0..=GAS_LIMIT]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn calls_end_as_in_revm(
        set in prop::sample::select(SETS.to_vec()),
        (address, input) in prop::sample::select(ADDRESSES.to_vec())
            .prop_flat_map(|address| (Just(address), input_for(address))),
        gas in gas(),
    ) {
        prop_assert!(
            ends_as_revm(set, address, &input, gas),
            "{:?}, revm {:?}",
            call(set, at(address), &input, gas),
            revm_call(set, address, &input, gas)
        );
    }

    #[test]
    fn versioned_hashes_are_revms(commitment in prop::collection::vec(any::<u8>(), 48)) {
        prop_assert_eq!(
            kzg_versioned_hash(&commitment),
            revm::precompile::kzg_point_evaluation::kzg_to_versioned_hash(&commitment)
        );
    }
}
