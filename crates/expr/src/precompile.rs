//! The precompiles as evm2 runs them, the interpreter forge runs, at Osaka for the runner and
//! its replay, so a witness computes what the replay will. The engine doesn't model gas: [`run`]
//! and [`cost`] give each all the gas a call can carry, and [`call`] the gas it is given.

use alloy_primitives::{Address, B256, U256};
use evm2::interpreter::GasTracker;
use evm2::precompiles::{
    PrecompileError, PrecompileHalt, PrecompileResult, blake2, bls12_381, bn254, crypto, hash,
    identity, kzg_point_evaluation, modexp, secp256k1, secp256r1,
};

/// `p256verify` (EIP-7951), which succeeds whatever its input, returning the word 1 for a
/// valid signature and nothing otherwise.
pub const P256VERIFY: u16 = 0x100;

/// forge's default block and transaction gas limit (`gas_limit` in foundry.toml), which
/// `ouroboros_evm::forge_env` re-exports: no call carries more. `run` and `cost` give a
/// precompile this much, as gas isn't modelled. With more, evm2 runs inputs no call can pay
/// for, and runs out of memory on some: a `modexp` with a 2^40-byte modulus and no base or
/// exponent costs past what a `u64` holds, which evm2 caps, then divides by three.
pub const GAS_LIMIT: u64 = 1 << 30;

/// A precompile's implementation in evm2: its input and the gas it may spend.
type Run = fn(&[u8], &mut GasTracker) -> PrecompileResult;

/// What a precompile with a symbolic input gives, as a function of the input's bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Part {
    /// 1 if the call succeeds, else 0; for `p256verify`, 1 if the signature is valid.
    Success,
    /// The output's word at this index, zero past its end and when the call fails.
    Word(u16),
}

/// The forks whose precompiles cost differently: each from that fork until the next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Set {
    Frontier,
    Byzantium,
    Istanbul,
    Berlin,
    Cancun,
    Prague,
    Osaka,
}

impl Set {
    /// evm2's implementation at the small address `address` in this set, as
    /// `evm2::precompiles::Precompiles::base` assigns them.
    fn get(self, address: u16) -> Option<Run> {
        let at_least = |fork: Self| self as u8 >= fork as u8;
        Some(match address {
            0x01 => secp256k1::run,
            0x02 => hash::run_sha256,
            0x03 => hash::run_ripemd160,
            0x04 => identity::run,
            0x05..=0x08 if !at_least(Self::Byzantium) => return None,
            0x05 if at_least(Self::Osaka) => modexp::run_osaka,
            0x05 if at_least(Self::Berlin) => modexp::run_berlin,
            0x05 => modexp::run_byzantium,
            0x06 if at_least(Self::Istanbul) => bn254::add::run_istanbul,
            0x06 => bn254::add::run_byzantium,
            0x07 if at_least(Self::Istanbul) => bn254::mul::run_istanbul,
            0x07 => bn254::mul::run_byzantium,
            0x08 if at_least(Self::Istanbul) => bn254::pair::run_istanbul,
            0x08 => bn254::pair::run_byzantium,
            0x09 if at_least(Self::Istanbul) => blake2::run,
            0x0a if at_least(Self::Cancun) => kzg_point_evaluation::run,
            0x0b if at_least(Self::Prague) => bls12_381::g1_add::run,
            0x0c if at_least(Self::Prague) => bls12_381::g1_msm::run,
            0x0d if at_least(Self::Prague) => bls12_381::g2_add::run,
            0x0e if at_least(Self::Prague) => bls12_381::g2_msm::run,
            0x0f if at_least(Self::Prague) => bls12_381::pairing::run,
            0x10 if at_least(Self::Prague) => bls12_381::map_fp_to_g1::run,
            0x11 if at_least(Self::Prague) => bls12_381::map_fp2_to_g2::run,
            P256VERIFY if at_least(Self::Osaka) => secp256r1::run_osaka,
            _ => return None,
        })
    }
}

/// The small address of `at`, if it is one a precompile can have.
fn small(at: Address) -> Option<u16> {
    let word = U256::from_be_bytes(B256::left_padding_from(at.as_slice()).0);
    u16::try_from(word).ok()
}

/// The precompile at the small address `address` run on `input`: its output, or `None`
/// if it fails or there is none there.
pub fn run(address: u16, input: &[u8]) -> Option<Vec<u8>> {
    let at = Address::from_word(B256::from(U256::from(address)));
    match call(Set::Osaka, at, input, GAS_LIMIT)? {
        Called::Returned { output, .. } => Some(output),
        Called::Reverted { .. } | Called::OutOfGas | Called::Failed => None,
    }
}

/// The versioned hash the point evaluation precompile requires of `commitment`: 0x01, then
/// the last 31 bytes of its SHA-256.
pub fn kzg_versioned_hash(commitment: &[u8]) -> [u8; 32] {
    let mut hash: [u8; 32] = crypto().sha256(commitment);
    hash[0] = 0x01;
    hash
}

/// The gas the precompile at `at` in `set` takes to succeed on `input`: less than this
/// and it runs out. `None` if it fails with any gas a call can carry, or there is none
/// there.
pub fn cost(set: Set, at: Address, input: &[u8]) -> Option<u64> {
    match call(set, at, input, GAS_LIMIT)? {
        Called::Returned { gas_used, .. } => Some(gas_used),
        Called::Reverted { .. } | Called::OutOfGas | Called::Failed => None,
    }
}

/// How a call to a precompile ended, as evm2's `execute_call_precompile` takes the
/// precompile's result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Called {
    /// It succeeded, using this much of its gas.
    Returned { gas_used: u64, output: Vec<u8> },
    /// It reverted, using this much of its gas; the output is the return data.
    Reverted { gas_used: u64, output: Vec<u8> },
    /// It ran out of gas: all its gas is spent and there is no output.
    OutOfGas,
    /// It halted on an input it rejects: all its gas is spent and there is no output.
    Failed,
}

/// A call with `gas` to the precompile at `at` in `set` on `input`, or `None` if there is
/// none there.
pub fn call(set: Set, at: Address, input: &[u8], gas: u64) -> Option<Called> {
    let run = set.get(small(at)?)?;
    let mut tracker = GasTracker::new(gas);
    let result = run(input, &mut tracker);
    // A spend past the gas left wraps it, and every precompile then stops with an error: the
    // gas left is within the call's only where it returns or reverts.
    let gas_used = || gas - tracker.remaining();
    Some(match result {
        Ok(output) => Called::Returned {
            gas_used: gas_used(),
            output: output.bytes().to_vec(),
        },
        Err(PrecompileError::Revert(output)) => Called::Reverted {
            gas_used: gas_used(),
            output: output.to_vec(),
        },
        Err(PrecompileError::Halt(PrecompileHalt::OutOfGas)) => Called::OutOfGas,
        // No precompile alone reads the database or fails fatally; taken as a halt.
        Err(
            PrecompileError::Halt(_) | PrecompileError::Database(_) | PrecompileError::Fatal(_),
        ) => Called::Failed,
    })
}

/// What `part` of the precompile at `address` is for `input`, as a word.
pub fn part(address: u16, part: Part, input: &[u8]) -> U256 {
    part_of(address, part, run(address, input).as_deref())
}

/// What `part` of the precompile at `address` is when it gives `output`, `None` if it
/// fails, as a word.
pub fn part_of(address: u16, part: Part, output: Option<&[u8]>) -> U256 {
    match part {
        Part::Success => {
            let success = match output {
                Some(output) if address == P256VERIFY => !output.is_empty(),
                Some(_) => true,
                None => false,
            };
            U256::from(u8::from(success))
        }
        Part::Word(index) => {
            let mut word = [0u8; 32];
            let start = usize::from(index) * 32;
            for (slot, byte) in word
                .iter_mut()
                .zip(output.unwrap_or_default().iter().skip(start))
            {
                *slot = *byte;
            }
            U256::from_be_bytes(word)
        }
    }
}
