//! Calls to the precompiles other than `ecrecover`, which `crypto` models. Identity copies
//! its input. A concrete input runs evm2's precompile. With a symbolic one, each output
//! word is a function of the input's bytes ([`ouroboros_expr::Interpretation::Precompile`]),
//! which final queries leave uninterpreted and replays pin to the real values. Whether the
//! call succeeds is split on first ([`Machine::validity_split`]): exactly where that is
//! cheap (the input lengths each precompile takes, `modexp`'s lengths, bn254 points with
//! concrete coordinates, `blake2f`'s final flag, the point evaluation precompile's versioned
//! hash and field elements), else as a function of the input too. A
//! bn254 point with a symbolic coordinate is left to the function: the curve's equation is
//! modular multiplication of 256-bit values, which solvers bit-blast slowly. Gas isn't
//! modelled, but a call that names how much gas a precompile gets can run out of it
//! ([`cost`]).

use alloy_primitives::{Address, B256, U256, uint};
use ouroboros_expr::precompile::{self as precompiles, P256VERIFY, Part};
use ouroboros_expr::{ExprId, ExprPool, Width};

use super::cheat::Ret;
use super::crypto::ECRECOVER;
use super::{Exit, Machine, Next, StuckReason};
use crate::Hardfork;
use crate::calldata::padded;
use crate::memory::Byte;
use crate::word::{self, Word, well_sorted};

const SHA256: u16 = 0x2;
const RIPEMD160: u16 = 0x3;
const IDENTITY: u16 = 0x4;
const MODEXP: u16 = 0x5;
const BN254_ADD: u16 = 0x6;
const BN254_MUL: u16 = 0x7;
const BN254_PAIRING: u16 = 0x8;
const BLAKE2F: u16 = 0x9;
const POINT_EVALUATION: u16 = 0xa;
const BLS12_G1_ADD: u16 = 0xb;
const BLS12_G1_MSM: u16 = 0xc;
const BLS12_G2_ADD: u16 = 0xd;
const BLS12_G2_MSM: u16 = 0xe;
const BLS12_PAIRING: u16 = 0xf;
const BLS12_MAP_FP_TO_G1: u16 = 0x10;
const BLS12_MAP_FP2_TO_G2: u16 = 0x11;

/// EIP-7823's limit on each of `modexp`'s lengths.
const MODEXP_LIMIT: usize = 1024;

/// The order of BLS12-381's scalar field, which the point evaluation precompile's `z` and
/// `y` must be below.
const BLS12_381_R: U256 =
    uint!(0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001_U256);

/// The prime of bn254's base field.
const BN254_P: U256 =
    uint!(0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47_U256);

/// The small address of the precompile at `address` in `hardfork`, if there is one there
/// other than `ecrecover`.
pub(super) fn modelled(address: Address, hardfork: Hardfork) -> Option<u16> {
    let index = u16::try_from(U256::from_be_slice(address.as_slice())).ok()?;
    ((matches!(index, SHA256..=BLS12_MAP_FP2_TO_G2) || index == P256VERIFY)
        && hardfork.has_precompile(address))
    .then_some(index)
}

/// What `ecrecover` costs, whatever its input.
const ECRECOVER_GAS: u64 = 3000;

/// What a call to a precompile costs, as evm2's precompiles find.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cost {
    /// It succeeds with this much gas and runs out with less.
    Known(u64),
    /// It fails whatever gas it gets, as it does when it runs out: with no data.
    Fails,
    /// The cost depends on input bytes the path leaves symbolic.
    Unknown,
}

/// What a call to the precompile at `to` (`ecrecover`, or one [`modelled`] gives) with
/// `input` costs at `hardfork`.
pub(super) fn cost(to: Address, input: &[Byte], hardfork: Hardfork) -> Cost {
    if to == ECRECOVER {
        return Cost::Known(ECRECOVER_GAS);
    }
    let Some(input) = input
        .iter()
        .map(|byte| byte.concrete())
        .collect::<Option<Vec<u8>>>()
    else {
        return Cost::Unknown;
    };
    precompiles::cost(hardfork.precompiles(), to, &input).map_or(Cost::Fails, Cost::Known)
}

/// Whether the precompile at `index` succeeds on `input` (for `p256verify`, whether the
/// signature is valid), as a Bool, and how long its output is then. `None` for an input
/// the call needs no split for: identity, and concrete input, which runs the precompile.
fn outcome(
    pool: &mut ExprPool,
    index: u16,
    input: &[Byte],
    hardfork: Hardfork,
) -> Result<Option<(ExprId, usize)>, Exit> {
    if index == MODEXP && hardfork < Hardfork::Osaka {
        let header = padded(input, U256::ZERO, 96, Byte::Concrete(0));
        let (base, lengths) = header.split_at(32);
        let (exponent, modulus) = lengths.split_at(32);
        // Before Osaka a length past the limit is taken, but witnesses compute with evm2's
        // Osaka `modexp`, which refuses it. A base or modulus length of 2^64 or more fails at
        // every fork, as evm2 charges more gas for it than any call has; it fails below as
        // past the limit.
        if !(past_u64(base) || past_u64(modulus))
            && [base, exponent, modulus].into_iter().any(past_modexp_limit)
        {
            return Err(Exit::Stuck(StuckReason::UnsupportedCallee(address_of(
                MODEXP,
            ))));
        }
    }
    if index == IDENTITY || input.iter().all(|byte| byte.concrete().is_some()) {
        return Ok(None);
    }
    let len = input.len();
    let by_length = |valid: bool, output: usize| (valid, output);
    let (valid, output) = match index {
        SHA256 | RIPEMD160 => by_length(true, 32),
        MODEXP => return modexp_outcome(pool, input).map(Some),
        BN254_ADD | BN254_MUL => {
            let points: &[usize] = if index == BN254_ADD { &[0, 64] } else { &[0] };
            let padded = padded(input, U256::ZERO, 128, Byte::Concrete(0));
            let mut known = true;
            let mut symbolic = false;
            for &at in points {
                match on_bn254(&padded, at) {
                    Some(valid) => known &= valid,
                    None => symbolic = true,
                }
            }
            if !known || !symbolic {
                return Ok(Some((pool.bool_const(known), 64)));
            }
            (true, 64)
        }
        BN254_PAIRING => by_length(len.is_multiple_of(192), 32),
        BLAKE2F => {
            let Some(&flag) = input.get(212).filter(|_| len == 213) else {
                return Ok(Some((pool.bool_const(false), 0)));
            };
            let flag = byte_expr(pool, flag);
            let [zero, one] =
                [0u8, 1].map(|value| well_sorted(pool.bv_const(U256::from(value), Width::BYTE)));
            let is_zero = well_sorted(pool.eq(flag, zero));
            let is_one = well_sorted(pool.eq(flag, one));
            return Ok(Some((well_sorted(pool.or(is_zero, is_one)), 64)));
        }
        POINT_EVALUATION if len == 192 => {
            let checked = point_evaluation_checks(pool, input);
            let bytes = byte_exprs(pool, input);
            let success = well_sorted(pool.precompile(index, Part::Success, &bytes));
            let zero = pool.word(U256::ZERO);
            let failed = well_sorted(pool.eq(success, zero));
            let proved = well_sorted(pool.not(failed));
            return Ok(Some((well_sorted(pool.and(checked, proved)), 64)));
        }
        POINT_EVALUATION => by_length(false, 0),
        BLS12_G1_ADD => by_length(len == 256, 128),
        BLS12_G1_MSM => by_length(len > 0 && len.is_multiple_of(160), 128),
        BLS12_G2_ADD => by_length(len == 512, 256),
        BLS12_G2_MSM => by_length(len > 0 && len.is_multiple_of(288), 256),
        BLS12_PAIRING => by_length(len > 0 && len.is_multiple_of(384), 32),
        BLS12_MAP_FP_TO_G1 => by_length(len == 64, 128),
        BLS12_MAP_FP2_TO_G2 => by_length(len == 128, 256),
        P256VERIFY => by_length(len == 160, 32),
        _ => {
            return Err(Exit::Stuck(StuckReason::UnsupportedCallee(address_of(
                index,
            ))));
        }
    };
    if !valid {
        return Ok(Some((pool.bool_const(false), 0)));
    }
    // Hashing never fails.
    if matches!(index, SHA256 | RIPEMD160) {
        return Ok(Some((pool.bool_const(true), output)));
    }
    let bytes = byte_exprs(pool, input);
    let success = well_sorted(pool.precompile(index, Part::Success, &bytes));
    let zero = pool.word(U256::ZERO);
    let failed = well_sorted(pool.eq(success, zero));
    Ok(Some((well_sorted(pool.not(failed)), output)))
}

/// `modexp`'s outcome: it fails when a length is past EIP-7823's limit, and returns as
/// many bytes as the modulus has. Its lengths must be concrete, unless a concrete byte
/// already puts one past the limit, as when calldata for another function reaches it.
fn modexp_outcome(pool: &mut ExprPool, input: &[Byte]) -> Result<(ExprId, usize), Exit> {
    let header = padded(input, U256::ZERO, 96, Byte::Concrete(0));
    if header.chunks(32).any(past_modexp_limit) {
        return Ok((pool.bool_const(false), 0));
    }
    let mut lengths = [0usize; 3];
    for (length, chunk) in lengths.iter_mut().zip(header.chunks(32)) {
        let value = word::from_bytes(pool, chunk)
            .concrete()
            .ok_or(Exit::Stuck(StuckReason::SymbolicModexpLength))?;
        *length = usize::try_from(value).unwrap_or(usize::MAX);
    }
    let [base, exponent, modulus] = lengths;
    let valid = base <= MODEXP_LIMIT && exponent <= MODEXP_LIMIT && modulus <= MODEXP_LIMIT;
    Ok((pool.bool_const(valid), if valid { modulus } else { 0 }))
}

/// Whether the 32-byte length `word` is past [`MODEXP_LIMIT`] whatever its symbolic bytes
/// are: a nonzero concrete byte above the low two, or concrete low two bytes over it.
fn past_modexp_limit(word: &[Byte]) -> bool {
    let (high, low) = word.split_at(word.len().saturating_sub(2));
    let low = match low {
        [first, second] => first.concrete().zip(second.concrete()),
        _ => None,
    };
    high.iter()
        .any(|byte| byte.concrete().is_some_and(|byte| byte != 0))
        || low.is_some_and(|(first, second)| {
            usize::from(u16::from_be_bytes([first, second])) > MODEXP_LIMIT
        })
}

/// Whether the 32-byte length `word` is 2^64 or more whatever its symbolic bytes are: a
/// nonzero concrete byte above the low eight.
fn past_u64(word: &[Byte]) -> bool {
    let (high, _) = word.split_at(word.len().saturating_sub(8));
    high.iter()
        .any(|byte| byte.concrete().is_some_and(|byte| byte != 0))
}

/// Whether the 64 bytes at `at` are a bn254 G1 point the precompiles take, if they are
/// concrete: both coordinates in the field, and on the curve `y² = x³ + 3` or the point at
/// infinity `(0, 0)`. Every point on the curve is in the group.
fn on_bn254(input: &[Byte], at: usize) -> Option<bool> {
    let coordinate = |offset: usize| {
        let bytes: Option<Vec<u8>> = input
            .get(offset..offset + 32)?
            .iter()
            .map(|byte| byte.concrete())
            .collect();
        Some(U256::from_be_slice(&bytes?))
    };
    let (x, y) = (coordinate(at)?, coordinate(at + 32)?);
    if x >= BN254_P || y >= BN254_P {
        return Some(false);
    }
    let x_cubed = x.mul_mod(x, BN254_P).mul_mod(x, BN254_P);
    let right = x_cubed.add_mod(U256::from(3u8), BN254_P);
    Some((x.is_zero() && y.is_zero()) || y.mul_mod(y, BN254_P) == right)
}

/// What evm2 checks of a 192-byte point evaluation input before the proof, as a Bool:
/// that its versioned hash is [`precompiles::kzg_versioned_hash`] of its commitment (only
/// the version byte when the commitment is symbolic), and that `z` and `y` are below
/// [`BLS12_381_R`], as its proof check requires.
fn point_evaluation_checks(pool: &mut ExprPool, input: &[Byte]) -> ExprId {
    let byte = |at: usize| input.get(at).copied().unwrap_or(Byte::Concrete(0));
    let commitment: Option<Vec<u8>> = (96..144).map(|at| byte(at).concrete()).collect();
    let expected = match commitment {
        Some(commitment) => precompiles::kzg_versioned_hash(&commitment).to_vec(),
        None => vec![0x01],
    };
    let mut checks = pool.bool_const(true);
    for (at, &want) in expected.iter().enumerate() {
        let got = byte_expr(pool, byte(at));
        let want = well_sorted(pool.bv_const(U256::from(want), Width::BYTE));
        let same = well_sorted(pool.eq(got, want));
        checks = well_sorted(pool.and(checks, same));
    }
    let modulus = pool.word(BLS12_381_R);
    for from in [32, 64] {
        let element: Vec<Byte> = (from..from + 32).map(byte).collect();
        let element = word::from_bytes(pool, &element).expr(pool);
        let canonical = well_sorted(pool.ult(element, modulus));
        checks = well_sorted(pool.and(checks, canonical));
    }
    checks
}

fn byte_expr(pool: &mut ExprPool, byte: Byte) -> ExprId {
    match byte {
        Byte::Concrete(byte) => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
        Byte::Symbolic(id) => id,
    }
}

fn byte_exprs(pool: &mut ExprPool, input: &[Byte]) -> Vec<ExprId> {
    input.iter().map(|&byte| byte_expr(pool, byte)).collect()
}

fn address_of(index: u16) -> Address {
    Address::from_word(B256::from(U256::from(index)))
}

impl Machine {
    /// The condition a call to the precompile at `index` with `input` splits on before it
    /// runs: that it succeeds, or for `p256verify` that the signature is valid. `None` if
    /// there is none to split on.
    pub(super) fn precompile_condition(
        pool: &mut ExprPool,
        index: u16,
        input: &[Byte],
        hardfork: Hardfork,
    ) -> Result<Option<ExprId>, Exit> {
        Ok(outcome(pool, index, input, hardfork)?.map(|(success, _)| success))
    }

    /// A call to the precompile at `index` with `input`, once [`Self::validity_split`]
    /// decided whether it succeeds: what it returns, or nothing if it fails, which leaves
    /// `ret`'s memory as it was.
    pub(super) fn precompile_call(
        &mut self,
        pool: &mut ExprPool,
        index: u16,
        input: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        if index == IDENTITY {
            return self.cheat_return(pool, ret, input.to_vec(), true);
        }
        let Some((success, len)) = outcome(pool, index, input, self.hardfork)? else {
            let concrete: Vec<u8> = input.iter().filter_map(|byte| byte.concrete()).collect();
            return match pool.precompile_bytes(index, &concrete) {
                Some(output) => {
                    let output = output.into_iter().map(Byte::Concrete).collect();
                    self.cheat_return(pool, ret, output, true)
                }
                None => self.cheat_return(pool, ret, Vec::new(), false),
            };
        };
        // The call split on it already.
        let Some(succeeds) = self.decided(pool, success) else {
            return Err(Exit::Stuck(StuckReason::UnsupportedCallee(address_of(
                index,
            ))));
        };
        if index == P256VERIFY {
            let output = if succeeds {
                word::to_bytes(pool, Word::Concrete(U256::from(1u8)))
            } else {
                Vec::new()
            };
            return self.cheat_return(pool, ret, output, true);
        }
        if !succeeds {
            return self.cheat_return(pool, ret, Vec::new(), false);
        }
        let bytes = byte_exprs(pool, input);
        let mut output = Vec::with_capacity(len.next_multiple_of(32));
        for word_index in 0..len.div_ceil(32) {
            let part = Part::Word(u16::try_from(word_index).unwrap_or(u16::MAX));
            let id = well_sorted(pool.precompile(index, part, &bytes));
            let word = Word::from_expr(pool, id);
            output.extend(word::to_bytes(pool, word));
        }
        output.truncate(len);
        self.cheat_return(pool, ret, output, true)
    }
}
