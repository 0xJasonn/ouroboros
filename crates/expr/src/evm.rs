//! Concrete EVM semantics on [`U256`]. Constant folding, the evaluator and the
//! interpreter's concrete fast path all call these, so each opcode has one definition.
//!
//! EVM arithmetic is total: nothing here fails or panics. Binary operands are in EVM
//! stack order, `a` being the top of the stack (`SHL(shift, value)`, `BYTE(i, x)`).

use alloy_primitives::{I256, U256, U512};
use ruint::algorithms::div::{div_2x1_mg10, reciprocal_mg10};

use crate::{BinOp, Width};

/// `op` on operands of `width` bits. Word-only operators (see
/// [`BinOp::is_word_only`]) are only defined for `width == 256`.
pub fn bin(op: BinOp, a: U256, b: U256, width: Width) -> U256 {
    let mask = width.mask();
    match op {
        BinOp::Add => a.wrapping_add(b) & mask,
        BinOp::Sub => a.wrapping_sub(b) & mask,
        BinOp::Mul => a.wrapping_mul(b) & mask,
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Div => div(a, b),
        BinOp::SDiv => sdiv(a, b),
        BinOp::Mod => rem(a, b),
        BinOp::SMod => smod(a, b),
        BinOp::Exp => a.wrapping_pow(b),
        BinOp::Shl => shl(a, b),
        BinOp::Shr => shr(a, b),
        BinOp::Sar => sar(a, b),
        BinOp::Byte => byte(a, b),
        BinOp::SignExtend => signextend(a, b),
    }
}

pub fn not(a: U256, width: Width) -> U256 {
    !a & width.mask()
}

/// `CLZ` (EIP-7939, Osaka): the number of leading zero bits, 256 for zero.
pub fn clz(a: U256) -> U256 {
    U256::from(a.leading_zeros())
}

pub fn ult(a: U256, b: U256) -> bool {
    a < b
}

pub fn slt(a: U256, b: U256, width: Width) -> bool {
    let sign = width.sign_bit();
    (a ^ sign) < (b ^ sign)
}

/// `DIV`: division by zero gives 0.
#[inline]
pub fn div(a: U256, b: U256) -> U256 {
    let [d, b1, b2, b3] = *b.as_limbs();
    if b1 | b2 | b3 != 0 {
        return a / b;
    }
    if d == 0 {
        return U256::ZERO;
    }
    let [a0, a1, a2, a3] = *a.as_limbs();
    if a1 | a2 | a3 == 0 {
        return U256::from(a0 / d);
    }
    U256::from_limbs(by_limb(a.as_limbs(), d).0)
}

/// `MOD`: modulo zero gives 0.
#[inline]
pub fn rem(a: U256, b: U256) -> U256 {
    let [d, b1, b2, b3] = *b.as_limbs();
    if b1 | b2 | b3 != 0 {
        return a % b;
    }
    if d == 0 {
        return U256::ZERO;
    }
    let [a0, a1, a2, a3] = *a.as_limbs();
    if a1 | a2 | a3 == 0 {
        return U256::from(a0 % d);
    }
    U256::from(by_limb(a.as_limbs(), d).1)
}

/// `(a / d, a % d)` for a nonzero one-limb `d`, by Möller and Granlund's division with one
/// reciprocal of the normalized divisor ("Improved division by invariant integers", 2011,
/// algorithms 3, 4 and 7), as ruint 1.20 divided. ruint 1.21 uses the hardware `div` here
/// on x86-64 (40 to 90 cycles on Skylake-era Intel, its author says): 3.5 times slower
/// for a 256-bit dividend on an i7-8700K.
#[inline(never)]
fn by_limb(a: &[u64; 4], d: u64) -> ([u64; 4], u64) {
    let shift = d.leading_zeros();
    let normalized = d << shift;
    // SAFETY: `normalized` has its top bit set.
    let reciprocal = unsafe { reciprocal_mg10(normalized) };
    // Each limb's bits that the shift moves into the limb above; `>> 1 >> (63 - shift)`
    // is `>> (64 - shift)` without overflowing when `shift` is 0.
    let spill = |limb: u64| limb >> 1 >> (63 - shift);
    let [a0, a1, a2, _] = *a;
    let below = [0, a0, a1, a2];
    let top = a.iter().rposition(|&limb| limb != 0).map_or(0, |i| i + 1);
    let mut remainder = top
        .checked_sub(1)
        .and_then(|i| a.get(i))
        .map_or(0, |&high| spill(high));
    let mut quotient = [0u64; 4];
    let limbs = quotient.iter_mut().zip(a).zip(below).take(top).rev();
    for ((limb_quotient, &limb), lower) in limbs {
        let numerator = (u128::from(remainder) << 64) | u128::from((limb << shift) | spill(lower));
        (*limb_quotient, remainder) = div_2x1_mg10(numerator, normalized, reciprocal);
    }
    (quotient, remainder >> shift)
}

fn is_negative(a: U256) -> bool {
    a.bit(255)
}

/// What `x + c` subtracts when compilers wrote `x - k` as it: `k = -c`, for a constant `c`
/// with its top bit set. `-2^255` is its own negation, so it is no such constant.
pub fn negated_addend(c: U256) -> Option<U256> {
    (c.bit(255) && c != U256::from(1u8) << 255).then(|| c.wrapping_neg())
}

/// Whether `ADD`, `SUB` or `MUL` on words, `a` the top of the stack, wraps: out of
/// `[0, 2^256)` as unsigned words, out of `[-2^255, 2^255)` as `signed` ones. No other `op`
/// wraps.
pub fn wraps(signed: bool, op: BinOp, a: U256, b: U256) -> bool {
    match (signed, op) {
        (false, BinOp::Add) => a.overflowing_add(b).1,
        (false, BinOp::Sub) => a < b,
        (false, BinOp::Mul) => a.overflowing_mul(b).1,
        (true, BinOp::Add) => I256::from_raw(a).overflowing_add(I256::from_raw(b)).1,
        (true, BinOp::Sub) => I256::from_raw(a).overflowing_sub(I256::from_raw(b)).1,
        (true, BinOp::Mul) => I256::from_raw(a).overflowing_mul(I256::from_raw(b)).1,
        (
            false | true,
            BinOp::And
            | BinOp::Or
            | BinOp::Xor
            | BinOp::Div
            | BinOp::SDiv
            | BinOp::Mod
            | BinOp::SMod
            | BinOp::Exp
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend,
        ) => false,
    }
}

fn abs(a: U256) -> U256 {
    if is_negative(a) { a.wrapping_neg() } else { a }
}

/// `SDIV`: truncates toward zero; division by zero gives 0, and `MIN / -1` wraps to `MIN`.
pub fn sdiv(a: U256, b: U256) -> U256 {
    let quotient = div(abs(a), abs(b));
    if is_negative(a) == is_negative(b) {
        quotient
    } else {
        quotient.wrapping_neg()
    }
}

/// `SMOD`: the result takes the dividend's sign; modulo zero gives 0.
pub fn smod(a: U256, b: U256) -> U256 {
    let remainder = rem(abs(a), abs(b));
    if is_negative(a) {
        remainder.wrapping_neg()
    } else {
        remainder
    }
}

/// `ADDMOD`: `(a + b) % n` without wrapping the sum; modulo zero gives 0.
pub fn addmod(a: U256, b: U256, n: U256) -> U256 {
    a.add_mod(b, n)
}

/// `MULMOD`: `(a * b) % n` without wrapping the product; modulo zero gives 0.
pub fn mulmod(a: U256, b: U256, n: U256) -> U256 {
    a.mul_mod(b, n)
}

/// The high word of the 512-bit product `a * b`.
pub fn mul_high(a: U256, b: U256) -> U256 {
    let product: U512 = a.widening_mul(b);
    let limbs = product.into_limbs();
    U256::from_limbs([limbs[4], limbs[5], limbs[6], limbs[7]])
}

/// The 512-bit product `a * b` divided by `d`, modulo `2^256`; division by zero gives 0.
pub fn mul_div(a: U256, b: U256, d: U256) -> U256 {
    if d.is_zero() {
        return U256::ZERO;
    }
    let product: U512 = a.widening_mul(b);
    let limbs = (product / U512::from(d)).into_limbs();
    U256::from_limbs([limbs[0], limbs[1], limbs[2], limbs[3]])
}

/// Shift amounts below 256 as `usize`; larger amounts shift everything out.
fn shift_amount(shift: U256) -> Option<usize> {
    usize::try_from(shift).ok().filter(|&s| s < 256)
}

pub fn shl(shift: U256, value: U256) -> U256 {
    shift_amount(shift).map_or(U256::ZERO, |s| value << s)
}

pub fn shr(shift: U256, value: U256) -> U256 {
    shift_amount(shift).map_or(U256::ZERO, |s| value >> s)
}

/// `SAR`: shifts in copies of the sign bit.
pub fn sar(shift: U256, value: U256) -> U256 {
    let negative = is_negative(value);
    match shift_amount(shift) {
        Some(s) if negative => !(!value >> s),
        Some(s) => value >> s,
        None if negative => U256::MAX,
        None => U256::ZERO,
    }
}

/// `BYTE(i, x)`: byte `i` of `x`, counting from the most significant; 0 for `i >= 32`.
pub fn byte(i: U256, x: U256) -> U256 {
    usize::try_from(i)
        .ok()
        .filter(|&i| i < 32)
        .map_or(U256::ZERO, |i| (x >> (8 * (31 - i))) & U256::from(0xffu8))
}

/// `SIGNEXTEND(b, x)`: extends the sign of the low `b + 1` bytes of `x`; `x` itself
/// for `b >= 31`.
pub fn signextend(b: U256, x: U256) -> U256 {
    let Some(b) = usize::try_from(b).ok().filter(|&b| b < 31) else {
        return x;
    };
    let sign_bit = 8 * b + 7;
    let low = U256::MAX >> (255 - sign_bit);
    if x.bit(sign_bit) { x | !low } else { x & low }
}

/// `hi` above `lo`, where `lo` is `lo_width` bits wide.
pub fn concat(hi: U256, lo: U256, lo_width: Width) -> U256 {
    (hi << usize::from(lo_width.bits())) | lo
}

/// Bits `hi` down to `lo` of `x`, inclusive.
pub fn extract(x: U256, hi: u16, lo: u16) -> U256 {
    let width = U256::MAX >> (255 - usize::from(hi - lo));
    (x >> usize::from(lo)) & width
}

#[cfg(test)]
mod tests {
    use super::*;

    fn w(x: u64) -> U256 {
        U256::from(x)
    }

    const MIN: U256 = U256::from_limbs([0, 0, 0, 1 << 63]);
    const NEG_ONE: U256 = U256::MAX;

    #[test]
    fn division_by_zero_is_zero() {
        for op in [BinOp::Div, BinOp::SDiv, BinOp::Mod, BinOp::SMod] {
            assert_eq!(bin(op, w(7), U256::ZERO, Width::WORD), U256::ZERO, "{op:?}");
        }
        assert_eq!(addmod(w(3), w(4), U256::ZERO), U256::ZERO);
        assert_eq!(mulmod(w(3), w(4), U256::ZERO), U256::ZERO);
    }

    /// ruint's `/` and `%`, which the one-limb path replaces.
    fn reference(a: U256, b: U256) -> (U256, U256) {
        if b == U256::ZERO {
            (U256::ZERO, U256::ZERO)
        } else {
            (a / b, a % b)
        }
    }

    #[test]
    fn one_limb_divisors_divide_as_ruint_does() {
        let one = U256::from(1u8);
        let words = [
            U256::ZERO,
            one,
            w(3),
            w(0x61),
            w(u64::MAX),
            w(1 << 63),
            w((1 << 63) - 1),
            one << 64,
            (one << 64) | one,
            U256::from(u128::MAX),
            (one << 192) - one,
            MIN,
            U256::MAX >> 1,
            U256::MAX,
        ];
        for a in words {
            for b in words {
                assert_eq!((div(a, b), rem(a, b)), reference(a, b), "{a:#x}, {b:#x}");
            }
        }
    }

    proptest::proptest! {
        /// Dividends of every length by one-limb divisors of every width, and wider
        /// divisors, which go to ruint.
        #[test]
        fn division_agrees_with_ruint(
            limbs in proptest::array::uniform4(proptest::num::u64::ANY),
            length in 0usize..=4,
            low in 0u32..64,
            divisor in proptest::num::u64::ANY,
            width in 1u32..=64,
            high in proptest::option::of(proptest::num::u64::ANY),
        ) {
            let mut a = [0u64; 4];
            for (to, from) in a.iter_mut().zip(limbs).take(length) {
                *to = from;
            }
            let a = U256::from_limbs(a) >> low;
            let d = divisor >> (64 - width);
            let b = high.map_or_else(|| w(d), |high| U256::from_limbs([d, high, 0, 0]));
            proptest::prop_assert_eq!((div(a, b), rem(a, b)), reference(a, b));
        }
    }

    #[test]
    fn signed_division_edges() {
        assert_eq!(sdiv(MIN, NEG_ONE), MIN);
        assert_eq!(sdiv(w(7).wrapping_neg(), w(2)), w(3).wrapping_neg());
        assert_eq!(smod(w(7).wrapping_neg(), w(2)), NEG_ONE);
        assert_eq!(smod(w(7), w(2).wrapping_neg()), w(1));
        assert_eq!(smod(MIN, NEG_ONE), U256::ZERO);
    }

    #[test]
    fn modular_arithmetic_does_not_wrap_intermediates() {
        assert_eq!(addmod(U256::MAX, w(2), w(10)), w(7));
        assert_eq!(mulmod(U256::MAX, U256::MAX, w(12)), w(9));
    }

    /// Exact products reduced by moduli near 2^256 and 2^255, which ruint 1.21.0's
    /// `mul_mod` gets wrong (it can even return a value at least the modulus). evm2's
    /// `MULMOD` calls the same routine, so the comparison with evm2 can't catch this.
    #[test]
    fn mulmod_with_moduli_near_a_power_of_two() {
        let min = U256::from(1u8) << 255usize;
        let cases = [
            (U256::MAX, U256::MAX, U256::MAX - w(1), w(1)),
            (U256::MAX, U256::MAX, U256::MAX - w(2), w(4)),
            (min, U256::MAX, min - w(1), w(1)),
            (U256::MAX - w(1), min + w(1), min - w(1), U256::ZERO),
            (U256::MAX - w(1), min, min - w(3), w(12)),
        ];
        for (a, b, n, expected) in cases {
            assert_eq!(mulmod(a, b, n), expected, "mulmod({a:#x}, {b:#x}, {n:#x})");
        }
    }

    #[test]
    fn shifts_of_256_or_more() {
        assert_eq!(shl(w(256), w(1)), U256::ZERO);
        assert_eq!(shr(U256::MAX, U256::MAX), U256::ZERO);
        assert_eq!(sar(w(256), MIN), U256::MAX);
        assert_eq!(sar(w(300), w(5)), U256::ZERO);
        assert_eq!(sar(w(255), MIN), U256::MAX);
        assert_eq!(sar(w(1), MIN), MIN | (MIN >> 1));
        assert_eq!(shl(w(255), w(1)), MIN);
    }

    #[test]
    fn byte_indexes_from_the_top() {
        let x = U256::from_be_bytes(core::array::from_fn::<u8, 32, _>(|i| {
            u8::try_from(i).unwrap()
        }));
        assert_eq!(byte(w(0), x), w(0));
        assert_eq!(byte(w(1), x), w(1));
        assert_eq!(byte(w(15), x), w(15));
        assert_eq!(byte(w(31), x), w(31));
        assert_eq!(byte(w(32), x), U256::ZERO);
        assert_eq!(byte(U256::MAX, x), U256::ZERO);
    }

    #[test]
    fn signextend_edges() {
        assert_eq!(signextend(w(0), w(0xff)), U256::MAX);
        assert_eq!(signextend(w(0), w(0x7f)), w(0x7f));
        assert_eq!(signextend(w(0), w(0x1ff)), U256::MAX);
        assert_eq!(signextend(w(1), w(0x8000)), U256::MAX << 15);
        assert_eq!(signextend(w(31), w(0x80)), w(0x80));
        assert_eq!(signextend(U256::MAX, w(0x80)), w(0x80));
        assert_eq!(signextend(w(30), MIN >> 8), U256::MAX << 247);
    }

    #[test]
    fn exp_edges() {
        assert_eq!(bin(BinOp::Exp, U256::ZERO, U256::ZERO, Width::WORD), w(1));
        assert_eq!(bin(BinOp::Exp, w(2), w(256), Width::WORD), U256::ZERO);
        assert_eq!(bin(BinOp::Exp, w(2), w(255), Width::WORD), MIN);
    }

    #[test]
    fn narrow_widths_wrap_at_their_width() {
        let byte_w = Width::BYTE;
        assert_eq!(bin(BinOp::Add, w(0xff), w(1), byte_w), U256::ZERO);
        assert_eq!(bin(BinOp::Sub, U256::ZERO, w(1), byte_w), w(0xff));
        assert_eq!(not(w(0x0f), byte_w), w(0xf0));
        assert!(slt(w(0x80), w(0x7f), byte_w));
        assert!(!slt(w(0x7f), w(0x80), byte_w));
    }

    #[test]
    fn concat_and_extract() {
        assert_eq!(concat(w(0xab), w(0xcd), Width::BYTE), w(0xabcd));
        assert_eq!(extract(w(0xabcd), 15, 8), w(0xab));
        assert_eq!(extract(U256::MAX, 255, 0), U256::MAX);
        assert_eq!(extract(MIN, 255, 255), w(1));
    }
}
