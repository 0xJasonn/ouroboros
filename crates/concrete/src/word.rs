//! The word operations the hot handlers run, forced inline. `run` is one large function,
//! and LLVM's inlining in it shifts with every handler added: ruint's `overflowing_add`
//! and `ouroboros_expr::evm::shr` have each ended up as calls, costing 7–18% on the
//! arithmetic loop. These keep the common operations in the loop whatever the heuristics
//! decide.

#![expect(
    clippy::inline_always,
    reason = "the point of this module: plain #[inline] leaves these to the heuristics that dropped them"
)]

use alloy_primitives::U256;

/// `x == 0` limb by limb: ruint's `is_zero` compiles to a call to `memcmp`.
#[inline(always)]
pub(crate) fn is_zero(x: U256) -> bool {
    let [l0, l1, l2, l3] = x.into_limbs();
    (l0 | l1 | l2 | l3) == 0
}

/// `x == y` limb by limb: ruint's `==` compiles to a call to `memcmp`.
#[inline(always)]
pub(crate) fn eq(x: U256, y: U256) -> bool {
    let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (x.into_limbs(), y.into_limbs());
    ((a0 ^ b0) | (a1 ^ b1) | (a2 ^ b2) | (a3 ^ b3)) == 0
}

/// `ADD`, wrapping.
#[inline(always)]
pub(crate) fn add(a: U256, b: U256) -> U256 {
    let mut out = [0u64; 4];
    let mut carry = false;
    for ((o, &x), &y) in out.iter_mut().zip(a.as_limbs()).zip(b.as_limbs()) {
        let (sum, c1) = x.overflowing_add(y);
        let (sum, c2) = sum.overflowing_add(u64::from(carry));
        *o = sum;
        carry = c1 | c2;
    }
    U256::from_limbs(out)
}

/// `SUB`, wrapping.
#[inline(always)]
pub(crate) fn sub(a: U256, b: U256) -> U256 {
    let mut out = [0u64; 4];
    let mut borrow = false;
    for ((o, &x), &y) in out.iter_mut().zip(a.as_limbs()).zip(b.as_limbs()) {
        let (diff, b1) = x.overflowing_sub(y);
        let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
        *o = diff;
        borrow = b1 | b2;
    }
    U256::from_limbs(out)
}

/// The shift amount if it is below 256; larger ones shift everything out. Written out
/// by hand: a closure or an array comparison here ended up as a call too.
#[inline(always)]
fn amount(shift: U256) -> Option<usize> {
    let [low, a, b, c] = *shift.as_limbs();
    if let Ok(s) = u8::try_from(low)
        && (a | b | c) == 0
    {
        Some(usize::from(s))
    } else {
        None
    }
}

/// `SHL(shift, value)`.
#[inline(always)]
pub(crate) fn shl(shift: U256, value: U256) -> U256 {
    if let Some(s) = amount(shift) {
        value.wrapping_shl(s)
    } else {
        U256::ZERO
    }
}

/// `SHR(shift, value)`.
#[inline(always)]
pub(crate) fn shr(shift: U256, value: U256) -> U256 {
    if let Some(s) = amount(shift) {
        value.wrapping_shr(s)
    } else {
        U256::ZERO
    }
}

/// `SAR(shift, value)`: ruint's select shift with the sign limb as fill, so every shift
/// amount takes the same branch-free path.
#[inline(always)]
pub(crate) fn sar(shift: U256, value: U256) -> U256 {
    value.arithmetic_shr(amount(shift).unwrap_or(256))
}

/// `BYTE(i, x)`: byte `i` of `x`, counting from the most significant; 0 for `i >= 32`.
#[inline(always)]
pub(crate) fn byte(i: U256, x: U256) -> U256 {
    let Some(i) = amount(i).filter(|&i| i < 32) else {
        return U256::ZERO;
    };
    let limb = x.as_limbs().get(3 - i / 8).copied().unwrap_or(0);
    U256::from((limb >> (8 * (7 - i % 8))) & 0xff)
}

/// `SIGNEXTEND(b, x)`: the low `b + 1` bytes moved to the top and shifted back down
/// arithmetically; `x` itself for `b >= 31`.
#[inline(always)]
pub(crate) fn signextend(b: U256, x: U256) -> U256 {
    let Some(b) = amount(b).filter(|&b| b < 31) else {
        return x;
    };
    let above = 8 * (31 - b);
    x.wrapping_shl(above).arithmetic_shr(above)
}

/// `SLT(a, b)`: limbs compared from the top, the top one as signed.
#[inline(always)]
pub(crate) fn slt(a: U256, b: U256) -> bool {
    let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (a.into_limbs(), b.into_limbs());
    (a3.cast_signed(), a2, a1, a0) < (b3.cast_signed(), b2, b1, b0)
}

/// 1 for true, 0 for false. Left to the heuristics, this was an out-of-line call whose
/// result went through memory, costing 12–17% of a comparison-heavy loop.
#[inline(always)]
pub(crate) fn flag(b: bool) -> U256 {
    U256::from_limbs([u64::from(b), 0, 0, 0])
}

#[cfg(test)]
mod tests {
    use super::*;
    use ouroboros_expr::{Width, evm as arith};
    use proptest::prelude::*;

    /// Words at the edges of every shift, byte and sign boundary.
    fn edges() -> Vec<U256> {
        let mut words = vec![U256::ZERO, U256::MAX, U256::from(1), U256::from(0xff)];
        for bit in [7usize, 8, 31, 63, 64, 127, 128, 247, 248, 254, 255] {
            words.push(U256::from(1) << bit);
            words.push((U256::from(1) << bit) - U256::from(1));
            words.push(!(U256::from(1) << bit));
        }
        words.extend([30, 31, 32, 255, 256, 257].map(U256::from));
        words.push(U256::from_limbs([5, 0, 0, 1]));
        words.push(U256::from_limbs([
            0x8000_0000_0000_00a5,
            0x1234,
            0,
            0x8000_0000_0000_0001,
        ]));
        words
    }

    fn agree(a: U256, b: U256) {
        assert_eq!(sar(a, b), arith::sar(a, b), "sar {a:#x} {b:#x}");
        assert_eq!(byte(a, b), arith::byte(a, b), "byte {a:#x} {b:#x}");
        assert_eq!(
            signextend(a, b),
            arith::signextend(a, b),
            "signextend {a:#x} {b:#x}"
        );
        assert_eq!(
            slt(a, b),
            arith::slt(a, b, Width::WORD),
            "slt {a:#x} {b:#x}"
        );
    }

    #[test]
    fn edge_words_agree_with_the_engine() {
        let words = edges();
        for &a in &words {
            for &b in &words {
                agree(a, b);
            }
        }
    }

    #[test]
    fn every_small_operand_agrees_with_the_engine() {
        let value = U256::from_limbs([
            0x0123_4567_89ab_cdef,
            0xfedc_ba98_7654_3210,
            7,
            0x8765_4321_0fed_cba9,
        ]);
        for value in [value, !value] {
            for small in 0..=300u32 {
                agree(U256::from(small), value);
            }
        }
    }

    #[test]
    fn flag_is_one_or_zero() {
        assert_eq!(flag(true), U256::from(1));
        assert_eq!(flag(false), U256::ZERO);
    }

    proptest! {
        #[test]
        fn random_words_agree_with_the_engine(a: [u64; 4], b: [u64; 4], small in 0..300u64) {
            let (a, b) = (U256::from_limbs(a), U256::from_limbs(b));
            agree(a, b);
            agree(U256::from(small), b);
        }
    }
}
