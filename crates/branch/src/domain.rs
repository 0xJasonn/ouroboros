//! What stage 1 knows about a term without solving: an unsigned range plus known bits for
//! bitvectors, and three-valued truth for Bools. Every operation over-approximates, so a
//! decided truth or an empty range is a proof, and `Unknown` proves nothing.

use alloy_primitives::{I256, U256};
use ouroboros_expr::{BinOp, Width};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Truth {
    True,
    False,
    Unknown,
}

impl Truth {
    pub(crate) fn from_bool(b: bool) -> Self {
        if b { Self::True } else { Self::False }
    }

    pub(crate) fn not(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
        }
    }

    pub(crate) fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, Self::True) => Self::True,
            (Self::Unknown, Self::True | Self::Unknown) | (Self::True, Self::Unknown) => {
                Self::Unknown
            }
        }
    }

    pub(crate) fn or(self, other: Self) -> Self {
        self.not().and(other.not()).not()
    }

    pub(crate) fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

/// Every value `x` of the term satisfies `lo <= x <= hi`, `x & ones == ones` and
/// `x & zeros == 0`. All four stay within `mask`, the term's width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Abs {
    pub(crate) lo: U256,
    pub(crate) hi: U256,
    pub(crate) ones: U256,
    pub(crate) zeros: U256,
    mask: U256,
}

impl Abs {
    /// The least value.
    pub fn lo(&self) -> U256 {
        self.lo
    }

    /// The greatest value.
    pub fn hi(&self) -> U256 {
        self.hi
    }

    /// The bits every value has set.
    pub fn ones(&self) -> U256 {
        self.ones
    }

    /// The bits every value has clear.
    pub fn zeros(&self) -> U256 {
        self.zeros
    }

    /// Whether `value` is within the range and has the known bits.
    pub fn contains(&self, value: U256) -> bool {
        (self.lo..=self.hi).contains(&value)
            && value & self.ones == self.ones
            && value & self.zeros == U256::ZERO
    }

    pub(crate) fn top(width: Width) -> Self {
        Self {
            lo: U256::ZERO,
            hi: width.mask(),
            ones: U256::ZERO,
            zeros: U256::ZERO,
            mask: width.mask(),
        }
    }

    pub(crate) fn exact(value: U256, width: Width) -> Self {
        Self {
            lo: value,
            hi: value,
            ones: value,
            zeros: width.mask() & !value,
            mask: width.mask(),
        }
    }

    /// `lo..=hi`, or `None` if that is empty.
    pub fn range(lo: U256, hi: U256, width: Width) -> Option<Self> {
        Self {
            lo,
            hi: hi.min(width.mask()),
            ..Self::top(width)
        }
        .normalize()
    }

    /// Every value with the bits `ones` set and `zeros` clear, or `None` if they overlap.
    pub fn bits(ones: U256, zeros: U256, width: Width) -> Option<Self> {
        Self {
            ones: ones & width.mask(),
            zeros: zeros & width.mask(),
            ..Self::top(width)
        }
        .normalize()
    }

    pub(crate) fn singleton(self) -> Option<U256> {
        (self.lo == self.hi).then_some(self.lo)
    }

    /// Both hold: `None` if no value satisfies both.
    pub fn meet(self, other: Self) -> Option<Self> {
        Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
            ones: self.ones | other.ones,
            zeros: self.zeros | other.zeros,
            mask: self.mask,
        }
        .normalize()
    }

    /// Either holds.
    pub(crate) fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
            ones: self.ones & other.ones,
            zeros: self.zeros & other.zeros,
            mask: self.mask,
        }
    }

    /// Tightens the range to the bits and the bits to the range, or `None` if they
    /// contradict.
    fn normalize(mut self) -> Option<Self> {
        for _ in 0..2 {
            if self.ones & self.zeros != U256::ZERO {
                return None;
            }
            self.lo = self.lo.max(self.ones);
            self.hi = self.hi.min(self.mask & !self.zeros);
            if self.lo > self.hi {
                return None;
            }
            // Every value in lo..=hi shares the bits above the highest bit where lo and
            // hi differ.
            let diff = self.lo ^ self.hi;
            let fixed = self.mask & !(U256::MAX >> diff.leading_zeros());
            let ones = self.ones | (self.lo & fixed);
            let zeros = self.zeros | (!self.lo & fixed);
            // No new bits: another pass would compute the same range and bits.
            if ones == self.ones && zeros == self.zeros {
                return Some(self);
            }
            self.ones = ones;
            self.zeros = zeros;
        }
        (self.ones & self.zeros == U256::ZERO).then_some(self)
    }

    fn from_bits_or_top(ones: U256, zeros: U256, width: Width) -> Self {
        // Bits derived from consistent bits are consistent, so this is never empty.
        Self::bits(ones, zeros, width).unwrap_or_else(|| Self::top(width))
    }
}

/// `value` when `mask` is `2^k - 1` and `value` already fits in it, so `value & mask` is
/// `value`: Solidity's casts to narrower types, which the general rule would leave with no
/// lower bound.
fn fits_mask(value: Abs, mask: Abs) -> Option<Abs> {
    let m = mask.singleton()?;
    (m & m.wrapping_add(U256::from(1u8)) == U256::ZERO && value.hi <= m).then_some(value)
}

/// The range and bits of `op(a, b)` at `width`, from those of `a` and `b`: the unsigned rule,
/// narrowed by the signed one where the operation is signed arithmetic. A term built from
/// `int256` math, as in `K / x - c`, keeps a tight range only through the signed rule: its
/// negative values are the top of the unsigned range, which the unsigned rules give up on.
pub(crate) fn bin(op: BinOp, a: Abs, b: Abs, width: Width) -> Abs {
    let unsigned = unsigned_bin(op, a, b, width);
    if unsigned.singleton().is_some() {
        return unsigned;
    }
    let signed = match op {
        BinOp::Add => signed_bin(a, b, width, |x, y| {
            Signed::new(x.lo.checked_add(y.lo)?, x.hi.checked_add(y.hi)?)
        }),
        BinOp::Sub => signed_bin(a, b, width, |x, y| {
            Signed::new(x.lo.checked_sub(y.hi)?, x.hi.checked_sub(y.lo)?)
        }),
        BinOp::Mul => signed_bin(a, b, width, |x, y| corners(x, y, I256::checked_mul)),
        BinOp::SDiv => signed_bin(a, b, width, signed_quotient),
        BinOp::SMod => signed_bin(a, b, width, signed_remainder),
        BinOp::And
        | BinOp::Or
        | BinOp::Xor
        | BinOp::Div
        | BinOp::Mod
        | BinOp::Exp
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::Sar
        | BinOp::Byte
        | BinOp::SignExtend => None,
    };
    // Both over-approximate the same values, so they meet unless there are none.
    signed
        .and_then(|signed| unsigned.meet(signed))
        .unwrap_or(unsigned)
}

/// The values `lo..=hi` of a term read as two's complement, within one sign or across zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Signed {
    lo: I256,
    hi: I256,
}

impl Signed {
    fn new(lo: I256, hi: I256) -> Option<Self> {
        (lo <= hi).then_some(Self { lo, hi })
    }

    fn contains_zero(self) -> bool {
        self.lo <= I256::ZERO && I256::ZERO <= self.hi
    }
}

/// `value`'s values as signed intervals, one for each side of the sign boundary it has
/// values on, so each holds values of one sign only.
fn signed_halves(value: Abs, width: Width) -> [Option<Signed>; 2] {
    let sign = width.sign_bit();
    // Sign-extended to 256 bits, so a narrow word's order is `I256`'s.
    let extend = |raw: U256| {
        if raw >= sign {
            I256::from_raw(raw | !width.mask())
        } else {
            I256::from_raw(raw)
        }
    };
    let one = U256::from(1u8);
    [
        (value.lo < sign).then(|| Signed {
            lo: extend(value.lo),
            hi: extend(value.hi.min(sign - one)),
        }),
        (value.hi >= sign).then(|| Signed {
            lo: extend(value.lo.max(sign)),
            hi: extend(value.hi),
        }),
    ]
}

/// The words of `range`'s values at `width`, or `None` if some value doesn't fit, where the
/// operation would wrap, or if the range crosses zero, whose words no one unsigned range
/// holds more tightly than every word.
fn signed_word(range: Signed, width: Width) -> Option<Abs> {
    let max = I256::from_raw(width.sign_bit() - U256::from(1u8));
    let min = (-max).checked_sub(I256::ONE)?;
    if range.lo < min || range.hi > max {
        return None;
    }
    let word = |value: I256| value.into_raw() & width.mask();
    // Across zero, `lo`'s word is above `hi`'s, which is an empty range.
    Abs::range(word(range.lo), word(range.hi), width)
}

/// `quadrant` on each pair of sign halves of `a` and `b`, joined: `None` if any pair may leave
/// the signed range or crosses zero.
fn signed_bin(
    a: Abs,
    b: Abs,
    width: Width,
    quadrant: impl Fn(Signed, Signed) -> Option<Signed>,
) -> Option<Abs> {
    let (xs, ys) = (signed_halves(a, width), signed_halves(b, width));
    let mut joined: Option<Abs> = None;
    for x in xs.into_iter().flatten() {
        for y in ys.into_iter().flatten() {
            let word = signed_word(quadrant(x, y)?, width)?;
            joined = Some(joined.map_or(word, |joined| joined.join(word)));
        }
    }
    joined
}

/// The least and greatest of `f` at the four corners: its range over `x` and `y` when `f` is
/// monotone in each argument across them, as a product or a quotient is within one sign.
fn corners(x: Signed, y: Signed, f: impl Fn(I256, I256) -> Option<I256>) -> Option<Signed> {
    let values = [
        f(x.lo, y.lo)?,
        f(x.lo, y.hi)?,
        f(x.hi, y.lo)?,
        f(x.hi, y.hi)?,
    ];
    Signed::new(*values.iter().min()?, *values.iter().max()?)
}

/// `SDIV` of a dividend and a divisor of one sign each. Truncating division is monotone in
/// each argument while neither changes sign, so the corners bound it; a zero divisor gives 0.
/// `MIN / -1`, which wraps, gives up.
fn signed_quotient(x: Signed, y: Signed) -> Option<Signed> {
    let nonzero = if y.lo.is_zero() {
        Signed::new(I256::ONE, y.hi)
    } else {
        Some(y)
    };
    let quotient = match nonzero {
        Some(divisor) => Some(corners(x, divisor, I256::checked_div)?),
        None => None,
    };
    let zero = y.contains_zero().then_some(Signed {
        lo: I256::ZERO,
        hi: I256::ZERO,
    });
    [quotient, zero]
        .into_iter()
        .flatten()
        .reduce(|a, b| Signed {
            lo: a.lo.min(b.lo),
            hi: a.hi.max(b.hi),
        })
}

/// `SMOD` of a dividend and a divisor of one sign each: the dividend's sign, a magnitude below
/// the divisor's and at most the dividend's; 0 for a zero divisor.
fn signed_remainder(x: Signed, y: Signed) -> Option<Signed> {
    let divisor = y.lo.unsigned_abs().max(y.hi.unsigned_abs());
    let dividend = x.lo.unsigned_abs().max(x.hi.unsigned_abs());
    let bound = I256::from_raw(dividend.min(divisor.saturating_sub(U256::from(1u8))));
    if x.lo.is_negative() {
        Signed::new(-bound, I256::ZERO)
    } else {
        Signed::new(I256::ZERO, bound)
    }
}

/// The unsigned rule of [`bin`].
fn unsigned_bin(op: BinOp, a: Abs, b: Abs, width: Width) -> Abs {
    let mask = width.mask();
    let top = Abs::top(width);
    let ranged = |lo: U256, hi: U256| Abs::range(lo, hi, width).unwrap_or(top);
    let shift = |s: Abs| s.singleton().and_then(|s| usize::try_from(s).ok());
    match op {
        BinOp::Add => match a.hi.checked_add(b.hi) {
            Some(hi) if hi <= mask => ranged(a.lo + b.lo, hi),
            Some(_) | None => top,
        },
        BinOp::Sub if a.lo >= b.hi => ranged(a.lo - b.hi, a.hi - b.lo),
        // Every difference is negative, so each wraps by the same 2^width and they stay in
        // one range, as `95 - p` for a pointer `p` above 95 does.
        BinOp::Sub if a.hi < b.lo => ranged(
            a.lo.wrapping_sub(b.hi) & mask,
            a.hi.wrapping_sub(b.lo) & mask,
        ),
        BinOp::Mul => match a.hi.checked_mul(b.hi) {
            Some(hi) if hi <= mask => ranged(a.lo * b.lo, hi),
            Some(_) | None => top,
        },
        BinOp::And if let Some(kept) = fits_mask(a, b).or_else(|| fits_mask(b, a)) => kept,
        BinOp::And => Abs::from_bits_or_top(a.ones & b.ones, a.zeros | b.zeros, width)
            .meet(ranged(U256::ZERO, a.hi.min(b.hi)))
            .unwrap_or(top),
        BinOp::Or => Abs::from_bits_or_top(a.ones | b.ones, a.zeros & b.zeros, width)
            .meet(ranged(a.lo.max(b.lo), mask))
            .unwrap_or(top),
        BinOp::Xor => {
            let known = (a.ones | a.zeros) & (b.ones | b.zeros);
            let value = a.ones ^ b.ones;
            Abs::from_bits_or_top(value & known, !value & known, width)
        }
        // A quotient never exceeds the dividend, and division by zero gives 0.
        BinOp::Div if b.lo > U256::ZERO => ranged(a.lo / b.hi, a.hi / b.lo),
        BinOp::Div => ranged(U256::ZERO, a.hi),
        // A dividend below every divisor is its own remainder.
        BinOp::Mod if a.hi < b.lo => a,
        // A remainder is below a nonzero divisor and never exceeds the dividend.
        BinOp::Mod => ranged(U256::ZERO, a.hi.min(b.hi.saturating_sub(U256::from(1u8)))),
        BinOp::Shr => match shift(a) {
            Some(s) if s >= 256 => Abs::exact(U256::ZERO, width),
            Some(s) => Abs::from_bits_or_top(b.ones >> s, (b.zeros >> s) | !(mask >> s), width)
                .meet(ranged(b.lo >> s, b.hi >> s))
                .unwrap_or(top),
            None => ranged(U256::ZERO, b.hi),
        },
        BinOp::Shl => match shift(a) {
            Some(s) if s >= 256 => Abs::exact(U256::ZERO, width),
            Some(s) => {
                let bits =
                    Abs::from_bits_or_top(b.ones << s, (b.zeros << s) | !(U256::MAX << s), width);
                if (b.hi << s) >> s == b.hi {
                    bits.meet(ranged(b.lo << s, b.hi << s)).unwrap_or(top)
                } else {
                    bits
                }
            }
            None => top,
        },
        BinOp::Byte => ranged(U256::ZERO, U256::from(0xffu8)),
        // A non-negative value shifts as `SHR` does; a negative one is `SHR` of its complement,
        // complemented. TickMath v4's `sar(255, tick)` is 0 or all ones, which no one range
        // and set of bits holds, but each sign alone is exact.
        BinOp::Sar => by_sign(b, 255, width, |half, negative| {
            if negative {
                not(bin(BinOp::Shr, a, not(half, width), width), width)
            } else {
                bin(BinOp::Shr, a, half, width)
            }
        }),
        // The low `byte + 1` bytes, then copies of their top bit: Solidity's casts to signed
        // types narrower than a word, such as TickMath's `int24` tick.
        BinOp::SignExtend
            if let Some(byte) = a
                .singleton()
                .and_then(|byte| usize::try_from(byte).ok())
                .filter(|&byte| byte < 31) =>
        {
            let sign_bit = 8 * byte + 7;
            let low = U256::MAX >> (255 - sign_bit);
            by_sign(b, sign_bit, width, |half, negative| {
                if negative {
                    bin(BinOp::Or, half, Abs::exact(!low, width), width)
                } else {
                    bin(BinOp::And, half, Abs::exact(low, width), width)
                }
            })
        }
        BinOp::Sub | BinOp::SDiv | BinOp::SMod | BinOp::Exp | BinOp::SignExtend => top,
    }
}

/// `f` of the values of `value` with bit `sign_bit` clear and of those with it set, joined.
/// `value` is never empty, so at least one half is there.
fn by_sign(value: Abs, sign_bit: usize, width: Width, f: impl Fn(Abs, bool) -> Abs) -> Abs {
    let bit = U256::from(1u8) << sign_bit;
    let halves = [
        Abs::bits(U256::ZERO, bit, width)
            .and_then(|half| value.meet(half))
            .map(|half| f(half, false)),
        Abs::bits(bit, U256::ZERO, width)
            .and_then(|half| value.meet(half))
            .map(|half| f(half, true)),
    ];
    halves
        .into_iter()
        .flatten()
        .reduce(Abs::join)
        .unwrap_or_else(|| Abs::top(width))
}

/// `ADDMOD`/`MULMOD`: the result is below a nonzero modulus, and 0 for modulus 0.
pub(crate) fn modular(n: Abs) -> Abs {
    Abs::range(
        U256::ZERO,
        n.hi.saturating_sub(U256::from(1u8)),
        Width::WORD,
    )
    .unwrap_or_else(|| Abs::top(Width::WORD))
}

pub(crate) fn not(a: Abs, width: Width) -> Abs {
    let mask = width.mask();
    Abs {
        lo: mask - a.hi,
        hi: mask - a.lo,
        ones: a.zeros,
        zeros: a.ones,
        mask,
    }
}

/// `CLZ` decreases as its argument grows.
pub(crate) fn clz(a: Abs) -> Abs {
    let count = |x: U256| U256::from(x.leading_zeros());
    Abs::range(count(a.hi), count(a.lo), Width::WORD).unwrap_or_else(|| Abs::top(Width::WORD))
}

pub(crate) fn concat(hi: Abs, lo: Abs, lo_width: Width, width: Width) -> Abs {
    let s = usize::from(lo_width.bits());
    let bits = Abs::from_bits_or_top((hi.ones << s) | lo.ones, (hi.zeros << s) | lo.zeros, width);
    bits.meet(Abs::range((hi.lo << s) | lo.lo, (hi.hi << s) | lo.hi, width).unwrap_or(bits))
        .unwrap_or(bits)
}

pub(crate) fn extract(arg: Abs, lo: u16, width: Width) -> Abs {
    let s = usize::from(lo);
    let mask = width.mask();
    let bits = Abs::from_bits_or_top((arg.ones >> s) & mask, (arg.zeros >> s) & mask, width);
    if arg.hi >> s <= mask {
        bits.meet(Abs::range(arg.lo >> s, arg.hi >> s, width).unwrap_or(bits))
            .unwrap_or(bits)
    } else {
        bits
    }
}

pub(crate) fn zero_extend(arg: Abs, width: Width) -> Abs {
    let mask = width.mask();
    Abs {
        lo: arg.lo,
        hi: arg.hi,
        ones: arg.ones,
        zeros: arg.zeros | (mask & !arg.mask),
        mask,
    }
}

pub(crate) fn eq(a: Abs, b: Abs) -> Truth {
    let bits_clash = (a.ones & b.zeros) | (a.zeros & b.ones) != U256::ZERO;
    if a.hi < b.lo || b.hi < a.lo || bits_clash {
        return Truth::False;
    }
    match (a.singleton(), b.singleton()) {
        (Some(x), Some(y)) => Truth::from_bool(x == y),
        (Some(_) | None, Some(_) | None) => Truth::Unknown,
    }
}

pub(crate) fn ult(a: Abs, b: Abs) -> Truth {
    if a.hi < b.lo {
        Truth::True
    } else if a.lo >= b.hi {
        Truth::False
    } else {
        Truth::Unknown
    }
}

/// Signed `a < b`, decided only when neither range straddles the sign boundary.
pub(crate) fn slt(a: Abs, b: Abs, width: Width) -> Truth {
    let sign = width.sign_bit();
    let negative = |x: Abs| {
        if x.lo >= sign {
            Some(true)
        } else if x.hi < sign {
            Some(false)
        } else {
            None
        }
    };
    match (negative(a), negative(b)) {
        (Some(true), Some(false)) => Truth::True,
        (Some(false), Some(true)) => Truth::False,
        // Within one half, signed order is unsigned order.
        (Some(true), Some(true)) | (Some(false), Some(false)) => ult(a, b),
        (None, Some(_) | None) | (Some(_), None) => Truth::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use ouroboros_expr::evm;
    use proptest::prelude::*;

    use super::*;
    use Truth::{False, True, Unknown};

    fn w(x: u64) -> U256 {
        U256::from(x)
    }

    #[test]
    fn ranges_and_bits_tighten_each_other() {
        let a = Abs::range(w(0x10), w(0x1f), Width::BYTE).unwrap();
        assert_eq!(a.ones, w(0x10));
        assert_eq!(a.zeros, w(0xe0));
        let b = Abs::bits(w(0x80), w(0x01), Width::BYTE).unwrap();
        assert_eq!((b.lo, b.hi), (w(0x80), w(0xfe)));
        assert_eq!(Abs::range(w(5), w(4), Width::BYTE), None);
        assert_eq!(Abs::bits(w(1), w(1), Width::BYTE), None);
        assert_eq!(a.meet(b), None);
    }

    #[test]
    fn transfer_functions_bound_their_results() {
        let byte = |lo, hi| Abs::range(w(lo), w(hi), Width::WORD).unwrap();
        let sum = bin(BinOp::Add, byte(1, 5), byte(10, 20), Width::WORD);
        assert_eq!((sum.lo, sum.hi), (w(11), w(25)));
        let overflow = bin(BinOp::Add, Abs::top(Width::WORD), byte(1, 1), Width::WORD);
        assert_eq!(overflow, Abs::top(Width::WORD));
        let shifted = bin(
            BinOp::Shr,
            Abs::exact(w(224), Width::WORD),
            Abs::top(Width::WORD),
            Width::WORD,
        );
        assert_eq!(shifted.hi, w(u64::from(u32::MAX)));
        let masked = bin(
            BinOp::And,
            Abs::top(Width::WORD),
            Abs::exact(w(0xff), Width::WORD),
            Width::WORD,
        );
        assert_eq!(masked.hi, w(0xff));
        let rem = bin(BinOp::Mod, Abs::top(Width::WORD), byte(7, 7), Width::WORD);
        assert_eq!(rem.hi, w(6));
        let quotient = bin(BinOp::Div, byte(100, 200), byte(0, 4), Width::WORD);
        assert_eq!((quotient.lo, quotient.hi), (w(0), w(200)));
        let quotient = bin(BinOp::Div, byte(100, 200), byte(2, 4), Width::WORD);
        assert_eq!((quotient.lo, quotient.hi), (w(25), w(100)));
        let difference = bin(BinOp::Sub, byte(10, 20), byte(1, 5), Width::WORD);
        assert_eq!((difference.lo, difference.hi), (w(5), w(19)));
        let wrapped = bin(BinOp::Sub, byte(1, 5), byte(10, 20), Width::WORD);
        assert_eq!(
            (wrapped.lo, wrapped.hi),
            (U256::ZERO - w(19), U256::ZERO - w(5))
        );
        let narrow = Abs::range(w(1), w(5), Width::BYTE).unwrap();
        let wrapped = bin(
            BinOp::Sub,
            narrow,
            Abs::range(w(10), w(20), Width::BYTE).unwrap(),
            Width::BYTE,
        );
        assert_eq!((wrapped.lo, wrapped.hi), (w(256 - 19), w(256 - 5)));
        let straddling = bin(BinOp::Sub, byte(1, 15), byte(10, 20), Width::WORD);
        assert_eq!(straddling, Abs::top(Width::WORD));
        assert_eq!(clz(byte(1, 1)).singleton(), Some(w(255)));
    }

    #[test]
    fn meet_keeps_the_bits_of_both_and_join_only_the_shared_ones() {
        let low = Abs::bits(w(0b01), w(0b100), Width::WORD).unwrap();
        let high = Abs::bits(w(0b10), w(0b1000), Width::WORD).unwrap();
        let both = low.meet(high).unwrap();
        assert_eq!((both.ones, both.zeros), (w(0b11), w(0b1100)));
        assert_eq!(low.meet(low), Some(low));
        let either = low.join(Abs::bits(w(0b11), w(0b1100), Width::WORD).unwrap());
        assert_eq!((either.ones, either.zeros), (w(0b01), w(0b100)));
    }

    /// Known bits survive shifts and concatenation when the range says nothing.
    #[test]
    fn bits_only_inputs_keep_their_bits() {
        let word = Width::WORD;
        let nibble = Abs::bits(w(0xf0), w(0x0f), word).unwrap();
        let four = Abs::exact(w(4), word);
        let right = bin(BinOp::Shr, four, nibble, word);
        assert_eq!((right.ones, right.zeros), (w(0x0f), !(U256::MAX >> 4usize)));
        let left = bin(BinOp::Shl, four, nibble, word);
        assert_eq!((left.ones, left.zeros), (w(0xf00), w(0xff)));
        let byte = Width::BYTE;
        let pair = Width::new(16).unwrap();
        let joined = concat(
            Abs::bits(w(0x81), w(0x02), byte).unwrap(),
            Abs::bits(w(0x40), w(0x01), byte).unwrap(),
            byte,
            pair,
        );
        assert_eq!((joined.ones, joined.zeros), (w(0x8140), w(0x0201)));
    }

    /// Ranges survive shifts, concatenation and extraction when the bits say little.
    #[test]
    fn range_only_inputs_keep_their_range() {
        let word = Width::WORD;
        let r = |lo, hi| Abs::range(w(lo), w(hi), word).unwrap();
        let four = Abs::exact(w(4), word);
        // Bounds without a shared high prefix, so the known bits can't rebuild them.
        let right = bin(BinOp::Shr, four, r(0x100, 0x2ff), word);
        assert_eq!((right.lo, right.hi), (w(0x10), w(0x2f)));
        let left = bin(BinOp::Shl, four, r(0x11, 0x2f), word);
        assert_eq!((left.lo, left.hi), (w(0x110), w(0x2f0)));
        let byte = Width::BYTE;
        let b = |lo, hi| Abs::range(w(lo), w(hi), byte).unwrap();
        let joined = concat(b(1, 2), b(3, 4), byte, Width::new(16).unwrap());
        assert_eq!((joined.lo, joined.hi), (w(0x103), w(0x204)));
        let field = extract(r(0x1e00, 0x20ff), 8, byte);
        assert_eq!((field.lo, field.hi), (w(0x1e), w(0x20)));
    }

    /// Places where a range would be wrong if it ignored wrapping or truncation.
    #[test]
    fn wrapping_and_truncation_drop_the_range() {
        let word = Width::WORD;
        let one = Abs::exact(w(1), word);
        let across = Abs::range(w(1), word.sign_bit() + w(3), word).unwrap();
        // 2^255 << 1 wraps to 0.
        assert!(contains(bin(BinOp::Shl, one, across, word), U256::ZERO));
        let byte = Width::BYTE;
        let small = Abs::range(w(1), w(20), byte).unwrap();
        // 16 * 16 wraps to 0 in a byte.
        assert!(contains(bin(BinOp::Mul, small, small, byte), U256::ZERO));
        let straddle = Abs::range(w(0xf0), w(0x105), word).unwrap();
        // 0x100 truncates to 0.
        assert!(contains(extract(straddle, 0, Width::BYTE), U256::ZERO));
    }

    fn contains(abs: Abs, value: U256) -> bool {
        abs.lo <= value
            && value <= abs.hi
            && value & abs.ones == abs.ones
            && value & abs.zeros == U256::ZERO
    }

    /// A value and an abstraction of it: a range around it, met with some of its bits.
    #[derive(Clone, Copy, Debug)]
    struct Sample {
        value: U256,
        below: U256,
        above: U256,
        known: U256,
    }

    impl Sample {
        fn at(self, width: Width) -> (U256, Abs) {
            let mask = width.mask();
            let value = self.value & mask;
            let lo = value.saturating_sub(self.below);
            let hi = value.saturating_add(self.above).min(mask);
            let range = Abs::range(lo, hi, width).unwrap();
            let bits = Abs::bits(value & self.known, !value & self.known, width).unwrap();
            let abs = range.meet(bits).unwrap();
            assert!(contains(abs, value));
            (value, abs)
        }
    }

    fn word() -> impl Strategy<Value = U256> {
        prop_oneof![
            prop::sample::select(vec![
                U256::ZERO,
                w(1),
                w(7),
                w(255),
                w(256),
                Width::WORD.sign_bit(),
                U256::MAX,
            ]),
            (0u64..600).prop_map(w),
            any::<[u64; 4]>().prop_map(U256::from_limbs),
        ]
    }

    /// At least half the samples are exact, so constant shifts and masks get exercised.
    fn sample() -> impl Strategy<Value = Sample> {
        let spread = || prop_oneof![1 => Just(U256::ZERO), 3 => word()];
        (word(), spread(), spread(), word(), any::<bool>()).prop_map(
            |(value, below, above, known, exact)| Sample {
                value,
                below: if exact { U256::ZERO } else { below },
                above: if exact { U256::ZERO } else { above },
                known,
            },
        )
    }

    const OPS: [BinOp; 16] = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Div,
        BinOp::SDiv,
        BinOp::Mod,
        BinOp::SMod,
        BinOp::Exp,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Sar,
        BinOp::Byte,
        BinOp::SignExtend,
    ];

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(2048))]

        #[test]
        fn binary_operators_are_sound(
            op in prop::sample::select(OPS.to_vec()),
            narrow in any::<bool>(),
            a in sample(),
            b in sample(),
        ) {
            let width = if narrow && !op.is_word_only() { Width::BYTE } else { Width::WORD };
            let (x, x_abs) = a.at(width);
            let (y, y_abs) = b.at(width);
            let result = bin(op, x_abs, y_abs, width);
            prop_assert!(contains(result, evm::bin(op, x, y, width)), "{result:?}");
        }

        #[test]
        fn other_operators_are_sound(a in sample(), b in sample(), n in sample(), lo in 0u16..256, bits in 1u16..=256) {
            let (x, x_abs) = a.at(Width::WORD);
            let (y, _) = b.at(Width::WORD);
            let (m, m_abs) = n.at(Width::WORD);
            prop_assert!(contains(not(x_abs, Width::WORD), evm::not(x, Width::WORD)));
            prop_assert!(contains(clz(x_abs), evm::clz(x)));
            prop_assert!(contains(modular(m_abs), evm::addmod(x, y, m)));
            prop_assert!(contains(modular(m_abs), evm::mulmod(x, y, m)));
            let field = Width::new(bits.min(256 - lo)).unwrap();
            let hi = lo + field.bits() - 1;
            prop_assert!(contains(extract(x_abs, lo, field), evm::extract(x, hi, lo)));
            let (byte, byte_abs) = a.at(Width::BYTE);
            let (low, low_abs) = b.at(Width::BYTE);
            prop_assert!(contains(zero_extend(byte_abs, Width::WORD), byte));
            let pair = Width::new(16).unwrap();
            prop_assert!(contains(
                concat(byte_abs, low_abs, Width::BYTE, pair),
                evm::concat(byte, low, Width::BYTE),
            ));
        }

        /// Exact inputs give an exact result wherever no overflow forces a fallback.
        #[test]
        fn exact_inputs_give_exact_results(x in word(), y in word(), lo in 0u16..256) {
            let exact = |v: U256| Abs::exact(v, Width::WORD);
            let (a, b) = (exact(x), exact(y));
            let mut ops = vec![BinOp::And, BinOp::Or, BinOp::Xor];
            if x.checked_add(y).is_some() {
                ops.push(BinOp::Add);
            }
            if x >= y {
                ops.push(BinOp::Sub);
            }
            if x.checked_mul(y).is_some() {
                ops.push(BinOp::Mul);
            }
            if y > U256::ZERO {
                ops.push(BinOp::Div);
            }
            let (sx, sy) = (I256::from_raw(x), I256::from_raw(y));
            if sx.checked_add(sy).is_some() {
                ops.push(BinOp::Add);
            }
            if sx.checked_sub(sy).is_some() {
                ops.push(BinOp::Sub);
            }
            if sx.checked_mul(sy).is_some() {
                ops.push(BinOp::Mul);
            }
            if sx.checked_div(sy).is_some() {
                ops.push(BinOp::SDiv);
            }
            let shift = exact(U256::from(lo));
            for op in ops {
                prop_assert_eq!(bin(op, a, b, Width::WORD).singleton(), Some(evm::bin(op, x, y, Width::WORD)), "{:?}", op);
            }
            for op in [BinOp::Shl, BinOp::Shr] {
                let expected = evm::bin(op, U256::from(lo), x, Width::WORD);
                prop_assert_eq!(bin(op, shift, a, Width::WORD).singleton(), Some(expected), "{:?}", op);
            }
            prop_assert_eq!(not(a, Width::WORD).singleton(), Some(evm::not(x, Width::WORD)));
            prop_assert_eq!(clz(a).singleton(), Some(evm::clz(x)));
            let field = Width::new(256 - lo).unwrap();
            prop_assert_eq!(extract(a, lo, field).singleton(), Some(evm::extract(x, 255, lo)));
            let byte = x & Width::BYTE.mask();
            let wide = zero_extend(Abs::exact(byte, Width::BYTE), Width::WORD);
            prop_assert_eq!((wide.singleton(), wide.zeros), (Some(byte), !byte));
            let low = y & Width::BYTE.mask();
            let pair = Width::new(16).unwrap();
            let joined = concat(Abs::exact(byte, Width::BYTE), Abs::exact(low, Width::BYTE), Width::BYTE, pair);
            prop_assert_eq!(joined.singleton(), Some(evm::concat(byte, low, Width::BYTE)));
        }

        #[test]
        fn lattice_operations_are_sound(a in sample(), b in sample(), c in sample()) {
            let (x, x_abs) = a.at(Width::WORD);
            let (y, y_abs) = b.at(Width::WORD);
            let other = Sample { value: a.value, ..c };
            let (_, other_abs) = other.at(Width::WORD);
            let both = x_abs.meet(other_abs);
            prop_assert!(both.is_some_and(|both| contains(both, x)));
            let either = x_abs.join(y_abs);
            prop_assert!(contains(either, x) && contains(either, y));
        }

        #[test]
        fn comparisons_are_sound(a in sample(), b in sample(), narrow in any::<bool>()) {
            let width = if narrow { Width::BYTE } else { Width::WORD };
            let (x, x_abs) = a.at(width);
            let (y, y_abs) = b.at(width);
            let agrees = |truth: Truth, actual: bool| match truth {
                Truth::True => actual,
                Truth::False => !actual,
                Truth::Unknown => true,
            };
            prop_assert!(agrees(eq(x_abs, y_abs), x == y));
            prop_assert!(agrees(ult(x_abs, y_abs), evm::ult(x, y)));
            prop_assert!(agrees(slt(x_abs, y_abs, width), evm::slt(x, y, width)));
        }
    }

    #[test]
    fn comparisons_decide_only_when_ranges_do() {
        let r = |lo, hi| Abs::range(w(lo), w(hi), Width::WORD).unwrap();
        assert_eq!(ult(r(0, 4), r(5, 9)), Truth::True);
        assert_eq!(ult(r(5, 9), r(0, 5)), Truth::False);
        assert_eq!(ult(r(0, 5), r(5, 9)), Truth::Unknown);
        assert_eq!(eq(r(0, 4), r(5, 9)), Truth::False);
        assert_eq!(eq(r(3, 3), r(3, 3)), Truth::True);
        let even = Abs::bits(w(0), w(1), Width::WORD).unwrap();
        assert_eq!(eq(even, Abs::exact(w(7), Width::WORD)), Truth::False);
        let neg = Abs::range(Width::WORD.sign_bit(), U256::MAX, Width::WORD).unwrap();
        assert_eq!(slt(neg, r(0, 9), Width::WORD), Truth::True);
        assert_eq!(slt(r(0, 9), neg, Width::WORD), Truth::False);
    }

    /// The early exit in `normalize` gives what both passes give, bits included, for every
    /// 4-bit range and bits: a random sample missed the case where new zeros alone lower
    /// `hi` on the second pass.
    #[test]
    fn normalize_matches_two_full_passes() {
        let mask = Width::new(4).unwrap().mask();
        for word in 0..1u64 << 16 {
            let field = |at: u64| w((word >> at) & 0xf);
            let start = Abs {
                lo: field(0),
                hi: field(4),
                ones: field(8),
                zeros: field(12),
                mask,
            };
            let mut reference = Some(start);
            for _ in 0..2 {
                reference = reference.and_then(|mut abs| {
                    if abs.ones & abs.zeros != U256::ZERO {
                        return None;
                    }
                    abs.lo = abs.lo.max(abs.ones);
                    abs.hi = abs.hi.min(abs.mask & !abs.zeros);
                    if abs.lo > abs.hi {
                        return None;
                    }
                    let diff = abs.lo ^ abs.hi;
                    let fixed = abs.mask & !(U256::MAX >> diff.leading_zeros());
                    abs.ones |= abs.lo & fixed;
                    abs.zeros |= !abs.lo & fixed;
                    Some(abs)
                });
            }
            let reference = reference.filter(|abs| abs.ones & abs.zeros == U256::ZERO);
            assert_eq!(start.normalize(), reference, "{start:?}");
        }
    }

    /// A word of `int256` value `v`.
    fn int(v: i128) -> U256 {
        I256::try_from(v).unwrap().into_raw()
    }

    fn signed_range(lo: i128, hi: i128) -> Abs {
        Abs::range(int(lo), int(hi), Width::WORD).unwrap()
    }

    fn signed_bounds(abs: Abs) -> (I256, I256) {
        (I256::from_raw(abs.lo), I256::from_raw(abs.hi))
    }

    fn i(v: i128) -> I256 {
        I256::try_from(v).unwrap()
    }

    /// A signed quotient by an unknown divisor of one sign is bounded by the corners, and a
    /// divisor range reaching zero adds EVM's 0.
    #[test]
    fn signed_division_by_an_unknown_keeps_its_range() {
        let word = Width::WORD;
        let quotient = bin(
            BinOp::SDiv,
            signed_range(1000, 1000),
            signed_range(7, 9),
            word,
        );
        assert_eq!(signed_bounds(quotient), (i(111), i(142)));
        let negative = bin(
            BinOp::SDiv,
            signed_range(-1000, -1000),
            signed_range(7, 9),
            word,
        );
        assert_eq!(signed_bounds(negative), (i(-142), i(-111)));
        let by_negative = bin(
            BinOp::SDiv,
            signed_range(1000, 2000),
            signed_range(-9, -7),
            word,
        );
        assert_eq!(signed_bounds(by_negative), (i(-285), i(-111)));
        let through_zero = bin(
            BinOp::SDiv,
            signed_range(1000, 1000),
            signed_range(0, 9),
            word,
        );
        assert_eq!(signed_bounds(through_zero), (i(0), i(1000)));
        // `MIN / -1` wraps to `MIN`: no signed range, so the unsigned rule's answer stands.
        let min = Abs::exact(Width::WORD.sign_bit(), word);
        let wraps = bin(BinOp::SDiv, min, Abs::exact(U256::MAX, word), word);
        assert!(contains(wraps, Width::WORD.sign_bit()));
    }

    /// Mixed-sign sums and products, which wrap as unsigned words, keep their signed range.
    #[test]
    fn signed_arithmetic_keeps_ranges_the_unsigned_rules_drop() {
        let word = Width::WORD;
        let sum = bin(
            BinOp::Add,
            signed_range(-10, -5),
            signed_range(20, 30),
            word,
        );
        assert_eq!(signed_bounds(sum), (i(10), i(25)));
        let product = bin(BinOp::Mul, signed_range(-10, -5), signed_range(3, 4), word);
        assert_eq!(signed_bounds(product), (i(-40), i(-15)));
        let difference = bin(BinOp::Sub, signed_range(5, 10), signed_range(-4, -2), word);
        assert_eq!(signed_bounds(difference), (i(7), i(14)));
        let remainder = bin(
            BinOp::SMod,
            signed_range(50, 100),
            signed_range(-9, -7),
            word,
        );
        assert_eq!(signed_bounds(remainder), (i(0), i(8)));
        // Across zero no single unsigned range is tighter than every word.
        let across = bin(BinOp::Add, signed_range(-10, -5), signed_range(0, 30), word);
        assert_eq!((across.lo, across.hi), (U256::ZERO, U256::MAX));
    }

    /// TwocryptoMath v2.1.0's `get_y` near its wrap: `b = 2.56e51 / x_j - 3e32` for a balance
    /// within 1e6 wei of 8.0000000096e18. Its sign, which `get_y`'s guards branch on, is
    /// decided once the quotient keeps its range.
    #[test]
    fn a_quotient_chain_over_a_narrow_balance_keeps_its_sign() {
        let word = Width::WORD;
        let e = |digits: u32| U256::from(10u8).pow(U256::from(digits));
        let center = U256::from(8_000_000_009_600_000_000u64);
        let balance = Abs::range(center - e(6), center + e(6), word).unwrap();
        let k = Abs::exact(U256::from(256u16) * e(49), word);
        let quotient = bin(BinOp::SDiv, k, balance, word);
        let b = bin(
            BinOp::Sub,
            quotient,
            Abs::exact(U256::from(3u8) * e(32), word),
            word,
        );
        let zero = Abs::exact(U256::ZERO, word);
        assert_eq!(slt(b, zero, word), Truth::False);
        assert_eq!(slt(zero, b, word), Truth::True);
        let scaled = bin(
            BinOp::SDiv,
            Abs::exact(U256::from(3u8) * e(64), word),
            b,
            word,
        );
        assert!(scaled.hi - scaled.lo < e(40), "{scaled:?}");
    }

    #[test]
    fn truth_tables() {
        assert_eq!(Unknown.and(False), False);
        assert_eq!(Unknown.or(True), True);
        assert_eq!(Unknown.and(True), Unknown);
        assert_eq!(True.join(False), Unknown);
        assert_eq!(True.not(), False);
    }
}
