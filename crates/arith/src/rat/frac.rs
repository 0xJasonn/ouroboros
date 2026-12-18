//! The fixed-width fraction tier: a reduced fraction whose numerator and denominator are both
//! below `2^PART_BITS`, too wide for the inline tier.
//!
//! On the RewardsManager corpus the values past the inline tier that aren't integers were 99%
//! fractions of 193 to 320 bits (max of numerator and denominator), and each one cost a boxed
//! `BigRational` with three allocations, plus more for every operation's temporaries. Here an
//! operation computes in double width with no allocation but the result's box, and spills to
//! the big tier only when a reduced part reaches `2^PART_BITS`.

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};
use ruint::Uint;

use super::{Rat, Repr, U512, Wide, is_zero};

/// A numerator or denominator.
pub(super) type Part = Uint<384, 6>;

/// A product of two parts.
type Double = Uint<768, 12>;

/// The width of each part, for tests of which tier holds a value.
pub(super) const PART_BITS: usize = Part::BITS;

/// `num / den` in lowest terms with `den > 1`, where the value fits neither the inline tier
/// nor an integer tier.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Frac {
    pub(super) negative: bool,
    pub(super) num: Part,
    pub(super) den: Part,
}

/// A value's sign, numerator magnitude and positive denominator in parts, for any value whose
/// parts fit.
#[derive(Clone, Copy)]
pub(super) struct Parts {
    negative: bool,
    num: Part,
    den: Part,
}

impl Parts {
    /// `None` for a big value, or a wide integer past `2^PART_BITS`.
    pub(super) fn of(r: &Rat) -> Option<Parts> {
        match &r.0 {
            Repr::Small { num, den } => Some(Parts {
                negative: *num < 0,
                num: Part::from(num.unsigned_abs()),
                den: Part::from(den.unsigned_abs()),
            }),
            Repr::Wide(w) => Some(Parts {
                negative: w.negative,
                num: Part::checked_from_limbs_slice(w.magnitude.as_limbs())?,
                den: Part::from(1u8),
            }),
            Repr::Frac(f) => Some(Parts {
                negative: f.negative,
                num: f.num,
                den: f.den,
            }),
            Repr::Big(_) => None,
        }
    }

    /// `self ± other` by Henrici's method: the denominators' GCD first, so the cross products
    /// are as small as they can be and the final reduction only divides by a factor of it.
    /// `None` when a reduced part reaches `2^PART_BITS`.
    pub(super) fn add(self, other: Parts, subtract: bool) -> Option<Rat> {
        let other_negative = other.negative != subtract;
        let g = gcd(self.den, other.den);
        let (sd, od) = (div(self.den, g), div(other.den, g));
        let x: Double = product(self.num, od);
        let y: Double = product(other.num, sd);
        let (negative, t) = if self.negative == other_negative {
            (self.negative, x.checked_add(y)?)
        } else if x >= y {
            (self.negative, x - y)
        } else {
            (other_negative, y - x)
        };
        if is_zero(&t) {
            return Some(Rat::ZERO);
        }
        // Only a factor of `g` can divide both `t` and `sd · od · g`.
        let g2 = if is_one(&g) {
            g
        } else {
            gcd(narrow(t % widen(g))?, g)
        };
        let num = narrow(if is_one(&g2) { t } else { t / widen(g2) })?;
        let den: Double = product(sd, div(other.den, g2));
        let den = narrow(den)?;
        Some(Frac::into_rat(negative, num, den))
    }

    /// `self · other`, cross-cancelled first so both products are already in lowest terms.
    pub(super) fn mul(self, other: Parts) -> Option<Rat> {
        if is_zero(&self.num) || is_zero(&other.num) {
            return Some(Rat::ZERO);
        }
        let negative = self.negative != other.negative;
        // Nearly every product the simplex forms is an integer times a fraction (91% on
        // RewardsManager, 99.6% on Test116): only the integer and the denominator can share a
        // factor, so one GCD reduces it and the denominator needs no product.
        let integer = if is_one(&self.den) {
            Some((self, other))
        } else if is_one(&other.den) {
            Some((other, self))
        } else {
            None
        };
        if let Some((int, frac)) = integer {
            let g = gcd(int.num, frac.den);
            let num: Double = product(div(int.num, g), frac.num);
            return Some(Frac::into_rat(negative, narrow(num)?, div(frac.den, g)));
        }
        let g1 = gcd(self.num, other.den);
        let g2 = gcd(other.num, self.den);
        let num: Double = product(div(self.num, g1), div(other.num, g2));
        let den: Double = product(div(self.den, g2), div(other.den, g1));
        Some(Frac::into_rat(negative, narrow(num)?, narrow(den)?))
    }

    /// The largest `g > 0` with `self / g` and `other / g` both integers: the GCD of the
    /// numerators over the LCM of the denominators, already in lowest terms because each
    /// numerator is coprime to its own denominator. `None` when the LCM reaches `2^PART_BITS`.
    pub(super) fn gcd(self, other: Parts) -> Option<Rat> {
        let g = gcd(self.den, other.den);
        let den: Double = product(div(self.den, g), other.den);
        Some(Frac::into_rat(
            false,
            gcd(self.num, other.num),
            narrow(den)?,
        ))
    }

    /// `⌊self / d⌋`, or `⌈self / d⌉` when `ceil`, for `d ≠ 0`, from one division of the cross
    /// products. `None` when the quotient reaches `2^512`.
    pub(super) fn div_round(self, d: Parts, ceil: bool) -> Option<Rat> {
        let num: Double = product(self.num, d.den);
        let den: Double = product(self.den, d.num);
        let (q, rest) = num.div_rem(den);
        let negative = self.negative != d.negative;
        // Truncation rounds toward zero: down for a positive quotient, up for a negative one.
        let away = !is_zero(&rest) && ceil != negative;
        let q = U512::checked_from_limbs_slice(q.as_limbs())?;
        let q = if away {
            q.checked_add(U512::from(1u8))?
        } else {
            q
        };
        Some(Wide::new(negative, q).into_rat())
    }

    /// Compares by cross products, which double width always holds.
    pub(super) fn cmp(self, other: Parts) -> Ordering {
        let sign = |p: &Parts| {
            if is_zero(&p.num) {
                0
            } else if p.negative {
                -1
            } else {
                1
            }
        };
        let (a, b) = (sign(&self), sign(&other));
        if a != b || a == 0 {
            return a.cmp(&b);
        }
        let x: Double = product(self.num, other.den);
        let y: Double = product(other.num, self.den);
        if self.negative { y.cmp(&x) } else { x.cmp(&y) }
    }
}

impl Frac {
    /// The value of the reduced `num / den` with `den > 0`, in its tier.
    pub(super) fn into_rat(negative: bool, num: Part, den: Part) -> Rat {
        if is_one(&den) {
            return Wide::new(negative, U512::from_limbs_slice(num.as_limbs())).into_rat();
        }
        if let (Ok(n), Ok(d)) = (i64::try_from(num), i64::try_from(den)) {
            return Rat(Repr::Small {
                num: if negative { -n } else { n },
                den: d,
            });
        }
        Rat(Repr::Frac(Box::new(Frac { negative, num, den })))
    }

    /// The reduced `num / den` (`den > 1`) when both parts fit, as a `Frac` or in a smaller
    /// tier.
    pub(super) fn from_big(num: &BigInt, den: &BigInt) -> Option<Rat> {
        let n = Part::checked_from_limbs_slice(&num.magnitude().to_u64_digits())?;
        let d = Part::checked_from_limbs_slice(&den.magnitude().to_u64_digits())?;
        Some(Frac::into_rat(num.sign() == Sign::Minus, n, d))
    }

    pub(super) fn neg(self) -> Frac {
        Frac {
            negative: !self.negative,
            ..self
        }
    }

    /// `1 / self`.
    pub(super) fn recip(self) -> Rat {
        Frac::into_rat(self.negative, self.den, self.num)
    }

    /// `⌊self⌋`.
    pub(super) fn floor(self) -> Rat {
        let q = U512::from_limbs_slice((self.num / self.den).as_limbs());
        // A fraction is never an integer, so a negative one rounds away from zero.
        let magnitude = if self.negative {
            q + U512::from(1u8)
        } else {
            q
        };
        Wide::new(self.negative, magnitude).into_rat()
    }

    pub(super) fn numer_big(&self) -> BigInt {
        let sign = if self.negative {
            Sign::Minus
        } else {
            Sign::Plus
        };
        BigInt::from_biguint(sign, to_biguint(self.num))
    }

    pub(super) fn denom_big(&self) -> BigInt {
        BigInt::from(to_biguint(self.den))
    }

    /// The bits of the numerator's and the denominator's magnitudes together.
    pub(super) fn bits(&self) -> u64 {
        (self.num.bit_len() + self.den.bit_len()) as u64
    }
}

fn to_biguint(n: Part) -> BigUint {
    BigUint::from_bytes_le(n.as_le_slice())
}

/// `a · b` over the limbs in use: `widening_mul` multiplies all six limbs of each part, and the
/// parts here usually fill three or four.
fn product(a: Part, b: Part) -> Double {
    let (a, b) = (used(a.as_limbs()), used(b.as_limbs()));
    let mut out = [0u64; 12];
    for (i, &x) in a.iter().enumerate() {
        let Some(row) = out.get_mut(i..) else {
            unreachable!("a part has fewer limbs than a double")
        };
        let mut slots = row.iter_mut();
        let mut carry = 0u128;
        for (&y, slot) in b.iter().zip(&mut slots) {
            // At most (2^64 - 1)^2 + 2 (2^64 - 1) = 2^128 - 1.
            let t = u128::from(x) * u128::from(y) + u128::from(*slot) + carry;
            #[expect(clippy::cast_possible_truncation, reason = "the low limb")]
            {
                *slot = t as u64;
            }
            carry = t >> 64;
        }
        if let Some(slot) = slots.next() {
            #[expect(clippy::cast_possible_truncation, reason = "a carry is below 2^64")]
            {
                *slot = carry as u64;
            }
        }
    }
    Double::from_limbs(out)
}

/// `limbs` without its high zero limbs.
fn used(limbs: &[u64]) -> &[u64] {
    let len = limbs
        .iter()
        .rposition(|&limb| limb != 0)
        .map_or(0, |top| top + 1);
    limbs.get(..len).unwrap_or_default()
}

fn widen(n: Part) -> Double {
    Double::from_limbs_slice(n.as_limbs())
}

fn narrow(n: Double) -> Option<Part> {
    Part::checked_from_limbs_slice(n.as_limbs())
}

/// `n / d` for a divisor `d` of `n`; reduction usually divides by one, which costs no division.
fn div(n: Part, d: Part) -> Part {
    if is_one(&d) { n } else { n / d }
}

/// Whether `n` is 1, on the limbs: ruint's `==` against a constant compiles to a `memcmp` call,
/// which was 5% of a RewardsManager run.
fn is_one(n: &Part) -> bool {
    let [low, rest @ ..] = n.as_limbs();
    *low == 1 && rest.iter().fold(0, |acc, l| acc | l) == 0
}

/// The GCD of two parts; `gcd(0, b) = b`. One remainder step usually brings the larger down to
/// a machine word (denominators are often small), and then the rest runs on `u128`.
fn gcd(a: Part, b: Part) -> Part {
    let (large, small) = if a >= b { (a, b) } else { (b, a) };
    if is_zero(&small) {
        return large;
    }
    if is_one(&small) {
        return small;
    }
    if let (Ok(l), Ok(s)) = (u128::try_from(large), u128::try_from(small)) {
        return Part::from(super::gcd(l, s));
    }
    let rest = large % small;
    match (u128::try_from(small), u128::try_from(rest)) {
        (Ok(s), Ok(r)) => Part::from(super::gcd(s, r)),
        (Err(_), _) | (_, Err(_)) => small.gcd(rest),
    }
}
