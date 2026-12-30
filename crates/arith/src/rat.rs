use std::borrow::Cow;
use std::cell::Cell;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::{Integer, Roots};
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use ruint::Uint;

use frac::{Frac, Parts};

mod frac;

thread_local! {
    /// Arithmetic on values past the inline tier so far on this thread, in 64-bit words of
    /// the operands ([`work`]).
    static WORK: Cell<u64> = const { Cell::new(0) };
}

/// The big-number work this thread has done so far: each addition, subtraction,
/// multiplication or division with an operand past the inline tier counts its operands'
/// bits in 64-bit words. Pivots alone don't bound a solve's cost: on 256-bit words a few
/// pivots over rows of 512-bit fractions cost more than thousands over small ones.
pub fn work() -> u64 {
    WORK.with(Cell::get)
}

/// Counts an operation on `a` and `b` toward [`work`].
fn charge(a: &Rat, b: &Rat) {
    let words = (a.bits() + b.bits()).div_ceil(64);
    WORK.with(|work| work.set(work.get().saturating_add(words)));
}

/// An exact rational number: an inline `i64` fraction while the reduced value fits, a
/// fixed-width integer below `2^512` in magnitude, a fixed-width fraction while both parts
/// are below `2^FRAC_BITS`, and an unbounded value otherwise.
///
/// The representation is canonical (a value that fits a smaller tier is never stored in a
/// larger one), so the derived equality and hashing compare values.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rat(Repr);

#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    /// `num / den` in lowest terms, with `den > 0` and `num != i64::MIN`. Excluding `i64::MIN`
    /// keeps cross products of two inline values, and their sum, inside `i128`.
    Small {
        num: i64,
        den: i64,
    },
    /// An integer outside the inline tier, below `2^512` in magnitude. Under 256-bit bounds
    /// most values the solver makes are such integers (94% of those past `i64` on the
    /// UniswapTickMath corpus), and as `BigRational`s each took three allocations and more
    /// for every operation's temporaries.
    Wide(Box<Wide>),
    /// A fraction (never an integer) whose parts are below `2^FRAC_BITS`.
    Frac(Box<Frac>),
    Big(Box<BigRational>),
}

type U512 = Uint<512, 8>;

/// Whether `n` is zero, on the limbs: ruint's `is_zero` compiles to a `memcmp` call.
fn is_zero<const BITS: usize, const LIMBS: usize>(n: &Uint<BITS, LIMBS>) -> bool {
    n.as_limbs().iter().fold(0, |acc, l| acc | l) == 0
}

/// An integer as sign and magnitude: the `Wide` tier, and inline integers widened to it for
/// arithmetic with one.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Wide {
    /// Never set for zero.
    negative: bool,
    magnitude: U512,
}

impl Wide {
    fn from_i64(n: i64) -> Wide {
        Wide {
            negative: n < 0,
            magnitude: U512::from(n.unsigned_abs()),
        }
    }

    fn new(negative: bool, magnitude: U512) -> Wide {
        Wide {
            negative: negative && !is_zero(&magnitude),
            magnitude,
        }
    }

    /// `None` when the magnitude reaches `2^512`.
    fn from_big(n: &BigInt) -> Option<Wide> {
        let magnitude = U512::checked_from_limbs_slice(&n.magnitude().to_u64_digits())?;
        Some(Wide::new(n.sign() == Sign::Minus, magnitude))
    }

    fn to_big(self) -> BigInt {
        let sign = if self.negative {
            Sign::Minus
        } else {
            Sign::Plus
        };
        BigInt::from_biguint(
            sign,
            BigUint::from_bytes_le(&self.magnitude.to_le_bytes::<64>()),
        )
    }

    /// The value in its tier: inline when it fits.
    fn into_rat(self) -> Rat {
        match i64::try_from(self.magnitude) {
            Ok(n) => Rat(Repr::Small {
                num: if self.negative { -n } else { n },
                den: 1,
            }),
            Err(_) => Rat(Repr::Wide(Box::new(self))),
        }
    }

    fn neg(self) -> Wide {
        Wide::new(!self.negative, self.magnitude)
    }

    /// `None` when the sum's magnitude reaches `2^512`.
    fn add(self, other: Wide) -> Option<Wide> {
        if self.negative == other.negative {
            return Some(Wide::new(
                self.negative,
                self.magnitude.checked_add(other.magnitude)?,
            ));
        }
        let (large, small) = if self.magnitude >= other.magnitude {
            (self, other)
        } else {
            (other, self)
        };
        Some(Wide::new(large.negative, large.magnitude - small.magnitude))
    }

    /// `None` when the product's magnitude reaches `2^512`.
    fn mul(self, other: Wide) -> Option<Wide> {
        Some(Wide::new(
            self.negative != other.negative,
            self.magnitude.checked_mul(other.magnitude)?,
        ))
    }

    /// `⌊self / d⌋`, or `⌈self / d⌉` when `ceil`, for `d ≠ 0`.
    fn div_round(self, d: Wide, ceil: bool) -> Wide {
        let (q, r) = self.magnitude.div_rem(d.magnitude);
        let negative = self.negative != d.negative;
        // Truncation rounds toward zero: down for a positive quotient, up for a negative one.
        let away = !is_zero(&r) && ceil != negative;
        Wide::new(negative, if away { q + U512::from(1u8) } else { q })
    }

    fn cmp(&self, other: &Wide) -> Ordering {
        match (self.negative, other.negative) {
            (false, false) => self.magnitude.cmp(&other.magnitude),
            (true, true) => other.magnitude.cmp(&self.magnitude),
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
        }
    }
}

impl Rat {
    pub const ZERO: Rat = Rat(Repr::Small { num: 0, den: 1 });
    pub const ONE: Rat = Rat(Repr::Small { num: 1, den: 1 });
    /// The width of the fixed-width fraction tier's numerator and denominator.
    pub const FRAC_BITS: usize = frac::PART_BITS;

    pub fn int(n: i64) -> Rat {
        Rat::from_i128(i128::from(n), 1)
    }

    /// `num / den`, or `None` when `den` is zero.
    pub fn new(num: i64, den: i64) -> Option<Rat> {
        match den.cmp(&0) {
            Ordering::Equal => None,
            Ordering::Greater => Some(Rat::from_i128(i128::from(num), i128::from(den))),
            Ordering::Less => Some(Rat::from_i128(-i128::from(num), -i128::from(den))),
        }
    }

    pub fn pow2(k: u32) -> Rat {
        Rat::from(BigRational::from_integer(BigInt::one() << k))
    }

    /// A nonnegative 256-bit integer, as [`Rat::from_be_bytes`] reads its bytes but without
    /// building a `BigInt` on the way: the branch checker lifts every constant and bound this
    /// way.
    pub fn from_u256(n: &Uint<256, 4>) -> Rat {
        match n.as_limbs() {
            &[low, 0, 0, 0] if low <= i64::MAX.unsigned_abs() => Rat(Repr::Small {
                num: low.cast_signed(),
                den: 1,
            }),
            limbs => Rat(Repr::Wide(Box::new(Wide::new(
                false,
                U512::from_limbs_slice(limbs),
            )))),
        }
    }

    /// The unsigned big-endian integer in `bytes`.
    pub fn from_be_bytes(bytes: &[u8]) -> Rat {
        Rat::from(BigRational::from_integer(BigInt::from_bytes_be(
            Sign::Plus,
            bytes,
        )))
    }

    /// The unsigned big-endian bytes of a nonnegative integer, as [`Rat::from_be_bytes`]
    /// reads them; `None` for a fraction or a negative value.
    pub fn to_be_bytes(&self) -> Option<Vec<u8>> {
        if !self.is_integer() || self.is_negative() {
            return None;
        }
        Some(
            self.to_big_rational()
                .to_integer()
                .magnitude()
                .to_bytes_be(),
        )
    }

    /// Whether the value is held inline; for statistics and tests.
    pub fn is_inline(&self) -> bool {
        matches!(self.0, Repr::Small { .. })
    }

    /// Whether the value is held as a fixed-width integer; for tests.
    pub fn is_wide(&self) -> bool {
        matches!(self.0, Repr::Wide(_))
    }

    /// Whether the value is held as a fixed-width fraction; for tests.
    pub fn is_frac(&self) -> bool {
        matches!(self.0, Repr::Frac(_))
    }

    /// The bits of the numerator's and the denominator's magnitudes together.
    pub fn bits(&self) -> u64 {
        match &self.0 {
            Repr::Small { num, den } => {
                u64::from(num.unsigned_abs().bit_width())
                    + u64::from(den.unsigned_abs().bit_width())
            }
            Repr::Wide(w) => w.magnitude.bit_len() as u64 + 1,
            Repr::Frac(f) => f.bits(),
            Repr::Big(r) => r.numer().bits() + r.denom().bits(),
        }
    }

    pub fn signum(&self) -> Ordering {
        match &self.0 {
            Repr::Small { num, .. } => num.cmp(&0),
            Repr::Wide(w) => {
                if w.negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            Repr::Frac(f) => {
                if f.negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            Repr::Big(r) => r.numer().sign().cmp(&Sign::NoSign),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.signum() == Ordering::Equal
    }

    pub fn is_positive(&self) -> bool {
        self.signum() == Ordering::Greater
    }

    pub fn is_negative(&self) -> bool {
        self.signum() == Ordering::Less
    }

    pub fn abs(&self) -> Rat {
        if self.is_negative() {
            -self
        } else {
            self.clone()
        }
    }

    pub fn is_integer(&self) -> bool {
        match &self.0 {
            Repr::Small { den, .. } => *den == 1,
            Repr::Wide(_) => true,
            Repr::Frac(_) => false,
            Repr::Big(r) => r.is_integer(),
        }
    }

    pub fn floor(&self) -> Rat {
        match &self.0 {
            Repr::Small { num, den } => Rat::int(num.div_euclid(*den)),
            Repr::Wide(_) => self.clone(),
            Repr::Frac(f) => f.floor(),
            Repr::Big(r) => Rat::from(r.floor()),
        }
    }

    pub fn ceil(&self) -> Rat {
        -&(-self).floor()
    }

    /// `⌊√self⌋` for `self ≥ 0`: the largest integer whose square is at most `self`.
    pub fn floor_sqrt(&self) -> Rat {
        let n = self.floor().to_big_rational().to_integer();
        Rat::from(BigRational::from_integer(Roots::sqrt(&n)))
    }

    /// `⌊self / d⌋` for `d ≠ 0`, from one integer division of the cross products, without
    /// reducing the quotient as a fraction first.
    pub fn div_floor(&self, d: &Rat) -> Rat {
        if let (Some((an, ad)), Some((bn, bd))) = (self.small(), d.small()) {
            let (n, m) = (an * bd, ad * bn);
            let (n, m) = if m < 0 { (-n, -m) } else { (n, m) };
            return Rat::from_i128(floor_div(n, m), 1);
        }
        if let (Some(Int::Fixed(n)), Some(Int::Fixed(m))) = (self.integer(), d.integer()) {
            return n.div_round(m, false).into_rat();
        }
        if let (Some(x), Some(y)) = (Parts::of(self), Parts::of(d))
            && let Some(q) = x.div_round(y, false)
        {
            return q;
        }
        let (n, m) = self.cross(d);
        Rat::from_integer(Integer::div_floor(&n, &m))
    }

    /// `⌈self / d⌉` for `d ≠ 0`.
    pub fn div_ceil(&self, d: &Rat) -> Rat {
        if let (Some((an, ad)), Some((bn, bd))) = (self.small(), d.small()) {
            let (n, m) = (an * bd, ad * bn);
            let (n, m) = if m < 0 { (-n, -m) } else { (n, m) };
            return Rat::from_i128(-floor_div(-n, m), 1);
        }
        if let (Some(Int::Fixed(n)), Some(Int::Fixed(m))) = (self.integer(), d.integer()) {
            return n.div_round(m, true).into_rat();
        }
        if let (Some(x), Some(y)) = (Parts::of(self), Parts::of(d))
            && let Some(q) = x.div_round(y, true)
        {
            return q;
        }
        let (n, m) = self.cross(d);
        Rat::from_integer(Integer::div_ceil(&n, &m))
    }

    /// `self`'s numerator times `d`'s denominator, and the other cross product, for the
    /// quotient's integer division; an integer operand contributes no multiplication.
    fn cross(&self, d: &Rat) -> (BigInt, BigInt) {
        if let (Some(a), Some(b)) = (self.integer(), d.integer()) {
            return (a.into_big(), b.into_big());
        }
        let ((an, ad), (bn, bd)) = (self.parts(), d.parts());
        (&*an * &*bd, &*ad * &*bn)
    }

    /// The largest `g > 0` with `self / g` and `other / g` both integers: the GCD of the
    /// numerators over the LCM of the denominators. Zero when both are zero.
    pub fn gcd(&self, other: &Rat) -> Rat {
        // Normalizing a constraint takes the GCD of its coefficients, mostly machine words:
        // there the fraction tier's 384-bit parts cost far more than the answer needs. Both
        // denominators are below 2^63, so the LCM fits in 2^126.
        if let (Some((an, ad)), Some((bn, bd))) = (self.small(), other.small()) {
            let n = gcd(an.unsigned_abs(), bn.unsigned_abs());
            let (ad, bd) = (ad.unsigned_abs(), bd.unsigned_abs());
            let lcm = ad / gcd(ad, bd) * bd;
            if let (Ok(n), Ok(lcm)) = (i128::try_from(n), i128::try_from(lcm)) {
                return Rat::from_i128(n, lcm);
            }
        }
        if let (Some(x), Some(y)) = (Parts::of(self), Parts::of(other))
            && let Some(g) = x.gcd(y)
        {
            return g;
        }
        let ((an, ad), (bn, bd)) = (self.parts(), other.parts());
        let n = gcd_big(&an, &bn);
        let g = gcd_big(&ad, &bd);
        let d = &*ad / &g * &*bd;
        Rat::reduced(n, d)
    }

    pub fn to_big_rational(&self) -> BigRational {
        self.big().into_owned()
    }

    /// A reduced fraction with `den > 0`; both are below 2^127 in magnitude.
    fn from_i128(num: i128, den: i128) -> Rat {
        // Integers are the common case, and `u128` division is a slow library call.
        let (n, d) = (num.unsigned_abs(), den.unsigned_abs());
        let g = if d == 1 { 1 } else { gcd(n, d) };
        let (n, d) = if g == 1 { (n, d) } else { (n / g, d / g) };
        match (i64::try_from(n), i64::try_from(d)) {
            (Ok(n), Ok(d)) => Rat(Repr::Small {
                num: if num < 0 { -n } else { n },
                den: d,
            }),
            (Err(_), Ok(1)) => Wide::new(num < 0, U512::from(n)).into_rat(),
            (Err(_), _) | (_, Err(_)) => {
                Frac::into_rat(num < 0, frac::Part::from(n), frac::Part::from(d))
            }
        }
    }

    fn big(&self) -> Cow<'_, BigRational> {
        match &self.0 {
            Repr::Small { num, den } => {
                Cow::Owned(BigRational::new_raw(BigInt::from(*num), BigInt::from(*den)))
            }
            Repr::Wide(w) => Cow::Owned(BigRational::from_integer(w.to_big())),
            Repr::Frac(f) => Cow::Owned(BigRational::new_raw(f.numer_big(), f.denom_big())),
            Repr::Big(r) => Cow::Borrowed(r),
        }
    }

    /// Numerator and denominator, with the denominator positive.
    fn parts(&self) -> (Cow<'_, BigInt>, Cow<'_, BigInt>) {
        match &self.0 {
            Repr::Small { num, den } => (
                Cow::Owned(BigInt::from(*num)),
                Cow::Owned(BigInt::from(*den)),
            ),
            Repr::Wide(w) => (Cow::Owned(w.to_big()), Cow::Owned(BigInt::one())),
            Repr::Frac(f) => (Cow::Owned(f.numer_big()), Cow::Owned(f.denom_big())),
            Repr::Big(r) => (Cow::Borrowed(r.numer()), Cow::Borrowed(r.denom())),
        }
    }

    fn from_integer(n: BigInt) -> Rat {
        Rat::from(BigRational::from_integer(n))
    }

    /// The value as an integer, when it is one, without converting a big one.
    fn integer(&self) -> Option<Int<'_>> {
        match &self.0 {
            Repr::Small { num, den: 1 } => Some(Int::Fixed(Wide::from_i64(*num))),
            Repr::Wide(w) => Some(Int::Fixed(**w)),
            Repr::Big(r) if r.denom().is_one() => Some(Int::Big(r.numer())),
            Repr::Small { .. } | Repr::Frac(_) | Repr::Big(_) => None,
        }
    }

    /// `num / den` for `den > 0` already in lowest terms.
    fn from_parts(num: BigInt, den: BigInt) -> Rat {
        Rat::from(BigRational::new_raw(num, den))
    }

    /// `num / den` for `den > 0`.
    fn reduced(num: BigInt, den: BigInt) -> Rat {
        let g = gcd_big(&num, &den);
        if g.is_one() {
            Rat::from_parts(num, den)
        } else {
            Rat::from_parts(num / &g, den / g)
        }
    }

    /// `self + other`, or `self - other` when `subtract`, for operands not both inline.
    fn big_add(&self, other: &Rat, subtract: bool) -> Rat {
        charge(self, other);
        // Integers, the common case under integer bounds, need no denominators or GCD, and an
        // inline operand goes in as a machine word.
        if let (Some(a), Some(b)) = (self.integer(), other.integer()) {
            let n = match (a, b) {
                (Int::Fixed(x), Int::Fixed(y)) => {
                    let y = if subtract { y.neg() } else { y };
                    match x.add(y) {
                        Some(sum) => return sum.into_rat(),
                        None => x.to_big() + y.to_big(),
                    }
                }
                (Int::Big(x), Int::Big(y)) => {
                    if subtract {
                        x - y
                    } else {
                        x + y
                    }
                }
                (Int::Big(x), Int::Fixed(y)) => {
                    if subtract {
                        x - y.to_big()
                    } else {
                        x + y.to_big()
                    }
                }
                (Int::Fixed(x), Int::Big(y)) => {
                    if subtract {
                        x.to_big() - y
                    } else {
                        x.to_big() + y
                    }
                }
            };
            return Rat::from_integer(n);
        }
        if let (Some(x), Some(y)) = (Parts::of(self), Parts::of(other))
            && let Some(sum) = x.add(y, subtract)
        {
            return sum;
        }
        let ((an, ad), (bn, bd)) = (self.parts(), other.parts());
        let num = if ad == bd {
            if subtract { &*an - &*bn } else { &*an + &*bn }
        } else {
            let (x, y) = (&*an * &*bd, &*bn * &*ad);
            if subtract { x - y } else { x + y }
        };
        if ad == bd {
            Rat::reduced(num, ad.into_owned())
        } else {
            Rat::reduced(num, &*ad * &*bd)
        }
    }

    /// `self * other` for operands not both inline. Cross-cancelling keeps both factors'
    /// fractions in lowest terms, so the product needs no further reduction.
    fn big_mul(&self, other: &Rat) -> Rat {
        charge(self, other);
        match (self.integer(), other.integer()) {
            (Some(Int::Fixed(x)), Some(Int::Fixed(y))) => {
                return match x.mul(y) {
                    Some(product) => product.into_rat(),
                    None => Rat::from_integer(x.to_big() * y.to_big()),
                };
            }
            (Some(Int::Big(x)), Some(Int::Big(y))) => return Rat::from_integer(x * y),
            (Some(Int::Big(x)), Some(Int::Fixed(y))) | (Some(Int::Fixed(y)), Some(Int::Big(x))) => {
                return Rat::from_integer(x * y.to_big());
            }
            (Some(_) | None, _) => {}
        }
        if let (Some(x), Some(y)) = (Parts::of(self), Parts::of(other))
            && let Some(product) = x.mul(y)
        {
            return product;
        }
        let ((an, ad), (bn, bd)) = (self.parts(), other.parts());
        let g1 = gcd_big(&an, &bd);
        let g2 = gcd_big(&bn, &ad);
        let num = (&*an / &g1) * (&*bn / &g2);
        let den = (&*ad / &g2) * (&*bd / &g1);
        Rat::from_parts(num, den)
    }

    /// Compares by cross-multiplying; both denominators are positive.
    fn big_cmp(&self, other: &Rat) -> Ordering {
        if let (Some(a), Some(b)) = (self.integer(), other.integer()) {
            return a.cmp(&b);
        }
        if let (Some(x), Some(y)) = (Parts::of(self), Parts::of(other)) {
            return x.cmp(y);
        }
        let ((an, ad), (bn, bd)) = (self.parts(), other.parts());
        if ad == bd {
            an.cmp(&bn)
        } else {
            (&*an * &*bd).cmp(&(&*bn * &*ad))
        }
    }

    fn big_neg(&self) -> Rat {
        match &self.0 {
            Repr::Wide(w) => return w.neg().into_rat(),
            Repr::Frac(f) => return Rat(Repr::Frac(Box::new(f.neg()))),
            Repr::Small { .. } | Repr::Big(_) => {}
        }
        let (num, den) = self.parts();
        Rat::from_parts(-num.into_owned(), den.into_owned())
    }

    /// `1 / self`, or `None` for zero.
    fn recip(&self) -> Option<Rat> {
        if let Repr::Frac(f) = &self.0 {
            return Some(f.recip());
        }
        let (num, den) = self.parts();
        match num.sign() {
            Sign::NoSign => None,
            Sign::Plus => Some(Rat::from_parts(den.into_owned(), num.into_owned())),
            Sign::Minus => Some(Rat::from_parts(-den.into_owned(), -num.into_owned())),
        }
    }

    fn small(&self) -> Option<(i128, i128)> {
        match self.0 {
            Repr::Small { num, den } => Some((i128::from(num), i128::from(den))),
            Repr::Wide(_) | Repr::Frac(_) | Repr::Big(_) => None,
        }
    }
}

/// `⌊n / m⌋` for `m > 0`, in machine words when both fit: `i128` division is a library call.
fn floor_div(n: i128, m: i128) -> i128 {
    match (i64::try_from(n), i64::try_from(m)) {
        (Ok(n), Ok(m)) => i128::from(n.div_euclid(m)),
        (Err(_), _) | (_, Err(_)) => n.div_euclid(m),
    }
}

/// An integer value: fixed-width (inline or wide), or borrowed from a big fraction's
/// numerator.
enum Int<'a> {
    Fixed(Wide),
    Big(&'a BigInt),
}

impl Int<'_> {
    fn into_big(self) -> BigInt {
        match self {
            Int::Fixed(n) => n.to_big(),
            Int::Big(n) => n.clone(),
        }
    }

    /// A big integer is at least `2^512` in magnitude (the representation is canonical), so
    /// against a fixed-width one its sign decides.
    fn cmp(&self, other: &Int<'_>) -> Ordering {
        match (self, other) {
            (Int::Fixed(x), Int::Fixed(y)) => x.cmp(y),
            (Int::Big(x), Int::Big(y)) => x.cmp(y),
            (Int::Big(x), Int::Fixed(_)) => x.sign().cmp(&Sign::NoSign),
            (Int::Fixed(_), Int::Big(y)) => Sign::NoSign.cmp(&y.sign()),
        }
    }
}

/// The GCD of the magnitudes; `gcd(0, b) = |b|`.
///
/// num-bigint's GCD is Stein's loop, which removes about one bit of the larger operand per
/// iteration and copies both each time: `gcd(2^255, 3)` costs hundreds of big shifts. One
/// remainder step brings the larger operand down to the smaller's size, which is usually a
/// machine word here (denominators, coefficients), so the rest runs on `u128`. Wider pairs,
/// which 256-bit bounds make common, go through Lehmer's algorithm instead.
fn gcd_big(a: &BigInt, b: &BigInt) -> BigInt {
    let (a, b) = (a.magnitude(), b.magnitude());
    let (large, small) = if a >= b { (a, b) } else { (b, a) };
    if small.is_zero() {
        return BigInt::from(large.clone());
    }
    if small.is_one() {
        return BigInt::one();
    }
    let rest = large % small;
    match (small.to_u128(), rest.to_u128()) {
        (Some(s), Some(r)) => BigInt::from(gcd(s, r)),
        (None, _) | (_, None) => BigInt::from(lehmer(small.clone(), rest)),
    }
}

/// Lehmer's GCD for `a ≥ b` (Knuth, TAOCP vol. 2, §4.5.2, Algorithm L): Euclid's quotients
/// are found from the leading 64 bits of both operands in single precision, as long as they
/// are certain, and applied to the full operands in one combination, so most steps cost no
/// big division. Once `b` fits in 128 bits the rest runs on `u128`.
#[expect(
    clippy::many_single_char_names,
    reason = "the names are Knuth's, so the steps can be checked against Algorithm L"
)]
fn lehmer(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b.bits() > 128 {
        let shift = a.bits() - 64;
        let (Some(mut u), Some(mut v)) = ((&a >> shift).to_i128(), (&b >> shift).to_i128()) else {
            break;
        };
        // Cofactors: the leading parts are A·a + B·b and C·a + D·b's. They stay below 2^64
        // in magnitude, as the leading parts do, so `i128` cannot overflow.
        let (mut ca, mut cb, mut cc, mut cd) = (1_i128, 0_i128, 0_i128, 1_i128);
        while v + cc != 0 && v + cd != 0 {
            let q = (u + ca) / (v + cc);
            if q != (u + cb) / (v + cd) {
                break;
            }
            (ca, cc) = (cc, ca - q * cc);
            (cb, cd) = (cd, cb - q * cd);
            (u, v) = (v, u - q * v);
        }
        if cb == 0 {
            let rest = &a % &b;
            a = b;
            b = rest;
        } else {
            let (ia, ib) = (BigInt::from(a), BigInt::from(b));
            let combine = |x: i128, y: i128| {
                (&ia * BigInt::from(x) + &ib * BigInt::from(y))
                    .into_parts()
                    .1
            };
            (a, b) = (combine(ca, cb), combine(cc, cd));
        }
    }
    if b.is_zero() {
        return a;
    }
    let rest = &a % &b;
    match (b.to_u128(), rest.to_u128()) {
        (Some(s), Some(r)) => BigUint::from(gcd(s, r)),
        (None, _) | (_, None) => BigUint::gcd(&b, &rest),
    }
}

/// Binary GCD; `gcd(0, b) = b`.
fn gcd(mut a: u128, mut b: u128) -> u128 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

impl From<BigRational> for Rat {
    fn from(r: BigRational) -> Rat {
        let inline = r
            .numer()
            .to_i64()
            .filter(|&n| n != i64::MIN)
            .zip(r.denom().to_i64());
        match inline {
            Some((num, den)) => Rat(Repr::Small { num, den }),
            None if r.is_integer() => match Wide::from_big(r.numer()) {
                Some(w) => Rat(Repr::Wide(Box::new(w))),
                None => Rat(Repr::Big(Box::new(r))),
            },
            None => {
                Frac::from_big(r.numer(), r.denom()).unwrap_or_else(|| Rat(Repr::Big(Box::new(r))))
            }
        }
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Rat) -> Ordering {
        match (&self.0, &other.0) {
            (Repr::Small { num: a, den: 1 }, Repr::Small { num: b, den: 1 }) => a.cmp(b),
            (&Repr::Small { num: an, den: ad }, &Repr::Small { num: bn, den: bd }) => {
                (i128::from(an) * i128::from(bd)).cmp(&(i128::from(bn) * i128::from(ad)))
            }
            // A wide integer is past the inline tier's range, so its sign decides.
            (Repr::Small { .. }, Repr::Wide(w)) => {
                if w.negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (Repr::Wide(w), Repr::Small { .. }) => {
                if w.negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (Repr::Small { .. } | Repr::Wide(_) | Repr::Frac(_) | Repr::Big(_), _) => {
                self.big_cmp(other)
            }
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Rat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Add for &Rat {
    type Output = Rat;
    fn add(self, other: &Rat) -> Rat {
        match (self.small(), other.small()) {
            (Some((an, 1)), Some((bn, 1))) => Rat::from_i128(an + bn, 1),
            (Some((an, ad)), Some((bn, bd))) => Rat::from_i128(an * bd + bn * ad, ad * bd),
            (None, _) | (_, None) => self.big_add(other, false),
        }
    }
}

impl Sub for &Rat {
    type Output = Rat;
    fn sub(self, other: &Rat) -> Rat {
        match (self.small(), other.small()) {
            (Some((an, 1)), Some((bn, 1))) => Rat::from_i128(an - bn, 1),
            (Some((an, ad)), Some((bn, bd))) => Rat::from_i128(an * bd - bn * ad, ad * bd),
            (None, _) | (_, None) => self.big_add(other, true),
        }
    }
}

impl Mul for &Rat {
    type Output = Rat;
    fn mul(self, other: &Rat) -> Rat {
        match (self.small(), other.small()) {
            (Some((an, ad)), Some((bn, bd))) => Rat::from_i128(an * bn, ad * bd),
            (None, _) | (_, None) => self.big_mul(other),
        }
    }
}

/// Panics when the divisor is zero, like integer division.
impl Div for &Rat {
    type Output = Rat;
    fn div(self, other: &Rat) -> Rat {
        match (self.small(), other.small()) {
            (Some((an, ad)), Some((bn, bd))) if bn > 0 => Rat::from_i128(an * bd, ad * bn),
            (Some((an, ad)), Some((bn, bd))) if bn < 0 => Rat::from_i128(-(an * bd), -(ad * bn)),
            #[expect(
                clippy::panic,
                reason = "division by zero is a caller bug, as for integers"
            )]
            (Some(_) | None, _) => match other.recip() {
                Some(r) => self.big_mul(&r),
                None => panic!("denominator == 0"),
            },
        }
    }
}

impl Neg for &Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        // In lowest terms already, and `num` is never `i64::MIN`.
        match self.0 {
            Repr::Small { num, den } => Rat(Repr::Small { num: -num, den }),
            Repr::Wide(_) | Repr::Frac(_) | Repr::Big(_) => self.big_neg(),
        }
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small { num, den: 1 } => write!(f, "{num}"),
            Repr::Small { num, den } => write!(f, "{num}/{den}"),
            Repr::Wide(w) => write!(f, "{}", w.to_big()),
            Repr::Frac(r) => write!(f, "{}/{}", r.numer_big(), r.denom_big()),
            Repr::Big(r) if r.denom().is_one() => write!(f, "{}", r.numer()),
            Repr::Big(r) => write!(f, "{}/{}", r.numer(), r.denom()),
        }
    }
}

impl fmt::Debug for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Default for Rat {
    fn default() -> Rat {
        Rat::ZERO
    }
}

const _: () = assert!(
    size_of::<Rat>() == 24,
    "a rational is 24 bytes, inline when small"
);
