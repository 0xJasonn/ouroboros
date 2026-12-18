//! `Rat` against `BigRational` as the reference, with operands around the inline, wide and
//! fraction tiers' edges.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::ToPrimitive;
use ouroboros_arith::Rat;
use proptest::prelude::*;

fn edge_i64() -> impl Strategy<Value = i64> {
    prop_oneof![
        -4i64..=4,
        Just(i64::MAX),
        Just(i64::MAX - 1),
        Just(i64::MIN),
        Just(i64::MIN + 1),
        Just(1 << 62),
        Just(-(1 << 62)),
        Just(1 << 32),
        Just((1 << 31) - 1),
        any::<i64>(),
    ]
}

fn rat() -> impl Strategy<Value = Rat> {
    prop_oneof![
        3 => (edge_i64(), edge_i64().prop_filter("nonzero", |d| *d != 0))
            .prop_map(|(n, d)| Rat::new(n, d).unwrap()),
        1 => (edge_i64(), 0u32..600).prop_map(|(n, k)| &Rat::int(n) * &Rat::pow2(k)),
        // Integers next to `2^512`, where wide arithmetic overflows into big integers.
        1 => (any::<bool>(), 500u32..520, -3i64..=3).prop_map(|(negative, k, d)| {
            let n = &Rat::pow2(k) + &Rat::int(d);
            if negative { -&n } else { n }
        }),
        1 => (edge_i64(), 0u32..300).prop_map(|(n, k)| &Rat::int(n) / &Rat::pow2(k)),
        // Numerator and denominator both wide and not powers of two, so reductions need a
        // GCD of two values past 128 bits.
        1 => (edge_i64(), edge_i64(), 1i64..1000, 0u32..300).prop_map(|(n, m, d, k)| {
            let p = Rat::pow2(k);
            &(&(&Rat::int(n) * &p) + &Rat::int(m)) / &(&(&Rat::int(d) * &p) + &Rat::ONE)
        }),
        // Fractions with both parts next to 384 or 512 bits, the fraction tier's candidate
        // widths, where sums and products leave the tier or come back to it.
        1 => (prop::sample::select(vec![384u32, 512]), 0u32..16, 0u32..16, edge_i64(), 0i64..1000)
            .prop_map(|(width, k, j, m, d)| {
                let num = &Rat::pow2(width - 8 + k) + &Rat::int(m);
                let den = &(&Rat::pow2(width - 18 + j) * &Rat::int(2 * d + 1)) + &Rat::ONE;
                &num / &den
            }),
    ]
}

/// An integer of 64 to 384 bits and a fraction past the inline tier, often sharing a factor:
/// the simplex's usual product, which `Parts::mul` reduces with one GCD.
fn integer_and_fraction() -> impl Strategy<Value = (Rat, Rat)> {
    let common = prop::sample::select(vec![1i64, 2, 3, 6, 1 << 40, 999_983]);
    (
        64u32..384,
        edge_i64(),
        0u32..300,
        1i64..1000,
        edge_i64(),
        common,
        any::<bool>(),
    )
        .prop_map(|(k, m, j, d, n, c, negative)| {
            let common = Rat::int(c);
            let int = &(&Rat::pow2(k) + &Rat::int(m)) * &common;
            let den = &(&(&Rat::int(2 * d + 1) * &Rat::pow2(j)) + &Rat::ONE) * &common;
            let frac = &(&Rat::pow2(j + 40) + &Rat::int(n)) / &den;
            (if negative { -&int } else { int }, frac)
        })
}

fn inline_fits(r: &BigRational) -> bool {
    r.numer().to_i64().is_some_and(|n| n != i64::MIN) && r.denom().to_i64().is_some()
}

fn wide_fits(r: &BigRational) -> bool {
    r.is_integer() && !inline_fits(r) && r.numer().bits() <= 512
}

fn frac_fits(r: &BigRational) -> bool {
    let bits = u64::try_from(Rat::FRAC_BITS).unwrap();
    !r.is_integer() && !inline_fits(r) && r.numer().bits() <= bits && r.denom().bits() <= bits
}

fn check(got: &Rat, want: &BigRational) {
    assert_eq!(&got.to_big_rational(), want);
    assert_eq!(
        got.is_inline(),
        inline_fits(want),
        "{got} stored in the wrong tier"
    );
    assert_eq!(
        got.is_wide(),
        wide_fits(want),
        "{got} stored in the wrong tier"
    );
    assert_eq!(
        got.is_frac(),
        frac_fits(want),
        "{got} stored in the wrong tier"
    );
    assert_eq!(got, &Rat::from(want.clone()));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    #[test]
    fn arithmetic_matches_big_rationals(a in rat(), b in rat()) {
        let (x, y) = (a.to_big_rational(), b.to_big_rational());
        check(&a, &x);
        check(&(&a + &b), &(&x + &y));
        check(&(&a - &b), &(&x - &y));
        check(&(&a * &b), &(&x * &y));
        check(&-&a, &-x.clone());
        check(&a.abs(), &num_traits::Signed::abs(&x));
        if !b.is_zero() {
            check(&(&a / &b), &(&x / &y));
            check(&a.div_floor(&b), &(&x / &y).floor());
            check(&a.div_ceil(&b), &(&x / &y).ceil());
        }
        let g = BigRational::new(x.numer().gcd(y.numer()), x.denom().lcm(y.denom()));
        check(&a.gcd(&b), &g);
        prop_assert_eq!(a.cmp(&b), x.cmp(&y));
        prop_assert_eq!(a.signum(), x.cmp(&BigRational::from_integer(BigInt::from(0))));
    }

    #[test]
    fn integers_times_fractions_match_big_rationals((a, b) in integer_and_fraction()) {
        let (x, y) = (a.to_big_rational(), b.to_big_rational());
        check(&(&a * &b), &(&x * &y));
        check(&(&b * &a), &(&y * &x));
        if !a.is_zero() {
            check(&(&b / &a), &(&y / &x));
        }
        if !b.is_zero() {
            check(&(&a / &b), &(&x / &y));
        }
    }
}

#[test]
fn new_reduces_and_moves_the_sign_to_the_numerator() {
    assert_eq!(Rat::new(6, -4).unwrap(), Rat::new(-3, 2).unwrap());
    assert_eq!(Rat::new(0, -7).unwrap(), Rat::ZERO);
    assert_eq!(Rat::new(1, 0), None);
    assert_eq!(Rat::new(-3, 2).unwrap().to_string(), "-3/2");
}

#[test]
fn i64_min_is_stored_wide_and_comes_back_inline_when_it_shrinks() {
    let min = Rat::int(i64::MIN);
    assert!(min.is_wide());
    assert!((&min / &Rat::int(2)).is_inline());
    assert!(Rat::new(i64::MIN, i64::MIN).unwrap().is_inline());
}

#[test]
fn powers_of_two_switch_tiers_at_63_and_512_bits() {
    assert!(Rat::pow2(62).is_inline());
    assert!(Rat::pow2(63).is_wide());
    assert!(Rat::pow2(511).is_wide());
    assert!((&Rat::pow2(512) - &Rat::ONE).is_wide());
    let past = Rat::pow2(512);
    assert!(!past.is_inline() && !past.is_wide());
    assert!((&past - &Rat::ONE).is_wide());
    assert_eq!(&Rat::pow2(511) * &Rat::int(2), past);
    assert_eq!(&Rat::pow2(256) / &Rat::pow2(255), Rat::int(2));
}

#[test]
fn fractions_switch_tiers_at_the_part_width() {
    let bits = u32::try_from(Rat::FRAC_BITS).unwrap();
    let third = &Rat::pow2(64) / &Rat::int(3);
    assert!(third.is_frac());
    assert_eq!((-&third).floor(), Rat::int(-6_148_914_691_236_517_206));
    assert_eq!(third.floor(), Rat::int(6_148_914_691_236_517_205));
    // `2^bits - 1` is odd and has `bits` bits.
    let widest = &(&Rat::pow2(bits) - &Rat::ONE) / &Rat::int(2);
    assert!(widest.is_frac());
    let past = &Rat::pow2(bits) / &Rat::int(3);
    assert!(!past.is_inline() && !past.is_wide() && !past.is_frac());
    assert!((&past / &Rat::int(2)).is_frac());
    assert_eq!(&past * &Rat::int(3), Rat::pow2(bits));
    assert!((&widest * &Rat::int(2)).is_wide());
    assert!((&third / &Rat::pow2(64)).is_inline());
}

#[test]
#[should_panic(expected = "denominator == 0")]
fn division_by_zero_panics() {
    let _ = &Rat::ONE / &Rat::ZERO;
}

#[test]
fn big_values_print_as_integers_or_fractions() {
    assert_eq!(Rat::pow2(64).to_string(), "18446744073709551616");
    assert_eq!(
        (&Rat::pow2(64) / &Rat::int(3)).to_string(),
        "18446744073709551616/3"
    );
    assert_eq!(Rat::int(-7).to_string(), "-7");
    assert_eq!(format!("{:?}", Rat::new(-3, 2).unwrap()), "-3/2");
}

#[test]
fn big_endian_bytes_read_as_unsigned_integers() {
    assert_eq!(Rat::from_be_bytes(&[]), Rat::ZERO);
    assert_eq!(Rat::from_be_bytes(&[1, 0]), Rat::int(256));
    assert_eq!(Rat::from_be_bytes(&[0xff; 32]), &Rat::pow2(256) - &Rat::ONE);
    assert!(Rat::from_be_bytes(&[0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).is_inline());
}

fn wide() -> impl Strategy<Value = BigInt> {
    prop::collection::vec(any::<u64>(), 1..9).prop_map(|limbs| {
        BigInt::from(limbs.iter().fold(BigUint::default(), |acc, l| {
            (acc << 64u32) + BigUint::from(*l)
        }))
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    /// Wide integer pairs with a wide common factor, so Lehmer's single-precision steps,
    /// its full division steps and the `u128` tail all run.
    #[test]
    fn wide_gcds_match_num_integer(a in wide(), b in wide(), k in wide()) {
        let (x, y) = (&a * &k, &b * &k);
        let got = Rat::from(BigRational::from_integer(x.clone()))
            .gcd(&Rat::from(BigRational::from_integer(y.clone())));
        check(&got, &BigRational::from_integer(x.gcd(&y)));
    }
}

proptest! {
    /// The root is the largest integer whose square is at most the value, for fractions too.
    #[test]
    fn floor_sqrt_is_the_largest_root_at_most_the_value(n in wide(), den in 1u64..1000) {
        let value = Rat::from(BigRational::new(n, BigInt::from(den)));
        let root = value.floor_sqrt();
        prop_assert!(root.is_integer());
        prop_assert!(&root * &root <= value);
        let next = &root + &Rat::ONE;
        prop_assert!(&next * &next > value);
    }
}

proptest! {
    /// Bytes out are the bytes [`Rat::from_be_bytes`] reads back.
    #[test]
    fn to_be_bytes_inverts_from_be_bytes(bytes in proptest::collection::vec(any::<u8>(), 0..40)) {
        let value = Rat::from_be_bytes(&bytes);
        prop_assert_eq!(Rat::from_be_bytes(&value.to_be_bytes().unwrap()), value);
    }
}

#[test]
fn fractions_and_negatives_have_no_unsigned_bytes() {
    assert_eq!(Rat::new(1, 2).unwrap().to_be_bytes(), None);
    assert_eq!(Rat::int(-1).to_be_bytes(), None);
    assert_eq!(Rat::int(258).to_be_bytes(), Some(vec![1, 2]));
}

/// `from_u256` is `from_be_bytes` without the `BigInt`: equal values, and inline exactly when
/// the bytes' value would be.
#[test]
fn a_word_reads_as_its_bytes_do() {
    let one = ruint::Uint::<256, 4>::from(1u8);
    for n in [
        ruint::Uint::<256, 4>::ZERO,
        one,
        ruint::Uint::<256, 4>::from(i64::MAX.unsigned_abs()),
        ruint::Uint::<256, 4>::from(i64::MAX.unsigned_abs()) + one,
        one << 64usize,
        one << 200usize,
        ruint::Uint::<256, 4>::MAX,
    ] {
        let bytes = Rat::from_be_bytes(&n.to_be_bytes::<32>());
        let word = Rat::from_u256(&n);
        assert_eq!(word, bytes, "{n}");
        assert_eq!(word.is_inline(), bytes.is_inline(), "{n}");
    }
}
