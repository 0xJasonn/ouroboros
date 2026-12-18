//! `refutes` and `Constraint::holds`, which the simplex tests use as their oracle.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use ouroboros_arith::{Constraint, Rat, Rel, gcd_refutes, refutes};
use proptest::prelude::*;

fn c(terms: &[(usize, i64)], rel: Rel, constant: i64) -> Constraint {
    Constraint {
        terms: terms.iter().map(|(x, a)| (*x, Rat::int(*a))).collect(),
        rel,
        constant: Rat::int(constant),
    }
}

fn refuted(pairs: &[(&Constraint, i64)]) -> bool {
    let cert: Vec<(&Constraint, Rat)> = pairs.iter().map(|(c, k)| (*c, Rat::int(*k))).collect();
    refutes(&cert)
}

#[test]
fn contradictory_bounds_are_refuted() {
    let (le0, ge1) = (c(&[(0, 1)], Rel::Le, 0), c(&[(0, 1)], Rel::Ge, 1));
    assert!(refuted(&[(&le0, 1), (&ge1, 1)]));
    let (twice, ge1) = (c(&[(0, 2)], Rel::Le, 1), c(&[(0, 1)], Rel::Ge, 1));
    assert!(refuted(&[(&twice, 1), (&ge1, 2)]));
    assert!(!refuted(&[(&twice, 1), (&ge1, 1)]), "x does not cancel");
}

#[test]
fn touching_bounds_are_refuted_only_when_one_is_strict() {
    let (le0, ge0, lt0, gt0) = (
        c(&[(0, 1)], Rel::Le, 0),
        c(&[(0, 1)], Rel::Ge, 0),
        c(&[(0, 1)], Rel::Lt, 0),
        c(&[(0, 1)], Rel::Gt, 0),
    );
    assert!(!refuted(&[(&le0, 1), (&ge0, 1)]));
    assert!(refuted(&[(&lt0, 1), (&ge0, 1)]));
    assert!(refuted(&[(&le0, 1), (&gt0, 1)]));
}

#[test]
fn certificates_whose_variables_do_not_cancel_are_rejected() {
    let (x, y) = (c(&[(0, 1)], Rel::Le, 0), c(&[(1, 1)], Rel::Ge, 1));
    assert!(!refuted(&[(&x, 1), (&y, 1)]));
}

#[test]
fn multipliers_must_be_positive() {
    let (le0, ge1) = (c(&[(0, 1)], Rel::Le, 0), c(&[(0, 1)], Rel::Ge, 1));
    assert!(!refuted(&[(&le0, 0), (&ge1, 0)]));
    assert!(!refuted(&[(&le0, -1), (&ge1, -1)]));
}

#[test]
fn holds_tells_strict_from_non_strict_at_the_boundary() {
    let at = [Rat::int(2)];
    assert!(c(&[(0, 1)], Rel::Le, 2).holds(&at));
    assert!(!c(&[(0, 1)], Rel::Lt, 2).holds(&at));
    assert!(c(&[(0, 1)], Rel::Ge, 2).holds(&at));
    assert!(!c(&[(0, 1)], Rel::Gt, 2).holds(&at));
    assert!(!c(&[(0, 3)], Rel::Le, 5).holds(&at));
}

/// A constraint through or around `point`: `slack > 0` puts the point strictly inside,
/// `slack == 0` on the boundary, `slack < 0` outside.
fn around(point: &[Rat], terms: Vec<(usize, Rat)>, rel: Rel, slack: &Rat) -> Constraint {
    let lhs = terms
        .iter()
        .fold(Rat::ZERO, |sum, (x, a)| &sum + &(a * &point[*x]));
    let constant = match rel {
        Rel::Le | Rel::Lt => &lhs + slack,
        Rel::Ge | Rel::Gt => &lhs - slack,
    };
    Constraint {
        terms,
        rel,
        constant,
    }
}

fn small() -> impl Strategy<Value = Rat> {
    (-6i64..=6, 1i64..=3).prop_map(|(n, d)| Rat::new(n, d).unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(3000))]

    /// Constraints that a common point satisfies can never be refuted, whatever the multipliers,
    /// and `holds` agrees with how each constraint was built.
    #[test]
    fn constraints_with_a_common_solution_are_never_refuted(
        point in prop::collection::vec(small(), 3),
        parts in prop::collection::vec(
            (
                prop::collection::vec((0usize..3, small()), 1..=3),
                prop_oneof![Just(Rel::Le), Just(Rel::Lt), Just(Rel::Ge), Just(Rel::Gt)],
                small(),
                1i64..=5,
            ),
            1..=6,
        ),
    ) {
        let mut constraints = Vec::new();
        let mut all_hold = true;
        for (terms, rel, slack, _) in &parts {
            let built = around(&point, terms.clone(), *rel, slack);
            let strict = matches!(rel, Rel::Lt | Rel::Gt);
            let expected = slack.is_positive() || (!strict && slack.is_zero());
            prop_assert_eq!(built.holds(&point), expected, "{:?}", built);
            all_hold &= expected;
            constraints.push(built);
        }
        if all_hold {
            let cert: Vec<(&Constraint, Rat)> = constraints
                .iter()
                .zip(&parts)
                .map(|(c, (_, _, _, k))| (c, Rat::int(*k)))
                .collect();
            prop_assert!(!refutes(&cert));
        }
    }
}

/// `t = v` as the pair `t ≤ v`, `t ≥ v`.
fn eq(terms: &[(usize, i64)], v: i64) -> (Constraint, Constraint) {
    (c(terms, Rel::Le, v), c(terms, Rel::Ge, v))
}

fn gcd_refuted(eqs: &[(&(Constraint, Constraint), i64)], integer: &[bool]) -> bool {
    let cert: Vec<(&Constraint, &Constraint, Rat)> = eqs
        .iter()
        .map(|((le, ge), a)| (le, ge, Rat::int(*a)))
        .collect();
    gcd_refutes(&cert, |x| integer.get(x).copied().unwrap_or(false))
}

#[test]
fn equalities_with_an_indivisible_constant_are_refuted() {
    // 2x + 4y = 3 has no integer solution.
    let e = eq(&[(0, 2), (1, 4)], 3);
    assert!(gcd_refuted(&[(&e, 1)], &[true, true]));
    assert!(!gcd_refuted(&[(&e, 1)], &[true, false]), "y may be a real");
    // x − 2y = 1 and x − 2z = 0: subtracting gives 2z − 2y = 1.
    let (odd, even) = (eq(&[(0, 1), (1, -2)], 1), eq(&[(0, 1), (2, -2)], 0));
    assert!(gcd_refuted(&[(&odd, 1), (&even, -1)], &[true; 3]));
    // Adding them instead gives 2x − 2y − 2z = 1, refuted the same way.
    assert!(gcd_refuted(&[(&odd, 1), (&even, 1)], &[true; 3]));
}

#[test]
fn divisible_constants_and_malformed_pairs_are_not_refuted() {
    let e = eq(&[(0, 2), (1, 4)], 6);
    assert!(!gcd_refuted(&[(&e, 1)], &[true, true]));
    // Different terms, constants or relations don't make an equality.
    let terms = (c(&[(0, 2)], Rel::Le, 3), c(&[(0, 4)], Rel::Ge, 3));
    assert!(!gcd_refuted(&[(&terms, 1)], &[true]));
    let constants = (c(&[(0, 2)], Rel::Le, 3), c(&[(0, 2)], Rel::Ge, 1));
    assert!(!gcd_refuted(&[(&constants, 1)], &[true]));
    let relations = (c(&[(0, 2)], Rel::Lt, 3), c(&[(0, 2)], Rel::Ge, 3));
    assert!(!gcd_refuted(&[(&relations, 1)], &[true]));
    let swapped = (c(&[(0, 2)], Rel::Ge, 3), c(&[(0, 2)], Rel::Le, 3));
    assert!(!gcd_refuted(&[(&swapped, 1)], &[true]));
    // Every variable cancelling leaves `0 = c`, a contradiction only for c ≠ 0.
    let (a, b) = (eq(&[(0, 1)], 1), eq(&[(0, 1)], 0));
    assert!(gcd_refuted(&[(&a, 1), (&b, -1)], &[true]));
    assert!(!gcd_refuted(&[(&a, 1), (&a, -1)], &[true]));
}
