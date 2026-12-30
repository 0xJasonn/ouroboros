//! The DPLL(T) solver on random clause sets over linear atoms. Integer problems live in a small
//! box, so brute-force enumeration gives the true answer; real problems are checked through their
//! models, and their `Unsat` answers through the certificate checks inside the solver (a failed
//! check answers `Unknown`, which these tests reject).

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::many_single_char_names,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use ouroboros_arith::{Answer, Constraint, Limits, Lit, Rat, Rel, Solver};
use proptest::prelude::*;

const LIMITS: Limits = Limits {
    conflicts: 1_000_000,
    pivots: 10_000_000,
    branches: 100_000,
    lemmas: 10_000,
    arith: u64::MAX,
};
const BOX: i64 = 3;

#[derive(Clone, Debug)]
struct Problem {
    vars: usize,
    integer: bool,
    atoms: Vec<Constraint>,
    /// Clauses over atoms: (atom index, polarity).
    clauses: Vec<Vec<(usize, bool)>>,
    /// `(p, x, y)` for `p = x·y`.
    products: Vec<(usize, usize, usize)>,
}

fn rel() -> impl Strategy<Value = Rel> {
    prop_oneof![Just(Rel::Le), Just(Rel::Lt), Just(Rel::Ge), Just(Rel::Gt)]
}

fn problem(integer: bool) -> impl Strategy<Value = Problem> {
    (1usize..=3, 1usize..=6).prop_flat_map(move |(vars, n)| {
        let atom = (
            prop::collection::vec((0..vars, -3i64..=3), 1..=3),
            rel(),
            -6i64..=6,
            1i64..=2,
        )
            .prop_map(|(terms, rel, n, d)| Constraint {
                terms: terms.into_iter().map(|(x, a)| (x, Rat::int(a))).collect(),
                rel,
                constant: Rat::new(n, d).unwrap(),
            });
        let clause = prop::collection::vec((0..n, any::<bool>()), 1..=3);
        (
            prop::collection::vec(atom, n),
            prop::collection::vec(clause, 1..=6),
        )
            .prop_map(move |(atoms, clauses)| Problem {
                vars,
                integer,
                atoms,
                clauses,
                products: Vec::new(),
            })
    })
}

/// An integer problem plus products over its variables; a variable may be its own factor or a
/// factor of itself, as in `x = x·x`.
fn nonlinear() -> impl Strategy<Value = Problem> {
    problem(true).prop_flat_map(|p| {
        let vars = p.vars;
        let product = (0..vars, 0..vars, 0..vars);
        (Just(p), prop::collection::vec(product, 1..=2)).prop_map(|(mut p, products)| {
            p.products = products;
            p
        })
    })
}

fn bound(x: usize, rel: Rel, c: i64) -> Constraint {
    Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant: Rat::int(c),
    }
}

/// Every variable in `[-BOX, BOX]`, then the clauses.
fn build(p: &Problem) -> (Solver, Vec<Lit>) {
    let mut s = Solver::new(LIMITS);
    for _ in 0..p.vars {
        s.new_var(p.integer);
    }
    for x in 0..p.vars {
        let lo = s.atom(&bound(x, Rel::Ge, -BOX));
        let hi = s.atom(&bound(x, Rel::Le, BOX));
        s.add_clause(&[lo]);
        s.add_clause(&[hi]);
    }
    let lits: Vec<Lit> = p.atoms.iter().map(|a| s.atom(a)).collect();
    for clause in &p.clauses {
        let c: Vec<Lit> = clause
            .iter()
            .map(|(i, pos)| if *pos { lits[*i] } else { !lits[*i] })
            .collect();
        s.add_clause(&c);
    }
    for &(z, x, y) in &p.products {
        s.product(z, x, y);
    }
    (s, lits)
}

fn satisfies(p: &Problem, values: &[Rat]) -> bool {
    let in_box = values
        .iter()
        .all(|v| *v >= Rat::int(-BOX) && *v <= Rat::int(BOX));
    in_box
        && p.products
            .iter()
            .all(|&(z, x, y)| values[z] == &values[x] * &values[y])
        && p.clauses.iter().all(|clause| {
            clause
                .iter()
                .any(|(i, pos)| p.atoms[*i].holds(values) == *pos)
        })
}

fn brute_force(p: &Problem) -> bool {
    let width = usize::try_from(2 * BOX + 1).unwrap();
    (0..width.pow(u32::try_from(p.vars).unwrap())).any(|mut code| {
        let values: Vec<Rat> = (0..p.vars)
            .map(|_| {
                let v = i64::try_from(code % width).unwrap() - BOX;
                code /= width;
                Rat::int(v)
            })
            .collect();
        satisfies(p, &values)
    })
}

/// Equalities `Σ a·x = c` over integers, as `≤` and `≥` atoms that must both hold. Even
/// coefficients are common, so many have no integer solution although the reals do.
fn equalities() -> impl Strategy<Value = Problem> {
    let coefficient = prop::sample::select(vec![-6i64, -4, -3, -2, 0, 2, 3, 4, 6]);
    (1usize..=3, 1usize..=3).prop_flat_map(move |(vars, n)| {
        let equality = (
            prop::collection::vec((0..vars, coefficient.clone()), 1..=3),
            -6i64..=6,
        );
        prop::collection::vec(equality, n).prop_map(move |eqs| {
            let mut atoms = Vec::new();
            let mut clauses = Vec::new();
            for (terms, constant) in eqs {
                let terms: Vec<(usize, Rat)> =
                    terms.into_iter().map(|(x, a)| (x, Rat::int(a))).collect();
                for rel in [Rel::Le, Rel::Ge] {
                    clauses.push(vec![(atoms.len(), true)]);
                    atoms.push(Constraint {
                        terms: terms.clone(),
                        rel,
                        constant: Rat::int(constant),
                    });
                }
            }
            Problem {
                vars,
                integer: true,
                atoms,
                clauses,
                products: Vec::new(),
            }
        })
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn equality_answers_match_brute_force(p in equalities()) {
        let (mut s, _) = build(&p);
        match s.solve() {
            Answer::Sat(values) => prop_assert!(satisfies(&p, &values), "{:?}", values),
            Answer::Unsat => prop_assert!(!brute_force(&p), "unsat but brute force finds a point"),
            Answer::Unknown => prop_assert!(false, "unknown: a limit or a failed certificate"),
        }
    }

    #[test]
    fn integer_answers_match_brute_force(p in problem(true)) {
        let (mut s, _) = build(&p);
        let answer = s.solve();
        match &answer {
            Answer::Sat(values) => {
                prop_assert!(values.iter().all(Rat::is_integer), "{:?}", values);
                prop_assert!(satisfies(&p, values), "{:?}", values);
            }
            Answer::Unsat => prop_assert!(!brute_force(&p), "unsat but brute force finds a point"),
            Answer::Unknown => prop_assert!(false, "unknown within generous limits"),
        }
    }

    #[test]
    fn nonlinear_answers_match_brute_force(p in nonlinear()) {
        let (mut s, _) = build(&p);
        match s.solve() {
            Answer::Sat(values) => prop_assert!(satisfies(&p, &values), "{:?}", values),
            Answer::Unsat => prop_assert!(!brute_force(&p), "unsat but brute force finds a point"),
            Answer::Unknown => prop_assert!(false, "unknown within generous limits"),
        }
    }

    #[test]
    fn real_models_satisfy_every_clause(p in problem(false)) {
        let (mut s, _) = build(&p);
        match s.solve() {
            Answer::Sat(values) => prop_assert!(satisfies(&p, &values), "{:?}", values),
            Answer::Unsat => {}
            Answer::Unknown => prop_assert!(false, "unknown: a limit or a failed certificate"),
        }
    }

    #[test]
    fn answers_and_work_depend_only_on_the_problem(p in problem(true)) {
        let (mut a, _) = build(&p);
        let (mut b, _) = build(&p);
        prop_assert_eq!(a.solve(), b.solve());
        prop_assert_eq!(a.work(), b.work());
    }
}

/// `x = 2y + 1` and `x = 2z` over integers in a box: the reals allow it, so only divisibility
/// or branch and bound refutes it.
fn parity(limits: Limits, top: i64) -> Solver {
    let mut s = Solver::new(limits);
    let (x, y, z) = (s.new_var(true), s.new_var(true), s.new_var(true));
    let eq = |s: &mut Solver, terms: Vec<(usize, i64)>, c: i64| {
        let terms: Vec<(usize, Rat)> = terms.into_iter().map(|(v, a)| (v, Rat::int(a))).collect();
        for rel in [Rel::Le, Rel::Ge] {
            let lit = s.atom(&Constraint {
                terms: terms.clone(),
                rel,
                constant: Rat::int(c),
            });
            s.add_clause(&[lit]);
        }
    };
    eq(&mut s, vec![(x, 1), (y, -2)], 1);
    eq(&mut s, vec![(x, 1), (z, -2)], 0);
    for v in [x, y, z] {
        let lo = s.atom(&bound(v, Rel::Ge, 0));
        let hi = s.atom(&bound(v, Rel::Le, top));
        s.add_clause(&[lo]);
        s.add_clause(&[hi]);
    }
    s
}

/// `4x + 3y ≤ 3`, `3x − 4y ≤ 3` and `3x − 2y ≥ 1`: a triangle with real points and no
/// integer one. No constraint is an equality, so the GCD test has nothing to work with, and
/// the ranges of `x`, `y` and of each row all contain integers, so rounding single bounds
/// doesn't refute it either: only branching does.
fn triangle(limits: Limits) -> Solver {
    let mut s = Solver::new(limits);
    let (x, y) = (s.new_var(true), s.new_var(true));
    for (a, b, c) in [(-4, -3, -3), (-3, 4, -3), (3, -2, 1)] {
        let lit = s.atom(&Constraint {
            terms: vec![(x, Rat::int(a)), (y, Rat::int(b))],
            rel: Rel::Ge,
            constant: Rat::int(c),
        });
        s.add_clause(&[lit]);
    }
    s
}

#[test]
fn the_gcd_test_refutes_parity_without_branching() {
    let mut s = parity(LIMITS, 1 << 40);
    assert_eq!(s.solve(), Answer::Unsat);
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
}

#[test]
fn branch_and_bound_refutes_a_lattice_free_triangle() {
    let mut s = triangle(LIMITS);
    assert_eq!(s.solve(), Answer::Unsat);
    assert!(s.work().branches > 0, "{:?}", s.work());
}

#[test]
fn a_spent_branch_limit_answers_unknown() {
    let limits = Limits {
        branches: 0,
        ..LIMITS
    };
    assert_eq!(triangle(limits).solve(), Answer::Unknown);
}

#[test]
fn word_sized_bounds_and_sums_stay_exact() {
    let mut s = Solver::new(LIMITS);
    let (x, y) = (s.new_var(true), s.new_var(true));
    let max = &Rat::pow2(256) - &Rat::ONE;
    for v in [x, y] {
        let lo = s.atom(&Constraint {
            terms: vec![(v, Rat::ONE)],
            rel: Rel::Ge,
            constant: Rat::ZERO,
        });
        let hi = s.atom(&Constraint {
            terms: vec![(v, Rat::ONE)],
            rel: Rel::Le,
            constant: max.clone(),
        });
        s.add_clause(&[lo]);
        s.add_clause(&[hi]);
    }
    // x + y > 2^256 − 1 with x ≥ 2^255: satisfiable, and y must then be at least 2^255 − x + 2^255.
    let sum = s.atom(&Constraint {
        terms: vec![(x, Rat::ONE), (y, Rat::ONE)],
        rel: Rel::Gt,
        constant: max.clone(),
    });
    let big = s.atom(&Constraint {
        terms: vec![(x, Rat::ONE)],
        rel: Rel::Ge,
        constant: Rat::pow2(255),
    });
    s.add_clause(&[sum]);
    s.add_clause(&[big]);
    let Answer::Sat(values) = s.solve() else {
        panic!("expected sat")
    };
    assert!(&values[x] + &values[y] > max);
    assert!(values[x] >= Rat::pow2(255));
    // A sum above 2^256 − 1 is impossible with two more bounds: y ≤ 2^255 − 1 and x ≤ 2^255
    // force x + y ≤ 2^256 − 1.
    let y_small = s.atom(&Constraint {
        terms: vec![(y, Rat::ONE)],
        rel: Rel::Lt,
        constant: Rat::pow2(255),
    });
    let x_small = s.atom(&Constraint {
        terms: vec![(x, Rat::ONE)],
        rel: Rel::Le,
        constant: Rat::pow2(255),
    });
    s.add_clause(&[y_small]);
    s.add_clause(&[x_small]);
    assert_eq!(s.solve(), Answer::Unsat);
}

#[test]
fn equivalent_constraints_share_a_literal() {
    let mut s = Solver::new(LIMITS);
    let (x, y) = (s.new_var(true), s.new_var(true));
    let c = |terms: Vec<(usize, i64)>, rel, n, d| Constraint {
        terms: terms.into_iter().map(|(v, a)| (v, Rat::int(a))).collect(),
        rel,
        constant: Rat::new(n, d).unwrap(),
    };
    let a = s.atom(&c(vec![(x, 1), (y, 1)], Rel::Le, 3, 1));
    assert_eq!(
        s.atom(&c(vec![(x, 2), (y, 2)], Rel::Le, 7, 1)),
        a,
        "2x + 2y ≤ 7 is x + y ≤ 3"
    );
    assert_eq!(s.atom(&c(vec![(x, -1), (y, -1)], Rel::Ge, -3, 1)), a);
    assert_eq!(s.atom(&c(vec![(x, 1), (y, 1)], Rel::Gt, 3, 1)), !a);
    assert_eq!(
        s.atom(&c(vec![(x, 1), (y, 1)], Rel::Ge, 7, 2)),
        !a,
        "x + y ≥ 3.5 is x + y ≥ 4"
    );
}

#[test]
fn constraints_without_variables_are_constant_literals() {
    let mut s = Solver::new(LIMITS);
    s.new_var(true);
    let empty = |rel, c| Constraint {
        terms: vec![(0, Rat::ZERO)],
        rel,
        constant: Rat::int(c),
    };
    let yes = s.atom(&empty(Rel::Le, 0));
    let no = s.atom(&empty(Rel::Lt, 0));
    assert_eq!(no, !yes);
    s.add_clause(&[no]);
    assert_eq!(s.solve(), Answer::Unsat);
}

/// Each counter's limit is exact: the work a solve needs is allowed, one unit less is not.
#[test]
fn limits_allow_exactly_the_work_they_name() {
    let mut s = triangle(LIMITS);
    assert_eq!(s.solve(), Answer::Unsat);
    let need = s.work();
    assert!(
        need.conflicts > 0 && need.pivots > 0 && need.branches > 0,
        "{need:?}"
    );
    let cases = [
        Limits {
            conflicts: need.conflicts,
            ..LIMITS
        },
        Limits {
            pivots: need.pivots,
            ..LIMITS
        },
        Limits {
            branches: need.branches,
            ..LIMITS
        },
    ];
    let short = [
        Limits {
            conflicts: need.conflicts - 1,
            ..LIMITS
        },
        Limits {
            pivots: need.pivots - 1,
            ..LIMITS
        },
        Limits {
            branches: need.branches - 1,
            ..LIMITS
        },
    ];
    for limits in cases {
        assert_eq!(triangle(limits).solve(), Answer::Unsat, "{limits:?}");
    }
    for limits in short {
        assert_eq!(triangle(limits).solve(), Answer::Unknown, "{limits:?}");
    }
}

/// [`triangle`] moved by `2^70` in `x`, so its bounds and values are past the inline tier.
fn far_triangle(limits: Limits) -> Solver {
    let half = Rat::int(1 << 35);
    let far = &half * &half;
    let mut s = Solver::new(limits);
    let (x, y) = (s.new_var(true), s.new_var(true));
    for (a, b, c) in [(-4, -3, -3), (-3, 4, -3), (3, -2, 1)] {
        let lit = s.atom(&Constraint {
            terms: vec![(x, Rat::int(a)), (y, Rat::int(b))],
            rel: Rel::Ge,
            constant: &Rat::int(c) + &(&Rat::int(a) * &far),
        });
        s.add_clause(&[lit]);
    }
    s
}

/// The big-number work limit is exact too, and counts only arithmetic past the inline tier.
#[test]
fn the_arith_limit_allows_exactly_the_work_it_names() {
    let mut near = triangle(LIMITS);
    assert_eq!(near.solve(), Answer::Unsat);
    assert_eq!(near.work().arith, 0, "{:?}", near.work());
    let mut s = far_triangle(LIMITS);
    assert_eq!(s.solve(), Answer::Unsat);
    let need = s.work().arith;
    assert!(need > 0, "{:?}", s.work());
    let enough = Limits {
        arith: need,
        ..LIMITS
    };
    assert_eq!(far_triangle(enough).solve(), Answer::Unsat);
    let short = Limits {
        arith: need - 1,
        ..LIMITS
    };
    assert_eq!(far_triangle(short).solve(), Answer::Unknown);
}

#[test]
fn literal_values_come_from_the_last_model() {
    let mut s = Solver::new(LIMITS);
    let x = s.new_var(true);
    let (p, q) = (s.new_lit(), s.new_lit());
    let small = s.atom(&bound(x, Rel::Le, 0));
    // p, ¬q, and p → x ≤ 0
    s.add_clause(&[p]);
    s.add_clause(&[!q]);
    s.add_clause(&[!p, small]);
    let Answer::Sat(values) = s.solve() else {
        panic!("expected sat")
    };
    assert!(values[x] <= Rat::ZERO);
    assert_eq!(s.value(p), Some(true));
    assert_eq!(s.value(q), Some(false));
    assert_eq!(s.value(small), Some(true));
}

/// `e = 68 + 32·y − 2^256·k` with `e = 90`: the shape of a gas formula whose value is checked
/// against constants. The reals allow it, branching on 256-bit ranges never ends, and the GCD
/// test refutes it at once: `32·y − 2^256·k = 22` needs 32 to divide 22.
#[test]
fn an_indivisible_row_is_refuted_without_branching() {
    let mut s = Solver::new(LIMITS);
    let (e, y, k) = (s.new_var(true), s.new_var(true), s.new_var(true));
    let top = &Rat::pow2(256) - &Rat::ONE;
    let constraint = |terms: Vec<(usize, Rat)>, rel, constant: Rat| Constraint {
        terms,
        rel,
        constant,
    };
    let mut units = vec![
        constraint(vec![(e, Rat::ONE)], Rel::Ge, Rat::ZERO),
        constraint(vec![(e, Rat::ONE)], Rel::Le, top.clone()),
        constraint(vec![(y, Rat::ONE)], Rel::Ge, Rat::ZERO),
        constraint(vec![(y, Rat::ONE)], Rel::Le, top),
        constraint(vec![(k, Rat::ONE)], Rel::Ge, Rat::ZERO),
        constraint(vec![(k, Rat::ONE)], Rel::Le, Rat::ONE),
    ];
    let row = vec![(e, Rat::ONE), (y, Rat::int(-32)), (k, Rat::pow2(256))];
    for rel in [Rel::Le, Rel::Ge] {
        units.push(constraint(row.clone(), rel, Rat::int(68)));
        units.push(constraint(vec![(e, Rat::ONE)], rel, Rat::int(90)));
    }
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    assert_eq!(s.solve(), Answer::Unsat);
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
}

/// `m = a·q` and `q2 = m / q` give `q2 = a` once `q ≥ 1`: a multiply-then-divide round trip,
/// with 256-bit variables. The division is `n ≤ m < n + q` for the product `n = q·q2`, and
/// the order lemmas between `m` and `n`, which share the factor `q`, refute `q2 ≠ a`.
#[test]
fn order_lemmas_refute_a_wide_multiply_divide_round_trip() {
    let mut s = Solver::new(LIMITS);
    let [a, q, q2, m, n] = [(); 5].map(|()| s.new_var(true));
    let top = &Rat::pow2(512) - &Rat::ONE;
    let constraint = |terms: &[(usize, i64)], rel, constant: Rat| Constraint {
        terms: terms.iter().map(|(v, k)| (*v, Rat::int(*k))).collect(),
        rel,
        constant,
    };
    let mut units = vec![
        constraint(&[(q, 1)], Rel::Ge, Rat::ONE),
        constraint(&[(a, 1)], Rel::Ge, Rat::ZERO),
        constraint(&[(q2, 1)], Rel::Ge, Rat::ZERO),
        // n ≤ m < n + q
        constraint(&[(n, 1), (m, -1)], Rel::Le, Rat::ZERO),
        constraint(&[(m, 1), (n, -1), (q, -1)], Rel::Lt, Rat::ZERO),
    ];
    for v in [a, q, q2] {
        units.push(constraint(&[(v, 1)], Rel::Le, &Rat::pow2(256) - &Rat::ONE));
    }
    for v in [m, n] {
        units.push(constraint(&[(v, 1)], Rel::Le, top.clone()));
    }
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(m, a, q);
    s.product(n, q, q2);
    let differ = [
        s.atom(&constraint(&[(q2, 1), (a, -1)], Rel::Ge, Rat::ONE)),
        s.atom(&constraint(&[(a, 1), (q2, -1)], Rel::Ge, Rat::ONE)),
    ];
    s.add_clause(&differ);
    assert_eq!(s.solve(), Answer::Unsat, "{:?}", s.work());
}

/// `p = w + 2^256·k` with `p = 5·2^256 + 7` and `w` a word: the reals allow any `w` with a
/// fractional `k`, but over integers `k = 5` and `w = 7`. Propagating the row's bounds with
/// rounding fixes `k` at once, where branching would bisect a 256-bit range.
#[test]
fn bound_propagation_fixes_a_carry_without_branching() {
    let mut s = Solver::new(LIMITS);
    let [p, w, k] = [(); 3].map(|()| s.new_var(true));
    let word = &Rat::pow2(256) - &Rat::ONE;
    let value = &(&Rat::pow2(256) * &Rat::int(5)) + &Rat::int(7);
    let constraint = |terms: Vec<(usize, Rat)>, rel, constant: Rat| Constraint {
        terms,
        rel,
        constant,
    };
    let row = vec![(p, Rat::ONE), (w, -&Rat::ONE), (k, -&Rat::pow2(256))];
    let units = [
        constraint(vec![(w, Rat::ONE)], Rel::Ge, Rat::ZERO),
        constraint(vec![(w, Rat::ONE)], Rel::Le, word.clone()),
        constraint(vec![(k, Rat::ONE)], Rel::Ge, Rat::ZERO),
        constraint(vec![(k, Rat::ONE)], Rel::Le, word),
        constraint(row.clone(), Rel::Le, Rat::ZERO),
        constraint(row, Rel::Ge, Rat::ZERO),
        constraint(vec![(p, Rat::ONE)], Rel::Le, value.clone()),
        constraint(vec![(p, Rat::ONE)], Rel::Ge, value),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    let not_seven = [
        s.atom(&constraint(vec![(w, Rat::ONE)], Rel::Le, Rat::int(6))),
        s.atom(&constraint(vec![(w, Rat::ONE)], Rel::Ge, Rat::int(8))),
    ];
    s.add_clause(&not_seven);
    assert_eq!(s.solve(), Answer::Unsat, "{:?}", s.work());
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
}

#[test]
fn interval_products_bound_a_product_of_half_words() {
    let mut s = Solver::new(LIMITS);
    let [p, x, y] = [(); 3].map(|()| s.new_var(true));
    let half = &Rat::pow2(128) - &Rat::ONE;
    // Above (2^128 − 1)², the largest product of two half words.
    let above = &(&half * &half) + &Rat::ONE;
    let constraint = |x: usize, rel, constant: Rat| Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant,
    };
    let units = [
        constraint(x, Rel::Ge, Rat::ZERO),
        constraint(x, Rel::Le, half.clone()),
        constraint(y, Rel::Ge, Rat::ZERO),
        constraint(y, Rel::Le, half),
        constraint(p, Rel::Ge, above),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(p, x, y);
    assert_eq!(s.solve(), Answer::Unsat, "{:?}", s.work());
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
}

#[test]
fn a_bounded_product_bounds_a_factor_with_no_upper_bound() {
    let mut s = Solver::new(LIMITS);
    let [p, x, y] = [(); 3].map(|()| s.new_var(true));
    let constraint = |x: usize, rel, constant: i64| Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant: Rat::int(constant),
    };
    // p ≤ 1,000,000 and y ≥ 1,000 give x ≤ 1,000, though nothing bounds x from above.
    let units = [
        constraint(p, Rel::Le, 1_000_000),
        constraint(y, Rel::Ge, 1_000),
        constraint(x, Rel::Ge, 1_001),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(p, x, y);
    assert_eq!(s.solve(), Answer::Unsat, "{:?}", s.work());
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
    // One round derives x ≤ 1,000 directly, and a round that leaves no range isn't counted; a
    // looser bound would leave x a range of more than 256 values, a counted round.
    assert_eq!(s.work().lemmas, 0, "{:?}", s.work());
}

#[test]
fn a_product_bounded_below_bounds_a_factor_below() {
    let mut s = Solver::new(LIMITS);
    let [p, x, y] = [(); 3].map(|()| s.new_var(true));
    let constraint = |x: usize, rel, constant: i64| Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant: Rat::int(constant),
    };
    // p ≥ 101 and 1 ≤ y ≤ 10 give x ≥ 11 (⌈101 / 10⌉), so x ≤ 10 is refuted.
    let units = [
        constraint(p, Rel::Ge, 101),
        constraint(y, Rel::Ge, 1),
        constraint(y, Rel::Le, 10),
        constraint(x, Rel::Le, 10),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(p, x, y);
    assert_eq!(s.solve(), Answer::Unsat, "{:?}", s.work());
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
}

#[test]
fn interval_products_take_the_extreme_corner() {
    let constraint = |x: usize, rel, constant: i64| Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant: Rat::int(constant),
    };
    // (x range, y range, claim on p): each is satisfiable only at the corner named, so a
    // bound from any other corner refutes it.
    let cases = [
        // lx·uy = −10·1000 is the least product.
        ((-10, -2), (3, 1000), (Rel::Le, -3000)),
        // ux·ly = 10·−1000 is the least product.
        ((2, 10), (-1000, -3), (Rel::Le, -3000)),
        // ux·uy = 10·10 is the greatest product.
        ((2, 10), (3, 10), (Rel::Ge, 50)),
    ];
    for ((lx, ux), (ly, uy), (rel, claim)) in cases {
        let mut s = Solver::new(LIMITS);
        let [p, x, y] = [(); 3].map(|()| s.new_var(true));
        let units = [
            constraint(x, Rel::Ge, lx),
            constraint(x, Rel::Le, ux),
            constraint(y, Rel::Ge, ly),
            constraint(y, Rel::Le, uy),
            constraint(p, rel, claim),
        ];
        for c in &units {
            let lit = s.atom(c);
            s.add_clause(&[lit]);
        }
        s.product(p, x, y);
        let answer = s.solve();
        let Answer::Sat(values) = answer else {
            panic!("{lx}..{ux} × {ly}..{uy}: {answer:?} {:?}", s.work());
        };
        assert_eq!(values[p], &values[x] * &values[y], "{values:?}");
    }
}

#[test]
fn a_model_right_but_for_unconstrained_products_is_patched_without_lemmas() {
    let mut s = Solver::new(LIMITS);
    let [p, q, x, y] = [(); 4].map(|()| s.new_var(true));
    let constraint = |x: usize, rel, constant: i64| Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant: Rat::int(constant),
    };
    // q = p·y has p, another product, as a factor, so patching must reach a fixed point.
    let units = [
        constraint(x, Rel::Ge, 3),
        constraint(y, Rel::Ge, 5),
        constraint(p, Rel::Ge, 1),
        constraint(q, Rel::Ge, 1),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(q, p, y);
    s.product(p, x, y);
    let answer = s.solve();
    let work = s.work();
    let Answer::Sat(values) = answer else {
        panic!("{answer:?} {work:?}");
    };
    assert_eq!(values[p], &values[x] * &values[y], "{values:?}");
    assert_eq!(values[q], &values[p] * &values[y], "{values:?}");
    assert_eq!(work.lemmas, 0, "{work:?}");
}

#[test]
fn a_wrapped_sum_is_solved_again_with_the_factors_fixed() {
    let mut s = Solver::new(LIMITS);
    let [p, x, y, w, k, sum] = [(); 6].map(|()| s.new_var(true));
    let constraint = |terms: &[(usize, i64)], rel, constant: i64| Constraint {
        terms: terms.iter().map(|(v, a)| (*v, Rat::int(*a))).collect(),
        rel,
        constant: Rat::int(constant),
    };
    // sum = p + w − 256·k with sum = 7 and k = 1: setting p to x·y breaks the row unless w
    // moves too, which only solving the linear part again does.
    let row = [(sum, 1), (p, -1), (w, -1), (k, 256)];
    let units = [
        constraint(&row, Rel::Le, 0),
        constraint(&row, Rel::Ge, 0),
        constraint(&[(sum, 1)], Rel::Le, 7),
        constraint(&[(sum, 1)], Rel::Ge, 7),
        constraint(&[(k, 1)], Rel::Le, 1),
        constraint(&[(k, 1)], Rel::Ge, 1),
        constraint(&[(w, 1)], Rel::Ge, 0),
        constraint(&[(w, 1)], Rel::Le, 255),
        constraint(&[(p, 1)], Rel::Ge, 0),
        constraint(&[(x, 1)], Rel::Ge, 3),
        constraint(&[(x, 1)], Rel::Le, 10),
        constraint(&[(y, 1)], Rel::Ge, 5),
        constraint(&[(y, 1)], Rel::Le, 10),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(p, x, y);
    let answer = s.solve();
    let work = s.work();
    let Answer::Sat(values) = answer else {
        panic!("{answer:?} {work:?}");
    };
    assert_eq!(values[p], &values[x] * &values[y], "{values:?}");
    assert_eq!(
        values[sum],
        &(&values[p] + &values[w]) - &(&Rat::int(256) * &values[k]),
        "{values:?}"
    );
    assert_eq!(work.lemmas, 0, "{work:?}");
}

#[test]
fn monotonicity_orders_powers_of_a_number_and_its_successor() {
    let mut s = Solver::new(Limits {
        lemmas: 20,
        ..LIMITS
    });
    let [x, next, x2, x4, next2, next4] = [(); 6].map(|()| s.new_var(true));
    let constraint = |terms: &[(usize, i64)], rel, constant: i64| Constraint {
        terms: terms.iter().map(|(v, a)| (*v, Rat::int(*a))).collect(),
        rel,
        constant: Rat::int(constant),
    };
    // Test77's query: 3 ≤ x < 307, x⁴ ≥ 65535 and (x + 1)⁴ < 65535. The two powers share no
    // factor, so only monotonicity relates them; refining x's 304 values one at a time would
    // spend every round.
    let units = [
        constraint(&[(x, 1)], Rel::Ge, 3),
        constraint(&[(x, 1)], Rel::Le, 306),
        constraint(&[(next, 1), (x, -1)], Rel::Le, 1),
        constraint(&[(next, 1), (x, -1)], Rel::Ge, 1),
        constraint(&[(x4, 1)], Rel::Ge, 65535),
        constraint(&[(next4, 1)], Rel::Le, 65534),
    ];
    for c in &units {
        let lit = s.atom(c);
        s.add_clause(&[lit]);
    }
    s.product(x2, x, x);
    s.product(x4, x2, x2);
    s.product(next2, next, next);
    s.product(next4, next2, next2);
    assert_eq!(s.solve(), Answer::Unsat, "{:?}", s.work());
}

/// `x ≤ 5` implies every weaker atom `x ≤ 10 + k`. Propagated, each clause `¬(x ≤ 10 + k) ∨
/// y_k ≥ 1` sets `y_k ≥ 1` with no search; guessed false instead, each weaker atom comes back
/// from a simplex conflict.
#[test]
fn bounds_imply_weaker_atoms_on_the_same_variable_without_search() {
    let mut solver = Solver::new(LIMITS);
    let x = solver.new_var(true);
    let bound = |x: usize, rel: Rel, c: i64| Constraint {
        terms: vec![(x, Rat::ONE)],
        rel,
        constant: Rat::int(c),
    };
    let tight = solver.atom(&bound(x, Rel::Le, 5));
    solver.add_clause(&[tight]);
    for k in 0..20 {
        let y = solver.new_var(true);
        let weak = solver.atom(&bound(x, Rel::Le, 10 + k));
        let on = solver.atom(&bound(y, Rel::Ge, 1));
        solver.add_clause(&[!weak, on]);
    }
    assert!(matches!(solver.solve(), Answer::Sat(_)));
    assert_eq!(solver.work().conflicts, 0);
}

/// `2x₀ − 4x₁ − x₃ = −2` and `−4x₂ − 3x₃ + 2x₄ = 3` over integers in `[0, 2^40]`: each row
/// has coprime coefficients, but the second minus three times the first is
/// `−6x₀ + 12x₁ − 4x₂ + 2x₄ = 9`, even against odd. Solved together, the equations are refuted
/// before any branch; one row at a time, branching took 79 splits (found among 3,000 random
/// systems, none of whose answers the joint solve changed).
#[test]
fn fixed_equations_are_solved_together_before_branching() {
    let mut s = Solver::new(LIMITS);
    for _ in 0..5 {
        s.new_var(true);
    }
    for (terms, c) in [
        (vec![(0, 2), (1, -4), (3, -1)], -2),
        (vec![(2, -4), (3, -3), (4, 2)], 3),
    ] {
        let terms: Vec<(usize, Rat)> = terms.into_iter().map(|(v, a)| (v, Rat::int(a))).collect();
        for rel in [Rel::Le, Rel::Ge] {
            let lit = s.atom(&Constraint {
                terms: terms.clone(),
                rel,
                constant: Rat::int(c),
            });
            s.add_clause(&[lit]);
        }
    }
    for v in 0..5 {
        let lo = s.atom(&bound(v, Rel::Ge, 0));
        let hi = s.atom(&bound(v, Rel::Le, 1 << 40));
        s.add_clause(&[lo]);
        s.add_clause(&[hi]);
    }
    assert_eq!(s.solve(), Answer::Unsat);
    assert_eq!(s.work().branches, 0, "{:?}", s.work());
}

#[test]
fn a_bound_is_the_atom_of_its_one_term_constraint() {
    let mut s = Solver::new(LIMITS);
    let (x, r) = (s.new_var(true), s.new_var(false));
    for var in [x, r] {
        for rel in [Rel::Le, Rel::Lt, Rel::Ge, Rel::Gt] {
            for constant in [Rat::int(-3), Rat::ZERO, Rat::new(7, 2).unwrap()] {
                let bound = s.bound(var, rel, constant.clone());
                let atom = s.atom(&Constraint {
                    terms: vec![(var, Rat::ONE)],
                    rel,
                    constant,
                });
                assert_eq!(bound, atom, "{var} {rel:?}");
            }
        }
    }
    let unknown = s.bound(99, Rel::Le, Rat::ZERO);
    assert_eq!(
        unknown,
        s.atom(&Constraint {
            terms: vec![(99, Rat::ONE)],
            rel: Rel::Le,
            constant: Rat::ZERO,
        }),
        "a variable the solver doesn't have takes atom's own path"
    );
}
