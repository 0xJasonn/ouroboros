//! The simplex on random traces of asserts, checks, pushes and pops. Every answer is verified
//! independently: a model must satisfy every asserted constraint, and a conflict must name only
//! asserted constraints and come with a Farkas certificate that `refutes` accepts.

#![allow(
    clippy::unwrap_used,
    clippy::many_single_char_names,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use ouroboros_arith::{Conflict, Constraint, Delta, Rat, Rel, Simplex, Tag, Var, refutes};
use proptest::prelude::*;

fn coefficient() -> impl Strategy<Value = Rat> {
    prop_oneof![
        6 => (-4i64..=4).prop_filter("nonzero", |c| *c != 0).prop_map(Rat::int),
        1 => Just(Rat::int(1_000_000_000_000_000_000)),
        1 => (60u32..130).prop_map(Rat::pow2),
        1 => (1i64..5, 1i64..5).prop_map(|(n, d)| Rat::new(n, d).unwrap()),
    ]
}

fn constant() -> impl Strategy<Value = Rat> {
    prop_oneof![
        6 => (-10i64..=10).prop_map(Rat::int),
        1 => Just(&Rat::pow2(256) - &Rat::ONE),
        1 => (60u32..200).prop_map(|k| -&Rat::pow2(k)),
        1 => (-10i64..=10, 1i64..4).prop_map(|(n, d)| Rat::new(n, d).unwrap()),
    ]
}

fn constraint(vars: usize) -> impl Strategy<Value = Constraint> {
    (
        prop::collection::vec((0..vars, coefficient()), 1..=3),
        prop_oneof![Just(Rel::Le), Just(Rel::Lt), Just(Rel::Ge), Just(Rel::Gt)],
        constant(),
    )
        .prop_map(|(mut terms, rel, constant)| {
            terms.sort_by_key(|(x, _)| *x);
            terms.dedup_by_key(|(x, _)| *x);
            Constraint {
                terms,
                rel,
                constant,
            }
        })
}

#[derive(Clone, Debug)]
enum Op {
    Assert(usize),
    Check,
    Push,
    Pop,
}

#[derive(Clone, Debug)]
struct Trace {
    vars: usize,
    constraints: Vec<Constraint>,
    ops: Vec<Op>,
}

fn trace() -> impl Strategy<Value = Trace> {
    (1usize..=5, 1usize..=10).prop_flat_map(|(vars, n)| {
        let op = prop_oneof![
            5 => (0..n).prop_map(Op::Assert),
            2 => Just(Op::Check),
            2 => Just(Op::Push),
            1 => Just(Op::Pop),
        ];
        (
            prop::collection::vec(constraint(vars), n),
            prop::collection::vec(op, 1..60),
        )
            .prop_map(move |(constraints, ops)| Trace {
                vars,
                constraints,
                ops,
            })
    })
}

/// Bounds the constraint on one variable: the original itself for a single term, otherwise a
/// slack row for the sum (made on first use).
fn assert(
    s: &mut Simplex,
    slacks: &mut [Option<Var>],
    originals: &[Var],
    i: usize,
    c: &Constraint,
) -> Result<(), Conflict> {
    let (x, scale) = match c.terms.as_slice() {
        [(v, a)] => (originals[*v], a.clone()),
        terms => {
            let x = *slacks[i].get_or_insert_with(|| {
                let def: Vec<(Var, Rat)> = terms
                    .iter()
                    .map(|(v, a)| (originals[*v], a.clone()))
                    .collect();
                s.add_row(&def)
            });
            (x, Rat::ONE)
        }
    };
    let bound = &c.constant / &scale;
    let relation = if scale.is_negative() {
        match c.rel {
            Rel::Le => Rel::Ge,
            Rel::Lt => Rel::Gt,
            Rel::Ge => Rel::Le,
            Rel::Gt => Rel::Lt,
        }
    } else {
        c.rel
    };
    let tag = Tag(u32::try_from(i).unwrap());
    match relation {
        Rel::Le => s.assert_upper(x, Delta::exact(bound), tag),
        Rel::Lt => s.assert_upper(x, Delta::below(bound), tag),
        Rel::Ge => s.assert_lower(x, Delta::exact(bound), tag),
        Rel::Gt => s.assert_lower(x, Delta::above(bound), tag),
    }
}

fn verify_conflict(t: &Trace, asserted: &[usize], conflict: &Conflict) {
    let cert: Vec<(&Constraint, Rat)> = conflict
        .0
        .iter()
        .map(|(tag, k)| {
            let i = usize::try_from(tag.0).unwrap();
            assert!(
                asserted.contains(&i),
                "conflict names unasserted constraint {i}"
            );
            let c = &t.constraints[i];
            // A single-term constraint `a·x ⋈ c` was asserted as a bound on `x`, i.e. divided
            // by `|a|`, so its multiplier carries that factor.
            match c.terms.as_slice() {
                [(_, a)] => (c, k / &a.abs()),
                _ => (c, k.clone()),
            }
        })
        .collect();
    assert!(refutes(&cert), "certificate does not refute: {cert:?}");
}

/// Runs the trace with every answer checked; returns the answers for the determinism test.
fn run(t: &Trace) -> Vec<String> {
    let mut s = Simplex::new();
    let originals: Vec<Var> = (0..t.vars).map(|_| s.new_var()).collect();
    let mut slacks = vec![None; t.constraints.len()];
    // Per level: the constraints asserted at it, and whether it reached a conflict.
    let mut levels: Vec<(Vec<usize>, bool)> = vec![(Vec::new(), false)];
    let mut answers = Vec::new();
    for op in &t.ops {
        let conflicted = levels.iter().any(|(_, c)| *c);
        match op {
            Op::Push => {
                s.push();
                levels.push((Vec::new(), false));
            }
            Op::Pop if levels.len() > 1 => {
                s.pop();
                levels.pop();
            }
            Op::Pop => {}
            Op::Assert(_) | Op::Check if conflicted => {}
            Op::Assert(i) => {
                let result = assert(&mut s, &mut slacks, &originals, *i, &t.constraints[*i]);
                let last = levels.last_mut().unwrap();
                last.0.push(*i);
                if let Err(conflict) = result {
                    let asserted: Vec<usize> =
                        levels.iter().flat_map(|(a, _)| a).copied().collect();
                    verify_conflict(t, &asserted, &conflict);
                    levels.last_mut().unwrap().1 = true;
                    answers.push(format!("assert {i}: {conflict:?}"));
                }
            }
            Op::Check => {
                let asserted: Vec<usize> = levels.iter().flat_map(|(a, _)| a).copied().collect();
                match s.check() {
                    Ok(()) => {
                        let model = s.model();
                        let values: Vec<Rat> =
                            originals.iter().map(|x| model[x.index()].clone()).collect();
                        for i in &asserted {
                            let c = &t.constraints[*i];
                            assert!(c.holds(&values), "model {values:?} violates {c:?}");
                        }
                        answers.push(format!("sat {values:?}"));
                    }
                    Err(conflict) => {
                        verify_conflict(t, &asserted, &conflict);
                        levels.last_mut().unwrap().1 = true;
                        answers.push(format!("unsat {conflict:?}"));
                    }
                }
            }
        }
    }
    answers
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(3000))]

    #[test]
    fn every_answer_is_verified(t in trace()) {
        run(&t);
    }

    #[test]
    fn answers_depend_only_on_the_trace(t in trace()) {
        prop_assert_eq!(run(&t), run(&t));
    }
}

fn le(terms: &[(usize, i64)], rel: Rel, constant: i64) -> Constraint {
    Constraint {
        terms: terms.iter().map(|(x, a)| (*x, Rat::int(*a))).collect(),
        rel,
        constant: Rat::int(constant),
    }
}

#[test]
fn two_lower_bounds_against_a_row_bound_conflict_through_check() {
    let t = Trace {
        vars: 2,
        constraints: vec![
            le(&[(0, 1)], Rel::Ge, 1),
            le(&[(1, 1)], Rel::Ge, 1),
            le(&[(0, 1), (1, 1)], Rel::Le, 1),
        ],
        ops: vec![Op::Assert(2), Op::Assert(0), Op::Assert(1), Op::Check],
    };
    let answers = run(&t);
    assert!(answers.last().unwrap().starts_with("unsat"), "{answers:?}");
}

#[test]
fn strict_bounds_leave_an_open_interval_with_a_point_inside() {
    let t = Trace {
        vars: 1,
        constraints: vec![le(&[(0, 1)], Rel::Gt, 0), le(&[(0, 1)], Rel::Lt, 1)],
        ops: vec![Op::Assert(0), Op::Assert(1), Op::Check],
    };
    assert!(run(&t).last().unwrap().starts_with("sat"));
}

#[test]
fn strict_bounds_on_one_point_conflict_when_asserted() {
    let t = Trace {
        vars: 1,
        constraints: vec![le(&[(0, 1)], Rel::Ge, 1), le(&[(0, 1)], Rel::Lt, 1)],
        ops: vec![Op::Assert(0), Op::Assert(1)],
    };
    assert!(run(&t).last().unwrap().starts_with("assert 1"));
}

#[test]
fn popping_a_conflict_restores_satisfiability() {
    let t = Trace {
        vars: 2,
        constraints: vec![
            le(&[(0, 1), (1, -1)], Rel::Ge, 3),
            le(&[(0, 1)], Rel::Le, 2),
            le(&[(1, 1)], Rel::Ge, 0),
        ],
        ops: vec![
            Op::Assert(0),
            Op::Push,
            Op::Assert(1),
            Op::Assert(2),
            Op::Check,
            Op::Pop,
            Op::Check,
        ],
    };
    let answers = run(&t);
    assert_eq!(answers.len(), 2, "{answers:?}");
    assert!(
        answers[0].starts_with("unsat") && answers[1].starts_with("sat"),
        "{answers:?}"
    );
}

/// Two rows are infeasible at once, and the one listed first has the larger basic variable:
/// Bland's rule repairs the smallest basic variable, so the conflict comes from the second row.
#[test]
fn check_repairs_the_smallest_violated_basic_variable_first() {
    let mut s = Simplex::new();
    let x: Vec<Var> = (0..4).map(|_| s.new_var()).collect();
    let one = || Delta::exact(Rat::ONE);
    let zero = || Delta::exact(Rat::ZERO);
    let s4 = s.add_row(&[(x[0], Rat::ONE), (x[1], Rat::ONE)]);
    let s5 = s.add_row(&[(x[2], Rat::ONE), (x[3], Rat::ONE)]);
    s.assert_lower(s5, one(), Tag(0)).unwrap();
    s.check().unwrap(); // pivots x2 into s5's row: x2 = s5 − x3
    s.assert_upper(s5, one(), Tag(1)).unwrap();
    s.assert_lower(x[3], zero(), Tag(2)).unwrap();
    s.assert_lower(x[2], Delta::exact(Rat::int(5)), Tag(3))
        .unwrap();
    s.assert_upper(x[0], zero(), Tag(4)).unwrap();
    s.assert_upper(x[1], zero(), Tag(5)).unwrap();
    s.assert_lower(s4, one(), Tag(6)).unwrap();
    let Err(Conflict(conflict)) = s.check() else {
        panic!("expected a conflict")
    };
    let mut tags: Vec<u32> = conflict.iter().map(|(t, _)| t.0).collect();
    tags.sort_unstable();
    assert_eq!(tags, [1, 2, 3]);
}

/// `s = x + y` must rise to 1; `x` also defines `t ≤ 0` and `y` defines the unbounded `u`.
/// Raising `x`, the smallest candidate, would push `t` out of its bounds and cost a second
/// pivot. Both columns are two rows long, so only the count of bounded rows tells them apart:
/// the entering rule picks `y`, and one pivot repairs everything.
#[test]
fn check_enters_the_variable_that_disturbs_no_bounded_row() {
    let mut s = Simplex::new();
    let x = s.new_var();
    let y = s.new_var();
    let sum = s.add_row(&[(x, Rat::ONE), (y, Rat::ONE)]);
    let t = s.add_row(&[(x, Rat::ONE)]);
    s.add_row(&[(y, Rat::ONE)]);
    s.assert_upper(t, Delta::exact(Rat::ZERO), Tag(0)).unwrap();
    s.assert_lower(sum, Delta::exact(Rat::ONE), Tag(1)).unwrap();
    s.check().unwrap();
    assert_eq!(s.pivots(), 1);
    assert_eq!(s.value(x), &Delta::exact(Rat::ZERO));
    assert_eq!(s.value(y), &Delta::exact(Rat::ONE));
}

/// `s = x + y` must rise to 1, and neither variable is in another row; `x` has a bound it is
/// not at, `y` none. Moving `x` would make a bounded variable basic, where a later bound change
/// can push it out, so the entering rule moves `y`.
#[test]
fn check_enters_the_unbounded_variable_when_columns_tie() {
    let mut s = Simplex::new();
    let x = s.new_var();
    let y = s.new_var();
    let sum = s.add_row(&[(x, Rat::ONE), (y, Rat::ONE)]);
    s.assert_lower(x, Delta::exact(Rat::int(-5)), Tag(0))
        .unwrap();
    s.assert_lower(sum, Delta::exact(Rat::ONE), Tag(1)).unwrap();
    s.check().unwrap();
    assert_eq!(s.value(x), &Delta::exact(Rat::ZERO));
    assert_eq!(s.value(y), &Delta::exact(Rat::ONE));
}
