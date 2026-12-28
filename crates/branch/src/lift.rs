//! Stage 2B on the in-house solver: `crate::ints`'s integer translation of a query, solved by
//! `ouroboros_arith::Solver`. Its `Unsat` holds for the real query; its model is one of the
//! translation, which counts as `Sat` only once the words satisfy every conjunct by evaluation.

use ouroboros_arith::{Answer, Limits, Solver, Work};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Model, Node};

use crate::Bounds;
use crate::ints::{Lifter, Term};
use crate::repair::repair;

/// Candidate evaluations witness repair may spend from each rejected model after an `Unknown`:
/// the branch checker's default repair budget.
const REPAIRS: u32 = 64;

/// The in-house solver's answer for a query, in the query's terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lifted {
    /// Values for the query's variables under which every conjunct evaluates to true.
    Sat(Model),
    Unsat,
    /// A limit ran out.
    Unknown,
    /// The solver's model of the lifting fails the query: an operation the lifting leaves free
    /// (Keccak, a storage read, a signed division) takes a value the real one doesn't.
    Spurious,
}

/// The answer for `conjuncts` and the work the solver did.
pub fn check(pool: &ExprPool, conjuncts: &[ExprId], limits: Limits) -> (Lifted, Work) {
    check_with(pool, conjuncts, limits, Bounds::new(pool, conjuncts))
}

/// [`check`] over `bounds`, which must be `conjuncts`' own.
pub(crate) fn check_with(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    limits: Limits,
    bounds: Bounds,
) -> (Lifted, Work) {
    let (answer, work, bounds) = solve(pool, conjuncts, limits, false, bounds);
    let squares = || {
        pool.reachable_all(conjuncts)
            .iter()
            .any(|&id| matches!(*pool.node(id), Node::Bin(BinOp::Mul, a, b) if a == b))
    };
    if answer != Lifted::Unknown || !squares() {
        return (answer, work);
    }
    // Only where the lifting alone can't decide: its quotients by 2 and 4 cost the univariate
    // lemma its single variable, and with them double roots went undecided. A refutation by
    // parity is shallow, so the second solve gets a tenth of the limits: at full limits, one
    // sandbox query (5284290494382004862) spent 26 s more on it and stayed undecided.
    let again_limits = Limits {
        conflicts: limits.conflicts / 10,
        pivots: limits.pivots / 10,
        branches: limits.branches / 10,
        lemmas: limits.lemmas.min(2),
        arith: limits.arith / 10,
    };
    let (answer, again, _) = solve(pool, conjuncts, again_limits, true, bounds);
    let work = Work {
        conflicts: work.conflicts + again.conflicts,
        pivots: work.pivots + again.pivots,
        branches: work.branches + again.branches,
        lemmas: work.lemmas + again.lemmas,
        arith: work.arith + again.arith,
    };
    (answer, work)
}

/// One solve of `conjuncts`' lifting, with each square's parity mod 4 when `parity` is set;
/// the bounds come back for the next solve.
fn solve(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    limits: Limits,
    parity: bool,
    bounds: Bounds,
) -> (Lifted, Work, Bounds) {
    #[cfg(debug_assertions)]
    let bounds = {
        let mut bounds = bounds;
        bounds.assert_built_from(pool, conjuncts);
        bounds
    };
    let mut lifter = Lifter::new(pool, bounds, Solver::new(limits), parity);
    lifter.encode(conjuncts);
    for &c in conjuncts {
        if let Some(Term::Bool(lit)) = lifter.terms.get(&c) {
            lifter.backend.add_clause(&[*lit]);
        }
    }
    let answer = match lifter.backend.solve() {
        Answer::Sat(values) => lifter
            .model(conjuncts, &values)
            .map_or(Lifted::Spurious, Lifted::Sat),
        Answer::Unsat => Lifted::Unsat,
        // Products the search got wrong can still leave the query's words right: Solidity's
        // overflow check `sdiv(x·y, y) ≠ x` holds at any wrapping product, which the lemmas
        // never pinned to (MiniVat, corpus b69e8665). Whether a rejected model's own words
        // wrap depends on the vertices the simplex visited, so failing that, witness repair
        // starts from each: its standard values include the signed extremes, where products
        // wrap.
        Answer::Unknown => {
            let candidates = lifter.backend.candidates();
            candidates
                .iter()
                .find_map(|values| lifter.model(conjuncts, values))
                .or_else(|| {
                    candidates.iter().find_map(|values| {
                        repair(pool, conjuncts, &lifter.words(conjuncts, values)?, REPAIRS)
                    })
                })
                .map_or(Lifted::Unknown, Lifted::Sat)
        }
    };
    let work = lifter.backend.work();
    (answer, work, lifter.bounds)
}
