//! Minimal cases for bugs found by `platsat-stress`.

use internal_iterator::InternalIterator;
use platsat::{
    core::ExplainTheoryArg, interface::SolveResult, lbool, theory::TheoryArg, BasicSolver, Lit,
    SolverInterface, SolverOpts, Theory,
};

fn lits(s: &mut BasicSolver, n: usize) -> Vec<Lit> {
    (0..n)
        .map(|_| Lit::new(s.new_var_default(), true))
        .collect()
}

/// Units are enqueued by `add_clause` and propagated only by the next solve, so a checkpoint
/// can be taken before they are propagated.
#[test]
fn a_restore_propagates_units_added_before_the_checkpoint() {
    let mut s = BasicSolver::default();
    let x = lits(&mut s, 4);
    s.add_clause([!x[2]]);
    s.add_clause([x[2], x[1], x[3]]);
    s.add_clause([!x[3]]);
    s.add_clause([!x[1]]);
    let cp = s.checkpoint();
    s.restore_checkpoint_keep_lits(cp);
    assert_eq!(s.solve_limited(&[]), lbool::FALSE);
}

#[test]
fn a_restore_keeps_a_conflict_that_only_needs_clauses_before_the_checkpoint() {
    let mut s = BasicSolver::default();
    let x = lits(&mut s, 4);
    s.add_clause([!x[2]]);
    s.add_clause([x[2], x[1], x[3]]);
    s.add_clause([!x[3]]);
    s.add_clause([!x[1]]);
    let cp = s.checkpoint();
    assert_eq!(s.solve_limited(&[]), lbool::FALSE);
    s.restore_checkpoint(cp);
    assert_eq!(s.solve_limited(&[]), lbool::FALSE);
}

#[test]
fn the_core_from_solve_limited_th_full_holds_every_failed_assumption() {
    let mut s = BasicSolver::default();
    let x = lits(&mut s, 3);
    s.add_clause([!x[0], !x[1]]);
    let mut th = platsat::EmptyTheory::new();
    let SolveResult::Unsat(mut core) = s.solve_limited_th_full(&mut th, &[x[2], x[0], x[1]]) else {
        panic!("expected UNSAT");
    };
    let mut got: Vec<Lit> = core.unsat_core().collect();
    got.sort_unstable();
    let mut want = vec![!x[0], !x[1]];
    want.sort_unstable();
    assert_eq!(got, want);
}

/// Answers from `final_check`: a conflict clause, or a lemma added without a conflict.
struct Final {
    clause: Vec<Lit>,
    as_lemma: bool,
    levels: usize,
    calls: usize,
}

impl Theory for Final {
    fn final_check(&mut self, acts: &mut TheoryArg) {
        self.calls += 1;
        assert!(self.calls < 1000, "final_check called {} times", self.calls);
        if self
            .clause
            .iter()
            .all(|&l| acts.value_lit(l) == lbool::FALSE)
        {
            if self.as_lemma {
                acts.add_theory_lemma(self.clause.iter().copied());
            } else {
                acts.raise_conflict(&self.clause, false);
            }
        }
    }
    fn create_level(&mut self) {
        self.levels += 1
    }
    fn pop_levels(&mut self, n: usize) {
        self.levels -= n
    }
    fn n_levels(&self) -> usize {
        self.levels
    }
    fn explain_propagation_clause<'a>(
        &'a mut self,
        _: Lit,
        _: &'a mut ExplainTheoryArg,
        _: u8,
    ) -> &'a [Lit] {
        unreachable!("this theory never propagates")
    }
}

fn final_theory(clause: Vec<Lit>, as_lemma: bool) -> Final {
    Final {
        clause,
        as_lemma,
        levels: 0,
        calls: 0,
    }
}

/// A one-literal conflict clause whose literal is false at level 0 is the empty clause; it was
/// enqueued a second time, and the search never ended.
#[test]
fn a_unit_theory_conflict_false_at_level_0_is_unsat() {
    for as_lemma in [false, true] {
        let mut s = BasicSolver::default();
        let x = lits(&mut s, 2);
        s.add_clause([x[0]]);
        let mut th = final_theory(vec![!x[0]], as_lemma);
        assert_eq!(
            s.solve_limited_th(&mut th, &[]),
            lbool::FALSE,
            "as_lemma {as_lemma}"
        );
    }
}

/// A lemma false under the current assignment above level 0 used to watch two false
/// literals, never fire, and make `final_check` add it again forever.
#[test]
fn a_lemma_false_above_level_0_is_enforced() {
    let mut s = BasicSolver::default();
    let x = lits(&mut s, 3);
    let mut th = final_theory(vec![!x[0], !x[1]], true);
    assert_eq!(s.solve_limited_th(&mut th, &[x[0], x[1]]), lbool::FALSE);
    let mut th = final_theory(vec![!x[0], !x[1]], true);
    assert_eq!(
        s.solve_limited_preserving_trail_th(&mut th, &[x[0]]),
        lbool::TRUE
    );
    assert_eq!(s.raw_value_lit(x[1]), lbool::FALSE);
    s.pop_model(&mut th);
    let mut th = final_theory(vec![!x[0], !x[1], !x[2]], true);
    assert_eq!(
        s.solve_limited_th(&mut th, &[x[2], x[1], x[0]]),
        lbool::FALSE
    );
}

/// Random decisions sampled from the heap's whole allocation, including slots past its end.
#[test]
fn random_decisions_pick_only_live_heap_entries() {
    let opts = SolverOpts {
        random_var_freq: 1.0,
        random_seed: 7.0,
        ..SolverOpts::default()
    };
    let mut s = BasicSolver::new(opts, Default::default());
    let x = lits(&mut s, 60);
    for i in 0..58 {
        s.add_clause([x[i], x[i + 1], !x[i + 2]]);
        s.add_clause([!x[i], x[i + 2]]);
    }
    for round in 0..20 {
        let a = [x[round], !x[59 - round]];
        assert_ne!(s.solve_limited(&a), lbool::UNDEF);
    }
}
