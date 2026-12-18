//! Which solver starts first on a query: learned from the races already run, per test and
//! query class.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Duration;

use crate::{QueryClass, SolverKind};

/// Scores fade by this much at each decided race, so recent races count most.
const DECAY: f64 = 0.9;

#[derive(Debug, Default)]
pub(crate) struct Scores {
    /// Seconds each solver saved by winning, faded by [`DECAY`], per test and class.
    pairs: BTreeMap<(Arc<str>, QueryClass), BTreeMap<SolverKind, f64>>,
}

impl Scores {
    /// The solver to start first: the top score for `test` and `class`; with no race decided
    /// there yet, the top score for `class` summed over the other tests; then the first in
    /// `order`. Ties go to the earlier in `order`.
    pub(crate) fn leader(
        &self,
        test: &Arc<str>,
        class: QueryClass,
        order: &[SolverKind],
    ) -> SolverKind {
        let totals = if let Some(scores) = self.pairs.get(&(Arc::clone(test), class)) {
            scores.clone()
        } else {
            let mut totals = BTreeMap::new();
            for ((_, other), scores) in &self.pairs {
                if *other == class {
                    for (&kind, &score) in scores {
                        *totals.entry(kind).or_insert(0.0) += score;
                    }
                }
            }
            totals
        };
        let mut best: Option<(SolverKind, f64)> = None;
        for &kind in order {
            let score = totals.get(&kind).copied().unwrap_or(0.0);
            if best.is_none_or(|(_, top)| score > top) {
                best = Some((kind, score));
            }
        }
        best.map_or(SolverKind::Bitwuzla, |(kind, _)| kind)
    }

    /// Credits `winner`, which answered sat or unsat after `took`, with the time each other
    /// solver ran beyond that without answering, given in `others`: until it answered
    /// unknown, failed or was stopped. One that ran less proves nothing: it may have
    /// started later.
    pub(crate) fn decided(
        &mut self,
        test: &Arc<str>,
        class: QueryClass,
        winner: SolverKind,
        took: Duration,
        others: &[Duration],
    ) {
        let scores = self.pairs.entry((Arc::clone(test), class)).or_default();
        for score in scores.values_mut() {
            *score *= DECAY;
        }
        let saved: f64 = others
            .iter()
            .map(|ran| ran.saturating_sub(took).as_secs_f64())
            .sum();
        *scores.entry(winner).or_insert(0.0) += saved;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ORDER: [SolverKind; 3] = [SolverKind::Bitwuzla, SolverKind::Cvc5, SolverKind::Yices];
    const LINEAR: QueryClass = QueryClass {
        nonlinear: false,
        bitwise: false,
        arrays: false,
        functions: false,
    };
    const BITWISE: QueryClass = QueryClass {
        bitwise: true,
        ..LINEAR
    };

    fn ms(ms: u64) -> Duration {
        Duration::from_millis(ms)
    }

    #[test]
    fn with_no_races_the_first_solver_leads() {
        let scores = Scores::default();
        let test: Arc<str> = "t".into();
        assert_eq!(scores.leader(&test, LINEAR, &ORDER), SolverKind::Bitwuzla);
        assert_eq!(
            scores.leader(&test, LINEAR, &[SolverKind::Yices, SolverKind::Cvc5]),
            SolverKind::Yices
        );
    }

    #[test]
    fn the_winner_is_credited_with_the_time_the_others_ran_beyond_it() {
        let mut scores = Scores::default();
        let test: Arc<str> = "t".into();
        scores.decided(&test, LINEAR, SolverKind::Cvc5, ms(100), &[ms(2_100)]);
        let scored = &scores.pairs[&(Arc::clone(&test), LINEAR)];
        assert!((scored[&SolverKind::Cvc5] - 2.0).abs() < 1e-9, "{scored:?}");
        assert_eq!(scores.leader(&test, LINEAR, &ORDER), SolverKind::Cvc5);
    }

    #[test]
    fn a_solver_that_ran_less_than_the_winner_proves_nothing() {
        let mut scores = Scores::default();
        let test: Arc<str> = "t".into();
        scores.decided(&test, LINEAR, SolverKind::Cvc5, ms(500), &[ms(300)]);
        let scored = &scores.pairs[&(Arc::clone(&test), LINEAR)];
        assert!(scored[&SolverKind::Cvc5].abs() < 1e-9, "{scored:?}");
        // A tie at 0 keeps the configured order.
        assert_eq!(scores.leader(&test, LINEAR, &ORDER), SolverKind::Bitwuzla);
    }

    #[test]
    fn scores_fade_at_each_decided_race() {
        let mut scores = Scores::default();
        let test: Arc<str> = "t".into();
        scores.decided(&test, LINEAR, SolverKind::Cvc5, ms(0), &[ms(1_000)]);
        scores.decided(&test, LINEAR, SolverKind::Yices, ms(0), &[ms(950)]);
        // Cvc5's 1.0 faded to 0.9, below Yices's 0.95.
        assert_eq!(scores.leader(&test, LINEAR, &ORDER), SolverKind::Yices);
        scores.decided(&test, LINEAR, SolverKind::Bitwuzla, ms(0), &[]);
        let scored = &scores.pairs[&(Arc::clone(&test), LINEAR)];
        assert!(
            (scored[&SolverKind::Cvc5] - 0.81).abs() < 1e-9,
            "{scored:?}"
        );
        assert!(
            (scored[&SolverKind::Yices] - 0.855).abs() < 1e-9,
            "{scored:?}"
        );
    }

    #[test]
    fn a_new_test_follows_the_class_across_other_tests() {
        let mut scores = Scores::default();
        let (a, b, c): (Arc<str>, Arc<str>, Arc<str>) = ("a".into(), "b".into(), "c".into());
        scores.decided(&a, BITWISE, SolverKind::Yices, ms(0), &[ms(1_000)]);
        scores.decided(&b, BITWISE, SolverKind::Cvc5, ms(0), &[ms(400)]);
        scores.decided(&b, LINEAR, SolverKind::Cvc5, ms(0), &[ms(9_000)]);
        assert_eq!(scores.leader(&c, BITWISE, &ORDER), SolverKind::Yices);
        assert_eq!(scores.leader(&c, LINEAR, &ORDER), SolverKind::Cvc5);
        // A test with races of its own goes by them alone.
        assert_eq!(scores.leader(&b, BITWISE, &ORDER), SolverKind::Cvc5);
    }
}
