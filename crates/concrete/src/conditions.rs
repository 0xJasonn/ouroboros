//! Branch distance (Korel's, as AFL++'s and libFuzzer's comparison feedback use it): for each
//! comparison a call makes, how far its operands are from the outcome it didn't have; per
//! comparison site, the outcomes calls have had and, while one is still missing, the least
//! distance to it a kept call came. A call that comes strictly closer to a missing outcome
//! than any kept call did is worth keeping though it covers nothing new: from it, small
//! changes to its arguments climb the rest of the way, as to an equality with a value no
//! dictionary holds.
//!
//! A site is a comparison's pc in its program (forge-std assertions are compared at the call
//! to the cheat). Both outcomes had, it is done with. Sites live in flat arrays: per program
//! the site at each pc, then the sites by index.

use alloy_primitives::U256;
use ouroboros_evm::Relation;

use crate::Condition;
use crate::origin::Cmp;

/// No site at a pc.
const NO_SITE: u32 = u32::MAX;

/// The most sites [`Conditions`] tracks; comparisons at others are not scored.
const MAX_SITES: usize = 1 << 16;

/// The highest pc a site may have: past any deployed code, even with the size limit off.
const MAX_PC: u32 = 1 << 20;

/// Coming closer counts only if, closing the gap at the rate it just did, this many more
/// calls would reach the outcome, as in the symbolic engine's invariant search: every
/// checked `x += 1` compares `x` with the largest word, and each call comes 1 closer to it
/// out of about 2^256, as a counter toward a cap of 2^200 does.
const MAX_STEPS: u64 = 64;

/// The outcome of the comparison `kind` of `a` and `b`, and its distance to the other one
/// ([`Relation::distance`], as the symbolic engine's invariant search measures it): for
/// an unequal `EQ`, `a - b` or `b - a` wrapping, the shorter way round, and 1 for an equal
/// one; for `a < b`, `b - a` when it holds and `a - b + 1` (at most the
/// largest word) when it doesn't; signed ones compare as unsigned with the sign bits
/// flipped. `None` for a `SUB`, which has no outcome.
pub fn distance(kind: Cmp, a: U256, b: U256) -> Option<(bool, U256)> {
    match kind {
        Cmp::Eq => Some(Relation::Eq.distance(a, b)),
        Cmp::Lt => Some(Relation::Lt.distance(a, b)),
        Cmp::Gt => Some(Relation::Lt.distance(b, a)),
        Cmp::Slt => Some(Relation::Slt.distance(a, b)),
        Cmp::Sgt => Some(Relation::Slt.distance(b, a)),
        Cmp::Sub => None,
    }
}

/// A comparison site: what it compares, the outcomes calls have had there (bit 1 true, bit
/// 0 false), and the least distance to a missing one a kept call came (the largest word
/// until one did).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Site {
    pub kind: Cmp,
    outcomes: u8,
    pub closest: U256,
}

impl Site {
    /// Whether a call has had `outcome` here.
    pub fn had(&self, outcome: bool) -> bool {
        self.outcomes & bit(outcome) != 0
    }

    /// Whether calls have had both outcomes: nothing is left to come closer to.
    pub fn done(&self) -> bool {
        self.outcomes == 0b11
    }
}

fn bit(outcome: bool) -> u8 {
    1 << u8::from(outcome)
}

/// The comparison sites of the programs a campaign has run, what calls had there, and the
/// closest kept calls came to what they didn't.
#[derive(Clone, Debug, Default)]
pub struct Conditions {
    /// By program, the site at each pc, [`NO_SITE`] else; as long as its last site's pc.
    by_pc: Vec<Vec<u32>>,
    sites: Vec<Site>,
    /// The sites whose `closest` the calls since [`Conditions::start`] lowered, with what it
    /// was: what [`Conditions::undo`] puts back.
    lowered: Vec<(u32, U256)>,
}

impl Conditions {
    /// The site at `pc` of `program`, if it has one.
    pub fn site(&self, program: u32, pc: u32) -> Option<&Site> {
        let at = *self.by_pc.get(program as usize)?.get(pc as usize)?;
        self.sites.get(at as usize)
    }

    /// How many sites have been met.
    pub fn len(&self) -> usize {
        self.sites.len()
    }

    /// Whether no site has been met.
    pub fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    /// How many sites calls have had both outcomes at.
    pub fn done(&self) -> usize {
        self.sites.iter().filter(|site| site.done()).count()
    }

    /// A new call begins: what it lowers is all [`Conditions::undo`] puts back.
    pub fn start(&mut self) {
        self.lowered.clear();
    }

    /// Puts back what the calls since [`Conditions::start`] lowered, as for a call whose
    /// state isn't kept. The outcomes they had stay: a call had them, kept or not.
    pub fn undo(&mut self) {
        while let Some((at, closest)) = self.lowered.pop() {
            if let Some(site) = self.sites.get_mut(at as usize) {
                site.closest = closest;
            }
        }
    }

    /// Notes `condition`, run in `program`: its outcome, and if `scored` (the call's state
    /// may be kept) whether it came strictly closer than any kept call to an outcome no call
    /// had, at a rate that would reach it within `MAX_STEPS` calls, or had that outcome.
    /// The first meeting with a site sets its distance without counting, as a path is new
    /// before it is close.
    pub fn see(&mut self, program: u32, condition: &Condition, scored: bool) -> bool {
        if condition.kind == Cmp::Sub {
            return false;
        }
        let Some(at) = self.at(program, condition.pc, condition.kind) else {
            return false;
        };
        let Some(site) = self.sites.get_mut(at as usize) else {
            return false;
        };
        // Most sites a long campaign meets are done: they cost a lookup, not a distance.
        if site.done() {
            return false;
        }
        let Some((outcome, distance)) = distance(condition.kind, condition.a, condition.b) else {
            return false;
        };
        if site.outcomes == 0 {
            site.outcomes = bit(outcome);
            if scored {
                self.lowered.push((at, site.closest));
                site.closest = distance;
            }
            return false;
        }
        if !site.had(outcome) {
            site.outcomes |= bit(outcome);
            return scored;
        }
        // Only a call that counts lowers the distance: one that doesn't may not be kept, and
        // the calls after it are measured against what a kept one reached.
        if scored
            && distance < site.closest
            && distance.div_ceil(site.closest - distance) <= U256::from(MAX_STEPS)
        {
            self.lowered.push((at, site.closest));
            site.closest = distance;
            return true;
        }
        false
    }

    /// The index of the site at `pc` of `program`, made for a comparison `kind` if there is
    /// none; `None` past [`MAX_PC`] or [`MAX_SITES`].
    fn at(&mut self, program: u32, pc: u32, kind: Cmp) -> Option<u32> {
        if pc > MAX_PC {
            return None;
        }
        let program = program as usize;
        if self.by_pc.len() <= program {
            self.by_pc.resize_with(program + 1, Vec::new);
        }
        let by_pc = self.by_pc.get_mut(program)?;
        let pc = pc as usize;
        if by_pc.len() <= pc {
            by_pc.resize(pc + 1, NO_SITE);
        }
        let slot = by_pc.get_mut(pc)?;
        if *slot == NO_SITE {
            if self.sites.len() >= MAX_SITES {
                return None;
            }
            *slot = u32::try_from(self.sites.len()).ok()?;
            self.sites.push(Site {
                kind,
                outcomes: 0,
                closest: U256::MAX,
            });
        }
        Some(*slot)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloy_primitives::Address;

    fn word(n: u64) -> U256 {
        U256::from(n)
    }

    fn cond(pc: u32, kind: Cmp, a: U256, b: U256) -> Condition {
        Condition {
            address: Address::ZERO,
            pc,
            kind,
            a,
            b,
        }
    }

    /// Equality: unequal words are their difference from it the shorter way round the word,
    /// as a wrapping step moves an operand, equal ones one change from leaving it, whichever
    /// operand is larger.
    #[test]
    fn equality_is_as_far_as_the_operands_differ() {
        assert_eq!(distance(Cmp::Eq, word(7), word(7)), Some((true, U256::ONE)));
        assert_eq!(distance(Cmp::Eq, word(3), word(10)), Some((false, word(7))));
        assert_eq!(distance(Cmp::Eq, word(10), word(3)), Some((false, word(7))));
        assert_eq!(
            distance(Cmp::Eq, U256::ZERO, U256::MAX),
            Some((false, U256::ONE))
        );
        // -1 and 1, as a signed `x == -1` sees them.
        assert_eq!(
            distance(Cmp::Eq, U256::MAX, U256::ONE),
            Some((false, word(2)))
        );
        let half = U256::ONE << 255;
        assert_eq!(distance(Cmp::Eq, U256::ZERO, half), Some((false, half)));
        assert_eq!(distance(Cmp::Eq, half, U256::ZERO), Some((false, half)));
        assert_eq!(
            distance(Cmp::Eq, U256::ZERO, half + U256::ONE),
            Some((false, half - U256::ONE))
        );
        assert_eq!(
            distance(Cmp::Eq, U256::ZERO, U256::ZERO),
            Some((true, U256::ONE))
        );
    }

    /// Ordering: holding, the gap to the other operand; failing, one past it, which at the
    /// extremes stops at the largest word.
    #[test]
    fn an_ordering_is_one_past_the_gap_when_it_fails() {
        assert_eq!(distance(Cmp::Lt, word(3), word(10)), Some((true, word(7))));
        assert_eq!(distance(Cmp::Lt, word(10), word(3)), Some((false, word(8))));
        assert_eq!(
            distance(Cmp::Lt, word(5), word(5)),
            Some((false, U256::ONE))
        );
        assert_eq!(
            distance(Cmp::Lt, U256::ZERO, U256::MAX),
            Some((true, U256::MAX))
        );
        assert_eq!(
            distance(Cmp::Lt, U256::MAX, U256::ZERO),
            Some((false, U256::MAX))
        );
        assert_eq!(distance(Cmp::Gt, word(10), word(3)), Some((true, word(7))));
        assert_eq!(distance(Cmp::Gt, word(3), word(10)), Some((false, word(8))));
        assert_eq!(
            distance(Cmp::Gt, U256::ZERO, U256::ZERO),
            Some((false, U256::ONE))
        );
        assert_eq!(
            distance(Cmp::Gt, U256::MAX, U256::ZERO),
            Some((true, U256::MAX))
        );
    }

    /// Signed: -1 is just below 0, the least word far below the greatest, and the unsigned
    /// order of the same words doesn't count.
    #[test]
    fn a_signed_ordering_measures_across_zero() {
        let minus_one = U256::MAX;
        let min = U256::ONE << 255;
        let max = min - U256::ONE;
        assert_eq!(
            distance(Cmp::Slt, minus_one, U256::ZERO),
            Some((true, U256::ONE))
        );
        assert_eq!(
            distance(Cmp::Slt, U256::ZERO, minus_one),
            Some((false, word(2)))
        );
        assert_eq!(distance(Cmp::Slt, min, max), Some((true, U256::MAX)));
        assert_eq!(distance(Cmp::Slt, max, min), Some((false, U256::MAX)));
        assert_eq!(distance(Cmp::Slt, min, min), Some((false, U256::ONE)));
        assert_eq!(
            distance(Cmp::Sgt, U256::ZERO, minus_one),
            Some((true, U256::ONE))
        );
        assert_eq!(distance(Cmp::Sgt, min, max), Some((false, U256::MAX)));
        assert_eq!(distance(Cmp::Sgt, max, min), Some((true, U256::MAX)));
        assert_eq!(distance(Cmp::Sub, word(1), word(2)), None);
    }

    /// A call counts when it comes strictly closer to the outcome no call had, or has it;
    /// then the site is done.
    #[test]
    fn a_site_counts_strictly_closer_calls_until_both_outcomes_are_had() {
        let mut conditions = Conditions::default();
        let target = word(1000);
        let at = |x: u64| cond(8, Cmp::Eq, word(x), target);
        assert!(!conditions.see(0, &at(10), true), "first meeting sets it");
        assert_eq!(
            conditions.site(0, 8).map(|site| site.closest),
            Some(word(990))
        );
        assert!(!conditions.see(0, &at(10), true), "as close is not closer");
        assert!(!conditions.see(0, &at(1), true));
        assert!(conditions.see(0, &at(500), true));
        assert!(conditions.see(0, &at(1003), true));
        assert_eq!(
            conditions.site(0, 8).map(|site| site.closest),
            Some(word(3))
        );
        assert!(
            !conditions.see(0, &at(999), false),
            "unscored calls don't lower it"
        );
        assert_eq!(
            conditions.site(0, 8).map(|site| site.closest),
            Some(word(3))
        );
        assert!(conditions.see(0, &at(1000), true), "the missing outcome");
        assert!(conditions.site(0, 8).is_some_and(Site::done));
        assert!(!conditions.see(0, &at(5), true), "a done site never counts");
        assert_eq!(conditions.done(), 1);
        assert!(conditions.site(1, 8).is_none(), "sites are per program");
        assert!(conditions.site(0, 9).is_none());
    }

    /// Coming closer at a rate that would take more than [`MAX_STEPS`] calls to arrive
    /// doesn't count, nor lower the distance: a counter crawling toward a far cap. A crawl
    /// counts once its gap from the last count is wide enough.
    #[test]
    fn a_crawl_toward_a_far_outcome_does_not_count() {
        let mut conditions = Conditions::default();
        let cap = U256::ONE << 200;
        let at = |x: u64| cond(2, Cmp::Lt, word(x), cap);
        conditions.see(0, &at(0), true);
        assert!(!conditions.see(0, &at(1), true));
        assert!(!conditions.see(0, &at(2), true));
        assert_eq!(conditions.site(0, 2).map(|site| site.closest), Some(cap));
        let near = |x: u64| cond(3, Cmp::Lt, word(x), word(1000));
        conditions.see(0, &near(0), true);
        assert!(!conditions.see(0, &near(15), true), "985 left at 15 a call");
        assert_eq!(
            conditions.site(0, 3).map(|site| site.closest),
            Some(word(1000))
        );
        assert!(conditions.see(0, &near(16), true), "984 left at 16 a call");
    }

    /// An unscored call's outcome counts as had, so a later scored one with it adds nothing.
    #[test]
    fn an_unscored_call_has_outcomes_but_comes_no_closer() {
        let mut conditions = Conditions::default();
        assert!(!conditions.see(0, &cond(4, Cmp::Lt, word(10), word(3)), false));
        assert!(!conditions.see(0, &cond(4, Cmp::Lt, word(1), word(3)), false));
        assert!(conditions.site(0, 4).is_some_and(Site::done));
        assert!(!conditions.see(0, &cond(5, Cmp::Lt, word(10), word(3)), false));
        assert_eq!(
            conditions.site(0, 5).map(|site| site.closest),
            Some(U256::MAX)
        );
        assert!(
            conditions.see(0, &cond(5, Cmp::Lt, word(9), word(3)), true),
            "the first scored call is closer than none"
        );
    }

    /// Undoing puts back the distances the calls since the start lowered, in order, but not
    /// the outcomes they had.
    #[test]
    fn undo_puts_back_what_the_last_calls_lowered() {
        let mut conditions = Conditions::default();
        let at = |pc: u32, x: u64| cond(pc, Cmp::Eq, word(x), word(100));
        conditions.see(0, &at(1, 0), true);
        conditions.see(0, &at(2, 0), true);
        conditions.start();
        assert!(conditions.see(0, &at(1, 50), true));
        assert!(conditions.see(0, &at(1, 90), true));
        assert!(conditions.see(0, &at(2, 100), true));
        conditions.undo();
        assert_eq!(
            conditions.site(0, 1).map(|site| site.closest),
            Some(word(100))
        );
        assert!(conditions.site(0, 2).is_some_and(Site::done));
        conditions.start();
        assert!(conditions.see(0, &at(1, 60), true));
        conditions.start();
        conditions.undo();
        assert_eq!(
            conditions.site(0, 1).map(|site| site.closest),
            Some(word(40))
        );
    }

    /// A pc past any code is no site, and a `SUB` is never one.
    #[test]
    fn far_pcs_and_subtractions_make_no_site() {
        let mut conditions = Conditions::default();
        assert!(!conditions.see(0, &cond(u32::MAX, Cmp::Eq, word(1), word(2)), true));
        assert!(!conditions.see(0, &cond(3, Cmp::Sub, word(1), word(2)), true));
        assert!(conditions.is_empty());
    }
}
