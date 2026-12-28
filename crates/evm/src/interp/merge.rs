//! Merging the states one transaction's paths leave when they hold the same expressions and
//! differ only in their constraints: one state whose constraints are those they share and
//! one disjunction of the rest, so it holds exactly the concrete states they do.
//!
//! The states must hold the same expressions, not the same up to renaming: the paths of one
//! transaction share its input variables and those of the calls a host offers, so a model of the
//! disjunction gives inputs that reach one of the paths, and a replay of those inputs follows
//! it. Renaming one state's variables onto another's would break that link.
//!
//! A state that is another with some of those variables fixed to constants merges too,
//! into the other: under its own constraints the other's expressions take its values.

use std::collections::hash_map::Entry;

use ouroboros_branch::Budget;
use ouroboros_expr::{ExprId, ExprPool, Node, SortError};
use rustc_hash::FxHashMap;

use super::State;

impl State {
    /// Whether `self` and `other` can be merged: they hold the same expressions, with
    /// storage written back to how it started counting as never written, and made the same
    /// `create*` choices and nested panics, which a replay and a host read.
    pub fn mergeable(&self, other: &Self) -> bool {
        self.created == other.created
            && self.nested_panics == other.nested_panics
            && self.literal_shape().same_as(&other.literal_shape())
    }

    /// Whether `general` holds every concrete state `self` holds, a sibling of it: `self`'s
    /// constraints equate some variables with constants, and under them `general`'s
    /// expressions take `self`'s values. Then `general` with the disjunction of their
    /// constraints holds both. A sibling whose guard returned early when an input was 0,
    /// where the other side wrote what the slot already held at 0, is the usual case.
    ///
    /// First with those constants in place, where both must hold the same; else, as when
    /// the other side's write is at a symbolic key, by [`State::unchanged_from`]: the
    /// branch checker proves within `budget` that under `self`'s constraints no slot or
    /// balance either wrote reads differently. `false` when neither shows it.
    pub fn instance_of(
        &self,
        pool: &mut ExprPool,
        general: &Self,
        budget: Budget,
    ) -> Result<bool, SortError> {
        if self.created != general.created || self.nested_panics != general.nested_panics {
            return Ok(false);
        }
        let pins = pool.constant_vars(&self.constraints)?;
        if pins.is_empty() {
            return Ok(false);
        }
        let (mine, theirs) = (
            self.with_pins(pool, &pins)?,
            general.with_pins(pool, &pins)?,
        );
        if mine.literal_shape().same_as(&theirs.literal_shape()) {
            return Ok(true);
        }
        let assumed = Self {
            constraints: self.constraints.clone(),
            witness: self.witness.clone(),
            verified: self.verified,
            ..general.clone()
        };
        Ok(assumed.unchanged_from(pool, self, budget))
    }

    /// This state merged with `others`, each [`State::mergeable`] with it or a
    /// [`State::instance_of`] it: the constraints
    /// every one of them has, then the disjunction of what each has besides, shortened by
    /// `disjoin`. The witness stays this state's, which satisfies its own side of the
    /// disjunction.
    pub fn merged(mut self, pool: &mut ExprPool, others: &[Self]) -> Result<Self, SortError> {
        if others.is_empty() {
            return Ok(self);
        }
        let common: Vec<_> = self
            .constraints
            .iter()
            .copied()
            .filter(|constraint| {
                others
                    .iter()
                    .all(|other| other.constraints.contains(constraint))
            })
            .collect();
        let members = std::iter::once(&self)
            .chain(others)
            .map(|state| {
                state
                    .constraints
                    .iter()
                    .copied()
                    .filter(|constraint| !common.contains(constraint))
                    .collect()
            })
            .collect();
        let any = disjoin(pool, members)?;
        self.constraints = common;
        if pool.bool_value(any) != Some(true) {
            self.constraints.push(any);
        }
        self.verified = 0;
        Ok(self)
    }
}

/// The disjunction of `members`, each a conjunction of its constraints, shortened to a
/// fixpoint, as hevm's `simplifyDisjunction` does pairwise:
/// - Resolution: `p ∧ R` and `¬p ∧ R` are `R`. Each member is a sorted set, and each set
///   less one literal is a key, so the two meet in one bucket of a hash table and a pass
///   finds every such pair in time linear in the literals.
/// - Subsumption: a member that has all of another's literals adds nothing to it. An empty
///   member is true, and so is the disjunction.
///
/// Resolution often leaves a member another one subsumes, and subsumption a pair to resolve,
/// as `(p ∧ q) ∨ (p ∧ ¬q) ∨ ¬p` is `p ∨ ¬p` and then true.
pub(crate) fn disjoin(pool: &mut ExprPool, members: Vec<Vec<ExprId>>) -> Result<ExprId, SortError> {
    let mut members: Vec<Vec<ExprId>> = members
        .into_iter()
        .map(|mut member| {
            member.sort_unstable();
            member.dedup();
            member
        })
        .collect();
    while resolve(pool, &mut members) | subsume(&mut members) {}
    let mut any = pool.bool_const(false);
    for member in &members {
        let mut all = pool.bool_const(true);
        for &literal in member {
            all = pool.and(all, literal)?;
        }
        any = pool.or(any, all)?;
    }
    Ok(any)
}

/// One pass of [`disjoin`]'s resolution: each member that meets an earlier one on a key,
/// with the opposite sign on the literal left out, is removed, and the earlier one becomes
/// the key. Whether any were. A member rewritten so resolves no more in this pass: its
/// other keys in the table name literals it no longer has.
fn resolve(pool: &ExprPool, members: &mut Vec<Vec<ExprId>>) -> bool {
    let atom = |literal: ExprId| {
        if let Node::Not(atom) = *pool.node(literal) {
            (atom, false)
        } else {
            (literal, true)
        }
    };
    let mut seen: FxHashMap<(Vec<ExprId>, ExprId), (usize, bool)> = FxHashMap::default();
    // Each member removed or rewritten this pass.
    let mut touched = vec![false; members.len()];
    let mut gone = vec![false; members.len()];
    let mut resolved = false;
    for index in 0..members.len() {
        let Some(member) = members.get(index) else {
            break;
        };
        for (at, &literal) in member.iter().enumerate() {
            let (atom, sign) = atom(literal);
            let mut rest = member.clone();
            rest.remove(at);
            match seen.entry((rest, atom)) {
                Entry::Vacant(slot) => {
                    slot.insert((index, sign));
                }
                Entry::Occupied(slot) => {
                    let &(other, other_sign) = slot.get();
                    if other_sign == sign || touched.get(other) != Some(&false) {
                        continue;
                    }
                    let (key, _) = slot.remove_entry();
                    if let Some(kept) = members.get_mut(other) {
                        *kept = key.0;
                    }
                    for member in [other, index] {
                        if let Some(flag) = touched.get_mut(member) {
                            *flag = true;
                        }
                    }
                    if let Some(flag) = gone.get_mut(index) {
                        *flag = true;
                    }
                    resolved = true;
                    break;
                }
            }
        }
    }
    let mut flags = gone.into_iter();
    members.retain(|_| flags.next() == Some(false));
    resolved
}

/// One pass of [`disjoin`]'s subsumption: drops each member that holds all the literals of
/// one kept before it, shortest first, keeping the members' order. Whether any was dropped.
fn subsume(members: &mut Vec<Vec<ExprId>>) -> bool {
    let mut by_length: Vec<usize> = (0..members.len()).collect();
    by_length.sort_by_key(|&index| members.get(index).map_or(0, Vec::len));
    let mut kept: Vec<usize> = Vec::with_capacity(members.len());
    let mut gone = vec![false; members.len()];
    for index in by_length {
        let Some(member) = members.get(index) else {
            continue;
        };
        let covered = kept.iter().any(|&smaller| {
            members
                .get(smaller)
                .is_some_and(|smaller| is_subset(smaller, member))
        });
        if covered {
            if let Some(flag) = gone.get_mut(index) {
                *flag = true;
            }
        } else {
            kept.push(index);
        }
    }
    let dropped = gone.contains(&true);
    let mut flags = gone.into_iter();
    members.retain(|_| flags.next() == Some(false));
    dropped
}

/// Whether every literal of the sorted set `small` is in the sorted set `large`.
fn is_subset(small: &[ExprId], large: &[ExprId]) -> bool {
    let mut large = large.iter();
    small
        .iter()
        .all(|literal| large.by_ref().any(|other| other == literal))
}

#[cfg(test)]
mod tests {
    use super::*;

    use ouroboros_expr::{Sort, Width};

    #[test]
    fn disjoin_resolves_and_subsumes_to_a_fixpoint() {
        let mut pool = ExprPool::new();
        let mut flag = |name: &str| {
            let x = pool.var(name, Sort::BitVec(Width::WORD)).unwrap();
            let zero = pool.word(alloy_primitives::U256::ZERO);
            pool.eq(x, zero).unwrap()
        };
        let (p, q, r) = (flag("p"), flag("q"), flag("r"));
        let not = |pool: &mut ExprPool, a| pool.not(a).unwrap();
        let (not_p, not_q) = (not(&mut pool, p), not(&mut pool, q));
        // (p ∧ q) ∨ (p ∧ ¬q) ∨ ¬p: p, then true.
        let all = disjoin(&mut pool, vec![vec![p, q], vec![not_q, p], vec![not_p]]).unwrap();
        assert_eq!(pool.bool_value(all), Some(true));
        // (p ∧ q ∧ r) ∨ (p ∧ ¬q ∧ r) ∨ (p ∧ r ∧ q): p ∧ r.
        let pr = disjoin(
            &mut pool,
            vec![vec![p, q, r], vec![r, not_q, p], vec![p, r, q]],
        )
        .unwrap();
        assert_eq!(pr, pool.and(p, r).unwrap());
        // (p ∧ q) ∨ p ∨ (¬q ∧ r): p ∨ (¬q ∧ r), in the members' order.
        let kept = disjoin(&mut pool, vec![vec![p, q], vec![p], vec![not_q, r]]).unwrap();
        let other = pool.and(not_q, r).unwrap();
        assert_eq!(kept, pool.or(p, other).unwrap());
        // (p ∧ q) ∨ (¬p ∧ q) ∨ (p ∧ ¬q): q from the first two, and the third must not
        // resolve against the first's old literals, which would leave p alone.
        let q_or = disjoin(&mut pool, vec![vec![p, q], vec![not_p, q], vec![p, not_q]]).unwrap();
        let p_not_q = pool.and(p, not_q).unwrap();
        assert_eq!(q_or, pool.or(q, p_not_q).unwrap());
        // Nothing to shorten: p ∨ q.
        let plain = disjoin(&mut pool, vec![vec![p], vec![q]]).unwrap();
        assert_eq!(plain, pool.or(p, q).unwrap());
    }
}
