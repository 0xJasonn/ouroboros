//! What a fuzz campaign records for `--corpus` ([`crate::runner::corpus`]) and the path
//! report ([`super::paths`]): by state, what made it; by name the director gave a call,
//! whether it reverted; by path, the sources whose calls ran it. At the campaign's end, from
//! these: the sequence of each state chains start from, and each reached path's sources and
//! shortest kept sequence. Recorded only when the run
//! writes them, and read by nothing the campaign decides, so neither changes a call.

use std::collections::BTreeMap;

use fixedbitset::FixedBitSet;
use ouroboros_concrete::{Coverage, PathId, State, Tree};
use ouroboros_evm::abi;
use rustc_hash::FxHashMap;

use super::directed::Director;
use super::paths::RanBy;
use super::{Callee, Step};
use crate::harness;
use crate::runner::corpus::{self, Made};

/// What a campaign records beside its tree for the corpus.
pub(super) struct Kept {
    corpus: bool,
    paths: bool,
    /// By state index, what made it; `None` at the root and a wait.
    made: Vec<Option<Made>>,
    /// By the name [`Director::reached`] gave a call, whether it reverted.
    reverted: FixedBitSet,
    /// By code, function and id, the sources whose calls ran the path.
    sources: FxHashMap<(u32, u32, u64), Vec<&'static str>>,
}

impl Kept {
    /// Records what the corpus needs only with `corpus`, and what the path report needs only
    /// with `paths`.
    pub(super) fn new(corpus: bool, paths: bool) -> Self {
        Self {
            corpus,
            paths,
            made: Vec::new(),
            reverted: FixedBitSet::new(),
            sources: FxHashMap::default(),
        }
    }

    /// Records that a call from `source` ran the paths `coverage` holds for the last call,
    /// before [`Director::reached`] takes them.
    pub(super) fn ran(&mut self, coverage: &Coverage, source: &'static str) {
        if !self.paths {
            return;
        }
        for key in coverage.last_paths() {
            let sources = self.sources.entry(key).or_default();
            if !sources.contains(&source) {
                sources.push(source);
            }
        }
    }

    /// Records that a call from `source` made `state`, `None` for a wait, over what an
    /// evicted state at its index had.
    pub(super) fn made(&mut self, state: State, source: Option<&'static str>) {
        if !self.corpus {
            return;
        }
        let at = state.index();
        if at >= self.made.len() {
            self.made.resize(at + 1, None);
        }
        if let Some(slot) = self.made.get_mut(at) {
            *slot = source.map(|source| Made {
                source,
                added: [0; 3],
            });
        }
    }

    /// Records the paths, slots and values new to the campaign that the call that made
    /// `state` found.
    pub(super) fn added(&mut self, state: State, added: [usize; 3]) {
        if let Some(Some(made)) = self.made.get_mut(state.index()) {
            made.added = added;
        }
    }

    /// Records whether the call [`Director::reached`] kept under `name`, if it kept it,
    /// `reverted`.
    pub(super) fn named(&mut self, name: Option<u32>, reverted: bool) {
        if !self.paths {
            return;
        }
        let Some(name) = name.map(|name| name as usize) else {
            return;
        };
        self.reverted.grow(name + 1);
        self.reverted.set(name, reverted);
    }

    /// Records for `--corpus`, as `contract`'s from `worker` under `--jobs`, each state of
    /// `tree` but the root that `pickable` marks, with the calls `made` says made it, shown
    /// as `callees` name them.
    pub(super) fn record(
        &self,
        (contract, worker): (&str, Option<usize>),
        (tree, made, pickable): (&Tree, &[Option<Step>], &FixedBitSet),
        callees: &[Callee<'_>],
    ) {
        if !self.corpus {
            return;
        }
        let mut entries = Vec::new();
        for index in pickable.ones() {
            let Some(state) = tree.state(index).filter(|&state| state != State::ROOT) else {
                continue;
            };
            let calls: Vec<corpus::Call> = steps(tree, made, state)
                .into_iter()
                .map(|step| call(step, callees))
                .collect();
            let parent = ancestors(tree, state)
                .skip(1)
                .find(|&state| state == State::ROOT || pickable.contains(state.index()))
                .map(State::index);
            entries.push(corpus::Entry {
                state: index,
                worker,
                parent,
                depth: calls.len(),
                calls,
                made: self.made.get(index).copied().flatten(),
            });
        }
        corpus::record(contract, entries, 0);
    }

    /// By code, function and id, each path a call `director` keeps ran, with the sources whose
    /// calls ran it and the shortest sequence that ran it: the calls `made` says made a state of `tree` such a call ran
    /// from, then that call. Calls from a state the tree no longer holds are left out. Empty
    /// unless the path report is written.
    pub(super) fn reached(
        &self,
        (coverage, director): (&Coverage, &Director),
        (tree, made): (&Tree, &[Option<Step>]),
        callees: &[Callee<'_>],
    ) -> BTreeMap<PathId, RanBy> {
        let mut out: BTreeMap<PathId, RanBy> = BTreeMap::new();
        if !self.paths {
            return out;
        }
        // By state index, how many calls made it, once counted.
        let mut lengths: Vec<Option<usize>> = Vec::new();
        for (key, runs) in coverage.reaching() {
            let best = runs
                .iter()
                .filter_map(|&(number, name)| {
                    let (step, state, serial) = director.rerun(name)?;
                    let state = *state;
                    (state.index() == number as usize && tree.serial(state) == Some(*serial))
                        .then(|| (calls_to(tree, made, &mut lengths, state), name, step, state))
                })
                .min_by_key(|&(length, name, _, state)| (length, state, name));
            let ran_by = out.entry(key).or_default();
            if let Some(sources) = self.sources.get(&key) {
                ran_by.sources.clone_from(sources);
            }
            let Some((length, name, step, state)) = best else {
                continue;
            };
            if ran_by
                .shortest
                .as_ref()
                .is_some_and(|calls| calls.len() <= length + 1)
            {
                continue;
            }
            let mut calls: Vec<corpus::Call> = steps(tree, made, state)
                .into_iter()
                .map(|step| call(step, callees))
                .collect();
            let mut last = call(step, callees);
            last.call.reverts = self.reverted.contains(name as usize);
            calls.push(last);
            ran_by.shortest = Some(calls);
        }
        out
    }
}

/// How many calls made `state` from the root, by state index in `lengths` once counted.
fn calls_to(
    tree: &Tree,
    made: &[Option<Step>],
    lengths: &mut Vec<Option<usize>>,
    state: State,
) -> usize {
    // The states up from `state` to the first counted, or to the root.
    let mut uncounted = Vec::new();
    let mut base = 0;
    for at in ancestors(tree, state) {
        if let Some(Some(length)) = lengths.get(at.index()) {
            base = *length;
            break;
        }
        uncounted.push(at);
    }
    for &at in uncounted.iter().rev() {
        base += usize::from(made.get(at.index()).is_some_and(Option::is_some));
        if lengths.len() <= at.index() {
            lengths.resize(at.index() + 1, None);
        }
        if let Some(slot) = lengths.get_mut(at.index()) {
            *slot = Some(base);
        }
    }
    base
}

/// `state` and its ancestors up to the root, the nearest first.
fn ancestors(tree: &Tree, state: State) -> impl Iterator<Item = State> + '_ {
    std::iter::successors(Some(state), |&state| tree.parent(state))
}

/// The calls that made `state` from the root, in order. A wait made none: its delay is the
/// next call's.
fn steps<'s>(tree: &Tree, made: &'s [Option<Step>], state: State) -> Vec<&'s Step> {
    let mut steps: Vec<&Step> = ancestors(tree, state)
        .filter_map(|state| made.get(state.index())?.as_ref())
        .collect();
    steps.reverse();
    steps
}

/// `step` as a corpus call, its arguments shown unless its callee is a raw call's.
fn call(step: &Step, callees: &[Callee<'_>]) -> corpus::Call {
    corpus::Call {
        call: step.call.clone(),
        abi: callees
            .get(step.callee)
            .filter(|callee| !harness::is_raw(callee.target.function))
            .map(|callee| {
                (
                    callee.target.function.signature(),
                    step.args.iter().map(abi::show).collect(),
                )
            }),
    }
}
