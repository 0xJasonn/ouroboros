//! Directed calls (`path-coverage-plan.md`, part 3): for a path no call ran, the closest
//! call's branch where it left the path, rerun to learn what its condition was made of
//! ([`Origins`]), and a change to that call for each origin the condition names: an argument
//! set to the word it was compared with (or one either side, for an ordering), a key the
//! mapping holds, the sender it was compared with, or a call that wrote the slot made first.

use alloy_dyn_abi::JsonAbiExt;
use alloy_primitives::{Address, B256, U256};
use fixedbitset::FixedBitSet;
use ouroboros_concrete::input::{self, Rng};
use ouroboros_concrete::track::Flip;
use ouroboros_concrete::{
    Coverage, Interp, MAX_FIELD, Node, Origins, Run, State, Tag, Trace, Tree, World,
};
use ouroboros_evm::abi::ArgValue;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::hash::Hash;

use super::dictionary;
use super::keys::{self, Keys, Mapping};
use super::{Callee, Step};
use crate::replay;

/// How many times a frontier gap's directed calls are tried before the campaign moves on.
pub(super) const STALL: u32 = 8;

/// The most writers kept for one slot or mapping, the newest: calls with other arguments
/// than the closest call's, as a second `createMarket` must have, come from other branches.
const MAX_WRITERS: usize = 4;

/// The most slots, and apart from them the most mappings, [`Writers`] keeps writers for: a
/// contract that writes a fresh slot on most calls, as a nonce bitmap does, would otherwise
/// hold a call for every call the campaign made.
const MAX_WRITTEN: usize = 4096;

/// The calls that changed each slot, with the value each wrote, and for each mapping the calls
/// that set an entry under a key one of their arguments held, with that leaf: each distinct
/// call once, the newest [`MAX_WRITERS`], for the newest [`MAX_WRITTEN`] slots and mappings.
/// Their states the campaign may have dropped since, so only the calls are kept.
#[derive(Default)]
pub(super) struct Writers {
    slots: Written<(Address, U256), U256>,
    mappings: Written<Mapping, usize>,
}

/// The writers of each key, with what each wrote, for the [`MAX_WRITTEN`] keys first written
/// most recently; `order` holds the keys oldest first, to drop the oldest.
struct Written<K, T> {
    writers: FxHashMap<K, Vec<(Step, T)>>,
    order: VecDeque<K>,
}

impl<K, T> Default for Written<K, T> {
    fn default() -> Self {
        Self {
            writers: FxHashMap::default(),
            order: VecDeque::new(),
        }
    }
}

impl<K: Copy + Eq + Hash, T> Written<K, T> {
    /// The writers of `key`, oldest first.
    fn get(&self, key: &K) -> Option<&Vec<(Step, T)>> {
        self.writers.get(key)
    }

    /// Adds `step`, which wrote `wrote` under `key`, unless a call with its calldata and
    /// sender is there, dropping the oldest writer past [`MAX_WRITERS`] and the oldest key
    /// past [`MAX_WRITTEN`].
    fn remember(&mut self, key: K, step: &Step, wrote: T) {
        let list = match self.writers.entry(key) {
            Entry::Occupied(list) => list.into_mut(),
            Entry::Vacant(vacant) => {
                let list = vacant.insert(Vec::new());
                self.order.push_back(key);
                list
            }
        };
        if list.iter().any(|(old, _)| {
            old.call.calldata == step.call.calldata && old.call.sender == step.call.sender
        }) {
            return;
        }
        if list.len() == MAX_WRITERS {
            list.remove(0);
        }
        list.push((step.clone(), wrote));
        if self.order.len() > MAX_WRITTEN
            && let Some(oldest) = self.order.pop_front()
        {
            self.writers.remove(&oldest);
        }
    }
}

impl Writers {
    /// Learns what `step`, a call that succeeded, wrote, from its `trace`.
    pub(super) fn learn(&mut self, step: &Step, trace: &Trace) {
        let lookups = keys::lookups(&step.args, &trace.pairs);
        for write in trace.writes.iter().filter(|write| write.new != write.old) {
            self.slots
                .remember((write.address, write.key), step, write.new);
            let entry = trace.pairs.iter().find(|pair| {
                pair.address == write.address
                    && pair.hash <= write.key
                    && write.key - pair.hash < U256::from(MAX_FIELD)
            });
            if let Some(pair) = entry
                && let Some(&(leaf, mapping)) = lookups
                    .iter()
                    .find(|&&(_, mapping)| mapping == (pair.address, pair.base))
            {
                self.mappings.remember(mapping, step, leaf);
            }
        }
    }
}

/// A change to the closest call: the calls to make in its place, in order.
pub(super) type Response = Vec<Step>;

/// What the campaign knows for [`respond`]: the keys each mapping holds an entry under, the
/// state the call runs in, the senders it may send from, the writers, the mappings the
/// call's function looked each argument up in, and the campaign's callees, to decode calldata
/// a response changed.
pub(super) struct Known<'a> {
    pub(super) keys: &'a Keys,
    pub(super) world: &'a World,
    pub(super) senders: &'a [Address],
    pub(super) writers: &'a Writers,
    pub(super) lookups: &'a [(usize, Mapping)],
    pub(super) callees: &'a [Callee<'a>],
}

/// What [`Director::refresh`] takes from the campaign: the keys each mapping holds an entry
/// under, the senders, the mappings each callee looked each argument up in, and the callees.
pub(super) struct Campaign<'c, 'a> {
    pub(super) keys: &'c Keys,
    pub(super) senders: &'c [Address],
    pub(super) looked_up: &'c [Vec<(usize, Mapping)>],
    pub(super) callees: &'c [Callee<'a>],
}

/// The responses to `cond`, a condition of `step`'s rerun recorded in `origins`.
pub(super) fn respond(
    origins: &Origins,
    cond: Tag,
    step: &Step,
    known: &Known<'_>,
) -> Vec<Response> {
    let mut out = Vec::new();
    match origins.node(peel(origins, cond)) {
        // The same word on both sides, as solc's cleanup checks compare: nothing flips it.
        Node::Compare { a, b, .. } if a == b => {}
        Node::Compare { a, b, values, .. } => {
            side(origins, a, Some(values), step, known, &mut out);
            side(
                origins,
                b,
                Some((values.1, values.0)),
                step,
                known,
                &mut out,
            );
        }
        Node::Unknown
        | Node::Const
        | Node::Calldata(_)
        | Node::Caller
        | Node::CallValue
        | Node::Origin
        | Node::This
        | Node::Timestamp
        | Node::Number
        | Node::SelfBalance
        | Node::Balance(_)
        | Node::Load { .. }
        | Node::Hash { .. }
        | Node::Returned { .. }
        | Node::Derived(_)
        | Node::Not(_) => side(origins, cond, None, step, known, &mut out),
    }
    out
}

/// `tag` without the `ISZERO`s and arithmetic with constants around it: what a branch on it
/// asks of the word inside.
fn peel(origins: &Origins, tag: Tag) -> Tag {
    match origins.node(tag) {
        Node::Not(inner) | Node::Derived(inner) => peel(origins, inner),
        Node::Unknown
        | Node::Const
        | Node::Calldata(_)
        | Node::Caller
        | Node::CallValue
        | Node::Origin
        | Node::This
        | Node::Timestamp
        | Node::Number
        | Node::SelfBalance
        | Node::Balance(_)
        | Node::Load { .. }
        | Node::Hash { .. }
        | Node::Returned { .. }
        | Node::Compare { .. } => tag,
    }
}

/// The responses for one operand, tagged `tag`, of a comparison: `values` holds the operand's
/// value and the other's. `None` for a branch on the operand itself.
fn side(
    origins: &Origins,
    tag: Tag,
    values: Option<(U256, U256)>,
    step: &Step,
    known: &Known<'_>,
    out: &mut Vec<Response>,
) {
    let other = values.map(|(_, other)| other);
    match origins.node(peel(origins, tag)) {
        Node::Calldata(offset) => {
            let Some(leaf) = leaf_at(step, offset) else {
                return;
            };
            let Some((own, word)) = values else {
                for word in [U256::ZERO, U256::from(1)] {
                    out.push(vec![with_leaf(step, leaf, word)]);
                }
                return;
            };
            let mut targets = vec![word];
            // An operand that is the argument shifted by constants (`x - 1000 == 5`) meets the
            // word when the argument moves by as much as the operand must: exact for `+` and
            // `-`, a guess for the rest of the arithmetic.
            if let Some(arg) = leaf_value(&step.args, leaf)
                && arg != own
            {
                targets.push(arg.wrapping_add(word.wrapping_sub(own)));
            }
            let mut words: Vec<U256> = Vec::new();
            for target in targets {
                for word in [
                    target,
                    target.wrapping_add(U256::from(1)),
                    target.wrapping_sub(U256::from(1)),
                ] {
                    if !words.contains(&word) {
                        words.push(word);
                    }
                }
            }
            for word in words {
                out.push(vec![with_leaf(step, leaf, word)]);
            }
        }
        Node::Caller => {
            if let Some(word) = other {
                let sender = Address::from_word(B256::from(word.to_be_bytes::<32>()));
                if sender != step.call.sender && known.senders.contains(&sender) {
                    let mut changed = step.clone();
                    changed.call.sender = sender;
                    out.push(vec![changed]);
                }
            }
        }
        Node::Load { address, slot, key } => match origins.node(slot) {
            Node::Hash {
                key: by,
                values: (word, base),
                ..
            } => {
                let mapping = (address, base);
                let leaf = match origins.node(peel(origins, by)) {
                    Node::Calldata(offset) => leaf_at(step, offset),
                    Node::Unknown
                    | Node::Const
                    | Node::Caller
                    | Node::CallValue
                    | Node::Origin
                    | Node::This
                    | Node::Timestamp
                    | Node::Number
                    | Node::SelfBalance
                    | Node::Balance(_)
                    | Node::Load { .. }
                    | Node::Hash { .. }
                    | Node::Returned { .. }
                    | Node::Derived(_)
                    | Node::Not(_)
                    | Node::Compare { .. } => None,
                };
                let Some(leaf) = leaf else {
                    return;
                };
                // A key whose entry the state holds, or this call's key, set first by a call
                // that sets the mapping's entries.
                for held in known.keys.live(mapping, known.world).filter(|&k| k != word) {
                    out.push(vec![with_leaf(step, leaf, held)]);
                }
                for (writer, at) in known.writers.mappings.get(&mapping).into_iter().flatten() {
                    out.push(vec![with_leaf(writer, *at, word), step.clone()]);
                }
            }
            Node::Unknown
            | Node::Const
            | Node::Calldata(_)
            | Node::Caller
            | Node::CallValue
            | Node::Origin
            | Node::This
            | Node::Timestamp
            | Node::Number
            | Node::SelfBalance
            | Node::Balance(_)
            | Node::Load { .. }
            | Node::Returned { .. }
            | Node::Derived(_)
            | Node::Not(_)
            | Node::Compare { .. } => {
                // After the writer, the call again, or with an argument it looks up set to
                // another key the state holds, or to a fresh key a writer of that mapping sets
                // first: a writer that is the call itself, as one `createMarket` before another,
                // needs other arguments the second time.
                let mut again = vec![vec![step.clone()]];
                for &(leaf, mapping) in known.lookups {
                    let now = leaf_value(&step.args, leaf);
                    for held in known.keys.live(mapping, known.world) {
                        if Some(held) != now && again.len() <= MAX_WRITERS {
                            again.push(vec![with_leaf(step, leaf, held)]);
                        }
                    }
                    let fresh = now.unwrap_or_default().wrapping_add(U256::from(1));
                    for (writer, at) in known.writers.mappings.get(&mapping).into_iter().flatten() {
                        if again.len() <= 2 * MAX_WRITERS {
                            again.push(vec![
                                with_leaf(writer, *at, fresh),
                                with_leaf(step, leaf, fresh),
                            ]);
                        }
                    }
                }
                // A writer that wrote the word compared with, or one with the word it wrote in
                // its calldata changed to that word, as an argument or inside `bytes` it
                // forwards; then each as it was.
                let mut firsts = Vec::new();
                for (writer, wrote) in known
                    .writers
                    .slots
                    .get(&(address, key))
                    .into_iter()
                    .flatten()
                {
                    if let Some(word) = other
                        && *wrote != word
                        && let Some(changed) = rewritten(writer, *wrote, word, known.callees)
                    {
                        firsts.push(changed);
                    }
                }
                firsts.extend(
                    known
                        .writers
                        .slots
                        .get(&(address, key))
                        .into_iter()
                        .flatten()
                        .map(|(writer, _)| writer.clone()),
                );
                for writer in &firsts {
                    for then in &again {
                        let mut calls = vec![writer.clone()];
                        calls.extend(then.iter().cloned());
                        out.push(calls);
                    }
                }
            }
        },
        Node::Returned { inner, .. } => side(origins, inner, values, step, known, out),
        Node::Unknown
        | Node::Const
        | Node::CallValue
        | Node::Origin
        | Node::This
        | Node::Timestamp
        | Node::Number
        | Node::SelfBalance
        | Node::Balance(_)
        | Node::Hash { .. }
        | Node::Derived(_)
        | Node::Not(_)
        | Node::Compare { .. } => {}
    }
}

/// `step` with the first 32-byte word of its arguments' calldata that holds `from` holding
/// `to`, its arguments decoded again; `None` if no word holds `from` or the calldata no longer
/// decodes as its function's.
fn rewritten(step: &Step, from: U256, to: U256, callees: &[Callee<'_>]) -> Option<Step> {
    let callee = callees.get(step.callee)?;
    let (selector, data) = step.call.calldata.split_at_checked(4)?;
    let from = from.to_be_bytes::<32>();
    let at = data.windows(32).position(|word| word == from)?;
    let mut data = data.to_vec();
    data.get_mut(at..at + 32)?
        .copy_from_slice(&to.to_be_bytes::<32>());
    let values = callee.target.function.abi_decode_input(&data).ok()?;
    let args: Vec<ArgValue<U256>> = values
        .iter()
        .zip(&callee.types)
        .map(|(value, ty)| dictionary::arg_of(value, ty))
        .collect::<Option<_>>()?;
    let selector: [u8; 4] = selector.try_into().ok()?;
    let mut changed = step.clone();
    changed.call.calldata = input::calldata(selector, &args);
    changed.args = args;
    Some(changed)
}

/// The leaf of `step`'s arguments whose word starts at calldata byte `offset`.
fn leaf_at(step: &Step, offset: u32) -> Option<usize> {
    let word = offset.checked_sub(4).filter(|at| at % 32 == 0)? / 32;
    input::leaf_words(&step.args)
        .iter()
        .position(|&at| at == word as usize)
}

/// The value of leaf `leaf` of `args`, numbered as `ArgValue::map` visits them.
fn leaf_value(args: &[ArgValue<U256>], leaf: usize) -> Option<U256> {
    let mut leaves = Vec::new();
    for arg in args {
        arg.map(&mut |word| leaves.push(word));
    }
    leaves.get(leaf).copied()
}

/// `step` with leaf `leaf` of its arguments set to `word`, its calldata made again.
fn with_leaf(step: &Step, leaf: usize, word: U256) -> Step {
    let args = input::set_leaf(&step.args, leaf, word);
    let selector: [u8; 4] = step
        .call
        .calldata
        .get(..4)
        .and_then(|bytes| bytes.try_into().ok())
        .unwrap_or_default();
    let mut changed = step.clone();
    changed.call.calldata = input::calldata(selector, &args);
    changed.args = args;
    changed
}

/// A frontier gap: the code's index, the function's and the pruned id no call ran.
type GapKey = (u32, u32, u64);

/// An attempt's state index and its calls by sender and calldata, to line each up once.
type Lined = (usize, Vec<(Address, Vec<u8>)>);

/// The most attempts one refresh lines up.
pub(super) const MAX_ATTEMPTS: usize = 256;

/// A directed chain to start: the calls to make from `state`, for the gap `gap`.
pub(super) struct Attempt {
    pub(super) state: State,
    serial: u64,
    pub(super) calls: Response,
    gap: GapKey,
}

/// The most stalled gaps one refresh keeps.
const MAX_STALLED: usize = 64;

/// A gap its attempts didn't reach in [`STALL`] tries, or none could be made for, for the
/// engine (`--symbolic-worker`): the call closest to it, the state that call ran from, and the branch
/// it took the other way, at `pc` of code `code`, whose side `jumped` the gap is behind.
pub(super) struct Stalled {
    pub(super) step: Step,
    pub(super) state: State,
    pub(super) serial: u64,
    pub(super) code: u32,
    pub(super) pc: u32,
    pub(super) jumped: bool,
}

/// The campaign's directed calls: the calls the frontier names, what their reruns found, how
/// often each gap was tried, and the attempts lined up.
#[derive(Default)]
pub(super) struct Director {
    /// By the name [`Coverage::reached_from`] was given, the call, the state it ran from and
    /// that state's serial; `None` once the tree let the state go, its name then in `free`
    /// for the next call to take.
    reruns: Vec<Option<(Step, State, u64)>>,
    free: Vec<u32>,
    /// By call name, code and pc, the condition the call's rerun had there, if the rerun took
    /// that branch the way the call had.
    conds: BTreeMap<(u32, u32, u32), Option<(Origins, Tag)>>,
    tries: BTreeMap<GapKey, u32>,
    attempts: Vec<Attempt>,
    pub(super) writers: Writers,
    /// The last refresh's stalled gaps whose branch wasn't asked about yet, and by code, pc
    /// and side, the branches asked about.
    stalled: Vec<Stalled>,
    asked: BTreeSet<(u32, u32, u32)>,
}

impl Director {
    /// Puts the paths of `step`, just run from `state`, under it in `coverage`'s frontier,
    /// keeping the call to rerun if it is the first from there to run one of them. `state` is
    /// the one before the call's wait, if it waited: an attempt's chain from a wait's own
    /// state would leave that delay out of its counterexample, whose replay then runs the
    /// calls after it that much earlier. The name the call is kept under, if it is.
    pub(super) fn reached(
        &mut self,
        coverage: &mut Coverage,
        tree: &Tree,
        state: State,
        step: &Step,
    ) -> Option<u32> {
        let name = self
            .free
            .last()
            .copied()
            .unwrap_or_else(|| u32::try_from(self.reruns.len()).unwrap_or(u32::MAX));
        let number = u32::try_from(state.index()).unwrap_or(u32::MAX);
        if coverage.reached_from(number, name)
            && let Some(serial) = tree.serial(state)
        {
            let rerun = Some((step.clone(), state, serial));
            match self.free.pop() {
                Some(_) => {
                    if let Some(slot) = self.reruns.get_mut(name as usize) {
                        *slot = rerun;
                    }
                }
                None => self.reruns.push(rerun),
            }
            return Some(name);
        }
        None
    }

    /// Drops the calls from states the tree no longer holds, and from `coverage`'s frontier
    /// their paths: their calls can't be made again, and their indices may hold other states
    /// now. Then drops the calls the frontier no longer names for any path, as a call that
    /// made way for a lower state's: each freed name goes to the next call kept.
    pub(super) fn forget_gone(&mut self, tree: &Tree, coverage: &mut Coverage) {
        let mut gone = |reruns: &mut Vec<Option<(Step, State, u64)>>, name: usize| {
            if let Some(rerun) = reruns.get_mut(name)
                && rerun.take().is_some()
            {
                self.free.push(u32::try_from(name).unwrap_or(u32::MAX));
            }
        };
        for name in 0..self.reruns.len() {
            if let Some(Some((_, state, serial))) = self.reruns.get(name)
                && tree.serial(*state) != Some(*serial)
            {
                gone(&mut self.reruns, name);
            }
        }
        let held = |call: u32| self.reruns.get(call as usize).is_some_and(Option::is_some);
        coverage.retain_reach(|_, call| held(call));
        let mut named = FixedBitSet::with_capacity(self.reruns.len());
        for call in coverage.reaching_calls() {
            named.insert(call as usize);
        }
        for name in 0..self.reruns.len() {
            if !named.contains(name) {
                gone(&mut self.reruns, name);
            }
        }
        let held = |call: u32| self.reruns.get(call as usize).is_some_and(Option::is_some);
        self.conds.retain(|&(call, _, _), _| held(call));
    }

    /// The condition `run`'s call had at the branch `flip` of code `code`, rerun under `probe`
    /// from its state if not yet; `None` if the rerun went another way. The state must be one
    /// the tree still holds, as [`Director::forget_gone`] leaves. A rerun records every
    /// branch of its call, so `last` holds the latest one, by call name, for the next
    /// branch asked about in the same call: a refresh asks about several in a row.
    pub(super) fn condition(
        &mut self,
        probe: &mut Interp<'_, Origins>,
        tree: &mut Tree,
        coverage: &Coverage,
        last: &mut Option<(u32, Origins)>,
        (run, code, flip): (Run, u32, Flip),
    ) -> Option<&(Origins, Tag)> {
        let (step, state, _) = rerun(&self.reruns, run.call)?;
        self.conds
            .entry((run.call, code, flip.pc))
            .or_insert_with(|| {
                let origins = match last {
                    Some((call, origins)) if *call == run.call => origins,
                    _ => {
                        tree.load(probe, *state);
                        probe.rec = Origins::new();
                        // A rerun that can't run is told by its missing condition.
                        let _ = replay::run_call(probe, &step.call);
                        tree.discard(probe);
                        &last.insert((run.call, std::mem::take(&mut probe.rec))).1
                    }
                };
                // The call went the other way from the gap's side.
                let cond = origins
                    .cond(|hash| coverage.code_index(hash) == Some(code), flip.pc)
                    .filter(|cond| cond.taken == (flip.side == 1))?;
                Some(origins.subtree(cond.cond))
            })
            .as_ref()
    }

    /// Lines up attempts for the frontier's gaps not yet tried [`STALL`] times, replacing the
    /// last refresh's.
    pub(super) fn refresh<'a>(
        &mut self,
        interp: Interp<'a, Trace>,
        tree: &mut Tree,
        coverage: &mut Coverage,
        campaign: &Campaign<'_, '_>,
    ) -> Interp<'a, Trace> {
        self.attempts.clear();
        self.stalled.clear();
        self.forget_gone(tree, coverage);
        let (mut probe, trace) = interp.with_recorder(Origins::new());
        // Gaps behind one branch get the same responses: each is lined up once.
        let mut lined: BTreeSet<Lined> = BTreeSet::new();
        // The branches answered, by call, code, pc and side: a gap behind one already
        // answered would get the same responses, every one already lined up. On Aave, 95% of
        // the gaps refreshes went through were behind a branch already answered.
        let mut answered: BTreeSet<(u32, u32, u32, u32)> = BTreeSet::new();
        let mut last = None;
        'gaps: for function in coverage.frontier(None) {
            for gap in &function.gaps {
                let Some((run, flip)) = gap.closest else {
                    continue;
                };
                let key = (function.code, function.function, gap.target);
                if self.tries.get(&key).copied().unwrap_or(0) >= STALL {
                    self.stall(function.code, run, flip);
                    continue;
                }
                if self.attempts.len() >= MAX_ATTEMPTS {
                    break 'gaps;
                }
                if !answered.insert((run.call, function.code, flip.pc, flip.side)) {
                    continue;
                }
                let Some((origins, tag)) = self
                    .condition(
                        &mut probe,
                        tree,
                        coverage,
                        &mut last,
                        (run, function.code, flip),
                    )
                    .map(|(origins, tag)| origins.subtree(*tag))
                else {
                    self.stall(function.code, run, flip);
                    continue;
                };
                let Some((step, state, serial)) = rerun(&self.reruns, run.call) else {
                    continue;
                };
                tree.load(&mut probe, *state);
                let known = Known {
                    keys: campaign.keys,
                    world: &probe.world,
                    senders: campaign.senders,
                    writers: &self.writers,
                    lookups: campaign
                        .looked_up
                        .get(step.callee)
                        .map_or(&[], Vec::as_slice),
                    callees: campaign.callees,
                };
                let responses = respond(&origins, tag, step, &known);
                let none = responses.is_empty();
                for calls in responses {
                    let made: Vec<(Address, Vec<u8>)> = calls
                        .iter()
                        .map(|call| (call.call.sender, call.call.calldata.clone()))
                        .collect();
                    if !lined.insert((state.index(), made)) {
                        continue;
                    }
                    self.attempts.push(Attempt {
                        state: *state,
                        serial: *serial,
                        calls,
                        gap: key,
                    });
                }
                // A branch no response is made for is as stalled as one tried enough.
                if none {
                    self.stall(function.code, run, flip);
                }
            }
        }
        probe.with_recorder(trace).0
    }

    /// An attempt lined up whose state the tree still holds, counted as a try of its gap.
    pub(super) fn take(&mut self, tree: &Tree, rng: &mut Rng) -> Option<Attempt> {
        while !self.attempts.is_empty() {
            let attempt = self.attempts.swap_remove(rng.below(self.attempts.len()));
            if tree.serial(attempt.state) == Some(attempt.serial) {
                *self.tries.entry(attempt.gap).or_default() += 1;
                return Some(attempt);
            }
        }
        None
    }

    /// Keeps the gap behind the branch `flip` of code `code`, which `run`'s call took the
    /// other way, as stalled, unless its branch was asked about or is kept already.
    fn stall(&mut self, code: u32, run: Run, flip: Flip) {
        let branch = (code, flip.pc, flip.side);
        if self.stalled.len() < MAX_STALLED
            && !self.asked.contains(&branch)
            && !self
                .stalled
                .iter()
                .any(|stalled| (stalled.code, stalled.pc, u32::from(!stalled.jumped)) == branch)
            && let Some((step, state, serial)) = rerun(&self.reruns, run.call)
        {
            self.stalled.push(Stalled {
                step: step.clone(),
                state: *state,
                serial: *serial,
                code,
                pc: flip.pc,
                jumped: flip.side == 0,
            });
        }
    }

    /// A stalled gap whose call's state the tree still holds, its branch then counted as
    /// asked about: the first the frontier listed.
    pub(super) fn take_stalled(&mut self, tree: &Tree) -> Option<Stalled> {
        while !self.stalled.is_empty() {
            let stalled = self.stalled.remove(0);
            if tree.serial(stalled.state) == Some(stalled.serial) {
                self.asked
                    .insert((stalled.code, stalled.pc, u32::from(!stalled.jumped)));
                return Some(stalled);
            }
        }
        None
    }

    pub(super) fn has_attempts(&self) -> bool {
        !self.attempts.is_empty()
    }

    /// The attempts lined up and not yet taken.
    pub(super) fn lined(&self) -> usize {
        self.attempts.len()
    }

    /// The call kept under `name`, the state it ran from and that state's serial, which tell
    /// whether the tree still holds that state; `None` once [`Director::forget_gone`] let the
    /// call go.
    pub(super) fn rerun(&self, name: u32) -> Option<&(Step, State, u64)> {
        rerun(&self.reruns, name)
    }
}

/// The call named `call` in `reruns`, the state it ran from and that state's serial, if the
/// tree held the state when [`Director::forget_gone`] last ran.
fn rerun(reruns: &[Option<(Step, State, u64)>], call: u32) -> Option<&(Step, State, u64)> {
    reruns.get(call as usize)?.as_ref()
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;

    use ouroboros_concrete::{Account, Block, Cmp, Code, Config, Pair, Pairs, Write};
    use ouroboros_evm::Hardfork;
    use ouroboros_evm::abi::Scalar;
    use ouroboros_expr::Width;

    use alloy_dyn_abi::DynSolValue;
    use alloy_json_abi::Function;
    use ouroboros_evm::abi::Type;

    use crate::harness::Target;
    use crate::replay::Call;

    const SELECTOR: [u8; 4] = [1, 2, 3, 4];

    fn word(n: u64) -> U256 {
        U256::from(n)
    }

    fn at(n: u8) -> Address {
        Address::with_last_byte(n)
    }

    /// A call from address 1 with these words as its arguments.
    fn step(words: &[u64]) -> Step {
        let args: Vec<ArgValue<U256>> = words
            .iter()
            .map(|&n| ArgValue::Scalar(Scalar::Uint(Width::WORD), word(n)))
            .collect();
        Step {
            call: Call {
                sender: at(1),
                value: U256::ZERO,
                delay: (U256::ZERO, U256::ZERO),
                to: Some(at(9)),
                calldata: input::calldata(SELECTOR, &args),
                reverts: false,
            },
            callee: 0,
            args,
        }
    }

    /// Each response's calls by their argument words, each call checked to encode them.
    fn words(responses: &[Response]) -> Vec<Vec<Vec<U256>>> {
        responses
            .iter()
            .map(|calls| {
                calls
                    .iter()
                    .map(|call| {
                        assert_eq!(call.call.calldata, input::calldata(SELECTOR, &call.args));
                        let mut leaves = Vec::new();
                        for arg in &call.args {
                            arg.map(&mut |leaf| leaves.push(leaf));
                        }
                        leaves
                    })
                    .collect()
            })
            .collect()
    }

    fn compare(origins: &mut Origins, a: Node, b: Node, values: (u64, u64)) -> Tag {
        let (a, b) = (origins.add(a), origins.add(b));
        origins.add(Node::Compare {
            op: Cmp::Lt,
            a,
            b,
            values: (word(values.0), word(values.1)),
        })
    }

    /// A world where address 9 holds `slots`, each set to 1.
    fn holding(slots: &[U256]) -> World {
        let mut account = Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)));
        for &slot in slots {
            account.storage.insert(slot, word(1));
        }
        let mut world = World::default();
        world.accounts.insert(at(9), account);
        world
    }

    fn respond_with(
        origins: &Origins,
        cond: Tag,
        step: &Step,
        known: &Known<'_>,
    ) -> Vec<Vec<Vec<U256>>> {
        words(&respond(origins, cond, step, known))
    }

    /// Keys that hold an entry of mapping `(at(9), 2)` under keys 7 and 5, at slots 1000 and 1001.
    fn keys_seven_and_five() -> Keys {
        let mut keys = Keys::default();
        for (key, entry) in [(7, 1000), (5, 1001)] {
            keys.learn(&Trace {
                pairs: Pairs::from_iter([Pair {
                    address: at(9),
                    hash: word(entry),
                    key: word(key),
                    base: word(2),
                }]),
                writes: vec![Write {
                    address: at(9),
                    key: word(entry),
                    old: word(0),
                    new: word(1),
                }],
                ..Trace::default()
            });
        }
        keys
    }

    #[test]
    fn an_argument_compared_with_a_word_is_set_to_it_and_to_either_side() {
        let mut origins = Origins::new();
        let cond = compare(&mut origins, Node::Calldata(36), Node::Unknown, (5, 9));
        let (keys, world, writers) = (Keys::default(), World::default(), Writers::default());
        let known = Known {
            keys: &keys,
            world: &world,
            senders: &[],
            writers: &writers,
            lookups: &[],
            callees: &[],
        };
        let at_one = |n: u64| vec![vec![word(5), word(n)]];
        assert_eq!(
            respond_with(&origins, cond, &step(&[5, 5]), &known),
            [at_one(9), at_one(10), at_one(8)]
        );
        // A word of no argument, as the selector's, gets none.
        let cond = compare(&mut origins, Node::Calldata(0), Node::Unknown, (5, 9));
        assert_eq!(
            respond_with(&origins, cond, &step(&[5, 5]), &known),
            Vec::<Vec<Vec<U256>>>::new()
        );
        // Nor does a word compared with itself.
        let same = origins.add(Node::Calldata(4));
        let cond = origins.add(Node::Compare {
            op: Cmp::Eq,
            a: same,
            b: same,
            values: (word(5), word(5)),
        });
        assert_eq!(
            respond_with(&origins, cond, &step(&[5]), &known),
            Vec::<Vec<Vec<U256>>>::new()
        );
        // A branch on the argument itself, under `ISZERO`, tries zero and one.
        let arg = origins.add(Node::Calldata(4));
        let cond = origins.add(Node::Not(arg));
        assert_eq!(
            respond_with(&origins, cond, &step(&[5]), &known),
            [vec![vec![word(0)]], vec![vec![word(1)]]]
        );
    }

    #[test]
    fn an_argument_shifted_by_a_constant_is_moved_by_what_its_operand_lacks() {
        // `x - 1000 < 5` with `x` 3000: the operand is 2000, so `x` moves to 1005, and to
        // either side, after the compared word itself and either side of it.
        let mut origins = Origins::new();
        let arg = origins.add(Node::Calldata(4));
        let cond = compare(&mut origins, Node::Derived(arg), Node::Unknown, (2000, 5));
        let (keys, world, writers) = (Keys::default(), World::default(), Writers::default());
        let known = Known {
            keys: &keys,
            world: &world,
            senders: &[],
            writers: &writers,
            lookups: &[],
            callees: &[],
        };
        let one = |n: u64| vec![vec![word(n)]];
        assert_eq!(
            respond_with(&origins, cond, &step(&[3000]), &known),
            [one(5), one(6), one(4), one(1005), one(1006), one(1004)]
        );
        // A shift next to the word (`x + 1 < 5`) adds only the words not already tried.
        let cond = compare(&mut origins, Node::Derived(arg), Node::Unknown, (3001, 5));
        assert_eq!(
            respond_with(&origins, cond, &step(&[3000]), &known),
            [one(5), one(6), one(4), one(3)]
        );
    }

    #[test]
    fn the_caller_compared_with_a_sender_of_the_pool_sends_from_it() {
        let mut origins = Origins::new();
        let other = U256::from_be_slice(at(2).as_slice());
        let cond = compare(&mut origins, Node::Caller, Node::Unknown, (1, 0));
        let cond = {
            let Node::Compare { a, b, .. } = origins.node(cond) else {
                panic!("no comparison");
            };
            origins.add(Node::Compare {
                op: Cmp::Eq,
                a,
                b,
                values: (word(1), other),
            })
        };
        let (keys, world, writers) = (Keys::default(), World::default(), Writers::default());
        let mut known = Known {
            keys: &keys,
            world: &world,
            senders: &[at(1), at(2)],
            writers: &writers,
            lookups: &[],
            callees: &[],
        };
        let responses = respond(&origins, cond, &step(&[5]), &known);
        let senders: Vec<Address> = responses
            .iter()
            .flatten()
            .map(|call| call.call.sender)
            .collect();
        assert_eq!(senders, [at(2)]);
        let alone = [at(1)];
        known.senders = &alone;
        assert!(respond(&origins, cond, &step(&[5]), &known).is_empty());
        // Compared with the call's own sender, the call is sent as it was: nothing to change.
        let Node::Compare { a, b, .. } = origins.node(cond) else {
            panic!("no comparison");
        };
        let itself = origins.add(Node::Compare {
            op: Cmp::Eq,
            a,
            b,
            values: (word(1), U256::from_be_slice(at(1).as_slice())),
        });
        let both = [at(1), at(2)];
        known.senders = &both;
        assert!(respond(&origins, itself, &step(&[5]), &known).is_empty());
    }

    #[test]
    fn a_fixed_slot_is_set_first_by_each_of_its_writers() {
        let mut origins = Origins::new();
        let load = Node::Load {
            address: at(9),
            slot: Tag::CONST,
            key: word(3),
        };
        // Read through a call's return data, as `markets()` is.
        let inner = origins.add(load);
        let cond = compare(
            &mut origins,
            Node::Returned {
                callee: at(9),
                offset: 0,
                inner,
            },
            Node::Const,
            (1, 2),
        );
        let mut writers = Writers::default();
        let trace = |key: u64| Trace {
            writes: vec![Write {
                address: at(9),
                key: word(key),
                old: word(0),
                new: word(1),
            }],
            ..Trace::default()
        };
        writers.learn(&step(&[100]), &trace(3));
        writers.learn(&step(&[101]), &trace(3));
        writers.learn(&step(&[102]), &trace(4));
        let (keys, world) = (Keys::default(), World::default());
        let known = Known {
            keys: &keys,
            world: &world,
            senders: &[],
            writers: &writers,
            lookups: &[],
            callees: &[],
        };
        assert_eq!(
            respond_with(&origins, cond, &step(&[5]), &known),
            [
                vec![vec![word(100)], vec![word(5)]],
                vec![vec![word(101)], vec![word(5)]]
            ]
        );
    }

    /// A writer of a fixed slot that wrote another word than the one compared comes first with
    /// that word in its calldata changed to the compared one, as an argument or inside `bytes`
    /// it forwards; then each writer as it was.
    #[test]
    fn a_slot_writer_that_wrote_another_word_is_changed_to_write_the_compared_one() {
        let mut origins = Origins::new();
        let load = Node::Load {
            address: at(9),
            slot: Tag::CONST,
            key: word(3),
        };
        let cond = compare(&mut origins, load, Node::Const, (0x77, 0x99));
        let set = |new: u64| Trace {
            writes: vec![Write {
                address: at(9),
                key: word(3),
                old: word(0),
                new: word(new),
            }],
            ..Trace::default()
        };
        static EMPTY: std::sync::LazyLock<alloy_json_abi::JsonAbi> =
            std::sync::LazyLock::new(alloy_json_abi::JsonAbi::new);
        fn callee(function: &Function) -> Callee<'_> {
            Callee {
                target: Target {
                    address: at(9),
                    contract: "T",
                    function,
                    abi: &EMPTY,
                    tail_of: None,
                },
                types: vec![Type::of(&function.inputs[0]).unwrap()],
                names: vec![String::new()],
            }
        }
        let plain = Function::parse("set(uint256)").unwrap();
        let forward = Function::parse("anything(bytes)").unwrap();
        let callees = [callee(&plain), callee(&forward)];
        let inner = |word: u64| {
            let mut data = vec![0x5d, 0x09, 0x8b, 0x38];
            data.extend(U256::from(word).to_be_bytes::<32>());
            data
        };
        let forwarding = |word: u64| {
            let args = vec![
                dictionary::arg_of(&DynSolValue::Bytes(inner(word)), &callees[1].types[0]).unwrap(),
            ];
            Step {
                call: Call {
                    calldata: input::calldata(SELECTOR, &args),
                    ..step(&[]).call
                },
                callee: 1,
                args,
            }
        };
        let mut writers = Writers::default();
        // Wrote its argument, wrote a word inside the bytes it forwards, wrote a word its
        // calldata doesn't hold, and wrote the compared word already.
        writers.learn(&step(&[0x77]), &set(0x77));
        writers.learn(&forwarding(0x77), &set(0x77));
        writers.learn(&step(&[5]), &set(0x77));
        writers.learn(&step(&[0x99]), &set(0x99));
        let (keys, world) = (Keys::default(), World::default());
        let known = Known {
            keys: &keys,
            world: &world,
            senders: &[],
            writers: &writers,
            lookups: &[],
            callees: &callees,
        };
        let firsts: Vec<Vec<u8>> = respond(&origins, cond, &step(&[1]), &known)
            .into_iter()
            .map(|calls| {
                assert_eq!(calls.len(), 2);
                let first = &calls[0];
                assert_eq!(first.call.calldata, input::calldata(SELECTOR, &first.args));
                first.call.calldata.clone()
            })
            .collect();
        let calldata = |step: Step| step.call.calldata;
        assert_eq!(
            firsts,
            [
                calldata(step(&[0x99])),
                calldata(forwarding(0x99)),
                calldata(step(&[0x77])),
                calldata(forwarding(0x77)),
                calldata(step(&[5])),
                calldata(step(&[0x99])),
            ]
        );
    }

    /// After a slot's writer, the call again with an argument it looks up set to another key
    /// the state holds, or to a fresh one a writer of that mapping sets first.
    #[test]
    fn after_a_writer_a_looked_up_argument_takes_another_key() {
        let mut origins = Origins::new();
        let cond = origins.add(Node::Load {
            address: at(9),
            slot: Tag::CONST,
            key: word(3),
        });
        let (mapping, entry) = ((at(9), word(2)), word(1000));
        let keys = keys_seven_and_five();
        let mut writers = Writers::default();
        writers.learn(
            &step(&[5]),
            &Trace {
                writes: vec![Write {
                    address: at(9),
                    key: word(3),
                    old: word(0),
                    new: word(1),
                }],
                ..Trace::default()
            },
        );
        // An enabler: its argument, 7, is the key of the entry it set.
        writers.learn(
            &step(&[7]),
            &Trace {
                pairs: Pairs::from_iter([Pair {
                    address: at(9),
                    hash: entry,
                    key: word(7),
                    base: word(2),
                }]),
                writes: vec![Write {
                    address: at(9),
                    key: entry,
                    old: word(0),
                    new: word(1),
                }],
                ..Trace::default()
            },
        );
        // The call's own key, 5, is held too: again with it is the call as it was.
        let world = holding(&[entry, word(1001)]);
        let known = Known {
            keys: &keys,
            world: &world,
            senders: &[],
            writers: &writers,
            lookups: &[(0, mapping)],
            callees: &[],
        };
        let one = |n: u64| vec![word(n)];
        assert_eq!(
            respond_with(&origins, cond, &step(&[5]), &known),
            [
                vec![one(5), one(5)],
                vec![one(5), one(7)],
                vec![one(5), one(6), one(6)]
            ]
        );
    }

    #[test]
    fn a_mapping_entry_keyed_by_an_argument_takes_a_held_key_or_its_writer_first() {
        let mut origins = Origins::new();
        let key = origins.add(Node::Calldata(4));
        let slot = origins.add(Node::Hash {
            key,
            base: Tag::CONST,
            values: (word(5), word(2)),
        });
        let load = origins.add(Node::Load {
            address: at(9),
            slot,
            key: word(999),
        });
        let cond = origins.add(Node::Derived(load));
        let entry = word(1000);
        let pair = Pair {
            address: at(9),
            hash: entry,
            key: word(7),
            base: word(2),
        };
        let set = Trace {
            pairs: Pairs::from_iter([pair]),
            writes: vec![Write {
                address: at(9),
                key: entry,
                old: word(0),
                new: word(1),
            }],
            ..Trace::default()
        };
        let keys = keys_seven_and_five();
        let mut writers = Writers::default();
        writers.learn(&step(&[7]), &set);
        // The call's own key, 5, is held too, and is no other key to try.
        let world = holding(&[entry, word(1001)]);
        let known = Known {
            keys: &keys,
            world: &world,
            senders: &[],
            writers: &writers,
            lookups: &[],
            callees: &[],
        };
        assert_eq!(
            respond_with(&origins, cond, &step(&[5]), &known),
            [vec![vec![word(7)]], vec![vec![word(5)], vec![word(5)]]]
        );
        // Where the state doesn't hold the entry, only the writer.
        let empty = World::default();
        let known = Known {
            world: &empty,
            ..known
        };
        assert_eq!(
            respond_with(&origins, cond, &step(&[5]), &known),
            [vec![vec![word(5)], vec![word(5)]]]
        );
    }

    /// Writers keep each distinct call once, the newest [`MAX_WRITERS`], and never a call
    /// whose write left its slot as it was.
    #[test]
    fn writers_keep_the_newest_distinct_calls_that_changed_a_slot() {
        let write = |old: u64, new: u64| Trace {
            writes: vec![Write {
                address: at(9),
                key: word(3),
                old: word(old),
                new: word(new),
            }],
            ..Trace::default()
        };
        let kept = |writers: &Writers| -> Vec<Vec<U256>> {
            writers
                .slots
                .get(&(at(9), word(3)))
                .into_iter()
                .flatten()
                .map(|(step, _)| words(&[vec![step.clone()]])[0][0].clone())
                .collect()
        };
        let mut writers = Writers::default();
        writers.learn(&step(&[1]), &write(0, 0));
        assert_eq!(kept(&writers), Vec::<Vec<U256>>::new());
        for n in [2, 3, 3] {
            writers.learn(&step(&[n]), &write(0, 1));
        }
        assert_eq!(kept(&writers), [[word(2)], [word(3)]]);
        for n in [4, 5, 6] {
            writers.learn(&step(&[n]), &write(0, 1));
        }
        assert_eq!(kept(&writers), [[word(3)], [word(4)], [word(5)], [word(6)]]);
        assert!(writers.mappings.writers.is_empty());
    }

    /// Past [`MAX_WRITTEN`] slots the slot first written longest ago is let go, so a contract
    /// that writes a fresh slot on every call holds no more writers than that.
    #[test]
    fn writers_keep_the_newest_slots_written() {
        let write = |key: usize| Trace {
            writes: vec![Write {
                address: at(9),
                key: U256::from(key),
                old: word(0),
                new: word(1),
            }],
            ..Trace::default()
        };
        let mut writers = Writers::default();
        for key in 0..MAX_WRITTEN {
            writers.learn(&step(&[1]), &write(key));
        }
        // Written again, the first slot stays the oldest: its place comes from its first write.
        writers.learn(&step(&[2]), &write(0));
        assert_eq!(writers.slots.writers.len(), MAX_WRITTEN);
        writers.learn(&step(&[1]), &write(MAX_WRITTEN));
        assert_eq!(writers.slots.writers.len(), MAX_WRITTEN);
        assert_eq!(writers.slots.order.len(), MAX_WRITTEN);
        assert!(writers.slots.get(&(at(9), word(0))).is_none());
        assert!(writers.slots.get(&(at(9), word(1))).is_some());
        assert!(
            writers
                .slots
                .get(&(at(9), U256::from(MAX_WRITTEN)))
                .is_some()
        );
    }

    /// A call kept for rerunning is let go with its state, its condition with it, and its
    /// name goes to the next call kept, so the director holds no more calls than the tree
    /// holds states for. A call whose paths a lower state's call took over is let go too.
    #[test]
    fn a_rerun_from_a_state_the_tree_let_go_frees_its_name() {
        /// Runs the call from `state` and tells `director` it reached its paths.
        fn run_from(
            interp: &mut Interp<'_, Trace>,
            (director, tree, coverage): (&mut Director, &mut Tree, &mut Coverage),
            state: State,
        ) {
            tree.load(interp, state);
            interp.rec = Trace::default();
            let mut call = step(&[1]);
            call.call.to = Some(at(0x42));
            assert!(replay::run_call(interp, &call.call).is_ok());
            coverage.ran(&interp.world, &interp.rec);
            director.reached(coverage, tree, state, &call);
            tree.discard(interp);
            // The tree evicts only a state it hasn't loaded.
            tree.load(interp, State::ROOT);
        }
        // A dispatcher to `SELECTOR`'s function, whose argument picks a side of one branch.
        let code = [
            0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63, 1, 2, 3, 4, 0x14, 0x60, 0x11, 0x57, 0x5f, 0x80,
            0xfd, 0x5b, 0x60, 0x04, 0x35, 0x60, 0x19, 0x57, 0x00, 0x5b, 0x00,
        ];
        let mut world = World::default();
        // Address 9 is a precompile's.
        world.accounts.insert(
            at(0x42),
            Account::with_code(Rc::new(Code::new(&code, Hardfork::Osaka))),
        );
        let config = Config {
            tx_gas_cap: false,
            ..Config::default()
        };
        let mut interp = Interp::new(world, Block::default(), config, Trace::default());
        let mut tree = Tree::new(&interp);
        let mut coverage = Coverage::default();
        coverage.record_reach();
        let mut director = Director::default();
        let first = tree.keep(&interp);
        run_from(
            &mut interp,
            (&mut director, &mut tree, &mut coverage),
            first,
        );
        assert_eq!(director.reruns.len(), 1);
        director.conds.insert((0, 0, 5), None);
        tree.evict(first);
        director.forget_gone(&tree, &mut coverage);
        assert!(director.reruns[0].is_none() && director.conds.is_empty());
        assert_eq!(director.free, [0]);
        let second = tree.keep(&interp);
        run_from(
            &mut interp,
            (&mut director, &mut tree, &mut coverage),
            second,
        );
        assert_eq!(director.reruns.len(), 1);
        assert_eq!(
            rerun(&director.reruns, 0).map(|&(_, state, _)| state),
            Some(second)
        );
        assert_eq!(director.free, Vec::<u32>::new());
        // 64 more states, run from highest to lowest: the path holds the second's call and the
        // 63 highest, its most, and the lowest's call takes the highest's place.
        let mut states: Vec<State> = (0..64).map(|_| tree.keep(&interp)).collect();
        states.sort_by_key(|state| state.index());
        for &state in states.iter().rev() {
            run_from(
                &mut interp,
                (&mut director, &mut tree, &mut coverage),
                state,
            );
        }
        assert_eq!(director.reruns.len(), 65);
        director.forget_gone(&tree, &mut coverage);
        assert_eq!(director.free, [1]);
        assert_eq!(
            rerun(&director.reruns, 1).map(|&(_, state, _)| state),
            None,
            "the highest state's call, {:?}",
            states[63]
        );
    }
}
