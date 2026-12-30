//! Getting a call past what stops it (`--unblock`, the percent of calls spent on it).
//!
//! `fulfill()` reverts because nobody asked to redeem; asking reverts because nobody deposited.
//! Drawn at random, the calls that build such a state seldom come in order. [`Unblock`] works
//! back from the failure: it reruns a call that reverted with [`Origins`], finds the last few
//! branches that a storage read or an input decided, and tries what may turn one: the argument, or
//! the value sent, at the comparison's edge, another sender, a wait or, made first, a call seen to
//! write that slot or, its key changed to this one, that mapping. A try counts when the call then
//! runs past that branch; the next branch that stops it is next. When a call to make first reverts
//! itself, it is got past its own first.

use alloy_primitives::{Address, B256, U256};
use ouroboros_concrete::input::{self, Rng};
use ouroboros_concrete::{Interp, Node, Origins, Seen, State, Tag, Trace, Tree, World};
use ouroboros_evm::abi::Scalar;
use rustc_hash::FxHashMap;

use super::keys::Keys;
use super::writers::Writers;
use super::{Delays, Step, formula};
use crate::replay;

/// The calls of its own a campaign makes before it spends any here: the writers and keys a
/// pursuit draws from are learned first.
const WARM_UP: u64 = 1000;

/// The most calls one pursuit makes, branches it gets one call past, tries for one branch,
/// calls of its sequence before the call it is for, and how deep a call made first may need
/// its own.
const FUEL: u64 = 200;
const MAX_ROUNDS: usize = 8;
const MAX_FIXES: usize = 16;
const MAX_FIRST: usize = 12;
const MAX_DEPTH: usize = 2;

/// The calls made first that a branch no fix turned is got past through, once each reverted.
const MAX_BROKEN: usize = 3;

/// The most reverted calls kept for one function, the newest, and pursuits until a function
/// that got nowhere has another.
const MAX_STOPPED: usize = 4;
const MAX_GAP: u64 = 64;

/// A function is pursued once more than this many of its calls failed for each that succeeded.
const STUCK: u64 = 2;

/// The percent of pursuits from setUp's state: what stops a call may be something done
/// already, which no call undoes.
const FRESH_PERCENT: usize = 10;

/// The most branches back from the failure whose fixes are tried, conditions looked at for
/// them, and calls of one function tried for one slot.
const MAX_BACK: usize = 3;
const MAX_CONDS: usize = 60;
const MAX_ALIKE: usize = 2;

/// How far back a condition's operands are followed.
const DEPTH: u32 = 12;

/// How many of 1,000 pursuits lately got somewhere, falling by a hundredth with each: at first,
/// and where the calls spent stop falling with it and rising with it.
const PAID_FIRST: u64 = 500;
const PAID_LEAST: u64 = 20;
const PAID_ENOUGH: u64 = 200;

/// A branch: its code and pc.
type Site = (B256, u32);

/// How one function's calls went, and those to get further.
#[derive(Default)]
struct Function {
    succeeded: u64,
    reverted: u64,
    /// Its newest reverted calls, with the states they ran from and those states' serials.
    stopped: Vec<(State, u64, Step)>,
    /// The first pursuit it may have again, and how many after its last that is: twice as many
    /// each time it gets nowhere.
    next: u64,
    gap: u64,
}

impl Function {
    /// How likely it is pursued at `turn`: the less often it succeeds the likelier, and not at
    /// all if it succeeds often enough without help.
    fn weight(&self, turn: u64) -> u64 {
        let stuck = self.succeeded * STUCK < self.reverted;
        if stuck && !self.stopped.is_empty() && self.next <= turn {
            1024 / (1 + self.succeeded) + 1
        } else {
            0
        }
    }
}

/// What a pursuit takes from the campaign.
pub(super) struct Known<'k> {
    pub(super) writers: &'k Writers,
    pub(super) keys: &'k Keys,
    pub(super) senders: &'k [Address],
    pub(super) delays: Option<Delays>,
    /// The most a call may send, made in a world.
    pub(super) most: &'k dyn Fn(&Step, &World) -> U256,
    /// Takes calls from the budget for a pursuit that has made that many (first) and is about
    /// to make so many more: whether they were left.
    pub(super) within: &'k dyn Fn(u64, u64) -> bool,
}

/// A pursuit's result: the calls it made, and, if it got its call further, the state to start
/// a chain from and the chain's first calls.
#[derive(Default)]
pub(super) struct Pursuit {
    pub(super) calls: u64,
    pub(super) found: Option<(State, Vec<Step>)>,
}

/// The calls that reverted, by function, and what getting them further has cost and paid.
pub(super) struct Unblock {
    /// The percent of calls spent while enough pursuits get somewhere.
    percent: u64,
    /// By callee.
    functions: Vec<Function>,
    /// The pursuits so far, the calls they cost, and how many of 1,000 lately got somewhere.
    turn: u64,
    spent: u64,
    paid: u64,
}

impl Unblock {
    pub(super) fn new(percent: u64, callees: usize) -> Self {
        Self {
            percent,
            functions: (0..callees).map(|_| Function::default()).collect(),
            turn: 0,
            spent: 0,
            paid: PAID_FIRST,
        }
    }

    pub(super) fn on(&self) -> bool {
        self.percent > 0
    }

    /// Counts a call of callee `callee` that succeeded.
    pub(super) fn passed(&mut self, callee: usize) {
        if let Some(function) = self.functions.get_mut(callee) {
            function.succeeded += 1;
        }
    }

    /// Counts `step`, which reverted from `state`, and keeps it to be got further, unless a
    /// pursuit has got it as far as it could (`pursued`).
    pub(super) fn stopped(&mut self, tree: &Tree, state: State, step: &Step, pursued: bool) {
        let Some(function) = self.functions.get_mut(step.callee) else {
            return;
        };
        function.reverted += 1;
        if let Some(serial) = tree.serial(state)
            && !pursued
        {
            if function.stopped.len() == MAX_STOPPED {
                function.stopped.remove(0);
            }
            function.stopped.push((state, serial, step.clone()));
        }
    }

    /// Whether a campaign of `calls` calls has calls to spend here: `percent` of them while
    /// one pursuit in five gets somewhere, down to a tenth of that.
    pub(super) fn due(&self, calls: u64) -> bool {
        let per_mille = self.percent * 10 * self.paid.clamp(PAID_LEAST, PAID_ENOUGH) / PAID_ENOUGH;
        calls > WARM_UP && self.spent * 1000 < per_mille * calls
    }

    /// Picks a function and one of its reverted calls, and gets it as far as it can. `interp`
    /// comes back in no particular state of `tree`.
    pub(super) fn pursue<'a>(
        &mut self,
        interp: Interp<'a, Trace>,
        tree: &mut Tree,
        known: &Known<'_>,
        rng: &mut Rng,
    ) -> (Interp<'a, Trace>, Pursuit) {
        self.turn += 1;
        let turn = self.turn;
        for function in &mut self.functions {
            function
                .stopped
                .retain(|&(state, serial, _)| tree.serial(state) == Some(serial));
        }
        let total: u64 = self.functions.iter().map(|f| f.weight(turn)).sum();
        if total == 0 {
            // Nothing is stuck: it counts as spent, so the next look is a while off.
            self.spent += FUEL / 2;
            return (interp, Pursuit::default());
        }
        let mut draw = rng.next_u64() % total;
        let drawn = self.functions.iter_mut().find(|function| {
            let own = function.weight(turn);
            let here = draw < own;
            draw = draw.saturating_sub(own);
            here
        });
        let Some(function) = drawn else {
            return (interp, Pursuit::default());
        };
        let Some((state, _, goal)) = function.stopped.get(rng.below(function.stopped.len())) else {
            return (interp, Pursuit::default());
        };
        let base = if rng.below(100) < FRESH_PERCENT {
            State::ROOT
        } else {
            *state
        };
        let (mut probe, trace) = interp.with_recorder(Origins::new());
        let mut search = Search {
            probe: &mut probe,
            tree,
            known,
            base,
            made: 0,
        };
        let reached = search.unblock(Vec::new(), goal.clone(), 0);
        let calls = search.made;
        function.gap = if reached.further {
            0
        } else {
            (function.gap * 2).clamp(1, MAX_GAP)
        };
        function.next = turn + function.gap;
        self.spent += calls;
        self.paid = self.paid * 99 / 100 + if reached.further { 10 } else { 0 };
        let found = reached.further.then(|| (base, reached.sequence()));
        (probe.with_recorder(trace).0, Pursuit { calls, found })
    }
}

/// What a rerun of a call after others found.
struct Look {
    succeeded: bool,
    /// Whether one of the calls before it reverted, so it wasn't made.
    broke: bool,
    /// The last branch something known decided, if it reverted, and what may turn it.
    site: Option<Site>,
    fixes: Vec<Fix>,
    /// How many branches it ran.
    conds: usize,
}

/// A change that may turn a branch.
enum Fix {
    /// The call changed.
    Goal(Step),
    /// A call to make first.
    First(Step),
    /// A call to make first and the call changed.
    Both(Step, Step),
}

/// How far a call got: the calls before it, the call, whether it then succeeds, and whether it
/// got past anything.
struct Reached {
    first: Vec<Step>,
    goal: Step,
    succeeded: bool,
    further: bool,
}

impl Reached {
    fn sequence(mut self) -> Vec<Step> {
        self.first.push(self.goal);
        self.first
    }
}

/// One pursuit, whose calls all run from `base` and are undone.
struct Search<'s, 'a> {
    probe: &'s mut Interp<'a, Origins>,
    tree: &'s mut Tree,
    known: &'s Known<'s>,
    base: State,
    made: u64,
}

impl Search<'_, '_> {
    /// Gets `goal`, made after `first`, as far as it can.
    fn unblock(&mut self, first: Vec<Step>, goal: Step, depth: usize) -> Reached {
        let mut reached = Reached {
            first,
            goal,
            succeeded: false,
            further: false,
        };
        let Some(mut look) = self.look(&reached.first, &reached.goal, None) else {
            return reached;
        };
        let mut passed: Vec<Site> = Vec::new();
        for _ in 0..MAX_ROUNDS {
            let Some(site) = look.site else {
                break;
            };
            passed.push(site);
            let Some((first, goal, next)) = self.turn(&reached, look, &passed, depth) else {
                return reached;
            };
            look = next;
            reached = Reached {
                first,
                goal,
                succeeded: look.succeeded,
                further: true,
            };
        }
        reached.succeeded = look.succeeded;
        reached
    }

    /// The first of `look`'s fixes to get `at`'s call further, past none of `passed` again: the
    /// calls to make first, the call, and what its rerun found.
    fn turn(
        &mut self,
        at: &Reached,
        look: Look,
        passed: &[Site],
        depth: usize,
    ) -> Option<(Vec<Step>, Step, Look)> {
        let further = |new: &Look| {
            !new.broke
                && (new.succeeded
                    || new.conds > look.conds
                        && new.site.is_none_or(|site| !passed.contains(&site)))
        };
        let mut broken: Vec<Step> = Vec::new();
        for fix in look.fixes {
            let (made, goal) = match fix {
                Fix::Goal(goal) => (None, goal),
                Fix::First(made) => (Some(made), at.goal.clone()),
                Fix::Both(made, goal) => (Some(made), goal),
            };
            if at.first.len() + usize::from(made.is_some()) > MAX_FIRST {
                continue;
            }
            let mut first = at.first.clone();
            first.extend(made.clone());
            let new = self.look(&first, &goal, Some(look.conds))?;
            if further(&new) {
                return Some((first, goal, new));
            }
            if new.broke {
                broken.extend(made);
            }
        }
        if depth == MAX_DEPTH {
            return None;
        }
        broken.dedup_by_key(|step| step.callee);
        for made in broken.into_iter().take(MAX_BROKEN) {
            let own = self.unblock(at.first.clone(), made, depth + 1);
            if !own.succeeded || own.first.len() >= MAX_FIRST {
                continue;
            }
            let first = own.sequence();
            let new = self.look(&first, &at.goal, Some(look.conds))?;
            if further(&new) {
                return Some((first, at.goal.clone(), new));
            }
        }
        None
    }

    /// Runs `goal` after `first` from the base and undoes them; `None` once the pursuit or the
    /// campaign has no calls left for them. What stopped `goal` is looked for only where it
    /// ran more branches than `least`: a run that got no further is dropped, and tagging one
    /// takes several times what running it does.
    fn look(&mut self, first: &[Step], goal: &Step, least: Option<usize>) -> Option<Look> {
        let calls = u64::try_from(first.len()).ok()? + 1;
        if self.made + calls > FUEL || !(self.known.within)(self.made, calls) {
            return None;
        }
        self.made += calls;
        self.tree.load(self.probe, self.base);
        let mut look = Look {
            succeeded: false,
            broke: false,
            site: None,
            fixes: Vec::new(),
            conds: 0,
        };
        // The states made on the way, each undone in turn.
        let mut kept = 0;
        for step in first {
            kept += usize::from(self.wait(step));
            if !self.call(step, Origins::counting()) {
                self.tree.discard(self.probe);
                look.broke = true;
                break;
            }
            self.tree.keep(self.probe);
            kept += 1;
        }
        if !look.broke {
            kept += usize::from(self.wait(goal));
            look.succeeded = self.call(goal, Origins::counting());
            look.conds = self.probe.rec.branches();
            // Back to the state the call ran from, which its fixes are for.
            self.tree.discard(self.probe);
            if !look.succeeded && least.is_none_or(|least| look.conds > least) {
                self.call(goal, Origins::with_formulas());
                self.tree.discard(self.probe);
                let origins = std::mem::take(&mut self.probe.rec);
                debug_assert_eq!(origins.branches(), look.conds, "both runs of a call");
                (look.site, look.fixes) = self.stop(&origins, goal);
            }
        }
        for _ in 0..kept {
            self.tree.forget(self.probe);
        }
        Some(look)
    }

    /// Waits what `step` does before its call, as a state of its own: whether it does.
    fn wait(&mut self, step: &Step) -> bool {
        let (time, blocks) = step.call.delay;
        let waits = !(time.is_zero() && blocks.is_zero());
        if waits {
            self.tree.wait(self.probe, time, blocks);
        }
        waits
    }

    /// Makes `step`'s call, without its wait, into `rec`: whether it succeeded.
    fn call(&mut self, step: &Step, rec: Origins) -> bool {
        self.probe.rec = rec;
        let mut call = step.call.clone();
        call.delay = Default::default();
        let outcome = replay::run_call(self.probe, &call);
        outcome.as_ref().is_ok_and(replay::succeeded)
    }

    /// The last branch of `goal` something known decided, and what may turn it and the few
    /// before it: the last one's first, then the others'.
    fn stop(&self, origins: &Origins, goal: &Step) -> (Option<Site>, Vec<Fix>) {
        let mut lists: Vec<(Site, std::vec::IntoIter<Fix>)> = Vec::new();
        for cond in origins.conds.iter().rev().take(MAX_CONDS) {
            let site = (cond.code, cond.pc);
            if lists.iter().any(|&(done, _)| done == site) {
                continue;
            }
            let fixes = self.fixes(origins, cond.cond, goal);
            if !fixes.is_empty() {
                lists.push((site, fixes.into_iter()));
            }
            if lists.len() == MAX_BACK {
                break;
            }
        }
        let last = lists.first().map(|&(site, _)| site);
        let mut fixes = Vec::new();
        while fixes.len() < MAX_FIXES {
            let before = fixes.len();
            for (at, (_, list)) in lists.iter_mut().enumerate() {
                fixes.extend(list.by_ref().take(if at == 0 { 4 } else { 2 }));
            }
            if fixes.len() == before {
                break;
            }
        }
        fixes.truncate(MAX_FIXES);
        (last, fixes)
    }

    /// What may change the condition `cond` of `goal`, in the state it ran from.
    fn fixes(&self, origins: &Origins, cond: Tag, goal: &Step) -> Vec<Fix> {
        let seen = comparison(origins, cond);
        let mut sources = Sources::default();
        sources.add(origins, cond, None, DEPTH);
        let mut fixes = Vec::new();
        let most = (self.known.most)(goal, &self.probe.world);
        if let Some(seen) = seen
            && (sources.argument || sources.value && !most.is_zero())
        {
            let state = (&self.probe.world, &self.probe.block);
            let aimed = formula::aimed(origins, seen, goal, state, most);
            fixes.extend(aimed.into_iter().take(6).map(Fix::Goal));
        }
        if let Some(seen) = seen
            && let Some(delays) = self.known.delays
            && sources.time
        {
            let gap = seen.values.0.abs_diff(seen.values.1);
            for wait in [gap, gap.saturating_add(U256::ONE)] {
                if !wait.is_zero() && wait <= U256::from(delays.time) {
                    let mut later = goal.clone();
                    let (time, blocks) = goal.call.delay;
                    later.call.delay = (time.saturating_add(wait), blocks.max(U256::ONE));
                    fixes.push(Fix::Goal(later));
                }
            }
        }
        if sources.caller {
            let others = self.known.senders.iter();
            let others = others.filter(|&&sender| sender != goal.call.sender);
            fixes.extend(others.take(4).map(|&sender| {
                let mut other = goal.clone();
                other.call.sender = sender;
                Fix::Goal(other)
            }));
        }
        // Calls that may set enough, tried after those that set anything.
        let mut enough = Vec::new();
        for read in sources.reads.into_iter().take(4) {
            self.write(origins, read, goal, (&mut fixes, &mut enough));
        }
        fixes.extend(few(enough));
        fixes
    }

    /// Adds what may change the slot `read` of `goal`: calls that wrote it, those whose value
    /// compares otherwise first and those that wrote what it holds last; for a mapping's entry, another key of it in the argument that
    /// gave this one, and calls that wrote another entry, with this key. To `enough` go those
    /// calls with the amount the comparison asks for ([`Search::raised`]).
    fn write(
        &self,
        origins: &Origins,
        read: Read,
        goal: &Step,
        (fixes, enough): (&mut Vec<Fix>, &mut Vec<Step>),
    ) {
        let Known { writers, keys, .. } = self.known;
        let held = |key| formula::stored(&self.probe.world, read.address, key).unwrap_or_default();
        let now = held(read.key);
        let same = |wrote: U256| {
            read.against
                .is_none_or(|other| now.cmp(&other) == wrote.cmp(&other))
        };
        // One that wrote what the slot holds now comes last: it may add as much again.
        let mut wrote: Vec<(bool, bool, &Step)> = writers
            .at(read.address, read.key)
            .rev()
            .map(|(step, wrote)| (wrote == now, same(wrote), step))
            .collect();
        wrote.sort_by_key(|&(held, same, _)| (held, same));
        for &(.., writer) in &wrote {
            enough.extend(self.raised(writer, None, (now, read.against)));
        }
        fixes.extend(few(wrote.into_iter().map(|(.., step)| step.clone())));
        let Some((key, (word, base))) = entry(origins, read.slot, 4) else {
            return;
        };
        let mapping = (read.address, base);
        let mut from = Sources::default();
        from.add(origins, key, None, DEPTH / 2);
        if from.argument
            && let Some(leaf) = goal.leaves().iter().position(|&leaf| leaf == word)
        {
            let others = keys.known(mapping).filter(|&(other, _)| other != word);
            for (other, slot) in others.take(6) {
                let aimed = goal.with_leaf(leaf, other);
                if !held(slot).is_zero() {
                    fixes.push(Fix::Goal(aimed));
                } else if let Some((first, _)) = writers
                    .at(read.address, slot)
                    .rfind(|(_, wrote)| !wrote.is_zero())
                {
                    fixes.push(Fix::Both(first.clone(), aimed));
                }
            }
        }
        let mut keyed = Vec::new();
        for (writer, leaf) in writers.under(mapping) {
            let writer = writer.with_leaf(leaf, word);
            enough.extend(self.raised(&writer, Some(leaf), (now, read.against)));
            keyed.push(writer);
        }
        fixes.extend(few(keyed));
    }

    /// `writer`, which wrote a slot that holds `now` and was compared with a word, with its
    /// amount at what the slot lacks of the word, as a deposit adds to what is there, and at a
    /// hundred times the word, as it may count in smaller units. Its amount is the ether it
    /// sent, unless an argument says as much, or else one of its first two numbers but the
    /// mapping's key, `key`. None if the slot holds enough.
    fn raised(
        &self,
        writer: &Step,
        key: Option<usize>,
        (now, against): (U256, Option<U256>),
    ) -> Vec<Step> {
        let Some(need) = against.filter(|&need| need > now) else {
            return Vec::new();
        };
        let amounts = [need - now, need.saturating_mul(U256::from(100))];
        let most = (self.known.most)(writer, &self.probe.world);
        let sent = writer.call.value;
        if !sent.is_zero() && !writer.leaves().contains(&sent) {
            let raised = amounts.into_iter().filter(|&amount| amount <= most);
            return raised
                .map(|amount| {
                    let mut raised = writer.clone();
                    raised.call.value = amount;
                    raised
                })
                .collect();
        }
        input::leaves(&writer.args)
            .into_iter()
            .enumerate()
            .filter(|&(at, (scalar, _))| Some(at) != key && matches!(scalar, Some(Scalar::Uint(_))))
            .take(2)
            .flat_map(|(at, _)| amounts.map(|amount| writer.with_amount(at, amount, most)))
            .collect()
    }
}

/// `steps` as calls to make first, but for the later ones of a function that has
/// [`MAX_ALIKE`] among them.
fn few(steps: impl IntoIterator<Item = Step>) -> impl Iterator<Item = Fix> {
    let mut counts: FxHashMap<usize, usize> = FxHashMap::default();
    steps
        .into_iter()
        .filter(move |step| {
            let count = counts.entry(step.callee).or_default();
            *count += 1;
            *count <= MAX_ALIKE
        })
        .map(Fix::First)
}

/// A slot a word was read from, and the word it was compared with, if it was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Read {
    address: Address,
    slot: Tag,
    key: U256,
    against: Option<U256>,
}

/// What a word was made of.
#[derive(Debug, Default, PartialEq, Eq)]
struct Sources {
    reads: Vec<Read>,
    argument: bool,
    value: bool,
    time: bool,
    caller: bool,
}

impl Sources {
    /// Adds the sources of the word tagged `tag`, which was compared with `against`.
    fn add(&mut self, origins: &Origins, tag: Tag, against: Option<U256>, depth: u32) {
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        if let Some(made) = origins.operation(tag) {
            self.add(origins, made.operands.0, against, depth);
            self.add(origins, made.operands.1, against, depth);
            return;
        }
        match origins.node(tag) {
            Node::Load { address, slot, key } => {
                if !self
                    .reads
                    .iter()
                    .any(|read| (read.address, read.key) == (address, key))
                {
                    self.reads.push(Read {
                        address,
                        slot,
                        key,
                        against,
                    });
                }
            }
            Node::Compare { a, b, values, .. } => {
                self.add(origins, a, Some(values.1), depth);
                self.add(origins, b, Some(values.0), depth);
            }
            Node::Returned { inner, .. } | Node::Derived(inner) | Node::Not(inner) => {
                self.add(origins, inner, against, depth);
            }
            Node::Calldata(_) => self.argument = true,
            Node::CallValue => self.value = true,
            Node::Timestamp | Node::Number => self.time = true,
            Node::Caller | Node::Origin => self.caller = true,
            Node::Unknown
            | Node::Const
            | Node::This
            | Node::SelfBalance
            | Node::Balance(_)
            | Node::Hash { .. } => {}
        }
    }
}

/// The mapping lookup `slot` is, or a field of whose entry it is: its key's source, and the
/// key and the mapping's own slot.
fn entry(origins: &Origins, slot: Tag, depth: u32) -> Option<(Tag, (U256, U256))> {
    let depth = depth.checked_sub(1)?;
    if let Some(made) = origins.operation(slot) {
        return entry(origins, made.operands.0, depth)
            .or_else(|| entry(origins, made.operands.1, depth));
    }
    match origins.node(slot) {
        Node::Hash { key, values, .. } => Some((key, values)),
        Node::Derived(inner) => entry(origins, inner, depth),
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
        | Node::Not(_)
        | Node::Compare { .. } => None,
    }
}

/// The comparison the condition `cond` is, under any `ISZERO`s, or the check of a word against
/// zero.
fn comparison(origins: &Origins, cond: Tag) -> Option<&Seen> {
    let made = |tag| {
        origins
            .seen()
            .iter()
            .rev()
            .find(move |seen| seen.result == tag)
    };
    let mut at = cond;
    for _ in 0..8 {
        if let Some(seen) = made(at).filter(|seen| seen.op != 0x15) {
            return Some(seen);
        }
        let (Node::Not(inner) | Node::Derived(inner)) = origins.node(at) else {
            break;
        };
        at = inner;
    }
    made(cond)
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;

    use ouroboros_concrete::{Account, Block, Code, Config};
    use ouroboros_evm::Hardfork;
    use ouroboros_evm::abi::ArgValue;
    use ouroboros_expr::Width;

    use crate::replay::Call;

    const TARGET: Address = Address::with_last_byte(0x42);

    fn word(n: u64) -> U256 {
        U256::from(n)
    }

    /// A call to the target of function `selector` with `n` as its argument, after `wait`
    /// seconds.
    fn step(selector: u8, n: u64, wait: u64) -> Step {
        let args = vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), word(n))];
        Step {
            call: Call {
                sender: Address::with_last_byte(0x11),
                value: U256::ZERO,
                delay: (word(wait), U256::ZERO),
                to: Some(TARGET),
                calldata: input::calldata([selector, 0, 0, 0], &args),
                reverts: false,
            },
            callee: usize::from(selector),
            args,
        }
    }

    /// A target whose function 1 stores its argument plus the time in slot 0, whose function 2
    /// reverts unless its argument is what slot 0 holds, and whose function 3 always reverts.
    fn target() -> (Interp<'static, Trace>, Tree) {
        let code = [
            // The selector's first byte: PUSH0 CALLDATALOAD PUSH1 248 SHR.
            0x5f, 0x35, 0x60, 248, 0x1c, // DUP1 PUSH1 1 EQ PUSH1 21 JUMPI.
            0x80, 0x60, 1, 0x14, 0x60, 21, 0x57, // PUSH1 2 EQ PUSH1 30 JUMPI.
            0x60, 2, 0x14, 0x60, 30, 0x57, // PUSH0 PUSH0 REVERT.
            0x5f, 0x5f, 0xfd,
            // 21: PUSH1 4 CALLDATALOAD TIMESTAMP ADD PUSH0 SSTORE STOP.
            0x5b, 0x60, 4, 0x35, 0x42, 0x01, 0x5f, 0x55, 0x00,
            // 30: PUSH1 4 CALLDATALOAD PUSH0 SLOAD EQ PUSH1 43 JUMPI, or a revert.
            0x5b, 0x60, 4, 0x35, 0x5f, 0x54, 0x14, 0x60, 43, 0x57, 0x5f, 0x5f, 0xfd,
            // 43: STOP.
            0x5b, 0x00,
        ];
        running(&code)
    }

    /// A target of `code`, at time 1,000.
    fn running(code: &[u8]) -> (Interp<'static, Trace>, Tree) {
        let mut world = World::default();
        world.accounts.insert(
            TARGET,
            Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka))),
        );
        let config = Config {
            tx_gas_cap: false,
            ..Config::default()
        };
        let block = Block {
            timestamp: word(1000),
            ..Block::default()
        };
        let interp = Interp::new(world, block, config, Trace::default());
        let tree = Tree::new(&interp);
        (interp, tree)
    }

    /// What a campaign with one sender and no waits knows.
    fn known<'k>(
        (writers, keys): (&'k Writers, &'k Keys),
        within: &'k dyn Fn(u64, u64) -> bool,
    ) -> Known<'k> {
        Known {
            writers,
            keys,
            senders: &[],
            delays: None,
            most: &|_, _| U256::ZERO,
            within,
        }
    }

    /// The fixes for a stopped call are for the state it ran from, its earlier calls made and
    /// its wait over, and a look leaves the tree as it was.
    #[test]
    fn fixes_read_the_state_the_earlier_calls_left() {
        let (interp, mut tree) = target();
        let (mut probe, _) = interp.with_recorder(Origins::new());
        let (writers, keys) = (Writers::default(), Keys::default());
        let known = known((&writers, &keys), &|_, _| true);
        let mut search = Search {
            probe: &mut probe,
            tree: &mut tree,
            known: &known,
            base: State::ROOT,
            made: 0,
        };
        // Slot 0 is then 500 more than the time, which the wait made 1,010.
        let first = [step(1, 500, 10)];
        let look = search.look(&first, &step(2, 5, 20), None).unwrap();
        assert!(!look.succeeded && !look.broke && look.site.is_some());
        let aimed: Vec<Vec<U256>> = look
            .fixes
            .iter()
            .map(|fix| match fix {
                Fix::Goal(goal) => goal.leaves(),
                Fix::First(_) | Fix::Both(..) => panic!("no call wrote anything"),
            })
            .collect();
        assert_eq!(aimed.first(), Some(&vec![word(1510)]), "{aimed:?}");
        assert!(
            search
                .look(&first, &step(2, 1510, 20), None)
                .unwrap()
                .succeeded
        );
        // A call before it that reverts is told apart.
        let look = search.look(&[step(3, 0, 0)], &step(2, 5, 0), None).unwrap();
        assert!(look.broke && look.fixes.is_empty());
        assert_eq!(search.made, 6);
        assert_eq!((tree.len(), tree.loaded()), (1, State::ROOT));
        assert_eq!(probe.block.timestamp, word(1000));
    }

    /// What stops a call is looked for only where it ran more branches than it must.
    #[test]
    fn a_run_that_got_no_further_is_not_looked_into() {
        let (interp, mut tree) = target();
        let (mut probe, _) = interp.with_recorder(Origins::new());
        let (writers, keys) = (Writers::default(), Keys::default());
        let known = known((&writers, &keys), &|_, _| true);
        let mut search = Search {
            probe: &mut probe,
            tree: &mut tree,
            known: &known,
            base: State::ROOT,
            made: 0,
        };
        let goal = step(2, 5, 20);
        let conds = search.look(&[], &goal, None).unwrap().conds;
        assert!(conds > 0);
        let further = search.look(&[], &goal, Some(conds - 1)).unwrap();
        assert!(further.site.is_some() && !further.fixes.is_empty());
        let same = search.look(&[], &goal, Some(conds)).unwrap();
        assert!(same.site.is_none() && same.fixes.is_empty());
        assert_eq!(
            (same.conds, same.succeeded, same.broke),
            (conds, false, false)
        );
        assert_eq!((tree.len(), tree.loaded()), (1, State::ROOT));
        assert_eq!(probe.block.timestamp, word(1000));
    }

    /// A check of the value sent is met by sending what it asks for, up to what the call may
    /// send; a call that may send none, as to a function that isn't payable, isn't stopped by it.
    #[test]
    fn a_stopped_calls_value_is_set_within_what_it_may_send() {
        // CALLVALUE PUSH1 100 EQ PUSH1 10 JUMPI PUSH0 PUSH0 REVERT, then 10: STOP.
        let code = [
            0x34, 0x60, 100, 0x14, 0x60, 10, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00,
        ];
        for (most, sent) in [(0, None), (99, None), (100, Some(100))] {
            let (interp, mut tree) = running(&code);
            let (mut probe, _) = interp.with_recorder(Origins::new());
            let (writers, keys) = (Writers::default(), Keys::default());
            let known = Known {
                most: &|_, _| word(most),
                ..known((&writers, &keys), &|_, _| true)
            };
            let mut search = Search {
                probe: &mut probe,
                tree: &mut tree,
                known: &known,
                base: State::ROOT,
                made: 0,
            };
            let look = search.look(&[], &step(2, 5, 0), None).unwrap();
            assert_eq!(look.site.is_some(), sent.is_some(), "{most}");
            let values: Vec<U256> = look
                .fixes
                .iter()
                .map(|fix| match fix {
                    Fix::Goal(goal) => goal.call.value,
                    Fix::First(_) | Fix::Both(..) => panic!("no call wrote anything"),
                })
                .collect();
            assert_eq!(
                values,
                sent.map(word).into_iter().collect::<Vec<_>>(),
                "{most}"
            );
        }
    }

    /// A call that wrote what the slot holds now is still tried, after those that wrote
    /// something else: a deposit made again adds as much again.
    #[test]
    fn a_call_that_wrote_what_a_slot_holds_is_tried_last() {
        let (mut interp, mut tree) = target();
        let mut writers = Writers::default();
        for deposit in [step(1, 9, 0), step(1, 7, 0)] {
            interp.rec.clear();
            assert!(replay::run_call(&mut interp, &deposit.call).is_ok());
            writers.learn(&deposit, &interp.rec);
            tree.discard(&mut interp);
        }
        let (mut probe, _) = interp.with_recorder(Origins::new());
        let keys = Keys::default();
        let known = known((&writers, &keys), &|_, _| true);
        let mut search = Search {
            probe: &mut probe,
            tree: &mut tree,
            known: &known,
            base: State::ROOT,
            made: 0,
        };
        let look = search.look(&[step(1, 7, 0)], &step(2, 5, 0), None).unwrap();
        let first: Vec<Vec<U256>> = look
            .fixes
            .iter()
            .filter_map(|fix| match fix {
                Fix::First(made) => Some(made.leaves()),
                Fix::Goal(_) | Fix::Both(..) => None,
            })
            .collect();
        assert_eq!(first, [[word(9)], [word(7)]]);
    }

    /// A call that wrote less than a check asks for is tried with what the slot lacks, in the
    /// ether it sent or, if it sent none, its argument, and within what it may send.
    #[test]
    fn a_call_that_wrote_too_little_is_made_again_with_what_is_missing() {
        // Function 1 adds its argument and the ether sent to slot 0; the others revert unless
        // it holds 1,000.
        let code = [
            // PUSH0 CALLDATALOAD PUSH1 248 SHR PUSH1 1 EQ PUSH1 23 JUMPI.
            0x5f, 0x35, 0x60, 248, 0x1c, 0x60, 1, 0x14, 0x60, 23, 0x57,
            // PUSH2 1000 PUSH0 SLOAD EQ PUSH1 34 JUMPI PUSH0 PUSH0 REVERT.
            0x61, 3, 232, 0x5f, 0x54, 0x14, 0x60, 34, 0x57, 0x5f, 0x5f, 0xfd,
            // 23: PUSH1 4 CALLDATALOAD CALLVALUE ADD PUSH0 SLOAD ADD PUSH0 SSTORE.
            0x5b, 0x60, 4, 0x35, 0x34, 0x01, 0x5f, 0x54, 0x01, 0x5f, 0x55, // 34: STOP.
            0x5b, 0x00,
        ];
        let paid = |value: u64| {
            let mut paid = step(1, 0, 0);
            paid.call.value = word(value);
            paid
        };
        let ether = |step: &Step| step.call.value;
        let argument = |step: &Step| step.leaves()[0];
        type Amount = fn(&Step) -> U256;
        for (deposit, amount, first, most, tried) in [
            (step(1, 9, 0), argument as Amount, 0, 0, vec![1000, 100_000]),
            (step(1, 9, 0), argument, 1, 0, vec![991, 100_000]),
            (paid(9), ether, 0, 5_000, vec![1000]),
            (paid(9), ether, 1, 5_000, vec![991]),
            (paid(9), ether, 0, 999, vec![]),
        ] {
            let (mut interp, _) = running(&code);
            let rich = Address::with_last_byte(0x11);
            let mut account = Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)));
            account.balance = word(10_000);
            interp.world.accounts.insert(rich, account);
            let mut tree = Tree::new(&interp);
            let mut writers = Writers::default();
            interp.rec.clear();
            assert!(replay::run_call(&mut interp, &deposit.call).is_ok());
            writers.learn(&deposit, &interp.rec);
            tree.discard(&mut interp);
            let (mut probe, _) = interp.with_recorder(Origins::new());
            let keys = Keys::default();
            let known = Known {
                most: &|_, _| word(most),
                ..known((&writers, &keys), &|_, _| true)
            };
            let mut search = Search {
                probe: &mut probe,
                tree: &mut tree,
                known: &known,
                base: State::ROOT,
                made: 0,
            };
            let before = vec![deposit.clone(); first];
            let look = search.look(&before, &step(2, 5, 0), None).unwrap();
            let amounts: Vec<U256> = look
                .fixes
                .iter()
                .filter_map(|fix| match fix {
                    Fix::First(made) => Some(amount(made)),
                    Fix::Goal(_) | Fix::Both(..) => None,
                })
                .filter(|&amount| amount != word(9))
                .collect();
            assert_eq!(amounts, tried.iter().copied().map(word).collect::<Vec<_>>());
            if let Some(&missing) = tried.first() {
                let mut all = before;
                all.push(if deposit.call.value.is_zero() {
                    step(1, missing, 0)
                } else {
                    paid(missing)
                });
                assert!(search.look(&all, &step(2, 5, 0), None).unwrap().succeeded);
            }
        }
    }

    /// A pursuit gets a stopped call through by its argument, counts its calls and takes no
    /// more than are left.
    #[test]
    fn a_pursuit_gets_a_stopped_call_through_within_the_calls_left() {
        let (interp, mut tree) = target();
        let mut rng = Rng::new(1);
        let mut unblock = Unblock::new(20, 4);
        assert!(!unblock.due(WARM_UP) && unblock.due(WARM_UP + 1));
        unblock.stopped(&tree, State::ROOT, &step(2, 5, 0), false);
        let (writers, keys) = (Writers::default(), Keys::default());
        let learned = (&writers, &keys);
        // Twice with no calls left, and then the function sits a pursuit out.
        let mut interp = interp;
        for within in [false, false, true] {
            let pursuit;
            (interp, pursuit) =
                unblock.pursue(interp, &mut tree, &known(learned, &|_, _| within), &mut rng);
            assert!(pursuit.calls == 0 && pursuit.found.is_none());
        }
        let within = |made, more| made + more <= 2;
        let (_, pursuit) = unblock.pursue(interp, &mut tree, &known(learned, &within), &mut rng);
        let (state, steps) = pursuit.found.unwrap();
        assert_eq!((pursuit.calls, state, steps.len()), (2, State::ROOT, 1));
        assert_eq!(steps[0].leaves(), [U256::ZERO]);
    }

    /// Only a function that fails more than twice for each success is pursued, the rarer its
    /// successes the likelier, and none whose calls' states are gone or that a pursuit made.
    #[test]
    fn functions_that_seldom_succeed_are_pursued() {
        let (interp, mut tree) = target();
        let mut unblock = Unblock::new(20, 4);
        let stop = |unblock: &mut Unblock, tree: &Tree, state, pursued| {
            unblock.stopped(tree, state, &step(2, 5, 0), pursued);
        };
        stop(&mut unblock, &tree, State::ROOT, true);
        assert_eq!(unblock.functions[2].weight(1), 0, "nothing kept");
        let state = tree.keep(&interp);
        stop(&mut unblock, &tree, state, false);
        assert_eq!(unblock.functions[2].weight(1), 1025);
        unblock.passed(2);
        assert_eq!(unblock.functions[2].weight(1), 0, "one in three succeeds");
        for _ in 0..2 {
            stop(&mut unblock, &tree, state, false);
        }
        assert_eq!(unblock.functions[2].weight(1), 513);
        for _ in 0..MAX_STOPPED {
            stop(&mut unblock, &tree, state, false);
        }
        assert_eq!(unblock.functions[2].stopped.len(), MAX_STOPPED);
    }

    /// The share spent falls to a tenth while pursuits get nowhere.
    #[test]
    fn less_is_spent_while_nothing_gets_further() {
        let mut unblock = Unblock::new(20, 0);
        unblock.spent = 1999;
        assert!(unblock.due(10_000));
        unblock.spent = 2000;
        assert!(!unblock.due(10_000));
        unblock.paid = 0;
        unblock.spent = 199;
        assert!(unblock.due(10_000));
        unblock.spent = 200;
        assert!(!unblock.due(10_000));
        assert!(!Unblock::new(0, 0).due(10_000) && !Unblock::new(0, 0).on());
    }
}
