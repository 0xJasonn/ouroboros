//! Raises the value a sequence of calls ends at, for an objective ([`super::objective`]).
//!
//! The campaign's own calls find which functions to call in which order; a climb takes one
//! such sequence and searches the rest: how much each call passes and sends, how many times
//! a block of calls repeats, which calls it needs. It is the inner problem of Mamori's and
//! Verite's searches for the most profitable attack, solved here without a model of the
//! contracts, on the campaign's own tree of states: a change to call `i` reruns only the
//! calls from `i` on.
//!
//! Two things make single changes fail on real protocols, and each has its move:
//! - Amounts are tied: a larger borrow needs a larger deposit. Groups of amounts grow
//!   together, and a change that loses is followed by a search over one other amount from
//!   where it left ([`Climb::follow`]).
//! - The best amount is on the edge of a revert. A search doubles its steps while they gain
//!   and quarters them once they don't, which closes in on the edge, and a word the call
//!   compared the amount with is tried as it is ([`Climb::snap`]).
//!
//! What no step from the amounts now reaches, such as the pair two equations allow, is asked of
//! the engine, with `--symbolic-worker`, once a sequence has only the calls it needs
//! ([`Climb::solve`]).

use std::ops::ControlFlow;
use std::time::{Duration, Instant};

use alloy_primitives::{Address, I256, U256};
use ouroboros_concrete::input::{self, Rng};
use ouroboros_concrete::{Halt, Interp, Outcome, State, Trace, Tree};
use ouroboros_evm::abi::{ArgValue, Scalar};
use ouroboros_evm::forge_env::SENDER;
use ouroboros_expr::Width;
use ouroboros_smt::SolverError;

use rustc_hash::FxHashSet;

use super::keys::{self, Keys};
use super::worker::env_of;
use super::{Callee, Context, MAX_HINTS, Step, calldata, delay, hints, sent, sent_at_most};
use crate::artifacts::{Artifact, Index};
use crate::chimera::{Chimera, Delays};
use crate::diagnose;
use crate::replay::{self, Call};
use crate::runner::Options;
use crate::runner::raise::{Ask, raise_call};

/// The most calls a sequence has: an objective that rises with every call has no largest
/// value, and the longer the sequence, the more each change to it costs to try.
pub(super) const LONGEST: usize = 200;

/// The most calls in a block that repeats, unless it is the whole sequence.
const BLOCK: usize = 3;

/// How many blocks a climb repeats before anything else, once the sequence is tuned.
const REPEATS: usize = 4;

/// The most times a call that reverts is mended.
const MENDS: usize = 4;

/// How many steps in a row may fail to gain before a search along one direction ends: with
/// a quarter of the step after each, the last is 1/4096 of the first that failed.
const MISSES: u32 = 6;

/// The time the engine may take before it is held to half of the campaign's: a campaign of
/// cheap calls is over in a second or two, less than one request takes.
const SOLVE_ALLOWANCE: Duration = Duration::from_secs(10);

/// The time one request to the engine may take, and one query of it.
const SOLVE_TIME: Duration = Duration::from_secs(2);
const QUERY_TIME: Duration = Duration::from_millis(500);

/// The most calls that may follow the one the engine is asked about: each multiplies the
/// paths, and its conditions the queries.
const SOLVE_REST: usize = 8;

/// The first step of a search is at least this power of two smaller than the amount: the
/// value is worth no more calls for less.
const FINEST: usize = 24;

/// What a climb takes from the campaign.
pub(super) struct Setting<'c, 'a> {
    pub(super) context: &'c Context<'c, 'a>,
    pub(super) keys: &'c Keys,
    pub(super) senders: &'c [Address],
    pub(super) delays: Option<Delays>,
    pub(super) chimera: Option<&'c Chimera>,
    /// With `--symbolic-worker`, the engine to ask for a call's inputs.
    pub(super) solving: Option<&'c mut Solving<'a>>,
}

/// The engine a campaign's climbs ask for a call's inputs ([`Climb::solve`]), and the time
/// that has taken.
pub(super) struct Solving<'a> {
    engine: (&'a Index, &'a Artifact, &'a Options),
    /// The hash inputs the campaign knows.
    pub(super) preimages: Vec<Vec<u8>>,
    began: Instant,
    spent: Duration,
    /// The calls asked about, each by its sequence and place in it: the answer is the same.
    asked: FxHashSet<(Vec<Call>, usize)>,
}

impl<'a> Solving<'a> {
    pub(super) fn new(engine: (&'a Index, &'a Artifact, &'a Options)) -> Self {
        Self {
            engine,
            preimages: Vec::new(),
            began: Instant::now(),
            spent: Duration::ZERO,
            asked: FxHashSet::default(),
        }
    }

    /// Whether another request fits the engine's share of the campaign's time.
    fn may_ask(&self) -> bool {
        self.spent < SOLVE_ALLOWANCE || self.spent * 2 < self.began.elapsed()
    }
}

/// A way to change a sequence.
#[derive(Clone, Copy, Debug)]
enum Move {
    /// Some amounts together, by steps along one direction.
    Line,
    /// One amount to a word its call compared it with.
    Snap,
    /// One amount, then another from where that left the value.
    Follow,
    /// A block of calls again, more and more times.
    Repeat,
    /// One more call.
    Insert,
    /// One call's argument, sender or wait drawn again, or its place changed.
    Redraw,
}

/// How far the climbs of a sequence have got.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Tuned {
    /// It may have calls it doesn't need.
    No,
    /// It has none, and its amounts may still rise.
    Slim,
    /// It has stopped rising, so its blocks may repeat: a block repeated 80 times makes each
    /// later change to its amounts cost 80 times as much to try.
    Fully,
}

/// How often each move is drawn: by what it has gained for the calls it took, so a protocol
/// that rewards repeating a block gets more of that.
#[derive(Clone, Debug)]
pub(super) struct Moves {
    /// By move: the calls its trials took, and the trials that gained.
    tried: [(Move, u64, u64); 6],
}

impl Default for Moves {
    fn default() -> Self {
        Self {
            tried: [
                Move::Line,
                Move::Snap,
                Move::Follow,
                Move::Repeat,
                Move::Insert,
                Move::Redraw,
            ]
            .map(|kind| (kind, 0, 0)),
        }
    }
}

impl Moves {
    /// The calls a move is credited with before it has made any, so that none is written
    /// off by its first failures.
    const PRIOR: u64 = 256;

    /// The gains and calls behind a move's odds are halved once it has made this many, so
    /// they follow what works now.
    const MEMORY: u64 = 4096;

    /// A move's index, [`Move::Repeat`]'s only if the sequence `repeats`.
    fn draw(&self, rng: &mut Rng, repeats: bool) -> usize {
        let weights = self.tried.map(|(kind, calls, gains)| match kind {
            Move::Repeat if !repeats => 0,
            Move::Line | Move::Snap | Move::Follow | Move::Repeat | Move::Insert | Move::Redraw => {
                (1 + gains) * 1_000_000 / (Self::PRIOR + calls)
            }
        });
        let mut draw = rng.next_u64() % weights.iter().sum::<u64>().max(1);
        for (at, weight) in weights.into_iter().enumerate() {
            match draw.checked_sub(weight) {
                Some(left) => draw = left,
                None => return at,
            }
        }
        0
    }

    fn record(&mut self, at: usize, calls: u64, gained: bool) {
        if let Some((_, tried, gains)) = self.tried.get_mut(at) {
            *tried += calls;
            *gains += u64::from(gained);
            if *tried > Self::MEMORY {
                *tried /= 2;
                *gains /= 2;
            }
        }
    }
}

/// An amount a climb changes: an integer among a call's arguments, by its leaf, or what the
/// call is sent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Leaf(usize, Scalar),
    Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Amount {
    step: usize,
    place: Place,
}

/// How far a step moves an amount.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Size {
    Units(U256),
    /// This many 2^32ths of the amount, at least one unit.
    Part(U256),
}

impl Size {
    fn of(self, amount: U256) -> U256 {
        match self {
            Self::Units(units) => units,
            Self::Part(part) => amount
                .checked_mul(part)
                .map_or_else(
                    || (amount >> 32usize).saturating_mul(part),
                    |all| all >> 32usize,
                )
                .max(U256::from(1u8)),
        }
    }

    fn times(self, change: impl Fn(U256) -> U256) -> Self {
        match self {
            Self::Units(units) => Self::Units(change(units)),
            Self::Part(part) => Self::Part(change(part)),
        }
    }

    fn is_zero(self) -> bool {
        match self {
            Self::Units(size) | Self::Part(size) => size.is_zero(),
        }
    }
}

/// `word`, an integer of type `scalar`, moved `up` or down by `size`, stopping at the
/// type's ends.
pub(crate) fn moved(word: U256, scalar: Scalar, size: Size, up: bool) -> U256 {
    // Signed words are ordered from the least one, so both kinds move the same way.
    let (mask, offset) = match scalar {
        Scalar::Int(_) => (
            input::mask(scalar),
            (input::mask(scalar) >> 1usize) + U256::from(1u8),
        ),
        Scalar::Uint(_) | Scalar::FixedBytes(_) | Scalar::Bool | Scalar::Address => {
            (input::mask(scalar), U256::ZERO)
        }
    };
    let ordered = word ^ offset;
    let magnitude = if offset.is_zero() {
        ordered
    } else {
        ordered.abs_diff(offset)
    };
    let by = size.of(magnitude);
    let to = if up {
        ordered.saturating_add(by).min(mask)
    } else {
        ordered.saturating_sub(by)
    };
    to ^ offset
}

/// Searches along one direction from a point worth `at`, by steps from `size` on that double
/// while they gain and quarter once they don't, the other way too if the first doesn't.
/// `attempt` makes a step of a size, `up` or down, from the last that gained, worth its third
/// argument, and gives what it is worth if that is more, or breaks off the search.
pub(crate) fn ascend(
    (mut size, mut up): (Size, bool),
    mut at: I256,
    attempt: &mut dyn FnMut(Size, bool, I256) -> ControlFlow<(), Option<I256>>,
) {
    let (mut misses, mut gained, mut turned) = (0, false, false);
    while misses < MISSES && !size.is_zero() {
        let ControlFlow::Continue(value) = attempt(size, up, at) else {
            return;
        };
        if let Some(value) = value {
            at = value;
            (misses, gained) = (0, true);
            size = size.times(|size| size.saturating_mul(U256::from(2u8)));
        } else if !gained && !turned {
            (turned, up) = (true, !up);
        } else {
            misses += 1;
            size = size.times(|size| size >> 2usize);
        }
    }
}

/// A step to start a search of an amount of `word` with: a part of it, as small as
/// `2^-finest`, large ones more often, or, of a zero, any power of two.
pub(crate) fn first_size(rng: &mut Rng, word: U256, finest: usize) -> Size {
    if word.is_zero() {
        return Size::Units(U256::from(1u8) << rng.below(90));
    }
    let most = 1 + rng.below(finest);
    Size::Units((word >> rng.below(most)).max(U256::from(1u8)))
}

/// The amounts in range that `word` clamps to, given the words a call compared it with
/// (`compared`) and the moduli it was reduced by (`moduli`): what forge-std's `bound` and
/// Recon's `between` give for each pair of bounds, and `word % n`.
fn unclamped(word: U256, compared: &[U256]) -> Vec<U256> {
    let one = U256::from(1u8);
    let mut out = Vec::new();
    let lows = || compared.iter().copied().chain([U256::ZERO]);
    for &high in compared {
        for low in lows().filter(|&low| low < high) {
            if (low..=high).contains(&word) {
                continue;
            }
            let Some(size) = (high - low).checked_add(one) else {
                continue;
            };
            out.push(low + word % size);
            out.push(if word > high {
                match (word - high) % size {
                    U256::ZERO => high,
                    rest => low + rest - one,
                }
            } else {
                match (low - word) % size {
                    U256::ZERO => low,
                    rest => high - rest + one,
                }
            });
            // `bound` keeps the ends of the type, and the words next to them, at the ends.
            if U256::MAX - word < U256::from(4u8) {
                out.push(high - (U256::MAX - word).min(high - low));
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out.retain(|&found| found < word);
    out
}

/// What a trial did: the value after its calls and those that took effect, from call
/// `from` of the sequence it changes.
struct Trial {
    value: I256,
    from: usize,
    steps: Vec<Step>,
    states: Vec<State>,
    seen: Vec<Seen>,
}

/// What a call showed of its arguments: the words it compared each leaf with.
type Seen = Vec<(usize, U256)>;

/// One sequence being climbed, its states in the campaign's tree while it is.
pub(super) struct Climb<'s, 'c, 'i, 'a> {
    interp: &'s mut Interp<'i, Trace>,
    tree: &'s mut Tree,
    setting: Setting<'c, 'a>,
    /// The call that returns the value.
    objective: &'s Call,
    rng: &'s mut Rng,
    /// Takes one of the campaign's calls: whether it has one left and time to make it.
    take: &'s mut dyn FnMut() -> bool,
    /// How many more this climb may take, and has taken.
    left: u64,
    taken: u64,
    steps: Vec<Step>,
    /// The state before each step, then the one after them all.
    states: Vec<State>,
    seen: Vec<Seen>,
    value: I256,
}

/// What a climb did for a sequence.
pub(super) struct Climbed {
    /// Its calls now and the value they end at, or `None` if that can't be read.
    pub(super) found: Option<(Vec<Step>, I256)>,
    pub(super) calls: u64,
}

impl<'s, 'c, 'i, 'a> Climb<'s, 'c, 'i, 'a> {
    /// Climbs `steps`, run from the state `setUp()` left, for at most `budget` calls that
    /// `take` grants, and leaves that state loaded. `tuned` is what climbs before have done
    /// for it. One that ends below `least`, the value no calls
    /// leave, only gains calls until it ends above it.
    pub(super) fn run(
        (interp, tree): (&'s mut Interp<'i, Trace>, &'s mut Tree),
        (setting, objective): (Setting<'c, 'a>, &'s Call),
        (steps, tuned, least): (&[Step], Tuned, Option<I256>),
        moves: &mut Moves,
        rng: &'s mut Rng,
        (budget, take): (u64, &'s mut dyn FnMut() -> bool),
    ) -> Climbed {
        let mut climb = Self {
            interp,
            tree,
            setting,
            objective,
            rng,
            take,
            left: budget,
            taken: 0,
            steps: Vec::new(),
            states: vec![State::ROOT],
            seen: Vec::new(),
            value: I256::MIN,
        };
        let Some(first) = climb.trial(steps) else {
            climb.leave();
            return Climbed {
                found: None,
                calls: climb.taken,
            };
        };
        climb.accept(first);
        // Fewer calls, or smaller ones, would only undo what a losing sequence has paid: it
        // needs the call that collects, and counts for nothing until it has it.
        let paid = climb.value;
        if let Some(least) = least
            && paid < least
        {
            climb.value = least;
            while climb.left > 0 && climb.value == least {
                climb.insert();
                climb.left = climb.left.saturating_sub(1);
            }
            if climb.value == least {
                climb.leave();
                return Climbed {
                    found: Some((climb.steps, paid)),
                    calls: climb.taken,
                };
            }
            climb.slim();
        } else if tuned == Tuned::No {
            climb.slim();
        }
        if tuned != Tuned::No {
            climb.solve();
        }
        if tuned == Tuned::Fully {
            for _ in 0..REPEATS {
                climb.repeat();
            }
        }
        while climb.left > 0 && !climb.steps.is_empty() {
            let kind = moves.draw(climb.rng, tuned == Tuned::Fully);
            let before = (climb.taken, climb.value);
            match moves.tried.get(kind).map(|&(kind, ..)| kind) {
                Some(Move::Line) | None => climb.line(),
                Some(Move::Snap) => climb.snap(),
                Some(Move::Follow) => climb.follow(),
                Some(Move::Repeat) => climb.repeat(),
                Some(Move::Insert) => climb.insert(),
                Some(Move::Redraw) => climb.redraw(),
            }
            // A move with nothing to try takes no call; it counts as one, so the loop ends.
            let calls = (climb.taken - before.0).max(1);
            climb.left = climb
                .left
                .saturating_sub(u64::from(climb.taken == before.0));
            moves.record(kind, calls, climb.value > before.1);
        }
        climb.leave();
        Climbed {
            found: Some((climb.steps, climb.value)),
            calls: climb.taken,
        }
    }

    /// Takes the climb's states out of the tree, which has the root loaded after.
    fn leave(&mut self) {
        if let Some(&last) = self.states.last() {
            self.tree.load(self.interp, last);
        }
        while self.tree.loaded() != State::ROOT {
            self.tree.forget(self.interp);
        }
    }

    /// Runs `steps`, those it shares with the sequence at its start aside, and reads the
    /// value; a call that reverts is left out. The tree holds its states until
    /// [`Climb::accept`] or [`Climb::reject`]. `None`, with nothing held, when the calls run
    /// out or the value can't be read.
    fn trial(&mut self, steps: &[Step]) -> Option<Trial> {
        let from = self
            .steps
            .iter()
            .zip(steps)
            .take_while(|(old, new)| old.call == new.call)
            .count();
        self.tree.load(self.interp, *self.states.get(from)?);
        let mut trial = Trial {
            value: I256::MIN,
            from,
            steps: Vec::new(),
            states: Vec::new(),
            seen: Vec::new(),
        };
        for step in steps.get(from..).unwrap_or_default() {
            if self.left == 0 || !(self.take)() {
                self.left = 0;
                self.reject(from);
                return None;
            }
            self.left -= 1;
            self.taken += 1;
            let waits = step.call.delay != (U256::ZERO, U256::ZERO);
            if waits {
                self.tree
                    .wait(self.interp, step.call.delay.0, step.call.delay.1);
            }
            self.interp.rec.clear();
            let outcome = replay::run_call(
                self.interp,
                &Call {
                    delay: (U256::ZERO, U256::ZERO),
                    ..step.call.clone()
                },
            );
            if outcome.as_ref().is_ok_and(replay::succeeded) {
                trial
                    .seen
                    .push(hints(&step.args, &self.interp.rec.compares));
                trial.states.push(self.tree.keep(self.interp));
                trial.steps.push(step.clone());
            } else {
                self.tree.discard(self.interp);
                if waits {
                    self.tree.forget(self.interp);
                }
            }
        }
        let value = measure(self.interp, self.tree, self.objective);
        let Some(value) = value else {
            self.reject(from);
            return None;
        };
        trial.value = value;
        Some(trial)
    }

    /// Undoes a trial from call `from`, the last one run.
    fn reject(&mut self, from: usize) {
        let base = self.states.get(from).copied().unwrap_or(State::ROOT);
        while self.tree.loaded() != base {
            self.tree.forget(self.interp);
        }
    }

    /// Makes `trial`, the last one run, the sequence.
    fn accept(&mut self, trial: Trial) {
        let base = self.states.get(trial.from).copied().unwrap_or(State::ROOT);
        let mut at = self.states.last().copied();
        while let Some(state) = at
            && state != base
        {
            at = self.tree.evict(state);
        }
        self.steps.truncate(trial.from);
        self.states.truncate(trial.from + 1);
        self.seen.truncate(trial.from);
        self.steps.extend(trial.steps);
        self.states.extend(trial.states);
        self.seen.extend(trial.seen);
        self.value = trial.value;
    }

    /// Runs `steps` and keeps them as the sequence if their value is one `good` takes.
    fn attempt(&mut self, steps: &[Step], good: impl Fn(I256, I256) -> bool) -> bool {
        let Some(trial) = self.trial(steps) else {
            return false;
        };
        let good = good(trial.value, self.value);
        if good {
            self.accept(trial);
        } else {
            self.reject(trial.from);
        }
        good
    }

    /// Drops the calls the value doesn't need, halves of the sequence before single calls,
    /// the last ones first: they are the cheapest to try.
    fn slim(&mut self) {
        let mut size = self.steps.len().div_ceil(2);
        while size > 0 && self.left > 0 {
            let mut end = self.steps.len();
            while end > 0 && self.left > 0 {
                let start = end.saturating_sub(size);
                let mut trial = self.steps.clone();
                trial.drain(start..end);
                self.attempt(&trial, |value, old| value >= dusted(old));
                end = start.min(self.steps.len());
            }
            size /= 2;
        }
    }

    /// Every amount of the sequence.
    fn amounts(&self) -> Vec<Amount> {
        let mut out = Vec::new();
        for (step, made) in self.steps.iter().enumerate() {
            out.extend(self.amounts_of(step, made));
        }
        out
    }

    fn amounts_of(&self, step: usize, made: &Step) -> Vec<Amount> {
        let mut out: Vec<Amount> = input::leaves(&made.args)
            .into_iter()
            .enumerate()
            .filter_map(|(leaf, (scalar, _))| match scalar? {
                scalar @ (Scalar::Uint(_) | Scalar::Int(_)) => Some(Amount {
                    step,
                    place: Place::Leaf(leaf, scalar),
                }),
                Scalar::Bool | Scalar::Address | Scalar::FixedBytes(_) => None,
            })
            .collect();
        if !self.most_sent(made.callee, U256::MAX).is_zero() {
            out.push(Amount {
                step,
                place: Place::Value,
            });
        }
        out
    }

    /// The most a call to callee `at` may be sent by a sender that holds `balance`.
    fn most_sent(&self, at: usize, balance: U256) -> U256 {
        self.setting
            .context
            .callees
            .get(at)
            .map_or(U256::ZERO, |callee| {
                sent_at_most(callee.target.function, balance, self.setting.chimera)
            })
    }

    fn word(&self, amount: Amount) -> Option<U256> {
        word_in(&self.steps, amount)
    }

    /// `steps` with each of `amounts` set to its word, or `None` if that changes nothing.
    fn with(&self, steps: &[Step], amounts: &[(Amount, U256)]) -> Option<Vec<Step>> {
        let mut out = steps.to_vec();
        let mut changed = false;
        for &(amount, word) in amounts {
            let step = out.get_mut(amount.step)?;
            match amount.place {
                Place::Leaf(leaf, _) => {
                    let args = input::set_leaf(&step.args, leaf, word);
                    changed |= args != step.args;
                    self.set_args(step, args)?;
                }
                Place::Value => {
                    let value = word.min(self.most_sent(step.callee, U256::MAX));
                    changed |= value != step.call.value;
                    step.call.value = value;
                }
            }
        }
        changed.then_some(out)
    }

    fn set_args(&self, step: &mut Step, args: Vec<ArgValue<U256>>) -> Option<()> {
        let callee = self.setting.context.callees.get(step.callee)?;
        step.call.calldata = calldata(&callee.target, &args);
        step.args = args;
        Some(())
    }

    /// `steps` with every amount of `group` moved by `size`.
    fn shifted(&self, steps: &[Step], group: &[Amount], size: Size, up: bool) -> Option<Vec<Step>> {
        let words: Vec<(Amount, U256)> = group
            .iter()
            .filter_map(|&amount| {
                let scalar = match amount.place {
                    Place::Leaf(_, scalar) => scalar,
                    Place::Value => Scalar::Uint(Width::WORD),
                };
                Some((amount, moved(word_in(steps, amount)?, scalar, size, up)))
            })
            .collect();
        self.with(steps, &words)
    }

    /// Searches along `group` from `start`, which ends at `at` ([`ascend`]), from steps of
    /// `size`. Each one that beats the sequence replaces it.
    fn search(&mut self, start: Vec<Step>, at: I256, group: &[Amount], size: Size) {
        let mut here = start;
        let up = self.rng.one_in(2);
        ascend((size, up), at, &mut |size, up, at| {
            if self.left == 0 {
                return ControlFlow::Break(());
            }
            let Some(steps) = self.shifted(&here, group, size, up) else {
                return ControlFlow::Continue(None);
            };
            let Some(trial) = self.trial(&steps) else {
                return ControlFlow::Continue(None);
            };
            let value = trial.value;
            let best = value > self.value;
            if best {
                self.accept(trial);
            } else {
                self.reject(trial.from);
            }
            if value <= at {
                return ControlFlow::Continue(None);
            }
            here = steps;
            // The sequence leaves out what reverts, so `group` may no longer name its calls.
            if best && self.steps.len() != here.len() {
                return ControlFlow::Break(());
            }
            ControlFlow::Continue(Some(value))
        });
    }

    /// A step to start a search of `amount` with: a part of it, large ones more often, or,
    /// of a zero, any power of two.
    fn first_size(&mut self, amount: Amount) -> Size {
        first_size(self.rng, self.word(amount).unwrap_or_default(), FINEST)
    }

    fn part(&mut self) -> Size {
        let most = 1 + self.rng.below(12);
        Size::Part(U256::from(1u64 << (32 - self.rng.below(most))))
    }

    fn any_amount(&mut self, amounts: &[Amount]) -> Option<Amount> {
        amounts.get(self.rng.below(amounts.len())).copied()
    }

    /// One amount, or several that may be tied, along one direction.
    fn line(&mut self) {
        let amounts = self.amounts();
        let Some(amount) = self.any_amount(&amounts) else {
            return;
        };
        let word = self.word(amount);
        let same = |other: &Amount| {
            let callee = |amount: &Amount| self.steps.get(amount.step).map(|step| step.callee);
            other.place == amount.place && callee(other) == callee(&amount)
        };
        let group: Vec<Amount> = match self.rng.below(7) {
            // The same amount wherever it is passed: a deposit and its withdrawal.
            0 => amounts
                .iter()
                .copied()
                .filter(|&other| self.word(other) == word)
                .collect(),
            1 => amounts
                .iter()
                .copied()
                .filter(|other| other.step == amount.step)
                .collect(),
            2 => amounts.clone(),
            // The same argument of every call of its function: a block that repeats.
            3 => amounts.iter().copied().filter(same).collect(),
            4 => amounts
                .iter()
                .copied()
                .filter(|&other| other == amount || self.rng.one_in(2))
                .collect(),
            _ => vec![amount],
        };
        // Tied amounts move in proportion, or by as much each.
        let size = if group.len() > 1 && self.rng.below(3) > 0 {
            self.part()
        } else {
            self.first_size(amount)
        };
        self.search(self.steps.clone(), self.value, &group, size);
    }

    /// One amount, and half the time every other equal to it, to a word its call compared
    /// it with, or one next to it.
    fn snap(&mut self) {
        let at = self.rng.below(self.seen.len());
        let Some(seen) = self.seen.get(at) else {
            return;
        };
        let Some(&(leaf, word)) = seen.get(self.rng.below(seen.len())) else {
            return;
        };
        let one = U256::from(1u8);
        let word = match self.rng.below(4) {
            0 => word.saturating_sub(one),
            1 => word.saturating_add(one),
            _ => word,
        };
        let amounts = self.amounts();
        let Some(&amount) = amounts.iter().find(|amount| {
            amount.step == at && matches!(amount.place, Place::Leaf(found, _) if found == leaf)
        }) else {
            return;
        };
        let old = self.word(amount);
        let twins = self.rng.one_in(2);
        let words: Vec<(Amount, U256)> = amounts
            .iter()
            .filter(|&&other| other == amount || (twins && self.word(other) == old))
            .map(|&other| (other, word))
            .collect();
        if let Some(steps) = self.with(&self.steps, &words) {
            self.attempt(&steps, |value, old| value > old);
        }
    }

    /// One amount moved, whatever that does to the value, then another searched from there:
    /// what crosses to a better pair when each alone loses.
    fn follow(&mut self) {
        let amounts = self.amounts();
        let (Some(first), Some(second)) = (self.any_amount(&amounts), self.any_amount(&amounts))
        else {
            return;
        };
        if first == second {
            return;
        }
        let (size, up) = (self.first_size(first), self.rng.one_in(2));
        let Some(steps) = self.shifted(&self.steps, &[first], size, up) else {
            return;
        };
        let length = self.steps.len();
        let Some(trial) = self.trial(&steps) else {
            return;
        };
        let value = trial.value;
        if value > self.value {
            self.accept(trial);
            if self.steps.len() != length {
                return;
            }
        } else {
            self.reject(trial.from);
        }
        let size = self.first_size(second);
        self.search(steps, value, &[second], size);
    }

    /// Asks the engine for inputs of one of the last calls that end above the value, by which
    /// it finds what no step from the inputs now does: the pair two equations allow. Its
    /// answers are tried as any other change is.
    fn solve(&mut self) {
        let Some(solving) = self.setting.solving.take_if(|solving| solving.may_ask()) else {
            return;
        };
        let started = Instant::now();
        let first = self.steps.len().saturating_sub(SOLVE_REST + 1);
        let calls: Vec<Call> = self.steps.iter().map(|step| step.call.clone()).collect();
        // The last ones first, which the fewest calls follow.
        let next = self
            .amounts()
            .iter()
            .rev()
            .map(|amount| amount.step)
            .find(|&at| at >= first && solving.asked.insert((calls.clone(), at)));
        if let Some(at) = next
            && let Err(error) = self.solve_at(at, solving)
        {
            let fields: [&dyn std::fmt::Display; 2] = [&at, &error];
            diagnose::event("raise-error", &fields);
        }
        solving.spent += started.elapsed();
        self.setting.solving = Some(solving);
    }

    fn solve_at(&mut self, at: usize, solving: &Solving<'a>) -> Result<(), SolverError> {
        let (Some(step), Some(&state)) = (self.steps.get(at).cloned(), self.states.get(at)) else {
            return Ok(());
        };
        let Some(callee) = self.setting.context.callees.get(step.callee) else {
            return Ok(());
        };
        self.tree.load(self.interp, state);
        let world = &self.interp.world;
        let address = callee.target.address;
        let Some(code) = world
            .accounts
            .get(&address)
            .map(|account| account.code.bytes().to_vec())
        else {
            return Ok(());
        };
        let balance = world
            .accounts
            .get(&step.call.sender)
            .map_or(U256::ZERO, |account| account.balance);
        let env = env_of(
            world,
            &self.interp.block,
            (address, step.call.sender, U256::ZERO),
        );
        let rest: Vec<Call> = self
            .steps
            .iter()
            .skip(at + 1)
            .map(|step| step.call.clone())
            .chain([self.objective.clone()])
            .collect();
        let ask = Ask {
            env: &env,
            code: &code,
            preimages: &solving.preimages,
            call: &step.call,
            function: callee.target.function,
            args: &step.args,
            max_value: self.most_sent(step.callee, balance),
            rest: &rest,
            // As with more calls, a few wei more are worth no request: each answer would
            // leave the next one's to ask for.
            above: self
                .value
                .saturating_add(I256::from_raw(self.value.unsigned_abs() >> DUST)),
            time: SOLVE_TIME,
            query_time: QUERY_TIME,
        };
        let before = self.value;
        // The sequence as it is asked about: one that is accepted may leave out calls.
        let steps = self.steps.clone();
        raise_call(solving.engine, &ask, &mut |inputs| {
            let mut steps = steps.clone();
            let step = steps.get_mut(at)?;
            step.call.value = inputs.value;
            self.set_args(step, inputs.args.clone())?;
            let trial = self.trial(&steps)?;
            let value = trial.value;
            if value > self.value {
                self.accept(trial);
            } else {
                self.reject(trial.from);
            }
            Some(value)
        })?;
        let fields: [&dyn std::fmt::Display; 4] =
            [&callee.target.name(), &rest.len(), &before, &self.value];
        diagnose::event("raise", &fields);
        Ok(())
    }

    /// A block of calls, half the time all of them, again right after itself, twice as many
    /// times while that gains.
    fn repeat(&mut self) {
        if self.steps.is_empty() {
            return;
        }
        let (start, length) = if self.rng.one_in(2) {
            (0, self.steps.len())
        } else {
            let start = self.rng.below(self.steps.len());
            let most = BLOCK.min(self.steps.len() - start);
            (start, 1 + self.rng.below(most))
        };
        let mut times = 1;
        while self.steps.len() + length * times <= LONGEST && self.left > 0 {
            let Some(block) = self.steps.get(start..start + length).map(<[Step]>::to_vec) else {
                return;
            };
            let mut steps = self.steps.clone();
            for _ in 0..times {
                steps.splice(start..start, block.iter().cloned());
            }
            if !self.attempt(&steps, worth_calls) {
                return;
            }
            times *= 2;
        }
    }

    /// One more call, at the end half the time: another of the sequence's own, or a fresh one. If it doesn't
    /// gain as drawn, one of its amounts is searched.
    fn insert(&mut self) {
        let at = if self.rng.one_in(2) {
            self.steps.len()
        } else {
            self.rng.below(self.steps.len() + 1)
        };
        if let Some(&state) = self.states.get(at) {
            self.tree.load(self.interp, state);
        }
        if self.steps.len() >= LONGEST {
            return;
        }
        let Some(step) = self.fresh().and_then(|step| self.mended(step)) else {
            return;
        };
        let mut steps = self.steps.clone();
        steps.insert(at, step.clone());
        let Some(trial) = self.trial(&steps) else {
            return;
        };
        let value = trial.value;
        if worth_calls(value, self.value) {
            self.accept(trial);
            return;
        }
        let ran = trial
            .steps
            .first()
            .is_some_and(|first| first.call == step.call);
        self.reject(trial.from);
        let amounts = self.amounts_of(at, &step);
        if ran && let Some(amount) = self.any_amount(&amounts) {
            let size = self.part();
            self.search(steps, value, &[amount], size);
        }
    }

    /// A call drawn as the campaign draws one, in the loaded state, half the time from the
    /// sender of one of the sequence's calls: an attack's calls mostly share one.
    fn fresh(&mut self) -> Option<Step> {
        let context = self.setting.context;
        let at = self.rng.below(context.callees.len());
        let callee: &Callee<'_> = context.callees.get(at)?;
        let own = self.steps.get(self.rng.below(self.steps.len()));
        let sender = match own {
            Some(own) if self.rng.one_in(2) => own.call.sender,
            Some(_) | None => self
                .setting
                .senders
                .get(self.rng.below(self.setting.senders.len()))
                .copied()
                .unwrap_or(SENDER),
        };
        let args = input::draw_call(&callee.types, &callee.names, &context.domain, self.rng);
        let balance = self
            .interp
            .world
            .accounts
            .get(&sender)
            .map_or(U256::ZERO, |account| account.balance);
        let most = self.most_sent(at, balance);
        let (value, _) = sent(self.rng, most, &args, &context.domain.words);
        let (delay, _) = delay(self.rng, self.setting.delays, &context.domain.words);
        Some(Step {
            call: Call {
                sender,
                value,
                delay,
                to: Some(callee.target.address),
                calldata: calldata(&callee.target, &args),
                reverts: false,
            },
            callee: at,
            args,
        })
    }

    /// An argument the last run, of `step`, looked up in a mapping that holds nothing under
    /// it here, and a key that does have an entry: the account that owes, for one to
    /// liquidate.
    fn missing_key(&mut self, step: &Step) -> Option<(usize, U256)> {
        let leaves = input::leaves(&step.args);
        let found: Vec<(usize, U256)> = keys::lookups(&step.args, &self.interp.rec.pairs)
            .into_iter()
            .filter_map(|(leaf, mapping)| {
                let live: Vec<U256> = self
                    .setting
                    .keys
                    .live(mapping, &self.interp.world)
                    .collect();
                let (_, word) = leaves.get(leaf)?;
                if live.contains(word) {
                    return None;
                }
                Some((leaf, *live.get(self.rng.below(live.len()))?))
            })
            .collect();
        found.get(self.rng.below(found.len())).copied()
    }

    /// `step` changed until it no longer reverts in the loaded state, by the keys its run
    /// found nothing under, then the words it compared its arguments with, the last first:
    /// what it was checked against just before it reverted. `None` if [`MENDS`] changes don't do.
    fn mended(&mut self, mut step: Step) -> Option<Step> {
        for _ in 0..MENDS {
            if self.left == 0 || !(self.take)() {
                self.left = 0;
                return None;
            }
            self.left -= 1;
            self.taken += 1;
            self.interp.rec.clear();
            let outcome = replay::run_call(self.interp, &step.call);
            self.tree.discard(self.interp);
            if outcome.as_ref().is_ok_and(replay::succeeded) {
                return Some(step);
            }
            if let Some((leaf, key)) = self.missing_key(&step) {
                let args = input::set_leaf(&step.args, leaf, key);
                self.set_args(&mut step, args)?;
                continue;
            }
            let rec = &self.interp.rec;
            let words: Vec<U256> = rec.compares.iter().flat_map(|&(a, b)| [a, b]).collect();
            let mut found: Vec<(usize, U256)> = Vec::new();
            for (leaf, (_, word)) in input::leaves(&step.args).into_iter().enumerate() {
                let moduli: Vec<U256> = rec
                    .remainders
                    .iter()
                    .filter(|&&(dividend, _)| dividend == word)
                    .map(|&(_, modulus)| modulus)
                    .collect();
                // What a clamp made of the argument is what the code went on to compare.
                let mut stands = moduli
                    .iter()
                    .filter_map(|&modulus| word.checked_rem(modulus))
                    .chain([word])
                    .collect::<Vec<_>>();
                if words.contains(&word) {
                    let bounds: Vec<U256> = rec
                        .compares
                        .iter()
                        .filter_map(|&(a, b)| match (a == word, b == word) {
                            (true, false) => Some(b),
                            (false, true) => Some(a),
                            (true, true) | (false, false) => None,
                        })
                        .collect();
                    stands.extend(unclamped(word, &bounds));
                }
                for (a, b) in rec.compares.iter().rev().filter(|(a, b)| a != b) {
                    let other = if stands.contains(a) {
                        *b
                    } else if stands.contains(b) {
                        *a
                    } else {
                        continue;
                    };
                    found.push((leaf, other));
                    if found.len() >= MAX_HINTS {
                        break;
                    }
                }
            }
            // The first are the closest to the revert.
            let most = found.len().min(3);
            let &(leaf, word) = found.get(self.rng.below(most))?;
            let args = input::set_leaf(&step.args, leaf, word);
            self.set_args(&mut step, args)?;
        }
        None
    }

    /// One call with an argument, its sender or its wait drawn again, or moved elsewhere.
    fn redraw(&mut self) {
        let mut steps = self.steps.clone();
        let at = self.rng.below(steps.len());
        let context = self.setting.context;
        match self.rng.below(5) {
            0 => {
                let step = steps.remove(at);
                steps.insert(self.rng.below(steps.len() + 1), step);
            }
            1 => {
                let sender = self
                    .setting
                    .senders
                    .get(self.rng.below(self.setting.senders.len()))
                    .copied()
                    .unwrap_or(SENDER);
                let old = steps.get(at).map(|step| step.call.sender);
                let all = self.rng.one_in(2);
                for (index, step) in steps.iter_mut().enumerate() {
                    if index == at || (all && Some(step.call.sender) == old) {
                        step.call.sender = sender;
                    }
                }
            }
            2 => {
                let (delay, _) = delay(self.rng, self.setting.delays, &context.domain.words);
                if let Some(step) = steps.get_mut(at) {
                    step.call.delay = delay;
                }
            }
            _ => {
                if let Some(step) = steps.get_mut(at)
                    && let Some(callee) = context.callees.get(step.callee)
                {
                    let mut args = step.args.clone();
                    input::mutate_call(&mut args, &callee.types, &context.domain, self.rng);
                    if self.set_args(step, args).is_none() {
                        return;
                    }
                }
            }
        }
        self.attempt(&steps, |value, old| value > old);
    }
}

fn word_in(steps: &[Step], amount: Amount) -> Option<U256> {
    let step = steps.get(amount.step)?;
    match amount.place {
        Place::Leaf(at, _) => {
            let leaves = input::leaves(&step.args);
            leaves.get(at).map(|&(_, word)| word)
        }
        Place::Value => Some(step.call.value),
    }
}

/// The part of a value, as a power of two, that is too little to make more calls for: a
/// millionth.
const DUST: usize = 20;

/// The least that is worth as much as `value` to a sequence with fewer calls.
pub(super) fn dusted(value: I256) -> I256 {
    value.saturating_sub(I256::from_raw(value.unsigned_abs() >> DUST))
}

/// Whether `value` is worth more calls than `old` took: interest or rounding that each call
/// adds a few wei of would otherwise make every sequence as long as it may be.
fn worth_calls(value: I256, old: I256) -> bool {
    dusted(value) > old
}

/// What `objective` returns in the loaded state of `tree`, its changes undone, or `None` if
/// it doesn't return.
pub(super) fn measure(
    interp: &mut Interp<'_, Trace>,
    tree: &Tree,
    objective: &Call,
) -> Option<I256> {
    interp.rec.clear();
    let outcome = replay::run_call(interp, objective);
    tree.discard(interp);
    let Ok(Outcome::Halted(Halt::Return(data))) = outcome else {
        return None;
    };
    Some(I256::from_raw(U256::from_be_slice(data.get(..32)?)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(value: u64) -> U256 {
        U256::from(value)
    }

    /// An amount moves by units or by a part of itself, and stops at its type's ends.
    #[test]
    fn an_amount_moves_within_its_type() {
        let byte = Scalar::Uint(Width::new(8).unwrap());
        let half = Size::Part(word(1 << 31));
        assert_eq!(moved(word(100), byte, half, true), word(150));
        assert_eq!(moved(word(100), byte, half, false), word(50));
        assert_eq!(moved(word(200), byte, half, true), word(255));
        assert_eq!(
            moved(word(3), byte, Size::Units(word(9)), false),
            U256::ZERO
        );
        // A part of nothing is still a unit, so a zero can grow.
        assert_eq!(moved(U256::ZERO, byte, half, true), word(1));
        // The largest amounts don't wrap.
        let most = Scalar::Uint(Width::WORD);
        assert_eq!(moved(U256::MAX, most, half, true), U256::MAX);
        let fallen = moved(U256::MAX, most, Size::Part(word(1 << 32)), false);
        assert!(fallen < word(1 << 33), "{fallen}");
    }

    /// A signed amount's part is of its magnitude, and it crosses zero by units.
    #[test]
    fn a_signed_amount_moves_through_zero() {
        let byte = Scalar::Int(Width::new(8).unwrap());
        let half = Size::Part(word(1 << 31));
        let minus = |value: u64| word(256 - value);
        assert_eq!(moved(minus(100), byte, half, true), minus(50));
        assert_eq!(moved(minus(100), byte, half, false), minus(128));
        assert_eq!(moved(minus(2), byte, Size::Units(word(5)), true), word(3));
        assert_eq!(moved(word(100), byte, half, true), word(127));
    }

    /// forge-std's `bound`, for a word past its range.
    fn bound(x: U256, min: U256, max: U256) -> U256 {
        let size = max - min + U256::from(1u8);
        if (min..=max).contains(&x) {
            x
        } else if x > max {
            match (x - max) % size {
                U256::ZERO => max,
                rest => min + rest - U256::from(1u8),
            }
        } else {
            match (min - x) % size {
                U256::ZERO => min,
                rest => max - rest + U256::from(1u8),
            }
        }
    }

    /// Whatever an argument is clamped to is among the words tried in its place, for
    /// `bound`, `between` and `x % n`; a word in range has none.
    #[test]
    fn a_clamped_argument_is_replaced_by_what_it_clamps_to() {
        let mut rng = Rng::new(1);
        for _ in 0..500 {
            let min = word(100 + rng.next_u64() % 1000);
            let max = min + word(rng.next_u64() % 100_000);
            let x = max + word(1 + (rng.next_u64() >> 1));
            let found = unclamped(x, &[min, max]);
            assert!(found.contains(&bound(x, min, max)), "{x} {min} {max}");
            let between = min + x % (max - min + word(1));
            assert!(found.contains(&between), "{x} {min} {max}");
        }
        assert_eq!(unclamped(word(50), &[word(90)]), [] as [U256; 0]);
        // The type's end stays at the range's.
        let (min, max) = (word(1), word(1000));
        assert!(unclamped(U256::MAX, &[min, max]).contains(&max));
    }

    /// A search closes in on a peak, whichever way it is, and ends when told to or when
    /// nothing gains.
    #[test]
    fn a_search_ends_at_the_peak() {
        let peak = 1_000_003_i128;
        let worth = |x: i128| I256::try_from(-(x - peak).pow(2)).unwrap();
        for (from, up) in [(5, true), (5, false), (9_000_005, true)] {
            let mut x = from;
            ascend(
                (Size::Units(word(1000)), up),
                worth(x),
                &mut |size, up, at| {
                    let Size::Units(size) = size else {
                        unreachable!("the steps stay the kind they start as");
                    };
                    let size = i128::try_from(size).unwrap();
                    let next = if up { x + size } else { x - size };
                    ControlFlow::Continue((worth(next) > at).then(|| {
                        x = next;
                        worth(x)
                    }))
                },
            );
            // Its steps double all the way there, so it ends within the last of them.
            let way = (from - peak).abs();
            assert!((x - peak).abs() < way / 8, "{x} from {from}");
        }
        let mut tried = 0;
        ascend((Size::Units(word(1)), true), I256::ZERO, &mut |_, _, _| {
            tried += 1;
            ControlFlow::Break(())
        });
        assert_eq!(tried, 1);
        ascend((Size::Units(word(1)), true), I256::ZERO, &mut |_, _, _| {
            tried += 1;
            ControlFlow::Continue(None)
        });
        // Up, then down: a quarter of one is none.
        assert_eq!(tried, 3);
    }

    /// Only a rise past a millionth is worth more calls, and no fall is.
    #[test]
    fn a_few_wei_more_are_not_worth_more_calls() {
        let value = |text: &str| text.parse::<I256>().unwrap();
        let ether = value("1000000000000000000");
        assert!(!worth_calls(ether + I256::ONE, ether));
        assert!(worth_calls(value("1000002000000000000"), ether));
        // Of a small value every unit counts.
        assert!(worth_calls(value("8"), value("7")));
        assert!(!worth_calls(value("7"), value("7")));
        assert!(worth_calls(value("-7"), value("-8")));
        assert!(!worth_calls(I256::MIN, I256::MIN));
    }

    /// A move that gains is drawn more than those that don't, none of which is written off;
    /// blocks repeat only in a sequence that may.
    #[test]
    fn moves_are_drawn_by_what_they_gain() {
        let mut moves = Moves::default();
        for _ in 0..50 {
            for at in 0..6 {
                moves.record(at, 10, at == 1);
            }
        }
        let mut rng = Rng::new(1);
        let mut drawn = [0; 6];
        for _ in 0..6000 {
            drawn[moves.draw(&mut rng, true)] += 1;
        }
        assert!(drawn[1] > 4000, "{drawn:?}");
        assert!(drawn.iter().all(|&count| count > 0), "{drawn:?}");
        for _ in 0..6000 {
            assert_ne!(moves.draw(&mut rng, false), 3);
        }
    }
}
