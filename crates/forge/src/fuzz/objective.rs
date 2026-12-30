//! The search for the calls after which an objective, an `int256` function of the test
//! contract, returns the most: a profit, a loss, a rounding error piled up.
//!
//! An objective gets a campaign of its own, which goes about as one that looks for failures
//! does, with four differences:
//! - The objective is read after every kept call, its own changes undone, so it may do what
//!   it needs to know what the calls are worth: withdraw everything, swap it to one token
//!   and return the balance.
//! - A state is kept for the largest fall or rise its call's function has caused after the
//!   function before it, or for the best value yet, never by its value's rank: an attack pays
//!   before it collects, so ranking states by value would drop its first half (ripfuzz's value
//!   deltas).
//! - The best sequences, one for each order of functions, are climbed ([`super::climb`]):
//!   their amounts, repeats and calls changed while that raises the value.
//! - Some chains start from a state on the way to the best one.
//!
//! The largest value found is reported once a fresh deployment returns it, with the fewest
//! calls and smallest numbers that still reach it, or all but a millionth of it. No search of
//! this kind proves that no calls return more.

use std::cmp::Reverse;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError};

use alloy_primitives::{Address, I256, U256};
use ouroboros_concrete::input::Rng;
use ouroboros_concrete::{Interp, State, Trace, Tree};
use rustc_hash::FxHashMap;

use super::climb::{Climb, LONGEST, Moves, Setting, Tuned, dusted, measure};
use super::compound::{Compound, Found, LONGEST_COMPOUND, Lead};
use super::{Check, Context, End, Step, repro_form, shown, shrink_with, single_pranks, steps_to};
use crate::diagnose;
use crate::replay::{self, Call, Failure};
use crate::repro::{Ending, Repro};
use crate::runner::Verdict;

/// The percentage of the campaign's calls that climb sequences found, once there is one.
/// Verite splits its time about in half between its mutations and its gradient steps.
const CLIMB_PERCENT: u64 = 50;

/// The percentage of the campaign's calls that look for blocks whose gains compound
/// ([`super::compound`]).
const COMPOUND_PERCENT: u64 = 20;

/// The calls before the first such search: one takes thousands, and a campaign shorter than this
/// finds more with all its calls on the rest.
const COMPOUND_FROM: u64 = 50_000;

/// The percentage of other chains that start from a state on the way to the best one.
const BEST_PERCENT: usize = 25;

/// The most sequences kept to climb.
const MAX_ELITES: usize = 64;

/// The calls one climb may take for each call of its sequence, and one more: each trial
/// runs at most the whole sequence, so this is about how many trials it has.
const TRIALS: u64 = 48;

/// The most calls one climb takes, besides two runs of its sequence, so a long one doesn't
/// keep the campaign from the rest.
const MOST_CLIMB: u64 = 600;

/// The calls shrinking the best sequence makes beyond one pass that drops the calls it doesn't
/// need. Its amounts are the answer: lowering each to the wei would take longer than the search
/// on a fork.
const SHRINK_CALLS: u64 = 5000;

/// How much further than any before a fall or a rise must go for its state to be kept:
/// by this part of it, as a power of two, or each slightly larger amount would keep one.
const FURTHER: usize = 4;

/// The part of a value, as a power of two, below which a rise is no sign of more.
const RISE: usize = 6;

/// The best sequence of calls found for one order of functions.
struct Elite {
    value: I256,
    steps: Vec<Step>,
    /// The functions it calls, in order, each once for calls in a row.
    order: Vec<usize>,
    tuned: Tuned,
    /// How many climbs in a row haven't raised it.
    idle: u64,
}

/// The largest value found, and the calls it follows.
#[derive(Clone)]
pub(super) struct Best {
    value: I256,
    steps: Vec<Step>,
    /// Whether this worker found it, so that one alone confirms and shrinks it.
    own: bool,
}

/// The best sequence any worker of a run has found.
#[derive(Default)]
pub(super) struct Shared {
    /// How many times it has changed, so a worker looks at it only then.
    changed: AtomicU64,
    best: Mutex<Option<Best>>,
}

/// One campaign's search for the largest value of an objective.
pub(super) struct Search {
    name: String,
    call: Call,
    /// The value with no calls made.
    start: Option<I256>,
    best: Option<Best>,
    /// The state of the tree with the largest value, and its serial.
    top: Option<(State, u64, I256)>,
    /// By state index, the value there.
    values: Vec<Option<I256>>,
    /// By the function of the call before and of the call, the largest fall and rise the
    /// call caused.
    moves: FxHashMap<(Option<usize>, usize), (U256, U256)>,
    elites: Vec<Elite>,
    climbs: Moves,
    /// The calls climbs have made.
    climbed: u64,
    /// The calls the searches for compounding blocks have made.
    compounded: u64,
    /// The best of them, for the searches after it.
    lead: Lead,
    /// The best sequence, to run in the campaign's own tree next, if it isn't there.
    waiting: Option<Vec<Step>>,
    /// How many changes to the run's best this worker has seen.
    seen: u64,
}

impl Search {
    /// The search for the most `call` returns, its objective named `name`, from the state
    /// `setUp()` left, which is loaded.
    pub(super) fn new(
        name: String,
        call: Call,
        (interp, tree): (&mut Interp<'_, Trace>, &Tree),
    ) -> Self {
        let value = measure(interp, tree, &call);
        Self {
            name,
            call,
            start: value,
            best: value.map(|value| Best {
                value,
                steps: Vec::new(),
                own: true,
            }),
            top: None,
            values: vec![value],
            moves: FxHashMap::default(),
            elites: Vec::new(),
            climbs: Moves::default(),
            climbed: 0,
            compounded: 0,
            lead: Lead::default(),
            waiting: None,
            seen: 0,
        }
    }

    /// Reads the objective in the loaded state of `tree`, just kept, which a call from the
    /// state `from` made: whether to keep it for that. A state the tree no longer needs for
    /// being the best goes to `released`.
    pub(super) fn reached(
        &mut self,
        (interp, tree): (&mut Interp<'_, Trace>, &Tree),
        made: &[Option<Step>],
        from: State,
        released: &mut Vec<(State, u64)>,
        run_calls: u64,
    ) -> bool {
        let state = tree.loaded();
        let value = measure(interp, tree, &self.call);
        if self.values.len() <= state.index() {
            self.values.resize(state.index() + 1, None);
        }
        if let Some(slot) = self.values.get_mut(state.index()) {
            *slot = value;
        }
        let Some(value) = value else {
            return false;
        };
        let before = self.values.get(from.index()).copied().flatten();
        let callee = |state: State| {
            let step = made.get(state.index())?.as_ref()?;
            Some(step.callee)
        };
        let mut keep = false;
        if let (Some(before), Some(called)) = (before, callee(state))
            && value != before
        {
            let size = value.into_raw().wrapping_sub(before.into_raw());
            let (fell, rose) = self.moves.entry((callee(from), called)).or_default();
            let (record, size) = if value > before {
                (rose, size)
            } else {
                (fell, U256::ZERO.wrapping_sub(size))
            };
            if size > record.saturating_add(*record >> FURTHER) {
                *record = size;
                keep = true;
            }
        }
        let new_best = self.best.as_ref().is_none_or(|best| value > best.value);
        // A record fall is worth climbing too: a call that collects may be all it lacks.
        let offered = (keep || before.is_none_or(|before| value > before))
            && (self.elites.len() < MAX_ELITES
                || self.elites.iter().any(|elite| value > elite.value));
        if new_best || offered {
            let steps = steps_to(tree, made, state);
            if steps.len() > LONGEST {
                return false;
            }
            if offered {
                self.place(value, steps.clone(), (Tuned::No, 0));
            }
            if new_best {
                self.improved(value, steps, &format!("at call {run_calls} of the run"));
            }
        }
        // A state worth what the one before is may be one its call left unchanged, which the
        // campaign drops: past the longest sequence, that one isn't `top` itself.
        if before != Some(value)
            && self.top.is_none_or(|(.., top)| value > top)
            && let Some(serial) = tree.serial(state)
        {
            released.extend(self.top.map(|(state, serial, _)| (state, serial)));
            self.top = Some((state, serial, value));
            keep = true;
        }
        keep
    }

    fn improved(&mut self, value: I256, steps: Vec<Step>, how: &str) {
        crate::progress::fuzz_event(&format!(
            "{} returns {value} after {}, {how}",
            self.name,
            crate::progress::calls(steps.len())
        ));
        self.best = Some(Best {
            value,
            steps,
            own: true,
        });
    }

    /// Keeps a sequence that ends at `value` to climb if it is the best of its order of
    /// functions, the worst of them leaving past [`MAX_ELITES`].
    fn place(&mut self, value: I256, steps: Vec<Step>, (tuned, idle): (Tuned, u64)) {
        let mut order: Vec<usize> = steps.iter().map(|step| step.callee).collect();
        order.dedup();
        if order.is_empty() {
            return;
        }
        if let Some(elite) = self.elites.iter_mut().find(|elite| elite.order == order) {
            if value > elite.value {
                elite.value = value;
                elite.steps = steps;
                elite.tuned = tuned;
                elite.idle = idle;
            }
            return;
        }
        if self.elites.len() >= MAX_ELITES
            && let Some((worst, _)) = self
                .elites
                .iter()
                .enumerate()
                .min_by_key(|(_, elite)| elite.value)
        {
            self.elites.swap_remove(worst);
        }
        self.elites.push(Elite {
            value,
            steps,
            order,
            tuned,
            idle,
        });
    }

    /// Whether the campaign, with `calls` made, should climb before its next chain.
    pub(super) fn climbs(&self, calls: u64) -> bool {
        self.waiting.is_none()
            && !self.elites.is_empty()
            && self.climbed * 100 < calls * CLIMB_PERCENT
    }

    /// Climbs one of the sequences kept, drawn by its rank by value and against those that
    /// no longer rise; the best goes to [`Search::waiting`] if it rose.
    pub(super) fn climb(
        &mut self,
        campaign: (&mut Interp<'_, Trace>, &mut Tree),
        setting: Setting<'_, '_>,
        rng: &mut Rng,
        take: &mut dyn FnMut() -> bool,
    ) {
        // Those that lose come last, the shortest first: the less they do, the likelier one
        // more call completes them.
        let start = self.start.unwrap_or(I256::MIN);
        // Half the time the shortest of those that gain come first too: the largest value may be
        // a small gain many times over, and a short sequence is the cheap one to make gain more.
        let short = rng.one_in(2);
        self.elites.sort_by_key(|elite| {
            let gained = (elite.value >= start).then_some(Reverse(elite.value));
            let length = elite.steps.len();
            let first = if short { length } else { 0 };
            (gained.is_none(), first, gained, length)
        });
        let weights: Vec<u64> = self
            .elites
            .iter()
            .enumerate()
            .map(|(rank, elite)| {
                let slowed = (rank as u64 + 1).saturating_mul(1 + elite.idle);
                ((1 << 20) / slowed).max(1)
            })
            .collect();
        let mut draw = rng.next_u64() % weights.iter().sum::<u64>().max(1);
        let at = weights
            .iter()
            .position(|&weight| match draw.checked_sub(weight) {
                Some(left) => {
                    draw = left;
                    false
                }
                None => true,
            })
            .unwrap_or(0);
        if at >= self.elites.len() {
            return;
        }
        let elite = self.elites.swap_remove(at);
        let length = elite.steps.len() as u64;
        // One that loses is tried with one more call, mostly after the rest.
        let trial = if elite.value < start { 4 } else { length + 1 };
        let budget = (TRIALS * trial).min(MOST_CLIMB) + 2 * length;
        let climbed = Climb::run(
            campaign,
            (setting, &self.call),
            (&elite.steps, elite.tuned, self.start),
            &mut self.climbs,
            rng,
            (budget, take),
        );
        self.climbed += climbed.calls;
        // A sequence whose value can't be read again isn't worth a second try.
        let Some((steps, value)) = climbed.found else {
            return;
        };
        let idle = if rose(elite.value, value) {
            0
        } else {
            elite.idle + 1
        };
        if self.best.as_ref().is_none_or(|best| value > best.value) {
            self.improved(value, steps.clone(), "climbing");
            self.waiting = Some(steps.clone());
        }
        let tuned = if self.start.is_some_and(|start| value < start) {
            Tuned::No
        } else if idle == 0 {
            Tuned::Slim
        } else {
            Tuned::Fully
        };
        self.place(value, steps, (tuned, idle));
    }

    /// Whether the campaign, with `calls` made, should look for a block that compounds before
    /// its next chain.
    pub(super) fn compounds(&self, calls: u64) -> bool {
        self.waiting.is_none()
            && self.compounded * 100 < calls.saturating_sub(COMPOUND_FROM) * COMPOUND_PERCENT
    }

    /// Looks for a block of calls whose gains compound after those `made` tells led to the state
    /// `from`; the sequence it ends is kept to climb.
    pub(super) fn compound(
        &mut self,
        campaign: (&mut Interp<'_, Trace>, &mut Tree),
        setting: (&Context<'_, '_>, &[Address]),
        (from, made): (State, &[Option<Step>]),
        rng: &mut Rng,
        take: &mut dyn FnMut() -> bool,
    ) {
        let steps = steps_to(campaign.1, made, from);
        let (calls, found) = Compound::run(
            campaign,
            setting,
            (from, steps),
            (&self.call, &mut self.lead),
            (rng, take),
        );
        // A state no call can be made from would otherwise be drawn for ever.
        self.compounded += calls.max(1);
        let ends = found.as_ref().map(|found| found.value);
        let fields: [&dyn std::fmt::Display; 3] = [
            &calls,
            &found.as_ref().map_or(0, |found| found.steps.len()),
            &ends.map_or_else(|| String::from("-"), |value| value.to_string()),
        ];
        diagnose::event("compound", &fields);
        let Some(Found { steps, value, .. }) = found else {
            return;
        };
        if self.best.as_ref().is_none_or(|best| value > best.value) {
            self.improved(value, steps.clone(), "compounding");
            self.waiting = Some(steps.clone());
        }
        self.place(value, steps, (Tuned::No, 0));
    }

    /// The best sequence, if it isn't in the campaign's tree yet: its chain to run next.
    pub(super) fn take_waiting(&mut self) -> Option<Vec<Step>> {
        self.waiting.take()
    }

    /// A state on the way to the best one, [`BEST_PERCENT`] of the time.
    pub(super) fn draw_start(
        &self,
        tree: &Tree,
        made: &[Option<Step>],
        rng: &mut Rng,
    ) -> Option<State> {
        let (top, serial, _) = self.top?;
        if tree.serial(top) != Some(serial) || rng.below(100) >= BEST_PERCENT {
            return None;
        }
        let mut way = Vec::new();
        let mut at = Some(top);
        while let Some(state) = at {
            // A wait is no state to start from: it lasts as long as its call.
            if state == State::ROOT || made.get(state.index()).is_some_and(Option::is_some) {
                way.push(state);
            }
            at = tree.parent(state);
        }
        way.get(rng.below(way.len())).copied()
    }

    /// The state the tree must hold for this search: the best one.
    pub(super) fn held(&self) -> Option<State> {
        self.top.map(|(state, ..)| state)
    }

    /// Gives the other workers this one's best, or takes theirs if it is better, to climb
    /// and to run here.
    pub(super) fn exchange(&mut self, shared: &Shared) {
        let own = self.best.as_ref().map(|best| best.value);
        let changed = shared.changed.load(Ordering::Acquire);
        if changed == self.seen && self.best.as_ref().is_none_or(|best| !best.own) {
            return;
        }
        let mut theirs = shared.best.lock().unwrap_or_else(PoisonError::into_inner);
        match theirs.as_ref() {
            Some(best) if own.is_none_or(|own| best.value > own) => {
                let (value, steps) = (best.value, best.steps.clone());
                self.seen = changed;
                self.best = Some(Best {
                    value,
                    steps: steps.clone(),
                    own: false,
                });
                self.waiting = Some(steps.clone());
                drop(theirs);
                self.place(value, steps, (Tuned::No, 0));
            }
            Some(best) if own == Some(best.value) => self.seen = changed,
            Some(_) | None => {
                if self.best.is_some() {
                    theirs.clone_from(&self.best);
                    self.seen = shared.changed.fetch_add(1, Ordering::Release) + 1;
                }
            }
        }
    }

    /// Decides the objective among `checks` after the run's `calls` calls, unless another
    /// worker of the run found its largest value, which it left in `shared`.
    pub(super) fn decide(
        self,
        checks: &mut [Check<'_>],
        context: &Context<'_, '_>,
        shared: Option<&Shared>,
        calls: u64,
    ) {
        let open = format!("a search of {calls} calls");
        let decided = self.finish(context, shared, open);
        if let Some(check) = checks
            .iter_mut()
            .find(|check| check.objective.is_some() && check.verdict.is_none())
        {
            match decided {
                Some((verdict, repro)) => {
                    check.verdict = Some(verdict);
                    check.repro = repro;
                }
                None => check.elsewhere = true,
            }
        }
    }

    /// The verdict: the largest value found, returned again after a fresh deployment, with
    /// its calls shrunk while they return no less, and `open` for why it may not be the
    /// largest there is. `None` if another worker of the run found it.
    fn finish(
        self,
        context: &Context<'_, '_>,
        shared: Option<&Shared>,
        open: String,
    ) -> Option<(Verdict, Option<Repro>)> {
        let Some(best) = self.best else {
            let reason = format!("no value was found; it returned none in {open}");
            let query = String::new();
            return Some((Verdict::Unknown { reason, query }, None));
        };
        if let Some(shared) = shared
            && let Some(theirs) = &*shared.best.lock().unwrap_or_else(PoisonError::into_inner)
            && (theirs.value > best.value || (theirs.value == best.value && !best.own))
        {
            return None;
        }
        let end = End::Invariant {
            check: self.call.clone(),
            name: self.name.clone(),
        };
        let calls = |steps: &[Step]| -> Vec<Call> {
            steps
                .iter()
                .map(|step| step.call.clone())
                .chain([self.call.clone()])
                .collect()
        };
        let fresh = |steps: &[Step]| -> Result<Option<I256>, replay::Disagreement> {
            replay::Replayer::new(context.inputs)?
                .returned(&calls(steps))
                .map(value_of)
        };
        let mut steps = best.steps;
        let found = match fresh(&steps) {
            Ok(Some(value)) if value == best.value => value,
            other => {
                let reason = match other {
                    Ok(Some(value)) => format!("it returns {value}, not {}", best.value),
                    Ok(None) => String::from("it returns no value"),
                    Err(error) => error.to_string(),
                };
                let verdict = Verdict::ReplayMismatch {
                    counterexample: shown(&steps, &end, context),
                    reason,
                };
                return Some((verdict, None));
            }
        };
        let best_calls = steps.len();
        let least = dusted(found);
        let mut value = found;
        if let Ok(mut replayer) = replay::Replayer::new(context.inputs) {
            let original = steps.clone();
            // The pass tries runs of half the calls, a quarter and so on to one: two trials a
            // call in all. The campaign's own best may never have been climbed, so without it
            // a long one keeps calls that do nothing.
            let length = best_calls as u64;
            let limit = (SHRINK_CALLS / (length + 1) + 2 * length).min(context.shrink_limit);
            shrink_with(&mut steps, &end, (context, limit), |trial| {
                replayer
                    .returned(&calls(trial))
                    .ok()
                    .and_then(value_of)
                    .is_some_and(|value| value >= least)
            });
            match fresh(&steps) {
                Ok(Some(shrunk)) if shrunk >= least => value = shrunk,
                Ok(_) | Err(_) => steps = original,
            }
        }
        let repro = Repro {
            form: repro_form(context, |replayer| {
                let returned = replayer.returned(&calls(&steps));
                returned
                    .ok()
                    .and_then(value_of)
                    .is_some_and(|returned| returned >= value)
            }),
            start: context.inputs.start,
            balances: context.inputs.balances.clone(),
            calls: steps.iter().map(|step| step.call.clone()).collect(),
            ending: Ending::Objective {
                name: self.name.trim_end_matches("()").to_owned(),
                check: self.call.clone(),
                value,
            },
            single_pranks: single_pranks(&steps, &end, context),
            set_up: context.inputs.set_up.is_some(),
            failure: Failure::Assertion,
        };
        let open = if best_calls == LONGEST || best_calls == LONGEST_COMPOUND {
            format!("{open}, and the best has {best_calls}, the most a sequence may")
        } else {
            open
        };
        let open = if value < found {
            format!("{open}, which found {found} after {best_calls} calls")
        } else {
            open
        };
        let verdict = Verdict::Max {
            value,
            inputs: shown(&steps, &end, context),
            open: Some(open),
        };
        Some((verdict, Some(repro)))
    }
}

/// Whether `value` is above `old` by more than this power of two smaller part of it.
pub(super) fn rose(old: I256, value: I256) -> bool {
    let rise = value.into_raw().wrapping_sub(old.into_raw());
    value > old && rise > value.unsigned_abs() >> RISE
}

/// The `int256` in `data`, if it holds one.
fn value_of(data: Option<Vec<u8>>) -> Option<I256> {
    let data = data?;
    Some(I256::from_raw(U256::from_be_slice(data.get(..32)?)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn search() -> Search {
        Search {
            name: String::from("optimize_x()"),
            call: Call::test(Vec::new()),
            start: Some(I256::ZERO),
            best: None,
            top: None,
            values: Vec::new(),
            moves: FxHashMap::default(),
            elites: Vec::new(),
            climbs: Moves::default(),
            climbed: 0,
            compounded: 0,
            lead: Lead::default(),
            waiting: None,
            seen: 0,
        }
    }

    fn steps(callees: &[usize]) -> Vec<Step> {
        callees
            .iter()
            .map(|&callee| Step {
                call: Call::test(Vec::new()),
                callee,
                args: Vec::new(),
            })
            .collect()
    }

    fn value(value: u64) -> I256 {
        I256::from_raw(U256::from(value))
    }

    /// One sequence is kept for each order of functions, its best, and past the most kept
    /// the worst leaves.
    #[test]
    fn the_best_sequence_of_each_order_is_kept() {
        let mut search = search();
        search.place(value(5), steps(&[0, 0, 1]), (Tuned::Slim, 3));
        search.place(value(4), steps(&[0, 1, 1]), (Tuned::No, 0));
        assert_eq!(search.elites.len(), 1);
        assert_eq!(
            (search.elites[0].value, search.elites[0].idle),
            (value(5), 3)
        );
        search.place(value(6), steps(&[0, 1]), (Tuned::No, 0));
        assert_eq!(
            (search.elites[0].value, search.elites[0].idle),
            (value(6), 0)
        );
        // No calls are nothing to climb.
        search.place(value(9), Vec::new(), (Tuned::No, 0));
        assert_eq!(search.elites.len(), 1);
        for callee in 2..2 + MAX_ELITES {
            search.place(value(100), steps(&[callee]), (Tuned::No, 0));
        }
        assert_eq!(search.elites.len(), MAX_ELITES);
        assert!(search.elites.iter().all(|elite| elite.value == value(100)));
    }

    /// Climbs take their share of the calls and no more, once there is a sequence to climb,
    /// and wait while the best one has yet to run in the campaign's tree.
    #[test]
    fn climbs_take_their_share_of_the_calls() {
        let mut search = search();
        assert!(!search.climbs(100));
        search.place(value(1), steps(&[0]), (Tuned::No, 0));
        assert!(search.climbs(100));
        search.climbed = CLIMB_PERCENT;
        assert!(!search.climbs(100));
        assert!(search.climbs(101));
        search.waiting = Some(Vec::new());
        assert!(!search.climbs(101));
    }

    /// Workers share the best sequence: one that has a better one gives it, the others take
    /// it to climb and to run, and only its finder is to report it.
    #[test]
    fn workers_take_the_best_sequence_any_found() {
        let shared = Shared::default();
        let (mut one, mut other) = (search(), search());
        other.exchange(&shared);
        assert!(other.best.is_none());
        one.improved(value(7), steps(&[0]), "in a test");
        one.exchange(&shared);
        other.improved(value(3), steps(&[1]), "in a test");
        other.exchange(&shared);
        let best = other.best.as_ref().unwrap();
        assert_eq!((best.value, best.own), (value(7), false));
        assert_eq!(other.take_waiting().map(|steps| steps.len()), Some(1));
        assert_eq!(other.elites.len(), 1);
        // A better one goes back the same way.
        other.improved(value(8), steps(&[0, 1]), "in a test");
        other.exchange(&shared);
        one.exchange(&shared);
        assert!(
            one.best
                .as_ref()
                .is_some_and(|best| best.value == value(8) && !best.own)
        );
        assert!(other.best.is_some_and(|best| best.own));
    }
}
