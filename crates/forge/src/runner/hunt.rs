//! `--hunt`: the search for a failure instead of a proof. An invariant is searched in rounds
//! that start over, each going to its full depth but giving every call only so much work and
//! extending only so many states a depth, so one call whose paths don't run out can't keep the
//! search from the sequences past it. Four series of rounds share the time, as a bug may lie
//! behind many paths of few calls or few paths of many:
//!
//! - the heavy ones, a fifth of it, stay at `--invariant-depth` and give each call four times
//!   the work of the one before;
//! - the growing ones, two fifths, follow one long sequence each, going on with a step it hasn't
//!   taken yet, by turns the one the hunt saw least and the one it followed least ([`Offered`]),
//!   and try every function after each call. A call too many seldom hurts, as its arguments are
//!   free, so three calls that must come before the one that fails need only come in their order,
//!   one chance in six, however many functions there are. Only the step gone on from is asked
//!   about, as most paths of a long call are ones no input reaches;
//! - the long ones, a fifth, search the first call for as long as an attack inside one
//!   transaction may take, then up to 64 of the states it left, briefly: Climber's takes the
//!   vault in one call, after 107,000 steps, and what the vault holds in a second, after a few
//!   hundred. One runs at a time, beside at least two workers on the other series, and with fewer
//!   than three workers none does, which leaves its part to the others;
//! - the deep ones, a fifth, try every short sequence they have room for, one call deeper each
//!   and with twice the work, so nobody has to know how many calls a bug takes.
//!
//! Each round but the long ones also has its own time, or a single one whose queries are all hard
//! would take the others' share before it can be weighed against them. It doubles with the series'
//! rounds, but for the growing ones, where it doubles every eighth, as they are samples: many
//! orders of short calls find more than a few of long ones.
//!
//! Workers, each on a thread with expressions and solvers of its own, take rounds from one
//! schedule ([`Hunt`]) and count the steps they follow together, so two growing rounds at once go
//! different ways. A worker's round also ends once it holds its part of the memory, and the
//! first failure ends every worker's.
//!
//! A check test has one round ([`check`]), on one thread and with no limit but the time, which
//! searches by dives ([`Config::hunt_dives`]).
//!
//! A hunt finds nothing a replay doesn't confirm, and never proves: what it left out is
//! [`Limit::Hunt`], and its verdict without a failure is [`Verdict::NotFound`].

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use ouroboros_evm::{Config, Created};
use ouroboros_expr::ExprPool;
use ouroboros_smt::SolverError;
use rustc_hash::FxHashMap;

use super::{Limit, Options, TestResult, Verdict, limits_text};

/// How often a call's paths are taken up in the first heavy or deep round.
const FIRST_WORK: u64 = 256;

/// How often the first call's are in a long round, twice as often each round after.
const LONG_WORK: u64 = 1 << 17;

/// How often a later call's are in a long round.
const LONG_LATER: u64 = 1024;

/// How many states a depth extends in a long round.
const LONG_STATES: usize = 64;

/// The first long round's query limit, in milliseconds.
const LONG_QUERY_MS: u64 = 4_000;

/// How many parts of the memory a worker gets for a long round, whose one call leaves more paths
/// waiting than any other's.
const LONG_MEMORY: u64 = 2;

/// How many workers a hunt needs for long rounds: with fewer, one would keep the other series
/// from half their time or all of it.
const LONG_WORKERS: usize = 3;

/// How many states a depth extends in the first heavy or deep round. Each round after extends twice
/// as many, and starts choosing from others than the last.
const FIRST_STATES: usize = 8;

/// How long the first heavy or deep round may take.
const FIRST_TIME: Duration = Duration::from_secs(15);

/// How many growing rounds do the same work, each in another order, before it doubles.
const ORDERS: u32 = 8;

/// How many sequences a growing round follows.
const SEQUENCES: usize = 1;

/// The steps a call gets in a growing round. A state is extended once in it, so what a call
/// doesn't reach here the sequence misses: at 256 a flash loan's callback never ran, and at 8192
/// Selfie's queued action ended in the pool's dispatcher, short of the function that drains it.
const GROWING_WORK: u64 = 32_768;

/// The steps a call gets in the first growing round, less so that a function whose paths don't
/// run out doesn't keep the other series from their first rounds.
const FIRST_GROWING_WORK: u64 = 8192;

/// How long the first growing round lasts at most: longer than the whole length of one sequence
/// mostly takes, as one cut short wasted its time. The next round is another series' anyway.
const GROWING_TIME: Duration = Duration::from_secs(300);

/// How much of the time the growing series gets for each part each of the others gets.
const GROWING_SHARE: u32 = 2;

/// The first growing round's query limit. Its few long sequences reach states worth a longer
/// query than the many of the other series.
const GROWING_QUERY_MS: u64 = 20_000;

/// How many calls past `--invariant-depth` a growing round's sequences go.
const LONGER: usize = 6;

/// How long a query may take in the first heavy or deep round, in milliseconds, doubled each
/// round after. A state whose query runs out is kept, so a hard query costs a round little and hides
/// nothing.
const FIRST_QUERY_MS: u64 = 1_000;

/// Why a query asked after the hunt's end is unknown.
pub(super) const TIME_UP: &str = "the time was up before its last queries were asked";

/// How often the hunt's growing rounds could go on with each step, and did.
#[derive(Clone, Debug, Default)]
pub struct Offered(Arc<Mutex<FxHashMap<String, (u32, u32)>>>);

impl Offered {
    fn steps(&self) -> MutexGuard<'_, FxHashMap<String, (u32, u32)>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// How often `step` was offered before this time, and followed.
    pub(super) fn count(&self, step: &str) -> (u32, u32) {
        let mut steps = self.steps();
        let (seen, followed) = steps.entry(step.to_owned()).or_default();
        let before = (*seen, *followed);
        *seen += 1;
        before
    }

    pub(super) fn follow(&self, step: String) {
        self.steps().entry(step).or_default().1 += 1;
    }
}

/// What a round of a hunt may do.
#[derive(Clone, Debug)]
pub struct Round {
    /// When it ends, checked each time a path is taken up: at the hunt's end at the latest.
    ends: Instant,
    /// When the hunt does.
    deadline: Instant,
    /// Set once another worker's round found a failure, which ends the hunt.
    stop: Arc<AtomicBool>,
    /// How many bytes its thread may hold: past them it ends too, as ClimberBlind's took over
    /// 5 GB, half in paths under way and half in expressions.
    memory: u64,
    /// How often a call's paths are taken up.
    work: u64,
    /// The same for the calls after the first.
    later: u64,
    /// How many states a depth extends.
    pub(super) states: usize,
    /// How many rounds of its series came before: where among a depth's states it starts
    /// choosing.
    pub(super) before: u32,
    /// How long a query may take, in milliseconds.
    query: u64,
    /// How many calls deeper than the options say.
    deeper: usize,
    /// Whether the paths without a witness take turns ([`Config::hunt_unwitnessed`]). Only
    /// where one call has the time: they cost the checker its exact stage, and in the other
    /// rounds they kept Damn Vulnerable DeFi's Puppet from being found.
    unwitnessed: bool,
    /// Whether it searches by dives ([`Config::hunt_dives`]), as a check test does.
    dives: bool,
    /// Whether each sequence goes on with a function it hasn't called yet.
    pub(super) grows: bool,
}

impl Round {
    /// The heavy series' round after `before` others of it.
    fn heavy(deadline: Instant, before: u32) -> Self {
        let twice = 1_u64.checked_shl(before).unwrap_or(u64::MAX);
        let time = FIRST_TIME.saturating_mul(1_u32.checked_shl(before).unwrap_or(u32::MAX));
        Self {
            ends: (Instant::now().checked_add(time)).map_or(deadline, |ends| ends.min(deadline)),
            deadline,
            work: FIRST_WORK.saturating_mul(twice).saturating_mul(twice),
            later: u64::MAX,
            states: FIRST_STATES.saturating_mul(usize::try_from(twice).unwrap_or(usize::MAX)),
            before,
            stop: Arc::default(),
            memory: u64::MAX,
            query: FIRST_QUERY_MS.saturating_mul(twice),
            deeper: 0,
            grows: false,
            unwitnessed: false,
            dives: false,
        }
    }

    /// The growing series' round after `before` others of it.
    fn growing(deadline: Instant, before: u32) -> Self {
        let twice = 1_u32.checked_shl(before / ORDERS).unwrap_or(u32::MAX);
        let time = GROWING_TIME.saturating_mul(twice);
        Self {
            ends: (Instant::now().checked_add(time)).map_or(deadline, |ends| ends.min(deadline)),
            deadline,
            work: if before == 0 {
                FIRST_GROWING_WORK
            } else {
                GROWING_WORK.saturating_mul(u64::from(twice))
            },
            later: u64::MAX,
            states: SEQUENCES,
            before,
            stop: Arc::default(),
            memory: u64::MAX,
            query: GROWING_QUERY_MS.saturating_mul(u64::from(twice)),
            deeper: LONGER,
            grows: true,
            unwitnessed: false,
            dives: false,
        }
    }

    /// The long series' round after `before` others of it. It may last until it is done, as one
    /// cut short looked no further than a heavy one, but leaves a tenth of the hunt's last time
    /// for the queries of the failing paths it found.
    fn long(deadline: Instant, before: u32) -> Self {
        let twice = 1_u64.checked_shl(before).unwrap_or(u64::MAX);
        let left = deadline.saturating_duration_since(Instant::now());
        Self {
            ends: deadline.checked_sub(left / 10).unwrap_or(deadline),
            work: LONG_WORK.saturating_mul(twice),
            later: LONG_LATER,
            states: LONG_STATES,
            query: LONG_QUERY_MS.saturating_mul(twice),
            unwitnessed: true,
            ..Self::heavy(deadline, before)
        }
    }

    /// How often the paths of the call at `depth` are taken up.
    pub(super) fn work(&self, depth: usize) -> u64 {
        if depth > 1 {
            self.check_work()
        } else {
            self.work
        }
    }

    /// How often those of a check on a state are, an invariant's own call.
    pub(super) fn check_work(&self) -> u64 {
        self.later.min(self.work)
    }

    /// The deep series' round after `before` others of it.
    fn deep(deadline: Instant, before: u32) -> Self {
        let heavy = Self::heavy(deadline, before);
        Self {
            work: FIRST_WORK.saturating_mul(1_u64.checked_shl(before).unwrap_or(u64::MAX)),
            deeper: usize::try_from(before)
                .unwrap_or(usize::MAX)
                .saturating_add(1),
            ..heavy
        }
    }

    pub(super) fn over(&self) -> bool {
        self.stopped() || Instant::now() >= self.ends || self.full()
    }

    /// Whether another worker's failure ended the hunt.
    pub(super) fn stopped(&self) -> bool {
        self.stop.load(Ordering::Relaxed)
    }

    /// Whether it is too late to ask a solver. Later than [`Self::over`]: a failing path found
    /// just before the round ended still gets its query, and memory doesn't matter, as the
    /// solvers have their own.
    pub(super) fn too_late(&self) -> bool {
        let last = (self.ends).checked_add(Duration::from_millis(self.query));
        let last = last.map_or(self.deadline, |last| last.min(self.deadline));
        self.stopped() || Instant::now() >= last
    }

    /// Whether the round holds all the memory it may. In the middle of a call that ends the
    /// call, as its waiting paths hold most of it: Climber's 1,095 held ten times what the call
    /// left. Once a call is over, it ends the round.
    pub(super) fn full(&self) -> bool {
        crate::memory::held() >= self.memory
    }

    /// `options` as the round searches with them. Applied after the tags and the command line
    /// ([`super::test_options`]), which would otherwise undo it.
    pub(super) fn applied(&self, options: Options) -> Options {
        Options {
            config: Config {
                hunt: Some(self.work),
                hunt_unwitnessed: self.unwitnessed,
                hunt_dives: self.dives,
                ..options.config
            },
            invariant_depth: options.invariant_depth.saturating_add(self.deeper),
            early_exit: true,
            // Else an answer would wait for the end of the depth, which a call whose paths
            // don't run out reaches only as the round ends.
            early_exit_fastest: true,
            solver: options.solver.with_time_limit_at_most_ms(self.query),
            ..options
        }
    }
}

/// One series of rounds, and what it had so far.
struct Series {
    round: fn(Instant, u32) -> Round,
    /// Whether they are the long ones, of which one runs at a time.
    long: bool,
    /// How much of the time it gets for each part the others get.
    share: u32,
    spent: Duration,
    rounds: u32,
    /// When its rounds under way started.
    running: Vec<Instant>,
}

impl Series {
    /// What it had for each part of its share, its rounds under way included: a second for each
    /// that just started, so workers that start together take different series.
    fn had(&self) -> Duration {
        let running: Duration = (self.running.iter())
            .map(|started| started.elapsed() + Duration::from_secs(1))
            .sum();
        (self.spent + running) / self.share
    }
}

/// `options` for a check test: one round until the time is up, for all its explorations. There
/// is one for each combination of argument lengths and state `setUp` left, one after another, so
/// one whose paths don't run out leaves the next no time.
pub(super) fn check(options: &Options) -> Options {
    let Some(time) = options.hunt else {
        return options.clone();
    };
    let ends = Instant::now() + time;
    let round = Round {
        ends,
        deadline: ends,
        work: u64::MAX,
        later: u64::MAX,
        states: usize::MAX,
        before: 0,
        stop: Arc::default(),
        memory: u64::MAX,
        query: u64::try_from(time.as_millis()).unwrap_or(u64::MAX),
        deeper: 0,
        grows: false,
        unwitnessed: false,
        dives: true,
    };
    round.applied(Options {
        round: Some(round.clone()),
        ..options.clone()
    })
}

/// The rounds of one contract's invariants, which its workers take from.
pub(super) struct Hunt {
    deadline: Instant,
    stop: Arc<AtomicBool>,
    /// What a worker's thread may hold, in bytes, and [`LONG_MEMORY`] times that in a long round.
    memory: u64,
    offered: Offered,
    schedule: Mutex<Schedule>,
}

struct Schedule {
    series: Vec<Series>,
    rounds: u32,
    /// A round's results, the one's that ended the hunt if one did.
    results: Vec<TestResult>,
    /// Each result's verdict in the round that ran into the most serious thing: a last round
    /// cut short knows least of what the hunt ran into.
    worst: Vec<Verdict>,
}

impl Hunt {
    /// A hunt of `time` by `workers`, which may hold `memory` bytes together.
    pub(super) fn new(time: Duration, memory: u64, workers: usize) -> Self {
        let long = workers >= LONG_WORKERS;
        let series = [
            (Round::heavy as fn(Instant, u32) -> Round, 1, false),
            (Round::growing, GROWING_SHARE, false),
            (Round::long, 1, true),
            (Round::deep, 1, false),
        ]
        .into_iter()
        .filter(|&(_, _, is_long)| long || !is_long)
        .map(|(round, share, long)| Series {
            round,
            long,
            share,
            spent: Duration::ZERO,
            rounds: 0,
            running: Vec::new(),
        })
        .collect();
        let more = if long { LONG_MEMORY - 1 } else { 0 };
        let parts = u64::try_from(workers)
            .unwrap_or(u64::MAX)
            .saturating_add(more);
        Self {
            deadline: Instant::now() + time,
            stop: Arc::default(),
            memory: memory / parts.max(1),
            offered: Offered::default(),
            schedule: Mutex::new(Schedule {
                series,
                rounds: 0,
                results: Vec::new(),
                worst: Vec::new(),
            }),
        }
    }

    fn schedule(&self) -> MutexGuard<'_, Schedule> {
        self.schedule.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// One worker: runs rounds from what `pool` holds, each by a call of `run`, until the hunt
    /// is over. An error ends it for every worker.
    pub(super) fn work(
        &self,
        pool: &ExprPool,
        options: &Options,
        mut run: impl FnMut(&mut ExprPool, &Options) -> Result<Vec<TestResult>, SolverError>,
    ) -> Result<(), SolverError> {
        loop {
            let started = Instant::now();
            let (taken, number, round) = {
                let mut schedule = self.schedule();
                schedule.rounds += 1;
                let number = schedule.rounds;
                let Some((index, next)) = schedule.next() else {
                    unreachable!("all the series but the long one always have a round")
                };
                let round = (next.round)(self.deadline, next.rounds);
                let parts = if next.long { LONG_MEMORY } else { 1 };
                let round = Round {
                    stop: Arc::clone(&self.stop),
                    // On top of what the thread held before the round, which another round
                    // would find there as well.
                    memory: (self.memory.saturating_mul(parts))
                        .saturating_add(crate::memory::held()),
                    ..round
                };
                next.rounds += 1;
                next.running.push(started);
                (index, number, round)
            };
            let (grows, deeper) = (round.grows, round.deeper);
            super::progress::name_thread(&format!("round {number}: "));
            if options.verbosity >= 1 {
                super::progress::event(&format!(
                    "up to {} steps a call ({} past the first), {} states a depth, {} ms a query, \
                     {} calls deeper",
                    round.work,
                    round.work(2),
                    round.states,
                    round.query,
                    round.deeper
                ));
            }
            // A round shares nothing with the last but the states it starts from, so what it
            // built is dropped with it.
            let results = run(
                &mut pool.clone(),
                &Options {
                    round: Some(round),
                    offered: self.offered.clone(),
                    ..options.clone()
                },
            );
            super::progress::name_thread("");
            let results = results.inspect_err(|_| self.stop.store(true, Ordering::Relaxed))?;
            let mut schedule = self.schedule();
            if let Some(series) = schedule.series.get_mut(taken) {
                series.spent += started.elapsed();
                series.running.retain(|&running| running != started);
            }
            // One failure ends the hunt, as `--early-exit` does: every later round would stop
            // at the same one. A growing round never does without one, as it leaves out the
            // calls inside bytes, and a deeper one's error may be its depth's alone.
            let failed = failure(&results);
            let ends = failed
                || (!grows
                    && (results.iter()).all(|result| complete(&result.verdict, deeper == 0)));
            // Another worker ended the hunt first, which a failure found since still changes.
            if self.stop.load(Ordering::Relaxed) && (!failed || failure(&schedule.results)) {
                return Ok(());
            }
            schedule.take(results, ends);
            if ends {
                self.stop.store(true, Ordering::Relaxed);
            }
            if ends || Instant::now() >= self.deadline {
                return Ok(());
            }
        }
    }

    /// What the workers found, once they are done.
    pub(super) fn results(self) -> Vec<TestResult> {
        let schedule = (self.schedule.into_inner()).unwrap_or_else(PoisonError::into_inner);
        let (rounds, worst) = (schedule.rounds, schedule.worst);
        (schedule.results.into_iter().zip(worst))
            .map(|(result, worst)| TestResult {
                verdict: not_found(worst, rounds),
                ..result
            })
            .collect()
    }
}

impl Schedule {
    /// The series that had least of its share, with its index.
    fn next(&mut self) -> Option<(usize, &mut Series)> {
        (self.series.iter_mut().enumerate())
            .filter(|(_, series)| !series.long || series.running.is_empty())
            .min_by_key(|(_, series)| series.had())
    }

    fn take(&mut self, results: Vec<TestResult>, ends: bool) {
        for (index, result) in results.iter().enumerate() {
            match self.worst.get_mut(index) {
                Some(worst) if seriousness(worst) < seriousness(&result.verdict) => {
                    worst.clone_from(&result.verdict);
                }
                Some(_) => {}
                None => self.worst.push(result.verdict.clone()),
            }
        }
        if ends || self.results.is_empty() {
            self.results = results;
        }
    }
}

fn failure(results: &[TestResult]) -> bool {
    (results.iter()).any(|result| matches!(result.verdict, Verdict::Fail { .. }))
}

/// Whether the search behind `verdict` left nothing out that a longer round would do. An error
/// is as final only in a round no deeper than the options say.
fn complete(verdict: &Verdict, as_asked: bool) -> bool {
    match verdict {
        Verdict::Bounded { limits, .. } => !limits
            .iter()
            .any(|limit| matches!(limit, Limit::Hunt | Limit::Depth(_))),
        // Paths left out may stand behind these.
        Verdict::Stuck(_)
        | Verdict::Unknown { .. }
        | Verdict::ReplayMismatch { .. }
        | Verdict::RevertAll { .. }
        | Verdict::Vacuous { .. } => false,
        Verdict::Error(_) => as_asked,
        Verdict::Pass { .. }
        | Verdict::Fail { .. }
        | Verdict::NoFailure { .. }
        | Verdict::NotFound { .. }
        | Verdict::Max { .. }
        | Verdict::Rounding { .. } => true,
    }
}

/// How much `verdict` matters to whoever reads a hunt's result: a failure most, then a state that
/// may fail, then paths the engine couldn't follow, then the rest, and an error least: another
/// round got further.
fn seriousness(verdict: &Verdict) -> u8 {
    match verdict {
        Verdict::Fail { .. } => 5,
        Verdict::ReplayMismatch { .. } => 4,
        Verdict::Unknown { reason, .. } if reason != TIME_UP => 3,
        Verdict::Stuck(_) => 2,
        Verdict::Pass { .. }
        | Verdict::Bounded { .. }
        | Verdict::Unknown { .. }
        | Verdict::RevertAll { .. }
        | Verdict::Vacuous { .. }
        | Verdict::NoFailure { .. }
        | Verdict::NotFound { .. }
        | Verdict::Max { .. }
        | Verdict::Rounding { .. } => 1,
        Verdict::Error(_) => 0,
    }
}

/// What a hunt says where a proof would say PASS, BOUNDED, STUCK, REVERT_ALL or VACUOUS, or
/// UNKNOWN because the time was up.
pub(super) fn not_found(verdict: Verdict, rounds: u32) -> Verdict {
    let left = match &verdict {
        Verdict::Pass { .. } => String::from("it left nothing out that it knows of"),
        Verdict::Bounded { limits, .. } => limits_text(limits),
        Verdict::Stuck(stuck) => {
            let first = stuck.first().map_or_else(String::new, |first| {
                format!(", the first at pc {}: {:?}", first.pc.get(), first.reason)
            });
            format!("{} paths stuck{first}", stuck.len())
        }
        Verdict::Unknown { reason, query: _ } if reason == TIME_UP => reason.clone(),
        Verdict::RevertAll { .. } => String::from("every path it followed reverted"),
        Verdict::Vacuous { .. } => String::from("no path it followed checked anything"),
        Verdict::Fail { .. }
        | Verdict::ReplayMismatch { .. }
        | Verdict::Unknown { .. }
        | Verdict::Error(_)
        | Verdict::NoFailure { .. }
        | Verdict::NotFound { .. }
        | Verdict::Max { .. }
        | Verdict::Rounding { .. } => return verdict,
    };
    Verdict::NotFound { rounds, left }
}

/// The functions `created` says a call ran through `createCalldata`, or if none, through
/// `executeFromHere`, whose functions are otherwise the test's own way to them. Each goes with
/// the size of its calldata: a call that stores empty bytes and one that stores a call to make
/// later lead to different places.
pub(super) fn functions(created: &[Created]) -> Vec<(&str, usize)> {
    let (mut picked, mut reentered) = (Vec::new(), Vec::new());
    for created in created {
        match created {
            Created::Calldata { signature, bytes } => {
                picked.push((&**signature, bytes.len()));
            }
            Created::Reentry { call, .. } => {
                let call = call.as_ref();
                reentered.extend(call.map(|(signature, bytes)| (&**signature, bytes.len())));
            }
            Created::Var(_)
            | Created::Bytes { .. }
            | Created::Storage { .. }
            | Created::Random { .. }
            | Created::StorageSnapshot(_)
            | Created::StateSnapshot(_)
            | Created::ArbitraryStorage { .. }
            | Created::GasAssumed(_)
            | Created::PreimageAssumed(_) => {}
        }
    }
    if picked.is_empty() { reentered } else { picked }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workers_that_start_together_take_different_series() {
        let taken = |workers, rounds| -> Vec<usize> {
            let hunt = Hunt::new(Duration::from_secs(60), u64::MAX, workers);
            let mut schedule = hunt.schedule();
            (0..rounds)
                .map(|_| {
                    let (index, next) = schedule.next().unwrap();
                    next.running.push(Instant::now());
                    index
                })
                .collect()
        };
        // Each series, and then the growing one, which has twice a share, again.
        assert_eq!(taken(4, 5), [0, 1, 2, 3, 1]);
        // A second long round waits for the first.
        assert_eq!(taken(4, 20).iter().filter(|&&index| index == 2).count(), 1);
        // Two workers do without: heavy, growing and deep.
        assert_eq!(taken(2, 4), [0, 1, 2, 1]);
    }

    #[test]
    fn a_long_round_leaves_time_for_its_queries() {
        let deadline = Instant::now() + Duration::from_secs(100);
        let round = Round::long(deadline, 0);
        let left = deadline - round.ends;
        assert!(left > Duration::from_secs(9) && left <= Duration::from_secs(10));
        // One that starts when the time is up.
        let late = Round::long(Instant::now(), 0);
        assert_eq!(late.ends, late.deadline);
    }

    #[test]
    fn only_a_long_round_spends_on_its_first_call_and_gives_unwitnessed_paths_turns() {
        // Three workers' parts, and one more for the long round.
        let hunt = Hunt::new(Duration::from_secs(60), 4 << 40, 3);
        let mut seen = Vec::new();
        let ended = hunt.work(&ExprPool::new(), &Options::default(), |_, options| {
            let round = options.round.as_ref().unwrap();
            seen.push((
                round.work(1),
                round.work(2),
                round.applied(options.clone()).config.hunt_unwitnessed,
                // Each has what the thread held already on top.
                round.memory >> 40,
            ));
            if seen.len() == 4 {
                hunt.stop.store(true, Ordering::Relaxed);
            }
            Ok(result(Verdict::Bounded {
                paths: 1,
                limits: vec![Limit::Hunt],
            }))
        });
        assert!(ended.is_ok());
        seen.sort_unstable();
        assert_eq!(
            seen,
            [
                (FIRST_WORK, FIRST_WORK, false, 1),
                (FIRST_WORK, FIRST_WORK, false, 1),
                (FIRST_GROWING_WORK, FIRST_GROWING_WORK, false, 1),
                (LONG_WORK, LONG_LATER, true, LONG_MEMORY),
            ]
        );
    }

    fn result(verdict: Verdict) -> Vec<TestResult> {
        vec![TestResult {
            signature: String::from("invariant_f()"),
            verdict,
            states: Vec::new(),
            reverted_on: 0,
            assumed_away_on: 0,
            partial_depth: None,
            first_to_finish: false,
            model_from: None,
            default_senders: true,
            uncapped: None,
            repro: None,
        }]
    }

    /// How many rounds ran and the hunt's verdict, if they came to `rounds` and then left paths
    /// out.
    fn hunted(rounds: Vec<Verdict>) -> (usize, Verdict) {
        let mut rounds = rounds.into_iter();
        let hunt = Hunt::new(Duration::from_millis(50), u64::MAX, 1);
        let mut ran = 0;
        let ended = hunt.work(&ExprPool::new(), &Options::default(), |_, _| {
            ran += 1;
            std::thread::sleep(Duration::from_millis(5));
            let bounded = || Verdict::Bounded {
                paths: 1,
                limits: vec![Limit::Hunt],
            };
            let verdict = rounds.next().unwrap_or_else(bounded);
            Ok(result(verdict))
        });
        assert!(ended.is_ok());
        let result = hunt.results().pop().unwrap();
        (ran, result.verdict)
    }

    #[test]
    fn a_hunt_ends_once_a_heavy_round_leaves_nothing_out_and_not_after_a_growing_one() {
        let closed = || Verdict::Pass { paths: 1 };
        let open = || Verdict::Bounded {
            paths: 1,
            limits: vec![Limit::Hunt],
        };
        // The first round is the heavy series' and the second the growing one's.
        let (ran, verdict) = hunted(vec![closed()]);
        assert_eq!(ran, 1);
        assert!(matches!(verdict, Verdict::NotFound { .. }), "{verdict:?}");
        let (ran, _) = hunted(vec![open(), closed()]);
        assert!(ran > 2, "{ran}");
    }

    #[test]
    fn an_error_past_the_depth_asked_for_ends_no_hunt_and_is_not_its_result() {
        let error = || Verdict::Error(String::from("no"));
        let (ran, verdict) = hunted(vec![error()]);
        assert_eq!(ran, 1);
        assert!(matches!(verdict, Verdict::Error(_)), "{verdict:?}");
        let open = Verdict::Bounded {
            paths: 1,
            limits: vec![Limit::Hunt],
        };
        let (ran, verdict) = hunted(vec![open, error()]);
        assert!(ran > 2, "{ran}");
        assert!(matches!(verdict, Verdict::NotFound { .. }), "{verdict:?}");
    }

    #[test]
    fn a_failure_found_after_another_worker_ended_the_hunt_is_its_result() {
        let hunt = Hunt::new(Duration::from_secs(60), u64::MAX, 2);
        let ended = hunt.work(&ExprPool::new(), &Options::default(), |_, _| {
            // The other worker's round, over while this one's still ran.
            hunt.schedule()
                .take(result(Verdict::Pass { paths: 1 }), true);
            hunt.stop.store(true, Ordering::Relaxed);
            Ok(result(Verdict::Fail {
                counterexample: Vec::new(),
            }))
        });
        assert!(ended.is_ok());
        let verdict = hunt.results().pop().unwrap().verdict;
        assert!(matches!(verdict, Verdict::Fail { .. }), "{verdict:?}");
    }
}
