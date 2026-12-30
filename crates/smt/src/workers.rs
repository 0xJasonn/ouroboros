//! Threads that solve prefetched queries ahead of the thread that asks for them, racing
//! solvers on each. Each thread waits on its own solver process, so the threads spend
//! their time blocked, and the expression pool never reaches them: a query is its text.
//!
//! A query's race runs its solvers, each in a slot (a thread with its process):
//!
//! - The **leader**, the solver with the best score for the test and the query's class,
//!   starts first. The others are due once it has run for [`DELAY`], or at once on a
//!   nonlinear query: see [`delay`].
//! - **Main** runs are the leader and Bitwuzla, which every race runs. Main runs are never
//!   stopped to free a slot. **Rivals** are the others: they take only idle
//!   slots, and a main run of a race asked for that finds none stops the newest rival,
//!   which waits for a slot again. A rival still waiting [`ESCALATION`] after it was due
//!   starts as a main run.
//! - A free slot goes to a race that has started before a new prefetched one, so a race's
//!   solvers are all running by the time its delay is up, unless main runs hold every slot.
//! - A speculative race, prefetched but not yet asked for, leaves one slot for main runs of
//!   the race asked for, and its main runs stop no rival.
//! - The first `unsat` decides, as does Bitwuzla's `sat`, and stops the other runs. A
//!   rival's `sat` waits for Bitwuzla's answer: `unsat` there is a disagreement, which
//!   makes the answer unknown, and `unknown` there makes the rival's model the answer.
//!   Under `fastest`, any `sat` decides.
//! - A rival still going [`OVERRUN`] past its own time limit, counted from when its query
//!   was written, is stopped, and answered unknown. Bitwuzla's answer must not depend on
//!   how many threads there are, so its runs are stopped for this only by workers under a
//!   strict limit ([`crate::Solver::with_time_limit_at_most_ms`]).

use std::any::Any;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::panic::{self, AssertUnwindSafe};
use std::process::Child;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::scores::Scores;
use crate::solver::{Answer, Cancel, Decided, Query, Raw, query_hash, solve};
use crate::{QueryClass, SolverError, SolverKind};

/// How long the others wait for the leader: most queries are answered by then, and run a
/// single solver.
const DELAY: Duration = Duration::from_millis(250);

/// How long a race of `class` waits for its leader before the others are due. No solver
/// is reliably fastest on products and quotients of unknowns, and they take long when the
/// leader guesses wrong: starting the others at once took factorization from 3.4-3.7 s to
/// 0.33-0.37 s.
fn delay(class: QueryClass) -> Duration {
    if class.nonlinear {
        Duration::ZERO
    } else {
        DELAY
    }
}

/// How long after it was due a rival that found no idle slot starts as a main run. Under
/// load no slot is idle, and without this a query one solver is far faster on would never
/// see it.
const ESCALATION: Duration = Duration::from_secs(1);

/// How long past its own time limit a rival is stopped and taken to have answered unknown.
/// cvc5 checks its limit only as it spends resources, so a pass that spends none runs on
/// past it, and the race would wait for it. The limit counts from when the query was
/// written, so this covers parsing it.
const OVERRUN: Duration = Duration::from_secs(2);

/// How the queries [`crate::Solver::check`] was asked about were found, with workers.
/// A miss is a query nothing prefetched: with every consumer prefetching, only one asked
/// again after its answer was taken or after a discard, or the full-width text of one whose
/// narrowed text's model failed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Lookups {
    /// Answered, or being solved, when asked for.
    pub answered: usize,
    /// Prefetched, but no solver had started on it.
    pub unstarted: usize,
    pub missed: usize,
}

/// What the workers are doing at one moment, for a status line.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Activity {
    /// Solver runs in progress.
    pub running: usize,
    /// Queries no solver has started on.
    pub queued: usize,
    /// Queries answered `sat` or `unsat` so far.
    pub decided: usize,
}

/// One race as it ended, for finding where solver time goes.
#[derive(Clone, Debug)]
pub struct RaceRecord {
    /// [`query_hash`] of the query's text.
    pub hash: u64,
    pub class: QueryClass,
    pub bytes: usize,
    /// Whether a consumer had asked for its answer when it ended. A prefetched race may be
    /// asked for after that.
    pub wanted: bool,
    /// `sat`, `unsat`, `unknown`, `error`, or `discarded` for a race dropped undecided.
    pub outcome: &'static str,
    /// The solver that decided it.
    pub by: Option<SolverKind>,
    /// From the leader's start to the end; zero for a race that never started.
    pub took: Duration,
    /// Every solver's time on it, summed.
    pub cost: Duration,
}

impl RaceRecord {
    fn new(query: &Query, race: &Race, now: Instant) -> Self {
        let cost = race
            .runs
            .iter()
            .map(|run| match run {
                Run::Running { since, .. } => now.saturating_duration_since(*since),
                Run::Ended { ran, .. } => *ran,
                Run::Waiting => Duration::ZERO,
            })
            .sum();
        Self {
            hash: query_hash(&query.text),
            class: query.class,
            bytes: query.text.len(),
            wanted: race.wanted,
            outcome: "discarded",
            by: None,
            took: race.started.map_or(Duration::ZERO, |started| {
                now.saturating_duration_since(started)
            }),
            cost,
        }
    }
}

/// A prefetched query, to ask whether its answer is in.
#[derive(Debug, Clone)]
pub struct Ticket(Arc<Query>);

impl Ticket {
    /// The ticket a chained prefetch of `query` handed its consumer.
    pub(crate) fn of(query: Query) -> Self {
        Self(Arc::new(query))
    }
}

#[derive(Debug)]
enum Run {
    /// Not started: due later, or waiting for a slot.
    Waiting,
    Running {
        /// The process, once spawned, for stopping it.
        child: Option<Arc<Mutex<Child>>>,
        since: Instant,
        /// Whether it started as a main run.
        main: bool,
        /// Stopped to free its slot: it waits again once its thread is done.
        preempted: bool,
        /// When its query was written: its time limit runs from then.
        asked: Option<Instant>,
        /// Stopped once past its time limit: it answered unknown.
        overdue: bool,
    },
    /// Ended after running this long, zero if it never started: answered, failed, or was
    /// stopped or no longer needed. `note` says why it gave no answer, if it answered
    /// unknown or failed.
    Ended { ran: Duration, note: String },
}

#[derive(Debug)]
struct Race {
    /// Tells this race from an earlier one for an equal query, whose stopped runs may
    /// still be on their threads.
    id: u64,
    /// One per solver in the query's list.
    runs: Vec<Run>,
    leader: usize,
    /// When the leader started.
    started: Option<Instant>,
    /// When it was decided.
    ended: Option<Instant>,
    /// [`delay`] for the query's class.
    delay: Duration,
    /// Whether a consumer asked for it.
    wanted: bool,
    /// Prefetches of it not yet asked for. Paths that differ only in what their query
    /// slices away prefetch the same query, and each asks for the answer.
    tickets: usize,
    test: Arc<str>,
    /// A rival's `sat`, until Bitwuzla answers.
    rival_sat: Option<(usize, Raw)>,
    outcome: Option<Result<Decided, SolverError>>,
    /// The query to solve once this one is answered anything but `unsat`: the real text
    /// after the abstracted one, prefetched then so that it isn't solved cold when asked
    /// for. It gets a ticket for each holder of this race, which each takes or releases.
    then: Option<Arc<Query>>,
    /// Whether `then` was submitted.
    chained: bool,
}

impl Race {
    fn is_main(&self, index: usize) -> bool {
        index == 0 || index == self.leader
    }

    /// When a run other than the leader's may start: once [`Self::delay`] is up, or at once when
    /// the leader has ended. A rival's `sat` that waits for Bitwuzla's model ends every
    /// other rival, a rival leader included, so Bitwuzla is then running or due at once.
    fn due(&self) -> Option<Instant> {
        let started = self.started?;
        if matches!(self.runs.get(self.leader), Some(Run::Ended { .. })) {
            return Some(started);
        }
        Some(started + self.delay)
    }
}

/// A run to start.
#[derive(Debug, Clone)]
struct Pick {
    query: Arc<Query>,
    index: usize,
    main: bool,
    wanted: bool,
}

#[derive(Debug, Default)]
struct Queue {
    races: BTreeMap<Arc<Query>, Race>,
    /// Races whose leader hasn't started, in the order they were prefetched; one that has
    /// started, or is gone, is skipped.
    waiting: VecDeque<(Arc<Query>, u64)>,
    /// As `waiting`, for races a consumer asked for.
    urgent: VecDeque<(Arc<Query>, u64)>,
    /// Undecided races whose leader started, oldest first.
    racing: Vec<Arc<Query>>,
    next_id: u64,
    /// Every thread there is to run solvers on.
    threads: usize,
    /// Threads between taking a run and recording it.
    running: usize,
    test: Arc<str>,
    scores: Scores,
    /// Solvers that could not be started: left out of later races.
    disabled: BTreeSet<SolverKind>,
    warned: BTreeSet<SolverKind>,
    warnings: Vec<String>,
    decided: BTreeMap<SolverKind, usize>,
    /// Every race as it ended, once [`Workers::log_races`] asked for it.
    log: Option<Vec<RaceRecord>>,
    shutdown: bool,
    lookups: Lookups,
}

#[derive(Debug, Default)]
struct Shared {
    queue: Mutex<Queue>,
    /// Signalled whenever a race is queued, a run ends or a deadline may have passed.
    changed: Condvar,
}

impl Shared {
    fn wait<'a>(&self, queue: MutexGuard<'a, Queue>) -> MutexGuard<'a, Queue> {
        self.changed
            .wait(queue)
            .unwrap_or_else(PoisonError::into_inner)
    }
}

/// A mutex's contents even after a thread panicked holding it: every critical section
/// here leaves the queue consistent.
pub(crate) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Runs one solver on a query, as [`solve`] does: the boundary the workers' tests replace.
pub(crate) type Solve = fn(
    &Query,
    usize,
    &mut dyn FnMut(&Arc<Mutex<Child>>) -> bool,
    &mut dyn FnMut(),
) -> Result<Raw, SolverError>;

#[derive(Debug)]
pub(crate) struct Workers {
    shared: Arc<Shared>,
    threads: Vec<JoinHandle<()>>,
}

impl Workers {
    /// `count` threads to run solvers on, at least 2, and one that starts due runs.
    pub(crate) fn new(count: usize) -> Self {
        Self::solving(count, |query, index, started, asked| {
            solve(query, index, started, asked)
        })
    }

    /// As [`Self::new`], running each solver with `solve`.
    pub(crate) fn solving(count: usize, solve: Solve) -> Self {
        let shared = Arc::new(Shared::default());
        lock(&shared.queue).threads = count;
        let mut threads: Vec<JoinHandle<()>> = (0..count)
            .map(|_| {
                let shared = Arc::clone(&shared);
                thread::spawn(move || work(&shared, solve))
            })
            .collect();
        let timer = Arc::clone(&shared);
        threads.push(thread::spawn(move || time(&timer)));
        Self { shared, threads }
    }

    /// How many threads run solvers.
    pub(crate) fn count(&self) -> usize {
        lock(&self.shared.queue).threads
    }

    pub(crate) fn begin(&self, test: &str) {
        lock(&self.shared.queue).test = test.into();
    }

    pub(crate) fn take_warnings(&self) -> Vec<String> {
        std::mem::take(&mut lock(&self.shared.queue).warnings)
    }

    pub(crate) fn decided(&self) -> BTreeMap<SolverKind, usize> {
        lock(&self.shared.queue).decided.clone()
    }

    pub(crate) fn log_races(&self) {
        lock(&self.shared.queue).log.get_or_insert_with(Vec::new);
    }

    pub(crate) fn take_race_log(&self) -> Vec<RaceRecord> {
        lock(&self.shared.queue)
            .log
            .as_mut()
            .map_or_else(Vec::new, std::mem::take)
    }

    /// Prefetches `query`, and `then` once `query` is answered anything but `unsat`.
    pub(crate) fn submit(&self, query: Query, then: Option<Query>) -> Ticket {
        let query = Arc::new(query);
        let mut queue = lock(&self.shared.queue);
        if let Some(race) = queue.races.get_mut(&query) {
            race.tickets += 1;
            // A holder that came after the chain went out needs a ticket of its own.
            if race.chained
                && let Some(then) = race.then.clone()
                && let Some(next) = queue.races.get_mut(&then)
            {
                next.tickets += 1;
            }
        } else {
            add(&mut queue, &query, false, then.map(Arc::new));
        }
        self.shared.changed.notify_all();
        Ticket(query)
    }

    /// Whether a prefetch of `query` is held or its answer waits to be taken.
    pub(crate) fn holds(&self, query: &Query) -> bool {
        lock(&self.shared.queue).races.contains_key(query)
    }

    /// The answer to `query`, waiting for it; a query nobody prefetched is solved now.
    /// One thread asks: a second waiting on the same query would find its race gone once
    /// the first had taken the answer.
    ///
    /// With `then`, the query to ask next if this one isn't `unsat`, that query is
    /// prefetched once this one is answered; the caller then takes or releases it.
    ///
    /// Once `cancel` is cancelled the caller stops waiting: the race is given up as by
    /// [`Self::release`], and the answer is unknown.
    pub(crate) fn take(
        &self,
        query: Query,
        then: Option<Query>,
        cancel: &Cancel,
    ) -> Result<Decided, SolverError> {
        let query = Arc::new(query);
        let mut queue = lock(&self.shared.queue);
        let asked = Instant::now();
        let mut ahead = Duration::ZERO;
        match queue.races.get_mut(&query) {
            None => {
                queue.lookups.missed += 1;
                add(&mut queue, &query, true, then.map(Arc::new));
            }
            Some(race) => {
                if let Some(started) = race.started {
                    ahead = race
                        .ended
                        .unwrap_or(asked)
                        .saturating_duration_since(started);
                }
                race.wanted = true;
                race.tickets = race.tickets.saturating_sub(1);
                if race.started.is_some() || race.outcome.is_some() {
                    queue.lookups.answered += 1;
                } else {
                    let id = race.id;
                    queue.urgent.push_back((Arc::clone(&query), id));
                    queue.lookups.unstarted += 1;
                }
            }
        }
        preempt(&mut queue, Instant::now());
        self.shared.changed.notify_all();
        loop {
            if let Some(race) = queue.races.get_mut(&query)
                && race.outcome.is_some()
            {
                // An error stops the run, so no other ticket will be asked for.
                if race.tickets > 0
                    && let Some(Ok(decided)) = &race.outcome
                {
                    return Ok(Decided {
                        ahead,
                        ..decided.clone()
                    });
                }
                if let Some(race) = queue.races.remove(&query)
                    && let Some(outcome) = race.outcome
                {
                    return outcome.map(|decided| Decided { ahead, ..decided });
                }
            }
            // Checked under the queue's lock, which `wake` takes to notify: a cancel can't
            // land between this test and the wait.
            if cancel.is_cancelled() {
                if let Some(race) = queue.races.get_mut(&query) {
                    race.wanted = false;
                    race.tickets += 1;
                }
                release(&mut queue, &query);
                self.shared.changed.notify_all();
                return Ok(Decided {
                    ahead,
                    ..Cancel::given_up()
                });
            }
            queue = self.shared.wait(queue);
        }
    }

    /// Wakes every thread waiting on the pool, to see a cancel.
    pub(crate) fn wake(&self) {
        let _queue = lock(&self.shared.queue);
        self.shared.changed.notify_all();
    }

    pub(crate) fn lookups(&self) -> Lookups {
        lock(&self.shared.queue).lookups
    }

    pub(crate) fn activity(&self) -> Activity {
        let queue = lock(&self.shared.queue);
        Activity {
            running: queue.running,
            queued: queue
                .races
                .values()
                .filter(|race| race.started.is_none() && race.outcome.is_none())
                .count(),
            decided: queue.decided.values().sum(),
        }
    }

    /// Whether `ticket`'s race is decided.
    pub(crate) fn answered(&self, ticket: &Ticket) -> bool {
        answered(&lock(&self.shared.queue), ticket)
    }

    /// Whether `ticket`'s race is still to be decided.
    pub(crate) fn pending(&self, ticket: &Ticket) -> bool {
        pending(&lock(&self.shared.queue), ticket)
    }

    /// Puts `ticket`'s race ahead of the prefetched ones, as if a consumer waited on it,
    /// so its leader may stop a rival's run to start, a speculative race's first.
    pub(crate) fn hurry(&self, Ticket(query): &Ticket) {
        let mut queue = lock(&self.shared.queue);
        let Some(race) = queue.races.get_mut(query) else {
            return;
        };
        race.wanted = true;
        if race.started.is_none() {
            let id = race.id;
            queue.urgent.push_back((Arc::clone(query), id));
        }
        preempt(&mut queue, Instant::now());
        self.shared.changed.notify_all();
    }

    /// Whether asking for `ticket`'s answer would not wait on a solver: its race is
    /// answered, and so is the query chained after it, if that went out. One no longer
    /// held is settled too: asking solves it again, as it would have anyway.
    pub(crate) fn settled(&self, ticket: &Ticket) -> bool {
        settled(&lock(&self.shared.queue), ticket)
    }

    /// Waits until one of `tickets` is answered or no longer pending.
    pub(crate) fn wait_any(&self, tickets: &[&Ticket]) {
        let mut queue = lock(&self.shared.queue);
        while tickets
            .iter()
            .all(|ticket| !answered(&queue, ticket) && pending(&queue, ticket))
        {
            queue = self.shared.wait(queue);
        }
    }

    /// As [`Self::wait_any`], for `time` at most.
    pub(crate) fn wait_any_for(&self, tickets: &[&Ticket], time: Duration) {
        let queue = lock(&self.shared.queue);
        let waiting = |queue: &mut Queue| {
            (tickets.iter()).all(|ticket| !answered(queue, ticket) && pending(queue, ticket))
        };
        drop(self.shared.changed.wait_timeout_while(queue, time, waiting));
    }

    /// Gives up `ticket` without asking for its answer. Its race is dropped, and its runs
    /// stopped, once no other prefetch holds it and no consumer waits on it.
    /// A race whose chained query went out releases one ticket of that too.
    pub(crate) fn release(&self, Ticket(query): Ticket) {
        let mut queue = lock(&self.shared.queue);
        release(&mut queue, &query);
        self.shared.changed.notify_all();
    }

    /// Drops every race, stopping its processes, and returns once they are reaped.
    pub(crate) fn discard(&self) {
        let mut queue = lock(&self.shared.queue);
        queue.waiting.clear();
        queue.urgent.clear();
        queue.racing.clear();
        let now = Instant::now();
        for (query, race) in std::mem::take(&mut queue.races) {
            if race.outcome.is_none()
                && let Some(log) = &mut queue.log
            {
                log.push(RaceRecord::new(&query, &race, now));
            }
            for run in &race.runs {
                stop(run);
            }
        }
        self.shared.changed.notify_all();
        while queue.running > 0 {
            queue = self.shared.wait(queue);
        }
    }
}

impl Drop for Workers {
    fn drop(&mut self) {
        self.discard();
        lock(&self.shared.queue).shutdown = true;
        self.shared.changed.notify_all();
        for thread in self.threads.drain(..) {
            // A worker that panicked has nothing left to clean up.
            thread.join().ok();
        }
    }
}

/// Drops one ticket of `query`'s race, and the race, stopping its runs, once no other
/// prefetch holds it and no consumer waits on it. A race whose chained query went out
/// releases one ticket of that too.
fn release(queue: &mut Queue, query: &Arc<Query>) {
    let Some(race) = queue.races.get_mut(query) else {
        return;
    };
    race.tickets = race.tickets.saturating_sub(1);
    if race.chained
        && let Some(then) = race.then.clone()
    {
        release(queue, &then);
    }
    let Some(race) = queue.races.get(query) else {
        return;
    };
    if race.tickets > 0 || (race.wanted && race.outcome.is_none()) {
        return;
    }
    if let Some(race) = queue.races.remove(query) {
        if race.outcome.is_none()
            && let Some(log) = &mut queue.log
        {
            log.push(RaceRecord::new(query, &race, Instant::now()));
        }
        for run in &race.runs {
            stop(run);
        }
    }
    queue.racing.retain(|racing| racing != query);
}

/// Prefetches the query chained after `query`'s, now that its race is answered, unless
/// it is `unsat`, which decides, or an error, which stops the run.
fn chain(queue: &mut Queue, query: &Arc<Query>) {
    let Some(race) = queue.races.get_mut(query) else {
        return;
    };
    let Some(then) = race.then.clone() else {
        return;
    };
    let Some(Ok(decided)) = &race.outcome else {
        return;
    };
    let holders = race.tickets + usize::from(race.wanted);
    if race.chained || decided.raw.answer == Answer::Unsat || holders == 0 {
        return;
    }
    race.chained = true;
    if let Some(next) = queue.races.get_mut(&then) {
        next.tickets += holders;
    } else {
        add(queue, &then, false, None);
        if let Some(next) = queue.races.get_mut(&then) {
            next.tickets = holders;
        }
    }
}

/// Queues a race for `query`, with the leader the scores pick.
fn add(queue: &mut Queue, query: &Arc<Query>, wanted: bool, then: Option<Arc<Query>>) {
    let id = queue.next_id;
    queue.next_id += 1;
    let test = Arc::clone(&queue.test);
    let runs: Vec<Run> = query
        .solvers
        .iter()
        .enumerate()
        .map(|(index, program)| {
            if index > 0 && queue.disabled.contains(&program.kind) {
                Run::Ended {
                    ran: Duration::ZERO,
                    note: String::new(),
                }
            } else {
                Run::Waiting
            }
        })
        .collect();
    let order: Vec<SolverKind> = query
        .solvers
        .iter()
        .zip(&runs)
        .filter(|(_, run)| matches!(run, Run::Waiting))
        .map(|(program, _)| program.kind)
        .collect();
    let leader_kind = queue.scores.leader(&test, query.class, &order);
    let leader = query
        .solvers
        .iter()
        .position(|program| program.kind == leader_kind)
        .unwrap_or(0);
    queue.races.insert(
        Arc::clone(query),
        Race {
            id,
            runs,
            leader,
            started: None,
            ended: None,
            delay: delay(query.class),
            wanted,
            tickets: usize::from(!wanted),
            test,
            rival_sat: None,
            outcome: None,
            then,
            chained: false,
        },
    );
    if wanted {
        queue.urgent.push_back((Arc::clone(query), id));
    } else {
        queue.waiting.push_back((Arc::clone(query), id));
    }
}

fn answered(queue: &Queue, ticket: &Ticket) -> bool {
    queue
        .races
        .get(&ticket.0)
        .is_some_and(|race| race.outcome.is_some())
}

fn pending(queue: &Queue, ticket: &Ticket) -> bool {
    queue
        .races
        .get(&ticket.0)
        .is_some_and(|race| race.outcome.is_none())
}

fn settled(queue: &Queue, ticket: &Ticket) -> bool {
    let Some(race) = queue.races.get(&ticket.0) else {
        return true;
    };
    if race.outcome.is_none() {
        return false;
    }
    match (&race.then, race.chained) {
        (Some(then), true) => queue
            .races
            .get(then)
            .is_none_or(|next| next.outcome.is_some()),
        (Some(_) | None, _) => true,
    }
}

/// Kills a running run's process; it fails only for one that has exited already.
fn stop(run: &Run) {
    if let Run::Running {
        child: Some(child), ..
    } = run
    {
        lock(child).kill().ok();
    }
}

/// The front of `deque` once races that started or are gone are skipped.
fn front(
    races: &BTreeMap<Arc<Query>, Race>,
    deque: &mut VecDeque<(Arc<Query>, u64)>,
) -> Option<Arc<Query>> {
    while let Some((query, id)) = deque.front() {
        if races
            .get(query)
            .is_some_and(|race| race.id == *id && race.started.is_none() && race.outcome.is_none())
        {
            return Some(Arc::clone(query));
        }
        deque.pop_front();
    }
    None
}

/// The run that should start next in a free slot: the leaders, main runs and rivals of
/// races asked for, then the main runs and rivals of started speculative races, then the
/// leaders of new ones. A speculative race's main runs start only while they leave a slot
/// free. Started races go before new ones so that every solver of a race gets its turn
/// once the delay is up: with leaders of new races first, prefetched queries took every
/// slot, so rivals never ran and never won the score to lead.
fn best(queue: &mut Queue, now: Instant) -> Option<Pick> {
    let leader = |queue: &Queue, query: Arc<Query>, wanted: bool| {
        let index = queue.races.get(&query).map_or(0, |race| race.leader);
        Pick {
            query,
            index,
            main: true,
            wanted,
        }
    };
    if let Some(query) = front(&queue.races, &mut queue.urgent) {
        return Some(leader(queue, query, true));
    }
    // Main runs, then rivals, that are due in started races.
    let due = |queue: &Queue, wanted: bool, main: bool| {
        queue.racing.iter().find_map(|query| {
            let race = queue.races.get(query)?;
            if race.wanted != wanted || race.outcome.is_some() {
                return None;
            }
            race.runs.iter().enumerate().find_map(|(index, run)| {
                let due = race.due()?;
                let ready = matches!(run, Run::Waiting)
                    && index != race.leader
                    && if main {
                        now >= due && (race.is_main(index) || now >= due + ESCALATION)
                    } else {
                        now >= due && !race.is_main(index)
                    };
                ready.then(|| Pick {
                    query: Arc::clone(query),
                    index,
                    main,
                    wanted,
                })
            })
        })
    };
    if let Some(pick) = due(queue, true, true).or_else(|| due(queue, true, false)) {
        return Some(pick);
    }
    let speculative_mains = queue
        .racing
        .iter()
        .filter_map(|query| queue.races.get(query))
        .filter(|race| !race.wanted)
        .flat_map(|race| &race.runs)
        .filter(|run| {
            matches!(
                run,
                Run::Running {
                    main: true,
                    preempted: false,
                    ..
                }
            )
        })
        .count();
    let room = speculative_mains + 1 < queue.threads;
    if room && let Some(pick) = due(queue, false, true) {
        return Some(pick);
    }
    if let Some(pick) = due(queue, false, false) {
        return Some(pick);
    }
    if room && let Some(query) = front(&queue.races, &mut queue.waiting) {
        return Some(leader(queue, query, false));
    }
    None
}

/// With every slot taken and a main run of a race asked for due, stops the newest rival:
/// of a speculative race first. One at a time: the next is stopped once that one's slot is
/// taken. A speculative race's main runs stop none, or a new race would stop the rivals
/// of one that started before it.
fn preempt(queue: &mut Queue, now: Instant) {
    if queue.running < queue.threads {
        return;
    }
    let stopping = queue.racing.iter().any(|query| {
        queue.races.get(query).is_some_and(|race| {
            race.runs.iter().any(|run| {
                matches!(
                    run,
                    Run::Running {
                        preempted: true,
                        ..
                    }
                )
            })
        })
    });
    if stopping {
        return;
    }
    let Some(pick) = best(queue, now) else {
        return;
    };
    if !(pick.main && pick.wanted) {
        return;
    }
    let mut victim: Option<(Instant, bool, Arc<Query>, usize)> = None;
    for query in &queue.racing {
        let Some(race) = queue.races.get(query) else {
            continue;
        };
        for (index, run) in race.runs.iter().enumerate() {
            if let Run::Running {
                since,
                main: false,
                preempted: false,
                overdue: false,
                ..
            } = run
            {
                // Speculative first, then the newest.
                let better = victim.as_ref().is_none_or(|(newest, wanted, _, _)| {
                    (!race.wanted, *since) > (!*wanted, *newest)
                });
                if better {
                    victim = Some((*since, race.wanted, Arc::clone(query), index));
                }
            }
        }
    }
    if let Some((_, _, query, index)) = victim
        && let Some(run) = queue
            .races
            .get_mut(&query)
            .and_then(|race| race.runs.get_mut(index))
    {
        if let Run::Running { preempted, .. } = run {
            *preempted = true;
        }
        stop(run);
    }
}

/// The next time a run becomes due, may escalate or is overdue.
fn deadline(queue: &Queue, now: Instant) -> Option<Instant> {
    queue
        .racing
        .iter()
        .filter_map(|query| queue.races.get(query).map(|race| (query, race)))
        .filter(|(_, race)| race.outcome.is_none())
        .flat_map(|(query, race)| {
            let due = race
                .runs
                .iter()
                .enumerate()
                .filter(|&(index, run)| index != race.leader && matches!(run, Run::Waiting))
                .filter_map(|_| race.due())
                .flat_map(|due| [due, due + ESCALATION]);
            let overdue = race
                .runs
                .iter()
                .enumerate()
                .filter_map(|(index, run)| overdue_at(query, index, run));
            due.chain(overdue)
        })
        .filter(|&at| at > now)
        .min()
}

/// When the run at `index` of `query`'s race, if asked and not yet stopped, is overdue: a
/// rival's, or any under a strict limit.
fn overdue_at(query: &Query, index: usize, run: &Run) -> Option<Instant> {
    match run {
        Run::Running {
            asked: Some(asked),
            preempted: false,
            overdue: false,
            ..
        } if index > 0 || query.strict() => Some(*asked + query.time_limit(index)? + OVERRUN),
        Run::Running { .. } | Run::Waiting | Run::Ended { .. } => None,
    }
}

/// Stops every run that is overdue.
fn stop_overdue(queue: &mut Queue, now: Instant) {
    for query in &queue.racing {
        let Some(race) = queue.races.get_mut(query) else {
            continue;
        };
        if race.outcome.is_some() {
            continue;
        }
        for (index, run) in race.runs.iter_mut().enumerate() {
            if overdue_at(query, index, run).is_some_and(|at| at <= now) {
                if let Run::Running { overdue, .. } = run {
                    *overdue = true;
                }
                stop(run);
            }
        }
    }
}

fn start(queue: &mut Queue, pick: &Pick, now: Instant) -> Option<u64> {
    let race = queue.races.get_mut(&pick.query)?;
    let run = race.runs.get_mut(pick.index)?;
    *run = Run::Running {
        child: None,
        since: now,
        main: pick.main,
        preempted: false,
        asked: None,
        overdue: false,
    };
    let id = race.id;
    if race.started.is_none() {
        race.started = Some(now);
        queue.racing.push(Arc::clone(&pick.query));
    }
    queue.running += 1;
    Some(id)
}

fn work(shared: &Shared, solve: Solve) {
    loop {
        let (pick, id) = {
            let mut queue = lock(&shared.queue);
            loop {
                if queue.shutdown {
                    return;
                }
                let now = Instant::now();
                if let Some(pick) = best(&mut queue, now)
                    && let Some(id) = start(&mut queue, &pick, now)
                {
                    // The timer learns when the others are due.
                    shared.changed.notify_all();
                    break (pick, id);
                }
                queue = shared.wait(queue);
            }
        };
        let mut started = |child: &Arc<Mutex<Child>>| {
            let mut queue = lock(&shared.queue);
            let Some(race) = queue
                .races
                .get_mut(&pick.query)
                .filter(|race| race.id == id)
            else {
                return false;
            };
            let decided = race.outcome.is_some();
            match race.runs.get_mut(pick.index) {
                Some(Run::Running {
                    child: slot,
                    preempted: false,
                    overdue: false,
                    ..
                }) if !decided => {
                    *slot = Some(Arc::clone(child));
                    true
                }
                Some(_) | None => false,
            }
        };
        let mut asked = || {
            let mut queue = lock(&shared.queue);
            if let Some(Run::Running { asked, .. }) = queue
                .races
                .get_mut(&pick.query)
                .filter(|race| race.id == id)
                .and_then(|race| race.runs.get_mut(pick.index))
            {
                *asked = Some(Instant::now());
            }
            // The timer learns when it is overdue.
            shared.changed.notify_all();
        };
        // A panic is that run's error: otherwise its race would never be decided, and
        // whoever waits for it would wait forever.
        let result = panic::catch_unwind(AssertUnwindSafe(|| {
            solve(&pick.query, pick.index, &mut started, &mut asked)
        }));
        let mut queue = lock(&shared.queue);
        let result = result.unwrap_or_else(|payload| {
            // Its process, if it started one, is stopped nowhere else.
            if let Some(run) = queue
                .races
                .get(&pick.query)
                .filter(|race| race.id == id)
                .and_then(|race| race.runs.get(pick.index))
            {
                stop(run);
            }
            Err(SolverError::Solver(format!(
                "the solver thread panicked: {}",
                message(payload.as_ref())
            )))
        });
        queue.running -= 1;
        record(&mut queue, &pick, id, result, Instant::now());
        preempt(&mut queue, Instant::now());
        shared.changed.notify_all();
    }
}

fn message(payload: &(dyn Any + Send)) -> &str {
    payload
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("no message")
}

/// Starts runs as they become due: wakes the workers at each deadline, stops runs past their
/// time, and stops a rival
/// when a main run escalates with every slot taken.
fn time(shared: &Shared) {
    let mut queue = lock(&shared.queue);
    loop {
        if queue.shutdown {
            return;
        }
        let now = Instant::now();
        stop_overdue(&mut queue, now);
        preempt(&mut queue, now);
        shared.changed.notify_all();
        queue = match deadline(&queue, now) {
            Some(at) => {
                shared
                    .changed
                    .wait_timeout(queue, at.saturating_duration_since(now))
                    .unwrap_or_else(PoisonError::into_inner)
                    .0
            }
            None => shared.wait(queue),
        };
    }
}

/// Records what the run at `pick` gave, and decides its race if that settles it.
fn record(queue: &mut Queue, pick: &Pick, id: u64, result: Result<Raw, SolverError>, now: Instant) {
    let Some(race) = queue
        .races
        .get_mut(&pick.query)
        .filter(|race| race.id == id)
    else {
        return;
    };
    let Some(Run::Running {
        since,
        preempted,
        overdue,
        ..
    }) = race.runs.get(pick.index)
    else {
        return;
    };
    let (since, preempted, overdue) = (*since, *preempted, *overdue);
    let ran = now.saturating_duration_since(since);
    let ended = |note: String| Run::Ended { ran, note };
    let kind = pick
        .query
        .solvers
        .get(pick.index)
        .map_or(SolverKind::Bitwuzla, |program| program.kind);
    if race.outcome.is_some() {
        set(race, pick.index, ended(String::new()));
        return;
    }
    if preempted {
        set(race, pick.index, Run::Waiting);
        return;
    }
    let raw = match result {
        Ok(raw) => raw,
        Err(_) if overdue => {
            set(race, pick.index, ended(pick.query.unknown(pick.index)));
            settle(queue, pick, now);
            return;
        }
        Err(error) if pick.index == 0 => {
            set(race, pick.index, ended(String::new()));
            conclude(queue, pick, Err(error), None, now);
            return;
        }
        Err(error) => {
            set(race, pick.index, ended(format!("{kind} failed")));
            let spawn = matches!(error, SolverError::Spawn { .. });
            if spawn {
                queue.disabled.insert(kind);
            }
            if queue.warned.insert(kind) {
                queue.warnings.push(if spawn {
                    format!("{kind} is left out of the race for the rest of the run: {error}")
                } else {
                    format!(
                        "{kind} failed on a final query, so it was left out of that race: {error}"
                    )
                });
            }
            settle(queue, pick, now);
            return;
        }
    };
    match raw.answer {
        Answer::Unsat => {
            let rival_sat = race.rival_sat.take();
            set(race, pick.index, ended(String::new()));
            let decided = match rival_sat {
                Some((index, _)) => {
                    let sat = pick
                        .query
                        .solvers
                        .get(index)
                        .map_or(SolverKind::Bitwuzla, |program| program.kind);
                    unknown(kind, format!("solvers disagree: {sat} sat, {kind} unsat"))
                }
                None => Decided {
                    raw,
                    by: kind,
                    reason: String::new(),
                    fallback: false,
                    ahead: Duration::ZERO,
                },
            };
            let credit = (decided.raw.answer == Answer::Unsat).then_some((pick.index, ran));
            conclude(queue, pick, Ok(decided), credit, now);
        }
        Answer::Sat if pick.index == 0 || pick.query.fastest => {
            set(race, pick.index, ended(String::new()));
            let decided = Decided {
                raw,
                by: kind,
                reason: String::new(),
                fallback: false,
                ahead: Duration::ZERO,
            };
            conclude(queue, pick, Ok(decided), Some((pick.index, ran)), now);
        }
        Answer::Sat => {
            set(race, pick.index, ended(String::new()));
            race.rival_sat = Some((pick.index, raw));
            // Bitwuzla decides now; the other rivals have nothing left to add. Ended at
            // once, so that one killed here isn't taken for one that failed.
            for (index, run) in race.runs.iter_mut().enumerate() {
                if index != 0 && index != pick.index {
                    stop(run);
                    let ran = match run {
                        Run::Running { since, .. } => now.saturating_duration_since(*since),
                        Run::Waiting | Run::Ended { .. } => Duration::ZERO,
                    };
                    if !matches!(run, Run::Ended { .. }) {
                        *run = Run::Ended {
                            ran,
                            note: String::new(),
                        };
                    }
                }
            }
            settle(queue, pick, now);
        }
        Answer::Unknown => {
            set(race, pick.index, ended(pick.query.unknown(pick.index)));
            settle(queue, pick, now);
        }
    }
}

fn set(race: &mut Race, index: usize, to: Run) {
    if let Some(run) = race.runs.get_mut(index) {
        *run = to;
    }
}

fn unknown(by: SolverKind, reason: String) -> Decided {
    Decided {
        raw: Raw {
            answer: Answer::Unknown,
            values: String::new(),
        },
        by,
        reason,
        fallback: false,
        ahead: Duration::ZERO,
    }
}

/// Decides `pick`'s race once Bitwuzla has given up after a rival's `sat`, which is then
/// the answer, or once every run has ended without an answer.
fn settle(queue: &mut Queue, pick: &Pick, now: Instant) {
    let Some(race) = queue.races.get_mut(&pick.query) else {
        return;
    };
    let bitwuzla_ended = matches!(race.runs.first(), Some(Run::Ended { .. }));
    if bitwuzla_ended && let Some((index, raw)) = race.rival_sat.take() {
        let by = pick
            .query
            .solvers
            .get(index)
            .map_or(SolverKind::Bitwuzla, |program| program.kind);
        let took = match race.runs.get(index) {
            Some(Run::Ended { ran, .. }) => *ran,
            Some(Run::Waiting | Run::Running { .. }) | None => Duration::ZERO,
        };
        let decided = Decided {
            raw,
            by,
            reason: String::new(),
            fallback: true,
            ahead: Duration::ZERO,
        };
        // A rival's `sat` that waited is credited only here: Bitwuzla gave up.
        conclude(queue, pick, Ok(decided), Some((index, took)), now);
        return;
    }
    if race.runs.iter().all(|run| matches!(run, Run::Ended { .. })) {
        let notes: Vec<&str> = race
            .runs
            .iter()
            .filter_map(|run| match run {
                Run::Ended { note, .. } if !note.is_empty() => Some(note.as_str()),
                Run::Ended { .. } | Run::Waiting | Run::Running { .. } => None,
            })
            .collect();
        let decided = unknown(SolverKind::Bitwuzla, notes.join("; "));
        conclude(queue, pick, Ok(decided), None, now);
    }
}

/// Decides `pick`'s race with `outcome`, stops its other runs, and with `credit`, the
/// winner's index and how long it took, scores the race. A rival whose `sat` waited for
/// Bitwuzla answered too, so it doesn't count among those the winner beat.
fn conclude(
    queue: &mut Queue,
    pick: &Pick,
    outcome: Result<Decided, SolverError>,
    credit: Option<(usize, Duration)>,
    now: Instant,
) {
    let Some(race) = queue.races.get_mut(&pick.query) else {
        return;
    };
    let winner = credit.map(|(index, _)| index);
    let answered = race.rival_sat.as_ref().map(|(index, _)| *index);
    let mut record = queue
        .log
        .is_some()
        .then(|| RaceRecord::new(&pick.query, race, now));
    let mut others = Vec::new();
    for (index, run) in race.runs.iter_mut().enumerate() {
        match run {
            Run::Running { since, .. } => {
                others.push(now.saturating_duration_since(*since));
                stop(run);
            }
            Run::Ended { ran, .. } if Some(index) != winner && Some(index) != answered => {
                others.push(*ran);
            }
            Run::Ended { .. } => {}
            Run::Waiting => {
                *run = Run::Ended {
                    ran: Duration::ZERO,
                    note: String::new(),
                };
            }
        }
    }
    if let Ok(decided) = &outcome
        && decided.raw.answer != Answer::Unknown
    {
        *queue.decided.entry(decided.by).or_insert(0) += 1;
    }
    if let Some(record) = &mut record {
        (record.outcome, record.by) = match &outcome {
            Ok(decided) => (
                match decided.raw.answer {
                    Answer::Sat => "sat",
                    Answer::Unsat => "unsat",
                    Answer::Unknown => "unknown",
                },
                Some(decided.by),
            ),
            Err(_) => ("error", None),
        };
    }
    race.outcome = Some(outcome);
    race.ended = Some(now);
    if let (Some(log), Some(record)) = (&mut queue.log, record) {
        log.push(record);
    }
    let (test, class) = (Arc::clone(&race.test), pick.query.class);
    queue
        .racing
        .retain(|query| !Arc::ptr_eq(query, &pick.query));
    if let Some((winner, took)) = credit
        && let Some(program) = pick.query.solvers.get(winner)
        && pick.query.solvers.len() > 1
    {
        queue
            .scores
            .decided(&test, class, program.kind, took, &others);
    }
    chain(queue, &pick.query);
}
