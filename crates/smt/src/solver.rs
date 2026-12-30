use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use alloy_primitives::U256;
use ouroboros_expr::{ArrayValue, ExprId, ExprPool, Model, Node, Sort, Value, Width, eval};

use crate::print::term;
use crate::sexp::{self, Arena};
use crate::workers::{Activity, Lookups, RaceRecord, Ticket, Workers, lock};
use crate::{QueryClass, Script};

/// A solver's answer to one query. `Unknown` is neither Sat nor Unsat: a final query
/// that ends here gets its own verdict, never PASS.
#[derive(Debug, Clone)]
pub enum Verdict {
    /// Satisfiable, and the model satisfies the query under our own evaluator: a
    /// candidate counterexample, still to be replayed on the concrete interpreter.
    Sat(Model),
    /// Satisfiable only because `EXP` is uninterpreted: under real `EXP` the model does
    /// not satisfy the query. Not a counterexample, and it does not refute Infeasible.
    /// For a query with `EXP`, a printer or model-reader bug also lands here rather than
    /// as [`SolverError::Model`], because the two can't be told apart without `EXP`.
    SatAbstracted(Model),
    Unsat,
    Unknown {
        reason: String,
    },
}

#[derive(Debug, thiserror::Error)]
pub enum SolverError {
    #[error("could not start {program}: {source}")]
    Spawn { program: PathBuf, source: io::Error },
    #[error("solver failed: {0}")]
    Solver(String),
    #[error("could not read the solver's model: {0}")]
    Model(String),
}

/// A solver final queries can be raced on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SolverKind {
    /// The configured solver: every race runs it, and its model is the one reported unless
    /// the first `sat` decides ([`Solver::with_race_fastest`]) or it reaches its limit.
    Bitwuzla,
    /// cvc5 with bit-vectors solved as integers (`--solve-bv-as-int=iand`).
    Cvc5,
    Yices,
}

impl SolverKind {
    /// Its name in `--solver-race`, or `None`.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "bitwuzla" => Some(Self::Bitwuzla),
            "cvc5" => Some(Self::Cvc5),
            "yices" => Some(Self::Yices),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Bitwuzla => "bitwuzla",
            Self::Cvc5 => "cvc5",
            Self::Yices => "yices",
        }
    }

    /// The program run when none is named.
    pub fn program(self) -> &'static str {
        match self {
            Self::Bitwuzla => "bitwuzla",
            Self::Cvc5 => "cvc5",
            Self::Yices => "yices-smt2",
        }
    }

    /// The arguments the solver runs with, as a run's queries give them, with `time_ms` as
    /// its time limit per check.
    pub fn args_with_limit(self, time_ms: Option<u64>) -> Vec<String> {
        self.args(Limits {
            time_ms,
            memory_mb: None,
            strict: false,
        })
    }

    fn args(self, limits: Limits) -> Vec<String> {
        let mut args = Vec::new();
        match self {
            Self::Bitwuzla => {
                // No `--memory-limit`: Bitwuzla 0.9.1 then reads `/proc/self/statm` at each
                // check of its limits, which made a 29 ms query take 168 ms. Its address space
                // is capped instead, as the rivals' is.
                if let Some(ms) = limits.time_ms {
                    args.extend(["--time-limit-per".to_owned(), ms.to_string()]);
                }
            }
            Self::Cvc5 => {
                args.push("--solve-bv-as-int=iand".to_owned());
                if let Some(ms) = limits.time_ms {
                    args.push(format!("--tlimit-per={ms}"));
                }
            }
            Self::Yices => {
                if let Some(ms) = limits.time_ms {
                    args.push(format!("--timeout={}", yices_seconds(ms)));
                }
            }
        }
        args
    }

    /// Why this solver answered `unknown`, as far as its limits tell.
    fn unknown(self, limits: Limits) -> String {
        let limits: Vec<String> = match self {
            // Bitwuzla doesn't say which limit it reached.
            Self::Bitwuzla => [
                limits.time_ms.map(|ms| format!("time limit {ms} ms")),
                limits.memory_mb.map(|mb| format!("memory limit {mb} MB")),
            ]
            .into_iter()
            .flatten()
            .collect(),
            Self::Cvc5 => limits
                .time_ms
                .map(|ms| format!("time limit {ms} ms"))
                .into_iter()
                .collect(),
            Self::Yices => limits
                .time_ms
                .map(|ms| format!("time limit {} s", yices_seconds(ms)))
                .into_iter()
                .collect(),
        };
        if limits.is_empty() {
            format!("{} answered unknown", self.name())
        } else {
            format!("{} answered unknown ({})", self.name(), limits.join(", "))
        }
    }
}

impl std::fmt::Display for SolverKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// Yices takes whole seconds; rounded up, so it never stops before the others.
fn yices_seconds(ms: u64) -> u64 {
    ms.div_ceil(1000).max(1)
}

/// A fixed hash of a query's text, to match a [`RaceRecord`] with the query it raced on.
pub fn query_hash(text: &str) -> u64 {
    let mut hasher = std::hash::DefaultHasher::new();
    std::hash::Hash::hash(text, &mut hasher);
    std::hash::Hasher::finish(&hasher)
}

/// A verdict and the solver it came from: for `Sat`, whose model it is.
#[derive(Debug, Clone)]
pub struct Checked {
    pub verdict: Verdict,
    pub by: SolverKind,
    /// Whether the model is a rival's because Bitwuzla reached its limit, which Bitwuzla
    /// alone would have answered unknown. Under `fastest` a rival's model is the first
    /// one in, and this stays false.
    pub fallback: bool,
    /// Whether the answer is the one for [`Script::abstracted_text`].
    pub abstracted: bool,
    /// How long the solvers had run on the query, prefetched, when it was asked for; zero
    /// for a query asked for cold.
    pub ahead: Duration,
}

/// Final queries run as external processes, one per solver and query. With workers,
/// queries announced with [`Self::prefetch`] are solved ahead, several at once, and
/// [`Self::check`] takes their answers in whatever order it asks for them, so without
/// rivals what it returns is the same as without workers.
///
/// With workers and rivals, each query is raced: the solver that has done best on the
/// test's queries of its class starts first, the others join if it hasn't answered
/// within 0.25 s, or at once on a nonlinear query, and the first `unsat` decides. A rival's
/// `sat` waits for Bitwuzla's model, which is the one reported unless Bitwuzla reaches its
/// limit, and two solvers that disagree make the answer unknown; under
/// [`Self::with_race_fastest`] the first `sat` decides too.
#[derive(Debug, Clone)]
pub struct Solver {
    program: PathBuf,
    rivals: Vec<(SolverKind, PathBuf)>,
    fastest: bool,
    time_limit_ms: Option<u64>,
    /// Whether Bitwuzla too is stopped past its limit.
    strict: bool,
    memory_limit_mb: Option<u64>,
    /// Shared by every clone, so a test's options with their own time limit use them too.
    workers: Option<Arc<Workers>>,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new(SolverKind::Bitwuzla.program())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Answer {
    Sat,
    Unsat,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Limits {
    time_ms: Option<u64>,
    memory_mb: Option<u64>,
    strict: bool,
}

/// A solver to run on a query.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Program {
    pub(crate) kind: SolverKind,
    path: PathBuf,
}

/// One query as the solvers racing on it get it. Its answer depends on nothing else, so a
/// prefetched answer is the one for an equal query.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Query {
    /// Bitwuzla first, then the rivals.
    pub(crate) solvers: Vec<Program>,
    limits: Limits,
    /// Whether the first `sat` decides, whoever answers it.
    pub(crate) fastest: bool,
    pub(crate) class: QueryClass,
    pub(crate) text: String,
    /// [`Script::wide_text`], sent to Yices.
    wide: Option<String>,
    /// Sent after `sat`.
    get_value: Option<String>,
}

impl Query {
    /// The encoding `kind` is faster on: see [`Script::wide_text`].
    fn text_for(&self, kind: SolverKind) -> &str {
        match kind {
            SolverKind::Yices => self.wide.as_deref().unwrap_or(&self.text),
            SolverKind::Bitwuzla | SolverKind::Cvc5 => &self.text,
        }
    }

    /// Why the solver at `index` answered `unknown`.
    pub(crate) fn unknown(&self, index: usize) -> String {
        self.solvers
            .get(index)
            .map_or_else(String::new, |program| program.kind.unknown(self.limits))
    }

    /// Whether Bitwuzla too is stopped past its limit.
    pub(crate) fn strict(&self) -> bool {
        self.limits.strict
    }

    /// The time limit the solver at `index` is given, as it rounds it.
    pub(crate) fn time_limit(&self, index: usize) -> Option<Duration> {
        let program = self.solvers.get(index)?;
        let ms = self.limits.time_ms?;
        Some(match program.kind {
            SolverKind::Bitwuzla | SolverKind::Cvc5 => Duration::from_millis(ms),
            SolverKind::Yices => Duration::from_secs(yices_seconds(ms)),
        })
    }
}

/// Lets another thread give up a check in flight, once something beside the solver has answered
/// the query: the check's race is dropped (its runs stopped unless a prefetch still holds it), or
/// without workers its process is stopped, and the check answers unknown.
#[derive(Debug, Default)]
pub struct Cancel {
    cancelled: AtomicBool,
    /// What a cancel wakes or stops: the pool a check waits on, the process it runs.
    waiting: Mutex<Waiting>,
}

#[derive(Debug, Default)]
struct Waiting {
    workers: Option<Arc<Workers>>,
    child: Option<Arc<Mutex<Child>>>,
}

impl Cancel {
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::SeqCst);
        let waiting = lock(&self.waiting);
        if let Some(workers) = &waiting.workers {
            workers.wake();
        }
        if let Some(child) = &waiting.child {
            lock(child).kill().ok();
        }
    }

    pub(crate) fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::SeqCst)
    }

    /// The answer a given-up check gets.
    pub(crate) fn given_up() -> Decided {
        Decided {
            raw: Raw {
                answer: Answer::Unknown,
                values: String::new(),
            },
            by: SolverKind::Bitwuzla,
            reason: "given up: answered beside the solver".to_owned(),
            fallback: false,
            ahead: Duration::ZERO,
        }
    }
}

/// What a solver process printed: the answer and, after `sat`, the values.
#[derive(Debug, Clone)]
pub(crate) struct Raw {
    pub(crate) answer: Answer,
    pub(crate) values: String,
}

/// A query's answer: which solver gave it and, for `unknown`, why.
#[derive(Debug, Clone)]
pub(crate) struct Decided {
    pub(crate) raw: Raw,
    pub(crate) by: SolverKind,
    pub(crate) reason: String,
    /// A rival's `sat`, taken because Bitwuzla reached its limit.
    pub(crate) fallback: bool,
    /// How long the race had run when it was asked for: the head start a prefetch gave it.
    pub(crate) ahead: Duration,
}

impl Solver {
    pub fn new(program: impl Into<PathBuf>) -> Self {
        Self {
            program: program.into(),
            rivals: Vec::new(),
            fastest: false,
            time_limit_ms: None,
            strict: false,
            memory_limit_mb: None,
            workers: None,
        }
    }

    /// Bitwuzla has no deterministic work limit, so final queries are bounded by time.
    /// Running out answers `Unknown`. The limit covers each `check-sat` only
    /// (`--time-limit-per`): `--time-limit` runs from process start, so writing a large
    /// query used it up, and when it fired after a `sat` Bitwuzla printed `unknown` in
    /// place of the model. Rivals get the same limit.
    #[must_use]
    pub fn with_time_limit_ms(mut self, ms: u64) -> Self {
        self.time_limit_ms = Some(ms);
        self
    }

    /// The limit [`Self::with_time_limit_at_most_ms`] set, if it did.
    pub fn strict_limit(&self) -> Option<Duration> {
        let ms = self.time_limit_ms.filter(|_| self.strict)?;
        Some(Duration::from_millis(ms))
    }

    /// The shorter of `ms` and the limit it has, with workers kept to for Bitwuzla as for its
    /// rivals: Bitwuzla has run 26 s past a limit of 2 s. Whether a query is answered then
    /// depends on how busy the machine is, so this is for a search that proves nothing.
    #[must_use]
    pub fn with_time_limit_at_most_ms(mut self, ms: u64) -> Self {
        self.time_limit_ms = Some(self.time_limit_ms.map_or(ms, |limit| limit.min(ms)));
        self.strict = true;
        self
    }

    #[must_use]
    pub fn without_time_limit(mut self) -> Self {
        self.time_limit_ms = None;
        self
    }

    /// Bounds each solver process's memory: its address space is capped at twice the
    /// limit. A Bitwuzla that reaches the cap answers `unknown`, as for the time limit; a
    /// cvc5 or Yices that does fails and drops out of that race. `None` for no limit.
    #[must_use]
    pub fn with_memory_limit_mb(mut self, mb: Option<u64>) -> Self {
        self.memory_limit_mb = mb;
        self
    }

    /// Solvers raced against Bitwuzla, each with its program. Racing needs workers.
    #[must_use]
    pub fn with_rivals(mut self, rivals: Vec<(SolverKind, PathBuf)>) -> Self {
        self.rivals = rivals;
        self
    }

    /// Whether the first `sat` decides a race, whichever solver answers it, so its model
    /// may differ between runs.
    #[must_use]
    pub fn with_race_fastest(mut self, fastest: bool) -> Self {
        self.fastest = fastest;
        self
    }

    /// Whether the first `sat` decides, also one from outside the race
    /// ([`Self::with_race_fastest`]).
    pub fn takes_first_model(&self) -> bool {
        self.fastest
    }

    /// This solver with workers of its own, one of `parts` equal parts of this one's but at
    /// least two: with one, no worker stops a query past a strict limit.
    #[must_use]
    pub fn split(&self, parts: usize) -> Self {
        let threads = self.workers.as_ref().map_or(1, |workers| workers.count());
        self.clone()
            .with_threads(threads.div_ceil(parts.max(1)).max(2))
    }

    /// At most `threads` solver processes at once, all on worker threads, which solve
    /// prefetched queries ahead; [`Self::check`] waits for them. One thread or none
    /// prefetches nothing and races nothing: [`Self::check`] runs Bitwuzla itself.
    #[must_use]
    pub fn with_threads(mut self, threads: usize) -> Self {
        self.workers = (threads > 1).then(|| Arc::new(Workers::new(threads)));
        self
    }

    /// Whether queries are raced: there are rivals and workers to race them on.
    pub fn races(&self) -> bool {
        !self.rivals.is_empty() && self.workers.is_some()
    }

    /// Whether queries are raced and the first `sat` decides, so a model may differ
    /// between runs.
    pub fn races_fastest(&self) -> bool {
        self.fastest && self.races()
    }

    /// Starts `test`, whose queries the order of solvers is learned from from now on.
    pub fn begin(&self, test: &str) {
        if let Some(workers) = &self.workers {
            workers.begin(test);
        }
    }

    /// Problems the rivals had since the last call, each solver's once a run.
    pub fn take_warnings(&self) -> Vec<String> {
        self.workers
            .as_ref()
            .map_or_else(Vec::new, |workers| workers.take_warnings())
    }

    /// How many final queries each solver decided.
    pub fn decided(&self) -> BTreeMap<SolverKind, usize> {
        self.workers
            .as_ref()
            .map_or_else(BTreeMap::new, |workers| workers.decided())
    }

    fn query(&self, pool: &ExprPool, script: &Script) -> Query {
        let mut solvers = vec![Program {
            kind: SolverKind::Bitwuzla,
            path: self.program.clone(),
        }];
        if self.workers.is_some() {
            solvers.extend(
                self.rivals
                    .iter()
                    .filter(|(kind, _)| match kind {
                        SolverKind::Bitwuzla => true,
                        // Blasting to integers took 10 s or more where Bitwuzla took under
                        // 0.5 s on every array query measured, and without arrays-exp it
                        // can't take a constant array at all.
                        SolverKind::Cvc5 => !script.class().arrays,
                        SolverKind::Yices => !script.const_arrays(),
                    })
                    .map(|(kind, path)| Program {
                        kind: *kind,
                        path: path.clone(),
                    }),
            );
        }
        Query {
            solvers,
            limits: Limits {
                time_ms: self.time_limit_ms,
                memory_mb: self.memory_limit_mb,
                strict: self.strict,
            },
            fastest: self.fastest,
            class: script.class(),
            text: script.text().to_owned(),
            wide: script.wide_text().map(str::to_owned),
            get_value: script.get_value(pool),
        }
    }

    /// Has a worker solve `script` ahead of the [`Self::check`] that will ask for it.
    /// `None` without workers.
    pub fn prefetch(&self, pool: &ExprPool, script: &Script) -> Option<Ticket> {
        let workers = self.workers.as_ref()?;
        Some(workers.submit(self.first_query(pool, script), self.chained(pool, script)))
    }

    /// The real query, which [`Self::check_by`] asks after an abstracted one that didn't
    /// decide, if it asks one first.
    fn chained(&self, pool: &ExprPool, script: &Script) -> Option<Query> {
        script
            .abstracted_text()
            .is_some()
            .then(|| self.query(pool, script))
    }

    /// Whether a prefetch of `script` is held, so whatever its caller tried before
    /// prefetching it didn't decide it.
    pub fn prefetched(&self, pool: &ExprPool, script: &Script) -> bool {
        self.workers
            .as_ref()
            .is_some_and(|workers| workers.holds(&self.first_query(pool, script)))
    }

    /// The query [`Self::check_by`] asks first: the abstracted text, if there is one.
    fn first_query(&self, pool: &ExprPool, script: &Script) -> Query {
        let mut query = self.query(pool, script);
        if let Some(text) = script.abstracted_text() {
            text.clone_into(&mut query.text);
            query.wide = None;
        }
        query
    }

    /// Gives up a prefetch whose answer is no longer needed, so its query isn't solved for
    /// nothing unless something else asks for it.
    pub fn release(&self, ticket: Ticket) {
        if let Some(workers) = &self.workers {
            workers.release(ticket);
        }
    }

    /// Whether a worker has the answer to `ticket`'s query, so [`Self::check`] returns it
    /// without waiting.
    pub fn answered(&self, ticket: &Ticket) -> bool {
        self.workers
            .as_ref()
            .is_some_and(|workers| workers.answered(ticket))
    }

    /// Whether a worker is solving `ticket`'s query or will. One that isn't, and isn't
    /// answered either, was discarded, and [`Self::check`] solves it again.
    pub fn pending(&self, ticket: &Ticket) -> bool {
        self.workers
            .as_ref()
            .is_some_and(|workers| workers.pending(ticket))
    }

    /// Puts `ticket`'s query ahead of the prefetched ones, as if it were asked for.
    pub fn hurry(&self, ticket: &Ticket) {
        if let Some(workers) = &self.workers {
            workers.hurry(ticket);
        }
    }

    /// Whether [`Self::check`] on `ticket`'s query would return without waiting on a
    /// solver: the query and the real one chained after an abstracted query are answered.
    /// Always with no workers, whose queries are solved when asked.
    pub fn settled(&self, ticket: &Ticket) -> bool {
        self.workers
            .as_ref()
            .is_none_or(|workers| workers.settled(ticket))
    }

    /// Waits until one of `tickets` is answered or no longer pending.
    pub fn wait_any(&self, tickets: &[&Ticket]) {
        if let Some(workers) = &self.workers {
            workers.wait_any(tickets);
        }
    }

    /// As [`Self::wait_any`], for `time` at most.
    pub fn wait_any_for(&self, tickets: &[&Ticket], time: Duration) {
        if let Some(workers) = &self.workers {
            workers.wait_any_for(tickets, time);
        }
    }

    /// Has the workers keep a [`RaceRecord`] of every race from now on, for
    /// [`Self::take_race_log`]. Without workers there are no races to record.
    pub fn log_races(&self) {
        if let Some(workers) = &self.workers {
            workers.log_races();
        }
    }

    /// The races recorded since the last call, in the order they ended.
    pub fn take_race_log(&self) -> Vec<RaceRecord> {
        self.workers
            .as_ref()
            .map_or_else(Vec::new, |workers| workers.take_race_log())
    }

    /// How the queries asked about so far were found; all 0 without workers.
    pub fn lookups(&self) -> Lookups {
        self.workers
            .as_ref()
            .map_or_else(Lookups::default, |workers| workers.lookups())
    }

    /// What the workers are doing now; all 0 without workers.
    pub fn activity(&self) -> Activity {
        self.workers
            .as_ref()
            .map_or_else(Activity::default, |workers| workers.activity())
    }

    /// Drops every prefetched query not yet asked for, killing the processes still solving
    /// one. Returns once they are reaped. Only saves work: a query asked for later is
    /// solved then. Call it from the thread that prefetches, so that nothing is prefetched
    /// while a discard waits for the workers.
    pub fn discard_prefetched(&self) {
        if let Some(workers) = &self.workers {
            workers.discard();
        }
    }

    pub fn check(&self, pool: &ExprPool, script: &Script) -> Result<Verdict, SolverError> {
        self.check_by(pool, script).map(|checked| checked.verdict)
    }

    /// As [`Self::check`], with the solver the answer came from.
    ///
    /// A path bound can narrow a term the path itself constrains: `x * x == 0` bounds
    /// `x * x` by 0, and at one bit `x * x` is 0 for every even `x`. Every real model
    /// keeps its bounds, so the narrowed text is unsat only when the query is, but its
    /// models can break a bound and with it the query. Such a model sends the query again
    /// at full width, which is exact.
    ///
    /// A query with products or quotients of two unknowns is asked first with them
    /// uninterpreted ([`Script::abstracted_text`]); its `unsat` decides, and so does a
    /// model the real assertion holds under. Anything else sends the real query.
    pub fn check_by(&self, pool: &ExprPool, script: &Script) -> Result<Checked, SolverError> {
        self.check_until(pool, script, &Cancel::default())
    }

    /// As [`Self::check_by`], given up with an `unknown` once `cancel` is cancelled.
    pub fn check_until(
        &self,
        pool: &ExprPool,
        script: &Script,
        cancel: &Cancel,
    ) -> Result<Checked, SolverError> {
        let mut ahead = Duration::ZERO;
        if script.abstracted_text().is_some() {
            let chained = self.chained(pool, script);
            let decided = self.decide(self.first_query(pool, script), chained, cancel)?;
            let (by, fallback) = (decided.by, decided.fallback);
            ahead += decided.ahead;
            match Self::verdict(pool, script, decided) {
                Ok(verdict @ (Verdict::Unsat | Verdict::Sat(_))) => {
                    // A `sat` set the real query going, which is no longer needed.
                    if let (Verdict::Sat(_), Some(workers)) = (&verdict, &self.workers) {
                        workers.release(Ticket::of(self.query(pool, script)));
                    }
                    return Ok(Checked {
                        verdict,
                        by,
                        fallback,
                        abstracted: true,
                        ahead,
                    });
                }
                // A model of the abstraction alone, or one too unlike the real query's to
                // read.
                Ok(Verdict::SatAbstracted(_) | Verdict::Unknown { reason: _ })
                | Err(SolverError::Model(_)) => {}
                Err(error @ (SolverError::Spawn { .. } | SolverError::Solver(_))) => {
                    return Err(error);
                }
            }
        }
        let query = self.query(pool, script);
        let wide = query.wide.clone();
        let decided = self.decide(query, None, cancel)?;
        let (by, fallback) = (decided.by, decided.fallback);
        ahead += decided.ahead;
        let verdict = match (Self::verdict(pool, script, decided), wide) {
            (Err(SolverError::Model(_)) | Ok(Verdict::SatAbstracted(_)), Some(wide)) => {
                let mut query = self.query(pool, script);
                query.text = wide;
                query.wide = None;
                let decided = self.decide(query, None, cancel)?;
                let (by, fallback) = (decided.by, decided.fallback);
                ahead += decided.ahead;
                let verdict = Self::finish(by, Self::verdict(pool, script, decided))?;
                return Ok(Checked {
                    verdict,
                    by,
                    fallback,
                    abstracted: false,
                    ahead,
                });
            }
            (result, _) => Self::finish(by, result)?,
        };
        Ok(Checked {
            verdict,
            by,
            fallback,
            abstracted: false,
            ahead,
        })
    }

    /// The answer to `query`; with workers, `then` is prefetched once it is answered
    /// anything but `unsat`, and the caller must take or release it. Once `cancel` is
    /// cancelled, the answer is unknown and nothing is prefetched.
    fn decide(
        &self,
        query: Query,
        then: Option<Query>,
        cancel: &Cancel,
    ) -> Result<Decided, SolverError> {
        if cancel.is_cancelled() {
            return Ok(Cancel::given_up());
        }
        if let Some(workers) = &self.workers {
            lock(&cancel.waiting).workers = Some(Arc::clone(workers));
            return workers.take(query, then, cancel);
        }
        let started = |child: &Arc<Mutex<Child>>| {
            let mut waiting = lock(&cancel.waiting);
            waiting.child = Some(Arc::clone(child));
            !cancel.is_cancelled()
        };
        let solved = solve(&query, 0, started, || {});
        lock(&cancel.waiting).child = None;
        if cancel.is_cancelled() {
            return Ok(Cancel::given_up());
        }
        Ok(Decided {
            raw: solved?,
            by: SolverKind::Bitwuzla,
            reason: query.unknown(0),
            fallback: false,
            ahead: Duration::ZERO,
        })
    }

    /// The verdict `decided` gives. A model that doesn't hold up is an error from Bitwuzla,
    /// which stops the run, but from a rival only makes the answer unknown, as a rival that
    /// fails only drops out of its race.
    fn finish(
        by: SolverKind,
        verdict: Result<Verdict, SolverError>,
    ) -> Result<Verdict, SolverError> {
        match verdict {
            Err(SolverError::Model(message)) if by != SolverKind::Bitwuzla => {
                Ok(Verdict::Unknown {
                    reason: format!("{by} answered sat, but its model is unusable: {message}"),
                })
            }
            result => result,
        }
    }

    fn verdict(pool: &ExprPool, script: &Script, decided: Decided) -> Result<Verdict, SolverError> {
        let Decided {
            raw: Raw { answer, values },
            by,
            reason,
            fallback: _,
            ahead: _,
        } = decided;
        match answer {
            Answer::Unsat => Ok(Verdict::Unsat),
            Answer::Unknown => Ok(Verdict::Unknown { reason }),
            Answer::Sat => {
                let model = if script.requests().is_empty() {
                    Model::new()
                } else {
                    read_model(pool, script.requests(), &values).map_err(|message| {
                        SolverError::Model(format!("{by}: {message}; output: {values}"))
                    })?
                };
                match eval(pool, &model, script.assertion()) {
                    Value::Bool(true) => Ok(Verdict::Sat(model)),
                    Value::Bool(false) if script.uses_exp() => Ok(Verdict::SatAbstracted(model)),
                    other @ (Value::Bool(_)
                    | Value::Bv { value: _, width: _ }
                    | Value::Array(_)) => Err(SolverError::Model(format!(
                        "{by}'s model makes the query {other:?}; output: {values}"
                    ))),
                }
            }
        }
    }
}

/// Whether a solver that ended without answering reached its address-space cap: an
/// allocation failed (`std::bad_alloc`), or the cap left no room to load its libraries.
/// For Bitwuzla that is reaching its memory limit, which answers `unknown`.
fn out_of_memory(query: &Query, stderr: &str) -> bool {
    query.limits.memory_mb.is_some()
        && (stderr.contains("std::bad_alloc") || stderr.contains("failed to map segment"))
}

/// Caps the address space of the running process `pid`. Set from the parent once the solver
/// runs, not in a `pre_exec` closure: with a closure, `Command` forks the whole process
/// instead of using `posix_spawn`, and each fork of a large process stalls its other threads,
/// the fuzzer's among them (16% of its calls with the symbolic worker on). The solver has run
/// for microseconds when the cap lands, too few to map past it.
fn cap_address_space(pid: u32, bytes: u64) -> io::Result<()> {
    let limit = libc::rlimit {
        rlim_cur: bytes,
        rlim_max: bytes,
    };
    let pid = libc::pid_t::try_from(pid).map_err(io::Error::other)?;
    // SAFETY: `limit` is a valid rlimit that outlives the call, which only reads it, and a
    // null old limit asks for nothing back.
    if unsafe { libc::prlimit(pid, libc::RLIMIT_AS, &raw const limit, std::ptr::null_mut()) } == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

/// Runs the solver at `index` in `query`'s list on it. `started` is told the process once
/// it runs, and answers whether it is still wanted; a process can then be killed from
/// another thread, which ends the conversation with an error. `asked` is told once the
/// query is written, when the solver's per-check limit starts. The process is always
/// reaped here.
pub(crate) fn solve(
    query: &Query,
    index: usize,
    started: impl FnOnce(&Arc<Mutex<std::process::Child>>) -> bool,
    asked: impl FnOnce(),
) -> Result<Raw, SolverError> {
    let Some(program) = query.solvers.get(index) else {
        return Err(SolverError::Solver(format!(
            "no solver {index} for this query"
        )));
    };
    let mut command = Command::new(&program.path);
    command
        .args(program.kind.args(query.limits))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().map_err(|source| SolverError::Spawn {
        program: program.path.clone(),
        source,
    })?;
    if let Some(mb) = query.limits.memory_mb
        && let Err(source) = cap_address_space(child.id(), mb.saturating_mul(2 << 20))
    {
        child.kill().ok();
        child.wait().ok();
        return Err(SolverError::Spawn {
            program: program.path.clone(),
            source,
        });
    }
    let (Some(mut stdin), Some(stdout), Some(mut stderr)) =
        (child.stdin.take(), child.stdout.take(), child.stderr.take())
    else {
        unreachable!("all three streams were configured as pipes")
    };
    // Drained from the start: a solver that fills the stderr pipe while we write
    // the query or wait for its answer would otherwise block forever.
    let stderr = thread::spawn(move || {
        let mut text = String::new();
        // Best effort: stderr only adds detail to an error reported anyway.
        stderr.read_to_string(&mut text).ok();
        text
    });
    let child = Arc::new(Mutex::new(child));
    // Nothing returns between spawn and wait, so the solver never outlives `solve`:
    // after a failed conversation it is killed, since it may be stuck or still busy.
    let conversation = if started(&child) {
        converse(
            query,
            program.kind,
            &mut stdin,
            &mut BufReader::new(stdout),
            asked,
        )
    } else {
        Err("no longer wanted".to_owned())
    };
    drop(stdin);
    // Held only while the process ends: its output is closed, or it was just killed.
    let status = {
        let mut child = lock(&child);
        if conversation.is_err() {
            child.kill().ok();
        }
        child
            .wait()
            .map_or_else(|err| err.to_string(), |status| status.to_string())
    };
    let stderr = stderr.join().unwrap_or_default();
    if conversation.is_err()
        && program.kind == SolverKind::Bitwuzla
        && out_of_memory(query, &stderr)
    {
        return Ok(Raw {
            answer: Answer::Unknown,
            values: String::new(),
        });
    }
    let (answer, values) = conversation.map_err(|what| {
        SolverError::Solver(format!("{what}; {status}; stderr: {}", stderr.trim()))
    })?;
    Ok(Raw { answer, values })
}

/// Sends the query, reads the answer and, on sat, the values. Returns what went wrong
/// as text, for an error that also carries the solver's stderr.
fn converse(
    query: &Query,
    kind: SolverKind,
    stdin: &mut ChildStdin,
    stdout: &mut BufReader<ChildStdout>,
    asked: impl FnOnce(),
) -> Result<(Answer, String), String> {
    send(stdin, query.text_for(kind)).map_err(|err| format!("writing the query: {err}"))?;
    asked();
    let mut line = String::new();
    stdout
        .read_line(&mut line)
        .map_err(|err| format!("reading the answer to check-sat: {err}"))?;
    let answer = match line.trim() {
        "sat" => Answer::Sat,
        "unsat" => Answer::Unsat,
        "unknown" => Answer::Unknown,
        other => return Err(format!("unexpected answer {other:?} to check-sat")),
    };
    if answer == Answer::Sat
        && let Some(get_value) = &query.get_value
    {
        send(stdin, get_value).map_err(|err| format!("asking for the model: {err}"))?;
    }
    // A solver that stops on its own (Bitwuzla does after a time limit) may be gone
    // already. The answer is in hand, so failing to say goodbye loses nothing.
    send(stdin, "(exit)\n").ok();
    let mut values = String::new();
    stdout
        .read_to_string(&mut values)
        .map_err(|err| format!("reading the model: {err}"))?;
    Ok((answer, values))
}

fn send(stdin: &mut ChildStdin, text: &str) -> io::Result<()> {
    stdin.write_all(text.as_bytes())?;
    stdin.flush()
}

fn read_model(pool: &ExprPool, requests: &[ExprId], output: &str) -> Result<Model, String> {
    let (arena, root) = sexp::parse(output)?;
    let pairs = arena.list(root).ok_or("get-value did not answer a list")?;
    if pairs.len() != requests.len() {
        return Err(format!(
            "asked for {} values, got {}",
            requests.len(),
            pairs.len()
        ));
    }
    let mut values = Vec::with_capacity(requests.len());
    for (&pair, &id) in pairs.iter().zip(requests) {
        let Some(&[echo, value]) = arena.list(pair) else {
            return Err("get-value pairs have two elements".to_owned());
        };
        // Values are matched to requests by position; the echo proves the order.
        let requested = term(pool, id);
        let (requested_arena, requested_root) = sexp::parse(&requested)?;
        if !same_term(&arena, echo, &requested_arena, requested_root) {
            return Err(format!(
                "expected a value for {requested}, got one for another term"
            ));
        }
        values.push(read_value(&arena, value, pool.sort(id))?);
    }
    let value_of = |id: ExprId| {
        let position = requests
            .binary_search(&id)
            .map_err(|_| "a function argument was not requested".to_owned())?;
        values
            .get(position)
            .cloned()
            .ok_or_else(|| "missing value".to_owned())
    };
    let mut model = Model::new();
    for &id in requests {
        match pool.node(id) {
            Node::Var(var) => model
                .assign(pool, *var, value_of(id)?)
                .map_err(|err| err.to_string())?,
            Node::Apply { fun, args } => {
                let args = pool.args(*args);
                let mut arg_values = Vec::with_capacity(args.len());
                for &arg in args {
                    arg_values.push(value_of(arg)?);
                }
                model
                    .define(pool, *fun, arg_values, value_of(id)?)
                    .map_err(|err| err.to_string())?;
            }
            // Arguments are requested only to key the function table.
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            } => {}
        }
    }
    Ok(model)
}

/// Whether two terms are the same, up to how their bitvector literals are written: cvc5
/// echoes a requested `(_ bv5 8)` as `#b00000101`. Iterative, like the parser.
fn same_term(left: &Arena, left_root: usize, right: &Arena, right_root: usize) -> bool {
    let mut pairs = vec![(left_root, right_root)];
    while let Some((l, r)) = pairs.pop() {
        if let (Ok(l), Ok(r)) = (literal(left, l), literal(right, r)) {
            if l != r {
                return false;
            }
            continue;
        }
        match (left.get(l), right.get(r)) {
            (sexp::Sexp::Atom(l), sexp::Sexp::Atom(r)) if l == r => {}
            (sexp::Sexp::List(l), sexp::Sexp::List(r)) if l.len() == r.len() => {
                pairs.extend(l.iter().copied().zip(r.iter().copied()));
            }
            (
                sexp::Sexp::Atom(_) | sexp::Sexp::List(_),
                sexp::Sexp::Atom(_) | sexp::Sexp::List(_),
            ) => {
                return false;
            }
        }
    }
    true
}

fn read_value(arena: &Arena, node: usize, sort: Sort) -> Result<Value, String> {
    match sort {
        Sort::Bool => match arena.atom(node) {
            Some("true") => Ok(Value::Bool(true)),
            Some("false") => Ok(Value::Bool(false)),
            Some(_) | None => Err("expected true or false".to_owned()),
        },
        Sort::BitVec(width) => Ok(Value::Bv {
            value: read_bits(arena, node, width)?,
            width,
        }),
        Sort::Array { index, value } => {
            // Solvers print arrays as stores over a constant array, newest store
            // outermost, so the stores are applied innermost first.
            let mut stores = Vec::new();
            let mut node = node;
            let default = loop {
                let items = arena.list(node).ok_or("expected an array value")?;
                match *items {
                    [head, array, key, stored] if arena.atom(head) == Some("store") => {
                        stores.push((key, stored));
                        node = array;
                    }
                    [head, default] if is_const_array(arena, head) => break default,
                    _ => return Err("expected store or a constant array".to_owned()),
                }
            };
            let mut array = ArrayValue::constant(index, value, read_bits(arena, default, value)?);
            for &(key, stored) in stores.iter().rev() {
                array.set(
                    read_bits(arena, key, index)?,
                    read_bits(arena, stored, value)?,
                );
            }
            Ok(Value::Array(array))
        }
    }
}

/// `(as const <sort>)`.
fn is_const_array(arena: &Arena, node: usize) -> bool {
    match arena.list(node) {
        Some(&[r#as, r#const, _]) => {
            arena.atom(r#as) == Some("as") && arena.atom(r#const) == Some("const")
        }
        Some(_) | None => false,
    }
}

/// `#b..`, `#x..` or `(_ bvN w)`, checked against `width`.
fn read_bits(arena: &Arena, node: usize, width: Width) -> Result<U256, String> {
    let (value, bits) = literal(arena, node)?;
    if bits != usize::from(width.bits()) {
        return Err(format!("a {bits}-bit literal is not {width} bits wide"));
    }
    Ok(value)
}

/// A bitvector literal's value and width in bits: `#b..`, `#x..` or `(_ bvN w)`.
fn literal(arena: &Arena, node: usize) -> Result<(U256, usize), String> {
    let (digits, radix, bits_per_digit) = match arena.get(node) {
        sexp::Sexp::Atom(atom) => {
            if let Some(digits) = atom.strip_prefix("#b") {
                (digits, 2, 1)
            } else if let Some(digits) = atom.strip_prefix("#x") {
                (digits, 16, 4)
            } else {
                return Err(format!("expected a bitvector literal, found {atom}"));
            }
        }
        sexp::Sexp::List(items) => {
            let parts = match items.as_slice() {
                &[underscore, value, w] if arena.atom(underscore) == Some("_") => arena
                    .atom(value)
                    .and_then(|v| v.strip_prefix("bv"))
                    .zip(arena.atom(w).and_then(|w| w.parse::<usize>().ok())),
                _ => None,
            };
            let (value, bits) = parts.ok_or("expected (_ bvN w)")?;
            let value = U256::from_str_radix(value, 10).map_err(|err| err.to_string())?;
            return Ok((value, bits));
        }
    };
    let value = U256::from_str_radix(digits, radix).map_err(|err| err.to_string())?;
    Ok((value, digits.len() * bits_per_digit))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(text: &str, sort: Sort) -> Result<Value, String> {
        let (arena, root) = sexp::parse(text)?;
        read_value(&arena, root, sort)
    }

    const BYTE_ARRAY: Sort = Sort::Array {
        index: Width::BYTE,
        value: Width::BYTE,
    };

    #[test]
    fn a_solver_thread_that_panics_is_an_error_not_a_hang() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let zero = pool.word(U256::ZERO);
        let query = pool.eq(x, zero).unwrap();
        let script = crate::print(&pool, query).unwrap();
        let solver = Solver {
            workers: Some(Arc::new(Workers::solving(2, |_, _, _, _| panic!("a bug")))),
            ..Solver::default()
        };
        let result = solver.check(&pool, &script);
        assert!(
            matches!(&result, Err(SolverError::Solver(message)) if message.ends_with("panicked: a bug")),
            "{result:?}"
        );
    }

    #[test]
    fn a_wait_ends_with_its_time_or_the_answer() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let zero = pool.word(U256::ZERO);
        let query = pool.eq(x, zero).unwrap();
        let script = crate::print(&pool, query).unwrap();
        let slow = Workers::solving(2, |_, _, _, _| {
            std::thread::sleep(Duration::from_secs(1));
            Err(SolverError::Solver(String::from("slow")))
        });
        let solver = Solver {
            workers: Some(Arc::new(slow)),
            ..Solver::default()
        };
        let ticket = solver.prefetch(&pool, &script).unwrap();
        solver.wait_any_for(&[&ticket], Duration::from_millis(10));
        assert!(solver.pending(&ticket) && !solver.answered(&ticket));
        solver.wait_any_for(&[&ticket], Duration::from_secs(60));
        assert!(solver.answered(&ticket));
    }

    #[test]
    fn bitvectors_in_every_literal_form() {
        let five = Ok(Value::Bv {
            value: U256::from(5u8),
            width: Width::BYTE,
        });
        assert_eq!(value("#b00000101", Sort::BitVec(Width::BYTE)), five);
        assert_eq!(value("#x05", Sort::BitVec(Width::BYTE)), five);
        assert_eq!(value("(_ bv5 8)", Sort::BitVec(Width::BYTE)), five);
        for wrong in ["#b101", "#x005", "(_ bv5 16)", "(x bv5 8)", "(_ 5 8)", "5"] {
            assert!(value(wrong, Sort::BitVec(Width::BYTE)).is_err(), "{wrong}");
        }
    }

    #[test]
    fn terms_match_up_to_how_literals_are_written() {
        let same = |a: &str, b: &str| {
            let (left, l) = sexp::parse(a).unwrap();
            let (right, r) = sexp::parse(b).unwrap();
            same_term(&left, l, &right, r)
        };
        assert!(same("(f (_ bv5 8) x)", "(f #b00000101 x)"));
        assert!(same("(f (_ bv5 8) x)", "(f #x05 x)"));
        for other in [
            "(f #x06 x)",
            "(f (_ bv5 16) x)",
            "(f #x05 y)",
            "(g #x05 x)",
            "(f #x05)",
        ] {
            assert!(!same("(f (_ bv5 8) x)", other), "{other}");
        }
    }

    #[test]
    fn bools_are_true_or_false() {
        assert_eq!(value("true", Sort::Bool), Ok(Value::Bool(true)));
        assert_eq!(value("false", Sort::Bool), Ok(Value::Bool(false)));
        assert!(value("#b1", Sort::Bool).is_err());
    }

    #[test]
    fn arrays_apply_the_newest_store_last() {
        let text = "(store (store ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x07) #x01 #x02) #x01 #x03)";
        let mut expected = ArrayValue::constant(Width::BYTE, Width::BYTE, U256::from(7u8));
        expected.set(U256::from(1u8), U256::from(3u8));
        assert_eq!(value(text, BYTE_ARRAY), Ok(Value::Array(expected)));
    }

    #[test]
    fn arrays_reject_other_shapes() {
        for wrong in [
            "(select ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x00) #x01 #x02)",
            "((as konst (Array (_ BitVec 8) (_ BitVec 8))) #x00)",
            "((is const (Array (_ BitVec 8) (_ BitVec 8))) #x00)",
            "((as const) #x00)",
            "(lambda ((x (_ BitVec 8))) #x00)",
            "#x00",
        ] {
            assert!(value(wrong, BYTE_ARRAY).is_err(), "{wrong}");
        }
    }
}
