//! What the run is doing, shown while it runs. The runner says which contract and test it
//! is on and, in an invariant search, where the search is; the engine counts paths
//! ([`ouroboros_evm::progress`]) and the solver its queries ([`Solver::activity`]). It is
//! process-wide, like `diagnose`, so the search needn't carry it.
//!
//! A [`Display`] started on a terminal keeps one status line at the bottom of stderr,
//! redrawn a few times a second; elsewhere it writes a heartbeat line every
//! [`HEARTBEAT`], so a log shows the run is alive, and during a fuzz campaign a line every
//! [`FUZZ_BEAT`], as Echidna and Medusa write theirs. Lines the run prints go through
//! [`Display::println`], which clears the status line first so the two don't mix.

use std::cell::{Cell, RefCell};
use std::fmt::Write as _;
use std::io::{self, IsTerminal, Write};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use ouroboros_smt::Solver;

/// How often a terminal's status line is redrawn.
const REDRAW: Duration = Duration::from_millis(100);

/// The frames of a terminal status line's spinner, one per redraw, so a line whose counts
/// stand still still shows the run is alive.
const SPINNER: [char; 10] = ['⠋', '⠙', '⠹', '⠸', '⠼', '⠴', '⠦', '⠧', '⠇', '⠏'];

/// How often a heartbeat line is written when stderr isn't a terminal.
pub const HEARTBEAT: Duration = Duration::from_secs(30);

/// How often a fuzz campaign's line is written when stderr isn't a terminal: Echidna's
/// status ticker (`threadDelay 3_000_000` in `Echidna.UI`) and Medusa's metrics loop
/// (`time.Sleep(time.Second * 3)` in `printMetricsLoop`).
pub const FUZZ_BEAT: Duration = Duration::from_secs(3);

/// The least time between two of a fuzz campaign's notes of one kind ([`fuzz_note`]): once a
/// second, as Echidna writes its ordinary updates, so a campaign that finds coverage on every
/// call writes a line a second, not one a call.
pub const NOTE_GAP: Duration = Duration::from_secs(1);

/// Where an invariant search is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Search {
    pub depth: usize,
    pub max_depth: usize,
    /// The state being extended, counted from 1, of those at the depth before.
    pub parent: usize,
    pub parents: usize,
    /// The target being called, counted from 1, and its `Contract.function`.
    pub target: usize,
    pub targets: usize,
    pub target_name: String,
    /// States kept so far, at every depth.
    pub states: usize,
}

#[derive(Default)]
struct Status {
    contract: String,
    test: String,
    test_started: Option<Instant>,
    /// Paths ended in the process when the test started.
    paths_before: usize,
    search: Option<Search>,
}

static STATUS: Mutex<Status> = Mutex::new(Status {
    contract: String::new(),
    test: String::new(),
    test_started: None,
    paths_before: 0,
    search: None,
});

/// Where a fuzz campaign is, stored by it as it goes: atomics, so its loop takes no lock.
struct Fuzz {
    on: AtomicBool,
    calls: AtomicU64,
    /// The campaign's budget of calls.
    limit: AtomicU64,
    /// The reporting worker's own calls and how many of them reverted, for the revert rate:
    /// every worker counting into one word would share its cache line on every call.
    own_calls: AtomicU64,
    own_reverted: AtomicU64,
    states: AtomicUsize,
    paths: AtomicUsize,
    failed: AtomicUsize,
    checks: AtomicUsize,
}

static FUZZ: Fuzz = Fuzz {
    on: AtomicBool::new(false),
    calls: AtomicU64::new(0),
    limit: AtomicU64::new(0),
    own_calls: AtomicU64::new(0),
    own_reverted: AtomicU64::new(0),
    states: AtomicUsize::new(0),
    paths: AtomicUsize::new(0),
    failed: AtomicUsize::new(0),
    checks: AtomicUsize::new(0),
};

/// What a fuzz campaign notes at most once a [`NOTE_GAP`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Note {
    /// A call added coverage.
    Coverage,
    /// An input-domain request was answered.
    Domains,
}

/// When each [`Note`] was last written.
static NOTED: Mutex<[Option<Instant>; 2]> = Mutex::new([None, None]);

fn status() -> MutexGuard<'static, Status> {
    STATUS.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The run moved on to `contract`.
pub fn contract(name: &str) {
    let mut status = status();
    name.clone_into(&mut status.contract);
    status.test.clear();
    status.test_started = None;
    status.search = None;
    FUZZ.on.store(false, Ordering::Relaxed);
}

/// The run moved on to `test` (or to a contract's invariants) in the current contract.
pub fn test(name: &str) {
    let mut status = status();
    name.clone_into(&mut status.test);
    status.test_started = Some(Instant::now());
    status.paths_before = ouroboros_evm::progress::paths_ended();
    status.search = None;
}

/// The contract and test the run is on.
pub fn current() -> (String, String) {
    let status = status();
    (status.contract.clone(), status.test.clone())
}

/// The invariant search is now at `search`.
pub fn search(search: Search) {
    status().search = Some(search);
}

thread_local! {
    /// What this thread's events start with: which of a hunt's rounds it is on.
    static NAME: RefCell<String> = const { RefCell::new(String::new()) };
}

/// Starts this thread's events with `name` from now on.
pub fn name_thread(name: &str) {
    NAME.with_borrow_mut(|own| name.clone_into(own));
}

thread_local! {
    /// Whether this thread's campaign reports are dropped: the workers of a parallel fuzz
    /// campaign past the first (`fuzz --jobs`), which reports for them all.
    static MUTED: Cell<bool> = const { Cell::new(false) };
}

/// Drops this thread's campaign reports and events from now on.
pub fn mute_thread() {
    MUTED.set(true);
}

/// A fuzz campaign over `checks` checks, with a budget of `limit` calls, started in the
/// current contract.
pub fn fuzz_started(checks: usize, limit: u64) {
    if MUTED.get() {
        return;
    }
    FUZZ.calls.store(0, Ordering::Relaxed);
    FUZZ.limit.store(limit, Ordering::Relaxed);
    FUZZ.own_calls.store(0, Ordering::Relaxed);
    FUZZ.own_reverted.store(0, Ordering::Relaxed);
    *NOTED.lock().unwrap_or_else(PoisonError::into_inner) = [None, None];
    FUZZ.states.store(1, Ordering::Relaxed);
    FUZZ.paths.store(0, Ordering::Relaxed);
    FUZZ.failed.store(0, Ordering::Relaxed);
    FUZZ.checks.store(checks, Ordering::Relaxed);
    status().test_started = Some(Instant::now());
    FUZZ.on.store(true, Ordering::Relaxed);
}

/// The campaign has made `calls` calls. With `--jobs`, every worker counts the run's calls,
/// muted or not, so the line moves while the lead shrinks a failure; it shows the most any
/// worker has counted.
pub fn fuzz_calls(calls: u64) {
    FUZZ.calls.fetch_max(calls, Ordering::Relaxed);
}

/// The reporting worker has made `calls` calls of its own, `reverted` of which reverted.
pub fn fuzz_reverts(calls: u64, reverted: u64) {
    if MUTED.get() {
        return;
    }
    FUZZ.own_calls.store(calls, Ordering::Relaxed);
    FUZZ.own_reverted.store(reverted, Ordering::Relaxed);
}

/// Writes `text` as an event of the fuzz campaign, after the time since it started, as
/// Echidna stamps its workers' events.
pub fn fuzz_event(text: &str) {
    if MUTED.get() {
        return;
    }
    fuzz_failure(text);
}

/// Writes `text` as an event of the fuzz campaign from any worker, muted or not: a failure
/// and its shrinking are the run's, whichever worker found them.
pub fn fuzz_failure(text: &str) {
    let elapsed = status()
        .test_started
        .map_or(Duration::ZERO, |started| started.elapsed());
    write_event(&format!("fuzz: {} {text}", clock(elapsed)));
}

/// Writes `text` as a fuzz event of kind `note` unless one was written less than a
/// [`NOTE_GAP`] ago.
pub fn fuzz_note(note: Note, text: impl FnOnce() -> String) {
    if MUTED.get() {
        return;
    }
    let now = Instant::now();
    {
        let mut noted = NOTED.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(last) = noted.get_mut(note as usize) else {
            return;
        };
        if !note_due(*last, now) {
            return;
        }
        *last = Some(now);
    }
    fuzz_event(&text());
}

/// `count` calls, in words: `1 call`, `3 calls`.
pub fn calls(count: usize) -> String {
    if count == 1 {
        String::from("1 call")
    } else {
        format!("{count} calls")
    }
}

/// Whether a note last written at `last`, if ever, may be written again at `now`.
fn note_due(last: Option<Instant>, now: Instant) -> bool {
    last.is_none_or(|last| now.saturating_duration_since(last) >= NOTE_GAP)
}

/// The campaign keeps `states` states, its kept calls ran `paths` paths, and `failed` of
/// its checks have failed.
pub fn fuzz_kept(states: usize, paths: usize, failed: usize) {
    if MUTED.get() {
        return;
    }
    FUZZ.states.store(states, Ordering::Relaxed);
    FUZZ.paths.store(paths, Ordering::Relaxed);
    FUZZ.failed.store(failed, Ordering::Relaxed);
}

/// What a fuzz campaign's line shows.
struct FuzzLine<'a> {
    contract: &'a str,
    elapsed: Duration,
    calls: u64,
    limit: u64,
    /// The reporting worker's own calls and reverts.
    own: (u64, u64),
    /// The calls made by the line before, `window` ago.
    calls_before: u64,
    window: Duration,
    /// The paths kept calls ran: its coverage, as Echidna's `cov` and Medusa's branches hit.
    paths: usize,
    states: usize,
    failed: usize,
    checks: usize,
}

impl FuzzLine<'_> {
    /// In Medusa's shape: the calls with their rate since the line before, then coverage.
    fn text(&self) -> String {
        let made = u128::from(self.calls.saturating_sub(self.calls_before));
        let rate = made * 1000 / self.window.as_millis().max(1);
        let (own, reverted) = self.own;
        let reverts = (reverted * 100)
            .checked_div(own)
            .map_or_else(String::new, |percent| format!(", reverts: {percent}%"));
        format!(
            "{} elapsed: {}, calls: {}/{} ({rate}/sec){reverts}, coverage: {} paths, \
             states: {}, failures: {}/{}",
            self.contract,
            clock(self.elapsed),
            self.calls,
            self.limit,
            self.paths,
            self.states,
            self.failed,
            self.checks
        )
    }
}

/// The status line as it stands, without the solver's part.
fn line(started: Instant) -> String {
    let status = status();
    let mut line = format!("[{}]", clock(started.elapsed()));
    if !status.contract.is_empty() {
        let _ = write!(line, " {}", status.contract);
    }
    if !status.test.is_empty() {
        let _ = write!(line, " › {}", status.test);
    }
    if let Some(test_started) = status.test_started {
        let _ = write!(line, " {}", clock(test_started.elapsed()));
    }
    if let Some(search) = &status.search {
        let _ = write!(
            line,
            " · depth {}/{} · state {}/{} · target {}/{} {} · {} states kept",
            search.depth,
            search.max_depth,
            search.parent,
            search.parents,
            search.target,
            search.targets,
            search.target_name,
            search.states
        );
    }
    let ended = ouroboros_evm::progress::paths_ended().saturating_sub(status.paths_before);
    let _ = write!(
        line,
        " · paths {ended} ended, {} waiting",
        ouroboros_evm::progress::paths_pending()
    );
    line
}

/// `h:mm:ss`.
fn clock(elapsed: Duration) -> String {
    let seconds = elapsed.as_secs();
    format!(
        "{}:{:02}:{:02}",
        seconds / 3600,
        seconds / 60 % 60,
        seconds % 60
    )
}

struct Shared {
    stop: AtomicBool,
}

/// Held while anything is written, so a redraw never lands inside a printed line.
static OUTPUT: Mutex<()> = Mutex::new(());

/// Whether a status line is kept on a terminal, which a printed line clears first.
static TERMINAL: AtomicBool = AtomicBool::new(false);

/// The output lock, held while a line is written.
fn output() -> MutexGuard<'static, ()> {
    OUTPUT.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Whether the status line is on a terminal.
fn terminal() -> bool {
    TERMINAL.load(Ordering::Relaxed)
}

/// Writes `text` and a newline to stderr as it happens, between status redraws: an event of
/// the run, such as the symbolic worker's, as Echidna writes its workers' events.
pub fn event(text: &str) {
    if MUTED.get() {
        return;
    }
    NAME.with_borrow(|name| write_event(&format!("{name}{text}")));
}

/// Writes `text` and a newline to stderr between status redraws, whichever thread asks.
fn write_event(text: &str) {
    let _output = output();
    if terminal() {
        clear();
    }
    let _ = writeln!(io::stderr(), "{text}");
}

/// The status display, started by [`Display::start`] and stopped when dropped.
pub struct Display {
    shared: Arc<Shared>,
    thread: Option<JoinHandle<()>>,
}

impl Display {
    /// Starts showing the status, with `solver`'s queries. `quiet` shows nothing, but
    /// lines still go through [`Self::println`].
    pub fn start(solver: Solver, quiet: bool) -> Self {
        TERMINAL.store(!quiet && io::stderr().is_terminal(), Ordering::Relaxed);
        let shared = Arc::new(Shared {
            stop: AtomicBool::new(false),
        });
        let thread = (!quiet).then(|| {
            let shared = Arc::clone(&shared);
            std::thread::spawn(move || show(&shared, &solver))
        });
        Self { shared, thread }
    }

    /// Prints `text` and a newline to stdout, clearing the status line first.
    ///
    /// # Errors
    ///
    /// When stdout can't be written.
    pub fn println(&self, text: &str) -> io::Result<()> {
        let _output = output();
        if terminal() {
            clear();
        }
        let mut out = io::stdout().lock();
        writeln!(out, "{text}")?;
        out.flush()
    }

    /// As [`Self::println`], to stderr; a failure to write is dropped, as there is nowhere
    /// left to report it.
    pub fn eprintln(&self, text: &str) {
        let _output = output();
        if terminal() {
            clear();
        }
        let _ = writeln!(io::stderr(), "{text}");
    }
}

impl Drop for Display {
    fn drop(&mut self) {
        self.shared.stop.store(true, Ordering::Relaxed);
        if let Some(thread) = self.thread.take() {
            // Wakes it from its wait between redraws, so the run doesn't end up to a
            // redraw's time late.
            thread.thread().unpark();
            let _ = thread.join();
        }
        if terminal() {
            let _output = output();
            clear();
        }
    }
}

/// Clears the terminal's current line.
fn clear() {
    let _ = write!(io::stderr(), "\r\x1b[2K");
}

fn show(shared: &Shared, solver: &Solver) {
    let started = Instant::now();
    let mut last_beat = started;
    // The calls a fuzz campaign had made at the last line, and when.
    let mut window = (started, 0);
    // The fuzz campaign's line as of the last, which a terminal shows between lines.
    let mut fuzz_text = String::new();
    let mut frames = SPINNER.iter().cycle();
    loop {
        // Parked rather than asleep, so dropping the display can wake it at once; an
        // early wake-up only redraws sooner.
        std::thread::park_timeout(REDRAW);
        if shared.stop.load(Ordering::Relaxed) {
            return;
        }
        let fuzzing = FUZZ.on.load(Ordering::Relaxed);
        if !fuzzing {
            fuzz_text.clear();
        }
        if fuzzing {
            if last_beat.elapsed() >= FUZZ_BEAT || (terminal() && fuzz_text.is_empty()) {
                let calls = FUZZ.calls.load(Ordering::Relaxed);
                let (contract, test_started) = {
                    let status = status();
                    (
                        status.contract.clone(),
                        status.test_started.unwrap_or(started),
                    )
                };
                fuzz_text = FuzzLine {
                    contract: &contract,
                    elapsed: test_started.elapsed(),
                    calls,
                    limit: FUZZ.limit.load(Ordering::Relaxed),
                    own: (
                        FUZZ.own_calls.load(Ordering::Relaxed),
                        FUZZ.own_reverted.load(Ordering::Relaxed),
                    ),
                    calls_before: window.1.min(calls),
                    window: window.0.max(test_started).elapsed(),
                    paths: FUZZ.paths.load(Ordering::Relaxed),
                    states: FUZZ.states.load(Ordering::Relaxed),
                    failed: FUZZ.failed.load(Ordering::Relaxed),
                    checks: FUZZ.checks.load(Ordering::Relaxed),
                }
                .text();
                last_beat = Instant::now();
                window = (last_beat, calls);
                if !terminal() {
                    write_line(&format!("fuzz: {fuzz_text}"));
                }
            }
            if terminal() {
                draw(
                    *frames.next().unwrap_or(&' '),
                    &format!("fuzz: {fuzz_text}"),
                );
            }
            continue;
        }
        if !terminal() && last_beat.elapsed() < HEARTBEAT {
            continue;
        }
        let mut text = line(started);
        let activity = solver.activity();
        if activity != ouroboros_smt::Activity::default() {
            let _ = write!(
                text,
                " · queries {} decided, {} running, {} queued",
                activity.decided, activity.running, activity.queued
            );
        }
        if terminal() {
            draw(*frames.next().unwrap_or(&' '), &text);
        } else {
            last_beat = Instant::now();
            write_line(&format!("status: {text}"));
        }
    }
}

/// Writes `text` and a newline to stderr, between status redraws.
fn write_line(text: &str) {
    let _output = output();
    let mut err = io::stderr().lock();
    let _ = writeln!(err, "{text}");
    let _ = err.flush();
}

/// Redraws the terminal's status line as `text`, after the spinner's `frame`.
fn draw(frame: char, text: &str) {
    let _output = output();
    let mut err = io::stderr().lock();
    // Wrapping off while it's written, so a line wider than the terminal is cut rather than
    // spilling onto a row the next redraw wouldn't clear.
    let _ = write!(err, "\r\x1b[2K\x1b[?7l{frame} {text}\x1b[?7h");
    let _ = err.flush();
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A muted worker's count moves the line on, while the lead shrinks; an older count from
    /// any worker doesn't move it back.
    #[test]
    fn every_worker_moves_the_call_count_on_and_none_back() {
        fuzz_started(1, 1000);
        std::thread::spawn(|| {
            mute_thread();
            fuzz_calls(512);
        })
        .join()
        .unwrap();
        assert_eq!(FUZZ.calls.load(Ordering::Relaxed), 512);
        fuzz_calls(300);
        assert_eq!(FUZZ.calls.load(Ordering::Relaxed), 512);
    }

    #[test]
    fn stopping_the_display_does_not_wait_out_a_redraw() {
        let display = Display::start(Solver::default(), false);
        std::thread::sleep(Duration::from_millis(5));
        let stopping = Instant::now();
        drop(display);
        let took = stopping.elapsed();
        assert!(took < REDRAW / 2, "{took:?}");
    }

    #[test]
    fn a_fuzz_line_shows_the_calls_their_rate_since_the_line_before_and_coverage() {
        let line = FuzzLine {
            contract: "CryticTester",
            elapsed: Duration::from_secs(6),
            calls: 61_500,
            limit: 100_000,
            own: (8_000, 1_920),
            calls_before: 30_000,
            window: Duration::from_secs(3),
            paths: 812,
            states: 1607,
            failed: 5,
            checks: 43,
        };
        assert_eq!(
            line.text(),
            "CryticTester elapsed: 0:00:06, calls: 61500/100000 (10500/sec), reverts: 24%, \
             coverage: 812 paths, states: 1607, failures: 5/43"
        );
        // No time since the line before: no division by zero.
        let first = FuzzLine {
            contract: "T",
            elapsed: Duration::ZERO,
            calls: 0,
            limit: 50_000,
            own: (0, 0),
            calls_before: 0,
            window: Duration::ZERO,
            paths: 0,
            states: 1,
            failed: 0,
            checks: 2,
        };
        assert_eq!(
            first.text(),
            "T elapsed: 0:00:00, calls: 0/50000 (0/sec), coverage: 0 paths, states: 1, \
             failures: 0/2"
        );
    }

    #[test]
    fn the_clock_shows_hours_minutes_and_seconds() {
        assert_eq!(clock(Duration::ZERO), "0:00:00");
        assert_eq!(clock(Duration::from_secs(59)), "0:00:59");
        assert_eq!(clock(Duration::from_secs(3_661)), "1:01:01");
        assert_eq!(clock(Duration::from_secs(36_000)), "10:00:00");
    }

    #[test]
    fn one_call_is_singular() {
        assert_eq!(calls(1), "1 call");
        assert_eq!(calls(0), "0 calls");
        assert_eq!(calls(7), "7 calls");
    }

    /// A note of a kind waits a [`NOTE_GAP`] after the last one, and the first goes at once.
    #[test]
    fn a_fuzz_note_waits_its_gap() {
        let now = Instant::now();
        assert!(note_due(None, now));
        assert!(!note_due(
            Some(now),
            now + NOTE_GAP.saturating_sub(Duration::from_millis(1))
        ));
        assert!(note_due(Some(now), now + NOTE_GAP));
        // A clock read before the last note, on another thread, isn't a negative gap.
        assert!(!note_due(Some(now + NOTE_GAP), now));
    }
}
