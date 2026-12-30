//! `--diagnose DIR`: a record of what invariant searches did, to find where their time
//! goes. It is process-wide, like the flag, so the functions that query the solver needn't
//! carry it.
//!
//! - `DIR/events.tsv`: one tab-separated line per event, after the milliseconds since the
//!   run started:
//!   - `call`: one target call from one state: depth, parent node, target, milliseconds
//!     exploring it, then its paths that passed, reverted, failed and were stuck (by
//!     reason, a loop bound by its loop head's pc), the states they left that were new,
//!     already kept (in all, then by the node matched), over the limit and unreachable,
//!     the branch checker's sides found feasible, infeasible and inconclusive, and the
//!     same for `JUMPI`s alone, by `JUMPI`, as `ACCOUNT@PC:BOTH/FEASIBLE/INFEASIBLE/
//!     INCONCLUSIVE/SOLVED/UNSAT`, where `BOTH` counts the forks whose sides were both
//!     followed and the last two are stage 2B's queries and unsat answers, and
//!     how many of the new and over-the-limit states differ in all but their constraints
//!     (the rest could merge with a sibling), up to renaming and then as expressions, then
//!     the sides enumeration decided with stage 2B's queries and its unsat and sat answers,
//!     as `ENUMERATED/QUERIES/UNSAT/SAT`, then the states dropped because only storage a
//!     fork doesn't hold reaches them.
//!   - `state`: a new node: node, depth, parent, target, constraints, storage writes, and
//!     `witness` when the path's witness satisfies every constraint with the real hash
//!     functions, `no-witness` otherwise.
//!   - `access`: what one target call's paths did to storage: depth, parent node,
//!     target, the slots any path read and those a path that didn't fail wrote, each as
//!     `ACCOUNT:SLOT` with a mapping entry or array element named by the variable's slot
//!     (`0x3[]` an entry of the mapping at slot 3, `0x3[]+0x1` a field of one, `0x3[#]`
//!     an element of the array at slot 3, `?` a key it can't place), then the `JUMPI`
//!     sides taken, as `ACCOUNT@PC:J` for a jump and `ACCOUNT@PC:F` for a fall-through.
//!   - `flow`: under `--dataflow`, why a new node ranks as it does: node, the `JUMPI`
//!     sides its path took first, as `ACCOUNT@PC:1` for a jump and `:0` for a
//!     fall-through, and the comparison outcomes no path has had that it came closest to
//!     yet, as `ACCOUNT@PC:1` for holding and `:0` for not.
//!   - `value`: under `--dataflow value`, the balances a new node's call drained: node,
//!     then each as `TOKEN:HOLDER`.
//!   - `cost`: what the work around one target call's paths cost, since the last `cost`
//!     line, so work done once a call's line is written counts on the next: depth, parent
//!     node, target, the state identities computed, the milliseconds pinning and renaming
//!     them took, then the
//!     branch checker's knowledge builds for the engine's bounds and for branch checks,
//!     each as `BUILDS/MS/NODES`, the nodes walked in all. A search's last `cost` line has
//!     `-`, `-` and `end`: the work after its last call.
//!   - `check`: an invariant on a node: invariant, node, passes, reverts, fails, stuck.
//!   - `reach`: a reach query on a state a target call left: depth, the answer (`sat`,
//!     `sat-abstracted`, `unsat` or `unknown`), what keeping the state did (`new`, `seen`,
//!     `limited`, `unreachable`, `off-chain`, or `held` for a sibling merge) and the milliseconds
//!     both took.
//!   - `kept`: a state kept once a target call's held siblings are merged: depth, what
//!     keeping it did (as in `reach`), and how many held states it stands for.
//!   - `branch`: a side of a fork the branch checker couldn't decide: the query's hash,
//!     depth and parent node in an invariant search (`-` in a test's own call), target,
//!     query bytes, the class of the side's own condition (letters as in `race`), and the
//!     fork's place as `ACCOUNT@PC`. Its query, `branches/HASH.smt2`, names each conjunct
//!     `c<i>` and asks for an unsat core, and `branches/HASH.shapes` gives each one's
//!     shape; `ouroboros missed DIR` reads them.
//!   - `prefetch` and `decide`: queries as the runner sent and asked for them, and `race`,
//!     written at the end, what the solvers spent on each; all three start with the
//!     query's hash.
//!   - `model`, `enumerate`, `in-house`, `candidate`, `cuts` and `nia`: what else worked on a
//!     query. A model asked for while a path runs: hash and answer. The in-house solver, the
//!     division cuts and the nonlinear solvers: hash, outcome and milliseconds. Enumeration:
//!     `-`, purpose, answer and milliseconds. A model with bisection's candidate pinned: `-`,
//!     purpose, and `fails` or `open`.
//!   - `slices`: a query about to be decided, split into groups of conjuncts that share no
//!     variable: its hash and purpose, conjuncts, groups, the groups the path's witness
//!     satisfies with the real hash functions and their conjuncts, nodes in all and in
//!     those groups, and how many of those groups apply a function.
//!   - `tree-root`, `tree-load`, `tree-keep`, `tree-discard`, `tree-forget`, `tree-chain`,
//!     `tree-evict` and `tree-rescore`: a fuzz campaign's tree of states, by counts alone, to size and
//!     benchmark it. The root's accounts, nonzero
//!     slots and code bytes; each load's from, to, deltas undone and applied; each kept
//!     state's maker (as `record_kept` in `fuzz.rs` lists them), index (an
//!     evicted state's, reused), parent, depth and delta entries by kind (slots and the
//!     accounts they are in, balances, nonces, codes, created accounts and their slots);
//!     each discard and forget by reason; each chain's verdict: kept, states that added
//!     coverage, states it made, the tree's size, the states to pick and the tree's bytes;
//!     each state taken out of the states to pick, by why (`picks` or `bytes`), or no
//!     longer held (`released`), with how many states that evicted from the tree; and each
//!     rescoring's chains so far and states to pick.
//!   - `frontier-function` and `frontier-gap`: at a campaign's end, the paths its calls
//!     didn't take, as `record_frontier` in `fuzz.rs` describes.
//!   - `compound`: a fuzz campaign's search for a block of calls whose gains compound: the
//!     calls it took, and the calls of the best sequence it found and the value that ends at
//!     (`0` and `-` for none).
//!   - `raise` and `raise-error`: a climb's request to the engine for a call's inputs: callee,
//!     how many calls follow it, and the value before and after; or the call's place in the
//!     sequence and the error.
//!   - `domains-ask`, `domains-request`, `domains-found` and `domains-lookups`: a fuzz
//!     campaign's input domains (`--domains`). As a request starts, written at once: callee
//!     and request number. Each request as it ends: callee, request number, the milliseconds in all,
//!     exploring, solving, replaying the witnesses and recording their footprints, the
//!     machines followed, paths explored, returned, stuck and left undecided when the
//!     time ran out, the solver queries, the
//!     exactness checks the branch checker settled as exact, as leaving the path and not at
//!     all (`E/L/U`), the fork sides decided, the domains the engine gave
//!     and those whose witness replayed, why the exploration was cut (`-` if not), and of
//!     the solving, the milliseconds finding witnesses, bounding the boxes and deciding
//!     their exactness, and the arguments fixed because a storage key was made of them. Each
//!     domain kept: callee, request number, its label, each argument's pieces (`[lo,hi]`,
//!     `=v`, `|` between pieces, `*` for none), the sender's and the value's, and its
//!     footprint (`clock`, `balances`, `ACCOUNT:SLOT`, `ACCOUNT:*` for a whole storage, and
//!     `code of N` for the accounts whose code it ran, or `-` for none). At the end, per callee looked up: tries, hits, misses with no
//!     footprint met before and misses whose footprints' values all moved, then of the
//!     misses those asked about and those not while another request was pending or for the empty
//!     answers, then the parts that moved most often, as `PART=COUNT`. `domains`,
//!     `domains-error` and `domains-witness-fails` give each request's domains added, a
//!     request that failed, and a witness the replay didn't pass.
//!   - `symbolic-gap`, `symbolic-ask`, `symbolic-done`, `symbolic-descend` and
//!     `symbolic-error`: the symbolic worker's requests (`--symbolic-worker`). A gap's as it
//!     starts: callee, code index, pc and whether the goal side jumps; a descent's: job,
//!     depth and callee. As one ends: callee, whether it answered with a call, whether that
//!     is the new-state fallback, the milliseconds, the paths explored, the machines
//!     followed, the paths stuck, the paths that returned, why the exploration was cut
//!     (empty if not), and how it ended (`runner::domain::Ending`). A descent going on from
//!     a kept call's state: job and its new depth. And a request or helper that failed.
//! - `DIR/queries/HASH.smt2`: each distinct `prefetch` query, a final query as the solvers
//!   get it, so one can be timed on it offline.
//! - `DIR/branches/HASH.smt2`: each distinct `branch` query: the path's constraints, the
//!   side's condition and the hash axioms final queries carry, so a solver can be timed
//!   on it offline.
//! - `DIR/states/CONTRACT-nNODE.smt2`: each kept state as it is compared, with its
//!   variables renamed: the constraints left once those that don't concern the state are
//!   sliced away, and the storage writes its parent doesn't have.
//!
//! The first error writing either stops the record, and [`finish`] returns it.
//!
//! Environment variables hold secrets, and a value a test reads from one can reach a state's
//! storage or a path's constraints, as itself or through a value derived from it. So once
//! any `vm.env*` cheat has returned a variable's value, no more `states/`, `branches/`
//! or `queries/` files are written; a file written before can't hold it. `events.tsv` goes on
//! with the kinds of `VALUE_FREE` alone, whose fields don't show such a value: `access` names
//! slots, for one, `raise` gives values, and `call`, `branch` and `flow` name accounts, whose
//! addresses may be one, or an artifact a path was stuck on. A query's hash stays, against which
//! a guess at a value could be checked. [`finish`] names the variables, never their
//! values.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::fmt::Display;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::Instant;

use ouroboros_smt::{QueryClass, Script, Solver};

/// The kinds of event made of names from the code, counts, hashes, times and fixed words alone,
/// still written once a test has read the environment. A new kind is left out until listed here.
const VALUE_FREE: [&str; 27] = [
    "candidate",
    "check",
    "cost",
    "decide",
    "domains",
    "domains-ask",
    "enumerate",
    "frontier-function",
    "in-house",
    "kept",
    "nia",
    "prefetch",
    "race",
    "reach",
    "slices",
    "state",
    "symbolic-ask",
    "symbolic-descend",
    "symbolic-gap",
    "tree-chain",
    "tree-discard",
    "tree-evict",
    "tree-forget",
    "tree-keep",
    "tree-load",
    "tree-rescore",
    "tree-root",
];

struct Sink {
    dir: PathBuf,
    events: BufWriter<File>,
    start: Instant,
    error: Option<io::Error>,
    /// The directories and hashes of the queries written so far.
    written: BTreeSet<(&'static str, u64)>,
    /// The environment variables whose values tests have read.
    env_read: BTreeSet<String>,
}

static SINK: OnceLock<Mutex<Sink>> = OnceLock::new();

/// The record, even after a thread panicked writing it: a line is written whole or not.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Starts the record in `dir`, which is made if missing.
///
/// # Errors
///
/// When `dir`, one of its directories or `events.tsv` can't be made.
pub fn enable(dir: &Path) -> io::Result<()> {
    fs::create_dir_all(dir.join("states"))?;
    fs::create_dir_all(dir.join("branches"))?;
    fs::create_dir_all(dir.join("queries"))?;
    let events = BufWriter::new(File::create(dir.join("events.tsv"))?);
    let sink = Sink {
        dir: dir.to_owned(),
        events,
        start: Instant::now(),
        error: None,
        written: BTreeSet::new(),
        env_read: BTreeSet::new(),
    };
    // A second call keeps the first record.
    let _ = SINK.set(Mutex::new(sink));
    ouroboros_branch::cost::enable();
    Ok(())
}

thread_local! {
    /// Whether this thread's events are dropped: the workers of a parallel fuzz campaign
    /// past the first (`fuzz --jobs`), whose trees would interleave with its.
    static MUTED: Cell<bool> = const { Cell::new(false) };
}

/// Drops this thread's events from now on.
pub(crate) fn mute_thread() {
    MUTED.set(true);
}

pub(crate) fn enabled() -> bool {
    SINK.get().is_some() && !MUTED.get()
}

/// Writes one line: `kind`, then `fields`, tab-separated. Once a test has read the
/// environment, only for a kind of [`VALUE_FREE`].
pub(crate) fn event(kind: &str, fields: &[&dyn Display]) {
    let Some(sink) = SINK.get().filter(|_| !MUTED.get()) else {
        return;
    };
    let mut sink = lock(sink);
    if sink.error.is_some() || (!sink.env_read.is_empty() && !VALUE_FREE.contains(&kind)) {
        return;
    }
    let mut line = format!("{}\t{kind}", sink.start.elapsed().as_millis());
    for field in fields {
        line.push('\t');
        line.push_str(&field.to_string());
    }
    line.push('\n');
    if let Err(error) = sink.events.write_all(line.as_bytes()) {
        sink.error = Some(error);
    }
}

/// Writes what [`event`] buffered, so a run killed later still shows it.
pub(crate) fn flush() {
    let Some(sink) = SINK.get() else {
        return;
    };
    let mut sink = lock(sink);
    if sink.error.is_none()
        && let Err(error) = sink.events.flush()
    {
        sink.error = Some(error);
    }
}

/// The state identities computed since the last `cost` line, and the nanoseconds pinning
/// and then renaming took over all of them.
#[derive(Clone, Copy, Default)]
struct IdentitySpent {
    count: u64,
    pin: u64,
    rename: u64,
}

static IDENTITY: Mutex<IdentitySpent> = Mutex::new(IdentitySpent {
    count: 0,
    pin: 0,
    rename: 0,
});

/// Adds one identity's cost: `pin` and `rename` nanoseconds.
pub(crate) fn identity(pin: u128, rename: u128) {
    let mut spent = lock(&IDENTITY);
    spent.count += 1;
    spent.pin += u64::try_from(pin).unwrap_or(u64::MAX);
    spent.rename += u64::try_from(rename).unwrap_or(u64::MAX);
}

/// A `cost` line: `depth`, `parent` and `target`, then what the work around the paths
/// cost since the last one: the state identities computed, the milliseconds pinning and
/// renaming took, then the branch checker's knowledge builds for bounds and for checks,
/// each as `BUILDS/MS/NODES`.
pub(crate) fn cost(depth: usize, parent: usize, target: &str) {
    cost_line(&depth, &parent, &target);
}

/// The last `cost` line of a search, `-\t-\tend`: the work after its last target call.
pub(crate) fn cost_end() {
    cost_line(&"-", &"-", &"end");
}

fn cost_line(depth: &dyn Display, parent: &dyn Display, target: &dyn Display) {
    if !enabled() {
        return;
    }
    let spent = std::mem::take(&mut *lock(&IDENTITY));
    let (bounds, check) = ouroboros_branch::cost::take();
    let ms = |nanos: u64| nanos / 1_000_000;
    let builds = |spent: ouroboros_branch::cost::Spent| {
        format!("{}/{}/{}", spent.builds, ms(spent.nanos), spent.nodes)
    };
    let fields: [&dyn Display; 8] = [
        depth,
        parent,
        target,
        &spent.count,
        &ms(spent.pin),
        &ms(spent.rename),
        &builds(bounds),
        &builds(check),
    ];
    event("cost", &fields);
}

/// Notes that a test read the value of the environment variable `name`: no state, branch or
/// query file is written from then on, nor any event outside [`VALUE_FREE`].
pub(crate) fn env_read(name: &str) {
    let Some(sink) = SINK.get() else {
        return;
    };
    lock(sink).env_read.insert(name.to_owned());
}

/// Writes `contents` to `DIR/states/name`.
pub(crate) fn state_file(name: &str, contents: &str) {
    let Some(sink) = SINK.get() else {
        return;
    };
    let mut sink = lock(sink);
    if sink.error.is_some() || !sink.env_read.is_empty() {
        return;
    }
    if let Err(error) = fs::write(sink.dir.join("states").join(name), contents) {
        sink.error = Some(error);
    }
}

/// Writes `script` to `DIR/SUBDIR/HASH.smt2`, `branches` or `queries`, and its text for
/// Yices, if that differs, to `HASH.wide.smt2`, unless they were written there already.
pub(crate) fn query_file(subdir: &'static str, hash: u64, script: &Script) {
    let Some(sink) = SINK.get() else {
        return;
    };
    let mut sink = lock(sink);
    if sink.error.is_some() || !sink.env_read.is_empty() || !sink.written.insert((subdir, hash)) {
        return;
    }
    let dir = sink.dir.join(subdir);
    let files = [
        (Some(script.text()), "smt2"),
        (script.wide_text(), "wide.smt2"),
    ];
    for (text, extension) in files {
        if let Some(text) = text
            && let Err(error) = fs::write(dir.join(format!("{hash}.{extension}")), text)
        {
            sink.error = Some(error);
            return;
        }
    }
}

/// Writes a branch side's query to `DIR/branches/HASH.smt2` and the shapes of its
/// conjuncts, one a line in assertion order, to `HASH.shapes`, unless written already.
pub(crate) fn branch_file(hash: u64, script: &Script, shapes: &str) {
    let Some(sink) = SINK.get() else {
        return;
    };
    let mut sink = lock(sink);
    if sink.error.is_some() || !sink.env_read.is_empty() || !sink.written.insert(("branches", hash))
    {
        return;
    }
    let dir = sink.dir.join("branches");
    for (text, extension) in [(script.text(), "smt2"), (shapes, "shapes")] {
        if let Err(error) = fs::write(dir.join(format!("{hash}.{extension}")), text) {
            sink.error = Some(error);
            return;
        }
    }
}

/// `class` as letters: `n` nonlinear, `b` bitwise, `a` arrays, `f` functions.
pub(crate) fn class_letters(class: QueryClass) -> String {
    [
        (class.nonlinear, 'n'),
        (class.bitwise, 'b'),
        (class.arrays, 'a'),
        (class.functions, 'f'),
    ]
    .iter()
    .filter_map(|&(on, letter)| on.then_some(letter))
    .collect()
}

/// Writes a `race` line for each race `solver` ran since the last call: hash, class (`n`
/// nonlinear, `b` bitwise, `a` arrays, `f` functions), bytes, whether it was asked for by
/// the time it ended, outcome, the solver that decided it, milliseconds from start to end,
/// and milliseconds of every solver's time on it.
pub fn races(solver: &Solver) {
    if !enabled() {
        return;
    }
    for race in solver.take_race_log() {
        let class = class_letters(race.class);
        let by = race.by.map_or("-", |by| by.name());
        let fields: [&dyn Display; 8] = [
            &race.hash,
            &class,
            &race.bytes,
            &race.wanted,
            &race.outcome,
            &by,
            &race.took.as_millis(),
            &race.cost.as_millis(),
        ];
        event("race", &fields);
    }
}

/// Flushes the record, and gives the environment variables whose values tests read, after
/// which no state, branch or query file was written, nor any event outside `VALUE_FREE`.
///
/// # Errors
///
/// The first error writing it.
pub fn finish() -> io::Result<Vec<String>> {
    let Some(sink) = SINK.get() else {
        return Ok(Vec::new());
    };
    let mut sink = lock(sink);
    if let Some(error) = sink.error.take() {
        return Err(error);
    }
    sink.events.flush()?;
    Ok(sink.env_read.iter().cloned().collect())
}
