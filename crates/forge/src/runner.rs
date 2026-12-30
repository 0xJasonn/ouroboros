//! Runs a test contract's tests the way forge would set them up: deploy the contract from
//! Foundry's sender, run `setUp()`, then call each stateless test (`check…`, `prove…`) with
//! symbolic arguments and ask the solver whether any path fails. `runner/invariant.rs`
//! searches its invariants from the same states.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use alloy_json_abi::{Function, JsonAbi, StateMutability};
use alloy_primitives::{Address, U256};
use ouroboros_branch::enumerate::{self, Enumerated};
use ouroboros_branch::lift::{self, Lifted};
use ouroboros_branch::xor::{self, Solved};
use ouroboros_branch::{Bounds, Budget, Feasibility, cuts, exact_limits, nia};
use ouroboros_evm::alias::PathFacts;
use ouroboros_evm::{
    Account, Byte, Calldata, CalldataChoice, CalldataTarget, Config, Env, EnvOr, Exploration, Halt,
    Hardfork, Inconclusive, InitialStorage, Input, MemSize, Outcome, Path, Pc, Program, State,
    Stuck, StuckReason, To, TxInput, Word, Wrap, Wraps, explore_tx, explore_tx_until,
};
use ouroboros_expr::{
    ArrayValue, ExprId, ExprPool, FunId, Model, Node, Sort, Value, VarId, Width, eval, snapshot,
};
use ouroboros_smt::{
    Cancel, Checked, PrintError, QueryClass, Script, Solver, SolverError, SolverKind, Ticket,
    Verdict as SolverVerdict, crypto_axioms, held, keccak_axioms, pins, print, print_bounded,
    print_named, query_hash, realized,
};
use regex::Regex;
use rustc_hash::FxHashMap;

use ouroboros_evm::forge_env::{
    CHEATCODES, CREATE2_DEPLOYER, GAS_LIMIT, INITIAL_BALANCE, LIBRARY_DEPLOYER, MEMORY_LIMIT,
    SENDER, SVM, StartBlock, TEST_CONTRACT, library_deployment, system_accounts,
};

use crate::abi::{self, Arg};
use crate::artifacts::{Artifact, Index, Natspec, Project};
use crate::chimera::Chimera;
use crate::diagnose;
use crate::env::{self, Vars};
use crate::etherscan;
use crate::harness;
use crate::natspec::{Dataflow, Overrides, PanicCodes, inline_array_lengths, inline_isolate};
use crate::progress;
use crate::replay::{self, Created, Failure};
use crate::repro::is_repro;
use crate::trace::Traces;

pub mod corpus;
pub mod coverage;
pub mod domain;
pub mod dump;
pub mod flamegraph;
mod hunt;
mod invariant;
mod optimize;
pub(crate) mod raise;
mod rounding;
mod sample;
mod slots;

/// The selector of `Panic(uint256)`, which a failing Solidity `assert` reverts with.
pub const PANIC: [u8; 4] = [0x4e, 0x48, 0x7b, 0x71];

/// What `run_contract` needs besides the contract.
#[derive(Clone, Debug)]
pub struct Options {
    pub config: Config,
    pub solver: Solver,
    pub panic_codes: PanicCodes,
    pub lengths: abi::Lengths,
    /// Options given explicitly on the command line, which beat natspec tags, as in halmos.
    pub command_line: Overrides,
    /// What `vm.env*` reads.
    pub env: Vars,
    /// How many transactions an invariant's sequences take at most.
    pub invariant_depth: usize,
    /// How many distinct states an invariant search keeps before the rest are stuck.
    pub invariant_max_states: usize,
    /// How many times `judge` pins the real hash and signature functions where a model
    /// the replay rejected got them wrong, and solves again, before it reports the
    /// mismatch. Each round's query carries every earlier round's pins, so later rounds
    /// cost more: 128 rounds took 37 to 1,288 s of CPU on probes 8 rounds decide in 2 to
    /// 4 s.
    pub refinements: usize,
    /// Whether an invariant's search stops at its first confirmed failure, leaving that
    /// depth partly built, rather than finishing the depth.
    pub early_exit: bool,
    /// Whether early exit takes the failure whose query the solvers answer first rather
    /// than the first in search order, checking for answers while the depth is built. It
    /// implies `early_exit`. Which failure, and the counts beside it, may differ between
    /// runs.
    pub early_exit_fastest: bool,
    /// `--hunt`: how long each check test, and a contract's invariants together, are searched
    /// for a failure, leaving paths out rather than following every one.
    pub hunt: Option<Duration>,
    /// What the hunt's current round may do.
    pub round: Option<hunt::Round>,
    /// How many searches a hunt runs at once.
    pub hunt_workers: usize,
    /// How many bytes they may hold together, each its part before its round ends.
    pub hunt_memory: u64,
    /// What the hunt's growing rounds could go on with so far.
    pub offered: hunt::Offered,
    /// Whether a check test judges its failing paths in search order and reports the first
    /// one that fails, the same every run. Otherwise it judges each as its query's answer
    /// comes in, and the first confirmed failure ends the test: a hard query on an early
    /// path no longer holds up a failure a later path's witness shows at once.
    pub deterministic: bool,
    /// Whether an invariant search also checks `profit()`: that no sequence leaves the
    /// senders, less the test contract and the addresses setUp labelled, holding more
    /// native value together than they started with, by more than `profit_threshold` wei.
    pub profit: bool,
    pub profit_threshold: U256,
    /// Whether `profit()` searches on past its first FAIL, to the depth limit, for the most
    /// any sequence gains: each later state must beat the best gain found so far.
    pub profit_max: bool,
    /// Whether an invariant search merges the states one target call's paths leave when
    /// they hold the same expressions, into one whose condition is the disjunction of
    /// theirs: fewer states, with larger conditions. On by default; `--no-merge-siblings`
    /// turns it off.
    pub merge_siblings: bool,
    /// Whether an invariant search extends one state at a time, the one with the fewest
    /// symbolic values and then the deepest, rather than a depth at a time. Experimental:
    /// it reaches the same states, in an order that finds a failure concrete states lead
    /// to sooner.
    pub concrete_first: bool,
    /// How many argument draws a check test runs on the concrete interpreter before its
    /// symbolic run (`runner::sample`); 0 runs none, except in an `optimize…` or `rounding…`
    /// test, which then runs its own default. Experimental.
    pub sample: usize,
    /// How long an `optimize…` test may search, its draws included, before the value found
    /// is reported, not proven the largest. Experimental.
    pub optimize_time: Duration,
    /// Called after each replay of a counterexample with what it replayed and how it ended,
    /// so a test can replay the same inputs another way. `None` outside tests.
    pub replay_hook: Option<ReplayHook>,
    /// Which parts of the data flow order an invariant search, if any: one state at a time
    /// is extended, as with `concrete_first`, which this takes the place of. With `value`,
    /// the states whose call left a token balance (`balanceOf`) of an account no sender
    /// holds below its start and below the parent state's go first, so a loop that drains
    /// a victim is followed call by call. Then with `novelty`, the states whose call took a `JUMPI` side no call took before go first,
    /// so a chain of calls that each open the next one's branch is followed before calls
    /// that repeat what earlier ones did. With `distance`, then those whose call came
    /// closer than any before to a comparison's outcome no call has had, so a value that
    /// must be worn down call by call is followed. With `raw`, then those whose call wrote
    /// storage more target functions read. Then the deepest, then by content, never by
    /// names. Experimental: it reaches the same states.
    pub dataflow: Option<Dataflow>,
    /// Only the tests whose function names this matches run, as with forge's
    /// `--match-test`; all of them without it.
    pub match_test: Option<Regex>,
    /// For a Chimera tester, the fuzzers' settings: see [`crate::chimera`].
    pub chimera: Option<Chimera>,
    /// How far forge's invariant settings let the chain move on before each call of a
    /// sequence; `None` leaves it where it is, forge's default.
    pub delays: Option<crate::chimera::Delays>,
    /// forge's profile, whose inline `forge-config:` values apply: `FOUNDRY_PROFILE`, or
    /// `default`.
    pub profile: String,
    /// `--fork-url`: the chain state at a block that accounts and slots no test holds are
    /// read from, by the engine and by the replay alike.
    pub fork: Option<Arc<ouroboros_fork::Fork>>,
    /// How much the run reports, from `-v` counted: at 2 and above each counterexample
    /// shows its calls' traces from a rerun of its replay.
    pub verbosity: u8,
}

/// What answers final queries: the external solvers, after the in-house one unless
/// `--no-branch-solver` turned it off.
#[derive(Clone, Copy)]
pub(crate) struct Asker<'a> {
    pub(crate) solver: &'a Solver,
    pub(crate) in_house: bool,
    /// [`Options::verbosity`]: from `-v` a query that took [`SLOW_QUERY`] or longer is shown,
    /// from `-vvvv` every query.
    pub(crate) verbosity: u8,
    /// [`Options::fork`], whose slots a witness that reads unfetched ones is checked at.
    pub(crate) fork: Option<&'a ouroboros_fork::Fork>,
    /// Under `--hunt`, what ends it: a query asked past its time is unknown at once.
    pub(crate) round: Option<&'a hunt::Round>,
}

/// How long a final query takes before `-v` shows it.
const SLOW_QUERY: Duration = Duration::from_secs(10);

/// Records, for `--dump-smt-queries`, that the query for `condition` was answered `answer` by
/// `by` in `took`, with its script if it was printed.
fn record_decision(
    pool: &ExprPool,
    condition: ExprId,
    (answer, by, took): (&str, &str, Duration),
    script: Option<&Script>,
) {
    if !dump::queries_enabled() {
        return;
    }
    let purpose = purpose(pool, condition);
    let asks = if purpose == "reach" {
        "whether some input takes the path"
    } else {
        "whether some input takes the path and fails its check there"
    };
    let header = script.map(|script| {
        [
            format!("{purpose}: {asks}"),
            format!("answer: {answer} by {by} in {:.3} s", took.as_secs_f64()),
            format!("hash: {:016x}", query_hash(script.text())),
        ]
    });
    let decision = dump::Decision {
        purpose,
        answer,
        by,
        took,
    };
    dump::decision(
        &decision,
        header
            .as_ref()
            .zip(script)
            .map(|(header, script)| (header.as_slice(), script.text())),
    );
}

/// Shows, from `-vvvv`, that a query for `condition` was decided `how` without a solver.
fn decided_without_solver(asker: Asker<'_>, pool: &ExprPool, condition: ExprId, how: &str) {
    if asker.verbosity >= 4 {
        progress::event(&format!("query ({}): {how}", purpose(pool, condition)));
    }
}

impl Options {
    pub(crate) fn asker(&self) -> Asker<'_> {
        Asker {
            solver: &self.solver,
            in_house: self.config.branch_budget.exact,
            verbosity: self.verbosity,
            fork: self.fork.as_deref(),
            round: self.round.as_ref(),
        }
    }

    /// Whether the test `function` runs under `match_test`.
    pub(crate) fn selects(&self, function: &Function) -> bool {
        self.match_test
            .as_ref()
            .is_none_or(|pattern| pattern.is_match(&function.name))
    }

    /// These options with `overrides`, from natspec tags, on top.
    fn overridden(&self, overrides: &Overrides) -> Self {
        let mut options = self.clone();
        if let Some(bound) = overrides.loop_bound {
            options.config.loop_bound = bound;
        }
        if let Some(codes) = &overrides.panic_codes {
            options.panic_codes = codes.clone();
        }
        if let Some(named) = &overrides.array_lengths {
            options.lengths.named.clone_from(named);
        }
        if let Some(lengths) = &overrides.positional_lengths {
            options.lengths.positional.clone_from(lengths);
        }
        if let Some(lengths) = &overrides.default_array_lengths {
            options.lengths.arrays.clone_from(lengths);
        }
        if let Some(lengths) = &overrides.default_bytes_lengths {
            options.lengths.bytes.clone_from(lengths);
        }
        if let Some(max) = overrides.max_length_combinations {
            options.lengths.max_combinations = max;
        }
        if let Some(depth) = overrides.invariant_depth {
            options.invariant_depth = depth;
        }
        if let Some(max) = overrides.invariant_max_states {
            options.invariant_max_states = max;
        }
        if let Some(runs) = overrides.sample {
            options.sample = runs;
        }
        if let Some(seconds) = overrides.optimize_time {
            options.optimize_time = Duration::from_secs(seconds);
        }
        if let Some(rounds) = overrides.refinements {
            options.refinements = rounds;
        }
        if let Some(depth) = overrides.reentry_depth {
            options.config.reentry_depth = depth;
        }
        if let Some(limit) = overrides.step_limit {
            options.config.step_limit = limit;
        }
        if let Some(width) = overrides.width {
            options.config.path_limit = width;
        }
        if let Some(solver) = overrides.branch_solver {
            options.config.branch_budget.exact = solver;
        }
        if let Some(early_exit) = overrides.early_exit {
            options.early_exit = early_exit;
        }
        if let Some(fastest) = overrides.early_exit_fastest {
            options.early_exit_fastest = fastest;
            options.early_exit |= fastest;
        }
        if let Some(deterministic) = overrides.deterministic {
            options.deterministic = deterministic;
        }
        if let Some(profit) = overrides.profit {
            options.profit = profit;
        }
        if let Some(profit_max) = overrides.profit_max {
            options.profit_max = profit_max;
        }
        if let Some(threshold) = overrides.profit_threshold {
            options.profit_threshold = threshold;
        }
        if let Some(merge) = overrides.merge_siblings {
            options.merge_siblings = merge;
        }
        if let Some(merge) = overrides.merge_diamonds {
            options.config.merge_diamonds = merge;
        }
        if let Some(first) = overrides.concrete_first {
            options.concrete_first = first;
        }
        if let Some(dataflow) = overrides.dataflow {
            options.dataflow = Some(dataflow);
            options.config.access = true;
        }
        if let Some(deterministic) = overrides.solver_race_deterministic {
            options.solver = options.solver.with_race_fastest(!deterministic);
        }
        if let Some(limit) = overrides.solver_timeout {
            options.solver = match limit {
                Some(ms) => options.solver.with_time_limit_ms(ms),
                None => options.solver.without_time_limit(),
            };
        }
        options
    }
}

/// A verdict's label and its detail, as the command line prints them.
pub fn show(verdict: &Verdict) -> (&'static str, String) {
    match verdict {
        Verdict::Pass { paths } => ("PASS", format!("(paths: {paths})")),
        Verdict::Fail { counterexample } => {
            let values: Vec<String> = counterexample
                .iter()
                .map(|(name, value)| format!("{name} = {value}"))
                .collect();
            ("FAIL", format!("Counterexample: {}", values.join(", ")))
        }
        Verdict::ReplayMismatch {
            counterexample,
            reason,
        } => {
            let values: Vec<String> = counterexample
                .iter()
                .map(|(name, value)| format!("{name} = {value}"))
                .collect();
            (
                "MISMATCH",
                format!("{}; the replay disagrees: {reason}", values.join(", ")),
            )
        }
        Verdict::Unknown { reason, query: _ } => ("UNKNOWN", reason.clone()),
        Verdict::Stuck(stuck) => {
            let reasons: Vec<String> = stuck
                .iter()
                .map(|stuck| format!("pc {}: {:?}", stuck.pc.get(), stuck.reason))
                .collect();
            ("STUCK", reasons.join("; "))
        }
        Verdict::Bounded { paths, limits } => (
            "BOUNDED",
            format!("(paths: {paths}; {})", limits_text(limits)),
        ),
        Verdict::RevertAll { limits } if limits.is_empty() => {
            ("REVERT_ALL", String::from("every path reverted"))
        }
        Verdict::RevertAll { limits } => (
            "REVERT_ALL",
            format!("every path reverted; {}", limits_text(limits)),
        ),
        Verdict::Vacuous { limits } if limits.is_empty() => (
            "VACUOUS",
            String::from("no input reaches the end of any path"),
        ),
        Verdict::Vacuous { limits } => (
            "VACUOUS",
            format!(
                "no input reaches the end of any path; {}",
                limits_text(limits)
            ),
        ),
        Verdict::Error(reason) => ("ERROR", reason.clone()),
        Verdict::NoFailure {
            calls,
            states,
            seed,
        } => (
            "NO_FAILURE",
            format!("(no failure in {calls} calls, {states} states kept, seed {seed})"),
        ),
        Verdict::NotFound { rounds, left } => (
            "NOT_FOUND",
            format!("no failure in {rounds} rounds, which proves nothing: {left}"),
        ),
        Verdict::Rounding { above, below } => {
            let way = |rounded: &Option<Rounded>, word: &str| match rounded {
                Some(rounded) => format!("up to {} {word}", rounded.error.trim_start_matches('-')),
                None => format!("never {word}"),
            };
            (
                "ROUNDING",
                format!(
                    "{}, {} the exact value",
                    way(above, "above"),
                    way(below, "below")
                ),
            )
        }
        Verdict::Max { value, open, .. } => (
            "MAX",
            match open {
                None => format!("{value}, the largest: no path returns more"),
                Some(reason) => format!("{value}, the largest found; not proven: {reason}"),
            },
        ),
    }
}

/// What [`Limit::Forgery`] says.
const NO_FORGERY: &str = "assumed no signature of an address that signed nothing in the run";

/// The limits, each kind once, in the order the verdict lists them.
fn limits_text(limits: &[Limit]) -> String {
    let mut loops = Vec::new();
    let mut gas = Vec::new();
    let mut preimages = Vec::new();
    let mut harness = Vec::new();
    let mut lengths = Vec::new();
    let mut parts = Vec::new();
    for limit in limits {
        match limit {
            Limit::Loop(pc) => loops.push(pc.get().to_string()),
            Limit::CallGas(pc) => gas.push(pc.get().to_string()),
            Limit::Preimage(pc) => preimages.push(pc.get().to_string()),
            Limit::HarnessReentry(pc) => harness.push(pc.get().to_string()),
            Limit::Lengths(name, candidates) => {
                let candidates: Vec<String> = candidates.iter().map(ToString::to_string).collect();
                lengths.push(format!("{name} in {{{}}}", candidates.join(",")));
            }
            Limit::Reentry(depth) => parts.push(format!(
                "svm.executeFromHere only {depth} deep (--reentry-depth)"
            )),
            Limit::Hunt => parts.push(String::from("left paths or states out")),
            Limit::ForkStorage => parts.push(String::from(
                "only states inputs reach on the fork's real storage",
            )),
            Limit::Forgery => parts.push(String::from(NO_FORGERY)),
            Limit::Depth(depth) => parts.push(format!("only sequences of up to {depth} calls")),
        }
    }
    if !lengths.is_empty() {
        parts.insert(0, format!("only lengths {}", lengths.join(", ")));
    }
    if !harness.is_empty() {
        parts.insert(
            0,
            format!(
                "assumed the call at pc {} to a symbolic address didn't re-enter the test's \
                 own tests or setup hooks",
                harness.join(", ")
            ),
        );
    }
    if !preimages.is_empty() {
        parts.insert(
            0,
            format!(
                "assumed no input hashes to the constant compared at pc {} \
                 (--allow-chosen-preimages)",
                preimages.join(", ")
            ),
        );
    }
    if !gas.is_empty() {
        parts.insert(
            0,
            format!(
                "assumed the call at pc {} gave its callee enough gas",
                gas.join(", ")
            ),
        );
    }
    if !loops.is_empty() {
        parts.insert(
            0,
            format!("cut at the loop bound at pc {}", loops.join(", ")),
        );
    }
    parts.join("; ")
}

/// How long the solver may work on each final query, in milliseconds.
pub const SOLVER_TIME_LIMIT_MS: u64 = 60_000;

/// How long a final query's solver runs before cuts start beside it, and the integer race on a
/// query with no nonlinear operation. Most queries are answered sooner, and cuts cost a Z3
/// context per check.
const CUTS_GRACE: Duration = Duration::from_secs(1);

/// How long a query with a nonlinear operation has its solver alone before the integer race
/// starts. Products and quotients of unknowns are what the race answers in milliseconds and
/// bit-blasting may not at all: over 0.1 s, overflow-bench and forge's arithmetic proofs took
/// 22.2 s where they took 44.0 s over 1 s, and starting at once gained 3 s more. The other
/// queries keep the longer grace: with no graces at all, an EIP-712 vault's went from 8.5 s to
/// 47 s, as the race and cuts took the cores the solvers ran on.
const NONLINEAR_RACE_GRACE: Duration = Duration::from_millis(100);

/// How long the solver works on a query of `class` before the integer race starts beside it.
fn race_grace(class: QueryClass) -> Duration {
    if class.nonlinear {
        NONLINEAR_RACE_GRACE
    } else {
        CUTS_GRACE
    }
}

/// How long the integer race may run on after the solver answers `unknown` on a query solved
/// ahead. Its work budget ends it within seconds on the queries measured, but one nlsat step can
/// run for minutes uncounted (resultants over 256-bit coefficients on Solady's square root).
const RACE_AFTER_UNKNOWN: Duration = Duration::from_secs(20);

impl Default for Options {
    fn default() -> Self {
        Self {
            config: Config {
                // forge lifts EIP-170's limit in tests.
                code_size_limit: usize::MAX,
                memory_limit: MemSize::new(MEMORY_LIMIT),
                // halmos's default, which our BOUNDED verdict makes safe to keep low.
                loop_bound: Some(2),
                // forge's default; a project's `isolate` setting replaces it.
                isolate: true,
                ..Config::default()
            },
            // halmos's default for assertion queries. A query that runs out of time gets
            // UNKNOWN, so near the limit the verdict depends on the machine's load. Any
            // solver's `sat` decides: `--solver-race-deterministic` waits for Bitwuzla's.
            solver: Solver::default()
                .with_time_limit_ms(SOLVER_TIME_LIMIT_MS)
                .with_race_fastest(true),
            panic_codes: PanicCodes::default(),
            fork: None,
            lengths: abi::Lengths::default(),
            command_line: Overrides::default(),
            env: Vars::new(),
            // halmos's default.
            invariant_depth: 2,
            invariant_max_states: 4096,
            refinements: 8,
            early_exit: false,
            early_exit_fastest: false,
            hunt: None,
            round: None,
            hunt_workers: 1,
            hunt_memory: u64::MAX,
            offered: hunt::Offered::default(),
            deterministic: false,
            profit: false,
            profit_threshold: U256::ZERO,
            profit_max: false,
            merge_siblings: true,
            concrete_first: false,
            sample: 0,
            // Enough for the bisection on paths the branch checker settles; a test whose
            // paths are slow to explore reports its draws' value after it.
            optimize_time: Duration::from_secs(120),
            replay_hook: None,
            dataflow: None,
            match_test: None,
            chimera: None,
            delays: None,
            profile: String::from("default"),
            verbosity: 0,
        }
    }
}

/// One test's result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// No path fails, none is stuck, at least one returns, and no limit left inputs out:
    /// the test holds under the model for every input.
    Pass { paths: usize },
    /// A path fails for these arguments, by name and as Solidity would write them, and
    /// the replay on the concrete interpreter fails the same way with them.
    Fail {
        counterexample: Vec<(String, String)>,
    },
    /// The engine found a failing path, but the replay doesn't fail with its inputs: it ran out
    /// of gas, which the engine doesn't model, or met a cheat it doesn't run or a failed fork
    /// fetch, or it is an engine modelling bug.
    ReplayMismatch {
        counterexample: Vec<(String, String)>,
        reason: String,
    },
    /// A path the solver couldn't decide, with the query it was sent, empty if none was; or,
    /// without a query, an `optimize…` or `rounding…` test whose search found no value and left
    /// inputs out.
    Unknown { reason: String, query: String },
    /// Some path couldn't be followed to its end, so the test is incomplete.
    Stuck(Vec<Stuck>),
    /// No path fails and none is stuck, but the run's limits left inputs out: it holds
    /// only for the inputs within them.
    Bounded { paths: usize, limits: Vec<Limit> },
    /// Every path that ran reverted, so no input within the limits, if there are any, passes
    /// the test either.
    RevertAll { limits: Vec<Limit> },
    /// No input, or none within the limits if there are any, reaches the end of any path:
    /// `vm.assume` ruled them all out, or the paths left can't be reached. The test checked
    /// nothing.
    Vacuous { limits: Vec<Limit> },
    /// The test couldn't run: its arguments, the deployment or `setUp` failed.
    Error(String),
    /// The fuzzer made this many calls from this seed, keeping this many states to start
    /// calls from (the setUp state among them), and none failed the invariant. It proves nothing, and bounds
    /// nothing, about the calls it didn't make.
    NoFailure {
        calls: u64,
        states: usize,
        seed: u64,
    },
    /// `--hunt` found no failure in this many rounds, and what it knows it left out. It proves
    /// nothing.
    NotFound { rounds: u32, left: String },
    /// An `optimize…` test's largest return value found, and the inputs that return it,
    /// replayed. With `open: None` it is the largest any input returns: every path was
    /// bounded by it. Otherwise why it may not be.
    Max {
        value: alloy_primitives::I256,
        inputs: Vec<(String, String)>,
        open: Option<String>,
    },
    /// A `rounding…` test's largest errors found, the value it returns minus the exact
    /// value of its arithmetic: the most it returns above the exact value and the most
    /// below, `None` where no run did. Measured, not proven.
    Rounding {
        above: Option<Rounded>,
        below: Option<Rounded>,
    },
}

/// One way's largest rounding error found, each number in decimal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rounded {
    /// The value returned minus the exact value.
    pub error: String,
    pub returned: String,
    pub exact: String,
    pub inputs: Vec<(String, String)>,
}

/// A limit a test held only within. `limits_text` has the order verdicts list them in.
///
/// Every other bound either ends the test with a verdict of its own or leaves no behaviour
/// out. The step, path and state caps, and sizes the engine can't bound, are STUCK. More
/// length combinations than `max_combinations`, or types nested deeper than
/// [`abi::MAX_DEPTH`], are an ERROR, or STUCK inside `createCalldata`. The memory cap is
/// where forge's gas runs out ([`MEMORY_LIMIT`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Paths were cut at the loop bound, in the loop whose `JUMPI` is here: inputs that
    /// need more iterations weren't checked.
    Loop(Pc),
    /// A dynamic argument, or a parameter of a call `createCalldata` or an invariant's
    /// target offered, took only these lengths.
    Lengths(String, Vec<usize>),
    /// An invariant was checked after every sequence of up to this many calls, and longer
    /// ones could reach states not yet seen.
    Depth(usize),
    /// An `svm.executeFromHere` this many calls of it deep returned at once: calls from
    /// deeper inside the callbacks weren't explored.
    Reentry(u32),
    /// The call here named how much gas its callee got, and the callee ran as if that were
    /// enough: gas isn't modelled, so inputs that run it out weren't told apart.
    CallGas(Pc),
    /// The comparison here took a hash of an input that isn't concrete as unequal to a
    /// constant no input the run knew hashes to: an input that does wasn't searched for
    /// (`--allow-chosen-preimages` lets the solver choose one).
    Preimage(Pc),
    /// A query took any signature of an address nobody in the run signed for as a forgery:
    /// one published elsewhere, such as a permit on a forked chain, wasn't searched for.
    Forgery,
    /// The call here, to a symbolic address that may be the test contract or from another
    /// contract to the test itself, was cut where it calls one of the test's own tests or setup
    /// hooks: a deployed protocol never calls them, so re-entering them wasn't explored.
    HarnessReentry(Pc),
    /// An invariant search over a fork dropped states that only storage the fork doesn't
    /// hold reaches: their inputs, run on the fork's real slots, don't satisfy their
    /// constraints. A state that some other input reaches through the chain's storage
    /// wasn't searched from.
    ForkStorage,
    /// `--hunt` left paths or states out: it looks for a failure and proves nothing.
    Hunt,
}

/// The limits, each once: loops by pc, then calls given gas, comparisons assuming no preimage
/// and calls cut at the harness, each by pc, then forgeries, then lengths in the order the
/// arguments came, each name once, then the reentry bound, the fork's storage, the hunt and
/// the depth.
pub(crate) fn ordered(limits: impl IntoIterator<Item = Limit>) -> Vec<Limit> {
    let (mut loops, mut gas, mut preimages, mut lengths, mut depth, mut reentry) = (
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        Vec::new(),
        None,
        None,
    );
    let mut harness = BTreeSet::new();
    let mut fork_storage = false;
    let mut hunted = false;
    let mut forgery = false;
    for limit in limits {
        match limit {
            Limit::Loop(pc) => {
                loops.insert(pc);
            }
            Limit::CallGas(pc) => {
                gas.insert(pc);
            }
            Limit::Preimage(pc) => {
                preimages.insert(pc);
            }
            Limit::HarnessReentry(pc) => {
                harness.insert(pc);
            }
            Limit::Lengths(name, candidates) => {
                if !lengths.iter().any(|(seen, _)| *seen == name) {
                    lengths.push((name, candidates));
                }
            }
            Limit::Depth(at) => depth = Some(at),
            Limit::Reentry(at) => reentry = Some(at),
            Limit::ForkStorage => fork_storage = true,
            Limit::Hunt => hunted = true,
            Limit::Forgery => forgery = true,
        }
    }
    loops
        .into_iter()
        .map(Limit::Loop)
        .chain(gas.into_iter().map(Limit::CallGas))
        .chain(preimages.into_iter().map(Limit::Preimage))
        .chain(harness.into_iter().map(Limit::HarnessReentry))
        .chain(forgery.then_some(Limit::Forgery))
        .chain(
            lengths
                .into_iter()
                .map(|(name, candidates)| Limit::Lengths(name, candidates)),
        )
        .chain(reentry.map(Limit::Reentry))
        .chain(fork_storage.then_some(Limit::ForkStorage))
        .chain(hunted.then_some(Limit::Hunt))
        .chain(depth.map(Limit::Depth))
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestResult {
    /// The function's signature, `check_x(uint256)`.
    pub signature: String,
    pub verdict: Verdict,
    /// For an invariant, how many distinct states each depth reached, from setUp's on:
    /// what its PASS covers. For an invariant that failed, the levels searched until it
    /// did. Empty for a check test.
    pub states: Vec<usize>,
    /// For an invariant, how many of those states a witness shows it reverting on. A revert
    /// doesn't fail an invariant, so this is how a PASS shows one. 0 for a check test.
    pub reverted_on: usize,
    /// For an invariant, how many of those states a witness shows a `vm.assume` in it
    /// excluding: states it never checked. 0 for a check test.
    pub assumed_away_on: usize,
    /// For an invariant whose depth a confirmed failure stopped building under
    /// `--early-exit`, that depth: its count in `states` is partial, so it compares only
    /// with counts from other early-exit runs. An invariant without the flag can have one
    /// too, when a target call's failure, which fails every invariant, stopped the depth.
    pub partial_depth: Option<usize>,
    /// Whether the verdict is the one `--early-exit-fastest` found first, so it, the
    /// counterexample and the counts may differ between runs; or, without
    /// `--solver-race-deterministic`, a failure whose counterexample may.
    pub first_to_finish: bool,
    /// For a FAIL or MISMATCH, the rival solver whose model it is: Bitwuzla reached
    /// its limit on that query.
    pub model_from: Option<SolverKind>,
    /// For an invariant outside Chimera mode, whether its calls came from the default
    /// senders, as the test names none with `targetSender`; halmos would use any sender.
    pub default_senders: bool,
    /// For an invariant whose calls wait delays, the maximum the fuzzer or forge settings
    /// give them, seconds and blocks, which the search doesn't apply.
    pub uncapped: Option<(u64, u64)>,
    /// For a fuzzer's FAIL, its calls as `--repro` writes them for `forge test`.
    pub repro: Option<crate::repro::Repro>,
}

/// Supplies `vm.deployCode` and `vm.getCode` with creation code from the artifacts, and
/// `svm.createCalldata` with calls encoded as the test's arguments are, with its lengths.
struct Artifacts<'a> {
    index: &'a Index,
    /// For [`ouroboros_evm::Host::model`].
    solver: &'a Solver,
    lengths: &'a abi::Lengths,
    env: &'a Vars,
    /// The lengths of every call `createCalldata` offered, on any path: a limit whatever
    /// the paths through each call did, since other lengths weren't explored.
    offered: RefCell<Vec<Limit>>,
    /// In an invariant search, its senders: `executeFromHere` then draws address
    /// arguments from the [`harness::AddressPool`], as the target calls do.
    senders: RefCell<Option<Vec<Address>>>,
    /// In a hunt, the functions `createCalldata` also puts calls of in `bytes` arguments.
    inner: Vec<Function>,
    /// [`ouroboros_evm::Host::fork`].
    fork: Option<&'a Arc<ouroboros_fork::Fork>>,
    /// [`ouroboros_evm::Host::harness`]: the test contract and its reserved selectors.
    harness: Option<(Address, Vec<[u8; 4]>)>,
}

impl<'a> Artifacts<'a> {
    fn new(index: &'a Index, solver: &'a Solver, lengths: &'a abi::Lengths, env: &'a Vars) -> Self {
        Self {
            index,
            solver,
            lengths,
            env,
            offered: RefCell::new(Vec::new()),
            senders: RefCell::new(None),
            inner: Vec::new(),
            fork: None,
            harness: None,
        }
    }

    fn with_fork(self, fork: Option<&'a Arc<ouroboros_fork::Fork>>) -> Self {
        Self { fork, ..self }
    }

    /// The test contract at `address`, whose reserved functions ([`harness::is_reserved`])
    /// a call to a symbolic address, or by another contract, is taken not to re-enter.
    fn with_harness(self, address: Address, artifact: &Artifact) -> Self {
        let reserved = artifact
            .abi
            .functions()
            .filter(|function| harness::is_reserved(function))
            .map(|function| function.selector().0)
            .collect();
        Self {
            harness: Some((address, reserved)),
            ..self
        }
    }

    /// For a hunt from `starts`: the functions that take a list or bytes of every contract there
    /// but the test contract, view ones left out. Free bytes hold a call of any other as well.
    fn with_inner(self, starts: &[State], test: Address, options: &Options) -> Self {
        // A growing round needs its few steps to be ones that act: a call inside bytes that
        // nobody runs is the same step as the call around it.
        if options.hunt.is_none() || options.round.as_ref().is_some_and(|round| round.grows) {
            return self;
        }
        let mut inner: BTreeMap<[u8; 4], Function> = BTreeMap::new();
        for (address, code) in starts.iter().flat_map(State::accounts) {
            if address == test || code.is_empty() {
                continue;
            }
            for artifact in self.index.deployed_as(code) {
                for function in artifact.abi.functions() {
                    let view = matches!(
                        function.state_mutability,
                        StateMutability::View | StateMutability::Pure
                    );
                    if !view && abi::is_dynamic(function) {
                        (inner.entry(function.selector().0)).or_insert_with(|| function.clone());
                    }
                }
            }
        }
        Self {
            inner: inner.into_values().collect(),
            ..self
        }
    }

    fn draw_addresses(&self, senders: Vec<Address>) {
        *self.senders.borrow_mut() = Some(senders);
    }

    fn offered(&self) -> Vec<Limit> {
        self.offered.borrow().clone()
    }
}

impl ouroboros_evm::Host for Artifacts<'_> {
    fn fork(&self) -> Option<&Arc<ouroboros_fork::Fork>> {
        self.fork
    }

    fn harness(&self) -> Option<(Address, &[[u8; 4]])> {
        self.harness
            .as_ref()
            .map(|(address, reserved)| (*address, reserved.as_slice()))
    }

    fn model(&self, pool: &mut ExprPool, constraints: &[ExprId]) -> ouroboros_evm::Solved {
        let mut query = pool.bool_const(true);
        for &constraint in constraints {
            query = sorted(pool.and(query, constraint));
        }
        let pool: &ExprPool = pool;
        let mut bounds = Bounds::new(pool, constraints);
        let Ok(script) = print_bounded(pool, query, &mut |id| bounds.upper(pool, id)) else {
            return ouroboros_evm::Solved::Unknown;
        };
        let verdict = self.solver.check(pool, &script);
        if diagnose::enabled() {
            let answer = match &verdict {
                Ok(SolverVerdict::Sat(_)) => String::from("sat"),
                Ok(SolverVerdict::SatAbstracted(_)) => String::from("sat-abstracted"),
                Ok(SolverVerdict::Unsat) => String::from("unsat"),
                Ok(SolverVerdict::Unknown { reason }) => format!("unknown: {reason}"),
                Err(error) => format!("error: {error}"),
            };
            diagnose::event("model", &[&query_hash(script.text()), &answer]);
        }
        // Only a guess at a value to try first, so an abstraction's model does too.
        match verdict {
            Ok(SolverVerdict::Sat(model) | SolverVerdict::SatAbstracted(model)) => {
                ouroboros_evm::Solved::Model(model)
            }
            Ok(SolverVerdict::Unsat) => ouroboros_evm::Solved::Unreachable,
            Ok(SolverVerdict::Unknown { reason: _ }) | Err(_) => ouroboros_evm::Solved::Unknown,
        }
    }

    fn artifact(&self, id: &str) -> Option<Vec<u8>> {
        self.index.creation_code(id)
    }

    fn calldata(
        &self,
        pool: &mut ExprPool,
        target: &CalldataTarget,
        include_view: bool,
        prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        // Kept alive for the `&recovered` borrow below; only the no-artifact arm assigns it.
        let recovered;
        let (abi, contract, source): (&JsonAbi, &str, Source) = match target {
            CalldataTarget::Code(code) | CalldataTarget::Handler { code, .. } => {
                let found: Vec<&Artifact> = self.index.deployed_as(code).collect();
                match found[..] {
                    [] => {
                        // No project artifact carries this deployed code, as for a forked or
                        // `vm.etch`ed contract. Recover an ABI from the bytecode with evmole,
                        // the same path `--target` takes, so `createCalldata` works on
                        // unverified code instead of sticking here.
                        recovered = crate::bytecode::recover(code);
                        (&recovered, "<recovered>", Source::Recovered)
                    }
                    [first, ref rest @ ..] if rest.iter().all(|other| other.abi == first.abi) => {
                        (&first.abi, first.name.as_str(), Source::Compiled)
                    }
                    [..] => {
                        return Err(String::from(
                            "artifacts with different ABIs have the code at the address",
                        ));
                    }
                }
            }
            CalldataTarget::Name { file, contract } => {
                let id = file
                    .as_ref()
                    .map_or_else(|| contract.clone(), |file| format!("{file}:{contract}"));
                let found: Vec<&Artifact> = self.index.matching(&id).collect();
                match found[..] {
                    [artifact] => (&artifact.abi, artifact.name.as_str(), Source::Compiled),
                    [] => return Err(format!("no artifact is named `{id}`")),
                    [..] => return Err(format!("several artifacts are named `{id}`")),
                }
            }
        };
        let offer = match target {
            CalldataTarget::Handler {
                accounts, labels, ..
            } => For::Handler(self.senders.borrow().as_ref().map(|senders| {
                harness::AddressPool::new(senders, accounts.iter().copied(), labels.iter().copied())
            })),
            CalldataTarget::Code(_) | CalldataTarget::Name { .. } => For::CreateCalldata,
        };
        let (mut choices, limits) = calldata_choices(
            pool,
            (abi, source),
            contract,
            self.lengths,
            include_view,
            offer,
            prefix,
        )?;
        self.offered.borrow_mut().extend(limits);
        if !self.inner.is_empty() && !matches!(target, CalldataTarget::Handler { .. }) {
            for function in abi.functions() {
                let view = matches!(
                    function.state_mutability,
                    StateMutability::View | StateMutability::Pure
                );
                if view && !include_view {
                    continue;
                }
                let prefix = format!("{prefix}nested_");
                let calls = abi::nested(pool, function, &self.inner, self.lengths, &prefix)
                    .map_err(|error| format!("{}: {error}", function.signature()))?;
                choices.extend(calls.into_iter().map(|(inside, bytes)| CalldataChoice {
                    signature: format!("{} of {inside}", function.signature()).into(),
                    bytes: bytes.into(),
                    condition: None,
                }));
            }
        }
        Ok(choices)
    }

    fn cheat(&self, selector: [u8; 4], args: &[u8]) -> Option<Result<Vec<u8>, Vec<u8>>> {
        env::host_cheat(self.env, self.index.root(), selector, args)
    }

    fn runs_cheat(&self, selector: [u8; 4]) -> bool {
        env::is_host_cheat(selector)
    }

    fn env_or(&self, selector: [u8; 4], args: &[u8]) -> Option<EnvOr> {
        env::env_or(self.env, selector, args)
    }
}

/// Whom [`calldata_choices`] makes calls for.
enum For {
    CreateCalldata,
    /// `executeFromHere`, whose address arguments are drawn from the pool, if it has one.
    Handler(Option<harness::AddressPool>),
}

/// Where the ABI [`calldata_choices`] offers calls from came from.
#[derive(Clone, Copy)]
enum Source {
    /// A project artifact's: a compiler wrote it, so code it declares no `fallback` or
    /// `receive` for reverts on calldata that names none of its functions.
    Compiled,
    /// Recovered from the bytecode, which leaves out any `fallback` or `receive`.
    Recovered,
}

/// Every call of `abi`'s functions, view and pure ones only if `include_view`, then its
/// `receive` and `fallback`, and the lengths they leave out, named after `contract`. A
/// recovered ABI is offered both, as the code may have either. `receive`, or a fallback
/// without one, gets empty calldata. The fallback gets a symbolic 4-byte selector that is
/// none of the functions', followed by each of the `bytes` lengths in free bytes: calls with
/// other lengths are left out, as lengths are elsewhere. For a `handler` that
/// `executeFromHere` runs, only the functions an invariant search would call on a test
/// contract, with no `receive` or `fallback`: a callback that runs the cheat is one of those.
fn calldata_choices(
    pool: &mut ExprPool,
    (abi, source): (&JsonAbi, Source),
    contract: &str,
    lengths: &abi::Lengths,
    include_view: bool,
    offer: For,
    prefix: &str,
) -> Result<(Vec<CalldataChoice>, Vec<Limit>), String> {
    let (handler, addresses) = match offer {
        For::CreateCalldata => (false, None),
        For::Handler(addresses) => (true, addresses),
    };
    let cheat = if handler {
        "executeFromHere"
    } else {
        "createCalldata"
    };
    // The test's own names needn't be the target's.
    let lengths = abi::Lengths {
        required: BTreeSet::new(),
        ..lengths.clone()
    };
    let mut choices = Vec::new();
    let mut limits = Vec::new();
    for function in abi.functions() {
        if !include_view
            && matches!(
                function.state_mutability,
                StateMutability::View | StateMutability::Pure
            )
        {
            continue;
        }
        if handler && harness::is_reserved(function) {
            continue;
        }
        let signature = function.signature();
        let calls = abi::calldata_named(pool, function, &lengths, prefix)
            .map_err(|error| format!("{signature}: {error}"))?;
        limits.extend(calls.lengths.into_iter().map(|(param, candidates)| {
            Limit::Lengths(
                format!("{cheat} {contract}.{}.{param}", function.name),
                candidates,
            )
        }));
        for call in calls.calls {
            let condition = addresses
                .as_ref()
                .and_then(|addresses| addresses.condition(pool, &call.args));
            choices.push(CalldataChoice {
                signature: signature.as_str().into(),
                bytes: call.calldata.into(),
                condition,
            });
        }
    }
    if handler {
        return Ok((choices, limits));
    }
    let recovered = matches!(source, Source::Recovered);
    let fallback = recovered || abi.fallback.is_some();
    if recovered || abi.receive.is_some() || fallback {
        let signature = if abi.receive.is_some() || recovered {
            "receive()"
        } else {
            "fallback()"
        };
        choices.push(CalldataChoice {
            signature: signature.into(),
            bytes: [].into(),
            condition: None,
        });
    }
    if fallback {
        let selector: [ExprId; 4] = std::array::from_fn(|byte| {
            pool.fresh_var(
                &format!("{prefix}fallback_selector_{byte}"),
                Sort::BitVec(Width::BYTE),
            )
        });
        let joined = concat_bytes(pool, selector);
        let mut condition = None;
        for function in abi.functions() {
            let other = abi::real_selector(function)
                .map(|byte| sorted(pool.bv_const(U256::from(byte), Width::BYTE)));
            let other = concat_bytes(pool, other);
            let same = sorted(pool.eq(joined, other));
            let differs = sorted(pool.not(same));
            condition = Some(match condition {
                Some(earlier) => sorted(pool.and(earlier, differs)),
                None => differs,
            });
        }
        let mut tried = Vec::new();
        for &length in &lengths.bytes {
            let mut bytes = selector.map(Byte::Symbolic).to_vec();
            bytes.extend((0..length).map(|at| {
                Byte::Symbolic(pool.fresh_var(
                    &format!("{prefix}fallback_{length}_{at}"),
                    Sort::BitVec(Width::BYTE),
                ))
            }));
            tried.push(bytes.len());
            choices.push(CalldataChoice {
                signature: "fallback()".into(),
                bytes: bytes.into(),
                condition,
            });
        }
        limits.push(Limit::Lengths(
            format!("{cheat} {contract}.fallback calldata"),
            tried,
        ));
    }
    Ok((choices, limits))
}

/// What `path`, from its `from`th created value on, assumed: calls that named their
/// callee's gas and ran it as if that were enough, and comparisons that took a hash as
/// unequal to a constant without searching for a preimage.
pub(crate) fn assumed(path: &Path, from: usize) -> impl Iterator<Item = Limit> + '_ {
    path.state
        .created()
        .iter()
        .skip(from)
        .filter_map(|created| match created {
            &ouroboros_evm::Created::GasAssumed(pc) => Some(Limit::CallGas(pc)),
            &ouroboros_evm::Created::PreimageAssumed(pc) => Some(Limit::Preimage(pc)),
            ouroboros_evm::Created::Var(_)
            | ouroboros_evm::Created::Bytes { .. }
            | ouroboros_evm::Created::Calldata { .. }
            | ouroboros_evm::Created::Storage { .. }
            | ouroboros_evm::Created::Random { .. }
            | ouroboros_evm::Created::StorageSnapshot(_)
            | ouroboros_evm::Created::StateSnapshot(_)
            | ouroboros_evm::Created::ArbitraryStorage { .. }
            | ouroboros_evm::Created::Reentry { .. } => None,
        })
}

/// [`assumed`], and the reentry bound `depth` if an `svm.executeFromHere` met it: what `path`
/// left out from its `from`th created value on, however it ended.
fn left_out(path: &Path, from: usize, depth: u32) -> impl Iterator<Item = Limit> + '_ {
    let bounded = reentry_bounded(path, from).then_some(Limit::Reentry(depth));
    assumed(path, from).chain(bounded)
}

/// Whether an `svm.executeFromHere` on `path` returned at once at the reentry bound, which
/// limits the verdict however the path ended. Only what it created after the first `from`
/// counts.
pub(crate) fn reentry_bounded(path: &Path, from: usize) -> bool {
    path.state.created().iter().skip(from).any(|created| {
        matches!(
            created,
            ouroboros_evm::Created::Reentry { bounded: true, .. }
        )
    })
}

/// Whether `artifact` is a test contract: code to deploy, linked or not, and a check or
/// invariant function, or a `setUp()` and a `--profit` tag on the contract. Abstract contracts and
/// interfaces have none. One whose libraries can't be linked is a test contract all the same, whose
/// tests are an ERROR. A repro isn't, though it can inherit one.
pub fn is_test_contract(artifact: &Artifact) -> bool {
    !is_repro(artifact)
        && artifact
            .bytecode
            .as_ref()
            .is_none_or(|code| !code.is_empty())
        && (artifact
            .abi
            .functions()
            .any(|function| is_check(function) || harness::is_invariant(function))
            || (has_set_up(artifact)
                && contract_overrides(artifact).is_ok_and(|tags| tags.profit == Some(true))))
}

/// Whether `artifact` has a `setUp()`, which a `--profit` search starts from.
fn has_set_up(artifact: &Artifact) -> bool {
    artifact
        .abi
        .function("setUp")
        .is_some_and(|overloads| overloads.iter().any(|f| f.inputs.is_empty()))
}

/// Whether `function` is a stateless test: by the names forge gives symbolic tests, `check…`
/// or `prove…`, with or without an underscore, or an `optimize…` or `rounding…` test.
fn is_check(function: &Function) -> bool {
    function.name.starts_with("check")
        || function.name.starts_with("prove")
        || optimize::is_optimize(function)
        || rounding::is_rounding(function)
}

/// Whether `artifact` has stateless tests: `check…`, `prove…`, `optimize…` or `rounding…`
/// functions.
pub fn has_checks(artifact: &Artifact) -> bool {
    artifact.abi.functions().any(is_check)
}

/// Whether `artifact` is a test contract with a test that `options` selects.
pub fn runs_tests(artifact: &Artifact, options: &Options) -> bool {
    let selected = is_test_contract(artifact)
        && artifact.abi.functions().any(|function| {
            (is_check(function) || harness::is_invariant(function)) && options.selects(function)
        });
    // `profit()` runs on any contract with a `setUp()` that asks for it, if selected.
    selected
        || (!is_repro(artifact)
            && has_set_up(artifact)
            && Function::parse("profit()").is_ok_and(|profit| options.selects(&profit))
            && test_options(artifact, options, "setUp()").is_ok_and(|options| options.profit))
}

/// The world forge starts a test in: the sender with all the wei there is, as forge gives
/// it for the deployment, the test contract's address already funded, and the cheat
/// addresses with one byte of code, as forge gives them, so
/// Solidity's check that a callee has code passes, and forge's [`system_accounts`], or in
/// Chimera mode the fuzzers'. The block starts where forge's does, or the Chimera fuzzer's,
/// or at the fork's block.
fn genesis(
    pool: &mut ExprPool,
    chimera: Option<&Chimera>,
    fork: Option<&ouroboros_fork::Fork>,
) -> State {
    let start = chimera.map_or(StartBlock::FORGE, |chimera| chimera.start);
    let cheats = |address| {
        let account = Account {
            code: vec![0x00],
            storage: InitialStorage::Concrete(BTreeMap::new()),
            balance: Input::Concrete(U256::ZERO),
            nonce: 0,
        };
        (address, account)
    };
    let env = Env {
        address: SENDER,
        caller: Input::Concrete(SENDER),
        origin: Input::Concrete(SENDER),
        callvalue: Input::Concrete(U256::ZERO),
        calldata: Calldata::Concrete(Vec::new()),
        coinbase: Input::Concrete(Address::ZERO),
        timestamp: Input::Concrete(start.timestamp),
        number: start.number,
        gaslimit: U256::from(GAS_LIMIT),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::MAX),
        nonce: 1,
        accounts: BTreeMap::from([
            cheats(CHEATCODES),
            cheats(SVM),
            (
                TEST_CONTRACT,
                Account {
                    code: Vec::new(),
                    storage: InitialStorage::Concrete(BTreeMap::new()),
                    balance: Input::Concrete(INITIAL_BALANCE),
                    nonce: 0,
                },
            ),
        ]),
        ..Env::default()
    };
    let mut env = env;
    // The fork's block, but forge's gas limit and base fee, as the replay keeps them.
    if let Some(fork) = fork {
        let block = fork.block();
        env.number = U256::from(block.number);
        env.timestamp = Input::Concrete(block.timestamp);
        env.coinbase = Input::Concrete(block.coinbase);
        env.prevrandao = block.prevrandao.into();
        env.chainid = U256::from(block.chain_id);
    }
    for system in system_accounts(chimera.is_some()) {
        let account = Account {
            code: system.code.to_vec(),
            storage: InitialStorage::Concrete(system.storage),
            balance: Input::Concrete(U256::ZERO),
            nonce: system.nonce,
        };
        env.accounts.insert(system.address, account);
    }
    State::new(pool, &Program::decode(&[]), &env)
}

fn from_sender(to: To) -> TxInput {
    TxInput {
        caller: Input::Concrete(SENDER),
        origin: Input::Concrete(SENDER),
        callvalue: Input::Concrete(U256::ZERO),
        gasprice: U256::ZERO,
        to,
    }
}

/// The states a transaction's successful paths leave, or why there are none.
fn successes(exploration: Exploration, what: &str) -> Result<Vec<State>, String> {
    let mut states = Vec::new();
    for path in exploration.paths {
        match path.outcome {
            Outcome::Halted(Halt::Stop | Halt::Return(_)) => states.push(path.state),
            Outcome::Stuck(stuck) => {
                return Err(format!(
                    "{what} is stuck at pc {}: {:?}",
                    stuck.pc.get(),
                    stuck.reason
                ));
            }
            Outcome::AssertionFailed { pc } => {
                return Err(format!("{what} failed an assertion at pc {}", pc.get()));
            }
            Outcome::Halted(_) | Outcome::AssumedAway => {}
        }
    }
    if states.is_empty() {
        return Err(format!("{what} reverted on every path"));
    }
    Ok(states)
}

/// Runs every check function of the test contract `artifact`, in ABI order, then its
/// invariants. An error means the solver itself failed, which stops the whole run.
pub fn run_contract(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &Artifact,
    options: &Options,
) -> Result<Vec<TestResult>, SolverError> {
    let mut results = Vec::new();
    run_contract_reporting(pool, index, artifact, options, &mut |result, _| {
        results.push(result);
    })?;
    Ok(results)
}

/// The source of an artifact [`target_artifact`] makes, which no project file has.
pub(crate) const TARGET_SOURCE: &str = "<target>";

/// A synthetic artifact for a deployed contract known only by its address, code and ABI: the
/// `--target` run path, where there is no project to build. Its `deployed` is the fork's own
/// code, so [`Index::deployed_as`] matches it and the search picks the address as a target.
pub(crate) fn target_artifact(name: String, code: Vec<u8>, abi: JsonAbi) -> Artifact {
    Artifact {
        source: String::from(TARGET_SOURCE),
        name,
        abi,
        // Never deployed by the run: a non-`None`, empty creation code, as an already-deployed
        // contract has.
        bytecode: Some(Vec::new()),
        deployed: Some(code),
        immutables: Vec::new(),
        natspec: Natspec::default(),
        source_id: None,
        source_map: None,
        functions: Vec::new(),
        literals: Vec::new(),
        numbers: Vec::new(),
        project: Arc::new(Project::default()),
        unlinked: None,
        layout: crate::layout::Layout::default(),
    }
}

/// The setUp-less start state for a `--target` run: the genesis block over the fork, the
/// target's account loaded from the fork so the search can target it, and the attackers
/// funded as an invariant search funds its senders.
fn target_state(
    pool: &mut ExprPool,
    artifact: &Artifact,
    options: &Options,
    address: Address,
) -> Result<State, String> {
    let fork = options
        .fork
        .as_deref()
        .ok_or("--target needs a fork: pass --fork-url and --fork-block")?;
    let mut state = genesis(pool, None, Some(fork));
    if !state.load_fork_account(fork, address) {
        return Err(format!("no contract code at {address} on the fork"));
    }
    state.set_balance(SENDER, INITIAL_BALANCE);
    for (sender, balance) in balances(artifact, options) {
        state.set_balance(sender, balance);
    }
    Ok(state)
}

/// Runs the profit search (and any invariant the ABI happens to name) of the already-built
/// `index`/`artifact`/`state` of a `--target` run, reporting each result. Split from
/// [`run_target`] so a test can supply an offline fork and a known ABI instead of fetching
/// one.
pub fn run_target_reporting(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &Artifact,
    state: State,
    options: &Options,
    report: &mut dyn FnMut(TestResult, Option<Duration>),
) -> Result<(), SolverError> {
    seed_preimages(pool, index, artifact);
    let starts = Ok((TEST_CONTRACT, vec![state], Vec::new()));
    // A `--target` run's state came from the chain, by calls no other worker repeats.
    for result in hunted_invariants(pool, index, artifact, options, &starts, None)? {
        report(result, None);
    }
    Ok(())
}

/// A `--target <addr>` run: fork at the pinned block, read the address's code, and run the
/// profit search against it with the default senders as attackers, its ABI from
/// `fork_abi`.
pub fn run_target(
    pool: &mut ExprPool,
    address: Address,
    options: &Options,
    report: &mut dyn FnMut(TestResult, Option<Duration>),
) -> Result<(), SolverError> {
    let abi = (|| {
        let fork = options.fork.as_deref().ok_or_else(|| {
            String::from("--target needs a fork: pass --fork-url and --fork-block")
        })?;
        let code = fork
            .account(address)
            .map_err(|error| format!("couldn't read {address} from the fork: {error}"))?
            .code;
        if code.is_empty() {
            return Err(format!("no contract code at {address} on the fork"));
        }
        fork_abi(fork, address, &code, options)
    })();
    match abi {
        Ok(abi) => run_target_with_abi(pool, address, abi, options, report),
        Err(reason) => {
            report(target_result(reason), None);
            Ok(())
        }
    }
}

/// The ABI a contract at `address` on `fork`, with runtime `code`, is called with: for a proxy
/// whose implementation evmole finds in its code or its storage at the fork's block, the
/// implementation's, while the calls and the state stay at the proxy. The ABI is Etherscan's
/// when the contract is verified and `ETHERSCAN_API_KEY` is in `options.env`, and otherwise
/// recovered from the code with evmole. `--target` and the named targets no artifact matches
/// both take their ABI from here. `Err` carries a message for the user, never the key.
pub(crate) fn fork_abi(
    fork: &ouroboros_fork::Fork,
    address: Address,
    code: &[u8],
    options: &Options,
) -> Result<JsonAbi, String> {
    // A proxy's calls run its implementation's code: the functions are that contract's,
    // while the calls and the state stay at the proxy.
    let (source, code) = match implementation(fork, address, code)? {
        Some((implementation, code)) => {
            if options.verbosity >= 1 {
                progress::event(&format!(
                    "target {}: a proxy of {}",
                    ouroboros_evm::abi::show_address(address),
                    ouroboros_evm::abi::show_address(implementation)
                ));
            }
            (implementation, code)
        }
        None => (address, code.to_vec()),
    };
    // A verified contract's ABI from Etherscan; an unverified one's recovered from its code.
    let (abi, from) = match verified_abi(fork.block().chain_id, source, options) {
        Ok(abi) => (abi, "verified on Etherscan"),
        // With no function recovered, the target still gets a raw call.
        Err(_) => (crate::bytecode::recover(&code), "recovered from its code"),
    };
    if options.verbosity >= 1 {
        let functions = abi.functions().count();
        progress::event(&format!(
            "target {}: {functions} function{} {from}{}",
            ouroboros_evm::abi::show_address(source),
            if functions == 1 { "" } else { "s" },
            if abi.fallback.is_some() || abi.receive.is_some() {
                ", with a fallback"
            } else {
                ""
            }
        ));
    }
    Ok(abi)
}

/// The implementation a proxy at `address` with runtime `code` delegates to on `fork`, and
/// its code: the first of evmole's [`crate::bytecode::implementations`] that resolves to a
/// contract. `None` when `code` is no proxy, or no source it names holds a contract.
fn implementation(
    fork: &ouroboros_fork::Fork,
    address: Address,
    code: &[u8],
) -> Result<Option<(Address, Vec<u8>)>, String> {
    for source in crate::bytecode::implementations(code) {
        let implementation = match source {
            crate::bytecode::Implementation::At(at) => at,
            crate::bytecode::Implementation::InSlot { slot, offset, size } => {
                let word = fork
                    .slot(address, slot)
                    .map_err(|error| format!("couldn't read {address}'s slot {slot}: {error}"))?;
                let bits = usize::from(size) * 8;
                let mask = if bits >= 256 {
                    U256::MAX
                } else {
                    (U256::from(1) << bits) - U256::from(1)
                };
                let value = (word >> (usize::from(offset) * 8)) & mask;
                Address::from_word(value.into())
            }
        };
        let code = fork
            .account(implementation)
            .map_err(|error| format!("couldn't read {implementation} from the fork: {error}"))?
            .code;
        if !code.is_empty() {
            return Ok(Some((implementation, code.to_vec())));
        }
    }
    Ok(None)
}

/// The verified ABI of `address` from Etherscan, or an `Err` naming why there is none (the key
/// is absent, the contract is unverified, or the request failed). Never carries the key.
fn verified_abi(chainid: u64, address: Address, options: &Options) -> Result<JsonAbi, String> {
    let key = options
        .env
        .get("ETHERSCAN_API_KEY")
        .filter(|key| !key.is_empty())
        .ok_or_else(|| {
            String::from("set ETHERSCAN_API_KEY (in the environment or a .env) for --target")
        })?;
    etherscan::abi(chainid, address, key)
}

/// A `--target` run with the ABI already in hand: reads the address's code from the fork,
/// synthesizes its artifact and runs the profit search. Split from [`run_target`] so a test
/// can supply an offline fork and a known ABI, with no Etherscan call.
pub fn run_target_with_abi(
    pool: &mut ExprPool,
    address: Address,
    abi: JsonAbi,
    options: &Options,
    report: &mut dyn FnMut(TestResult, Option<Duration>),
) -> Result<(), SolverError> {
    let code = (|| {
        let fork = options.fork.as_deref().ok_or_else(|| {
            String::from("--target needs a fork: pass --fork-url and --fork-block")
        })?;
        let remote = fork
            .account(address)
            .map_err(|error| format!("couldn't read {address} from the fork: {error}"))?;
        if remote.code.is_empty() {
            return Err(format!("no contract code at {address} on the fork"));
        }
        Ok(remote.code.to_vec())
    })();
    let code = match code {
        Ok(code) => code,
        Err(reason) => {
            report(target_result(reason), None);
            return Ok(());
        }
    };
    let index = Index::new(vec![target_artifact(address.to_string(), code, abi)]);
    let Some(artifact) = index.artifacts().first() else {
        unreachable!("the index holds the one target artifact")
    };
    match target_state(pool, artifact, options, address) {
        Ok(state) => run_target_reporting(pool, &index, artifact, state, options, report),
        Err(reason) => {
            report(target_result(reason), None);
            Ok(())
        }
    }
}

/// A `profit()` ERROR result carrying `reason`, for a `--target` run that couldn't start.
fn target_result(reason: String) -> TestResult {
    TestResult {
        signature: String::from("profit()"),
        verdict: Verdict::Error(reason),
        states: Vec::new(),
        reverted_on: 0,
        assumed_away_on: 0,
        partial_depth: None,
        first_to_finish: false,
        model_from: None,
        default_senders: false,
        uncapped: None,
        repro: None,
    }
}

/// Gives `pool` the hashes of what the project's code may hash with inputs it holds, so
/// that [`ExprPool::eq`] lets a symbolic hash equal one of them: every string and hex
/// literal in the sources, and the signatures of the ABIs' functions, events and errors.
/// The literals `artifact`'s code may hold storage slots among, as solc folds `m[3]`
/// ([`Index::slot_literals`]), are searched once a storage key needs them.
fn seed_preimages(pool: &mut ExprPool, index: &Index, artifact: &Artifact) {
    pool.search_slots_later(index.slot_literals(artifact));
    for artifact in index.artifacts() {
        for literal in &artifact.literals {
            pool.keccak_bytes(literal);
        }
        let signatures = artifact
            .abi
            .functions()
            .map(alloy_json_abi::Function::signature)
            .chain(artifact.abi.events().map(alloy_json_abi::Event::signature))
            .chain(artifact.abi.errors().map(alloy_json_abi::Error::signature));
        for signature in signatures {
            pool.keccak_bytes(signature.as_bytes());
        }
    }
}

/// As [`run_contract`], handing each result to `report` as soon as there is one: each
/// check test's when it ends, the invariants' when their search does. A check test's comes
/// with how long it took from the end of setUp to its verdict, the replay of a
/// counterexample included: the span forge's `duration` covers. An invariant's comes with
/// none, as the invariants share their search.
pub fn run_contract_reporting(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &Artifact,
    options: &Options,
    report: &mut dyn FnMut(TestResult, Option<Duration>),
) -> Result<(), SolverError> {
    seed_preimages(pool, index, artifact);
    progress::test("setUp()");
    let set_up_started = Instant::now();
    let starts = test_options(artifact, options, "setUp()")
        .and_then(|options| set_up(pool, artifact, index, &options));
    if options.verbosity >= 1 {
        progress::event(&match &starts {
            Ok((_, states, _)) => format!(
                "{}: setUp() left {} state{} in {:.1} s",
                artifact.name,
                states.len(),
                if states.len() == 1 { "" } else { "s" },
                set_up_started.elapsed().as_secs_f64()
            ),
            Err(reason) => format!("{}: setUp() failed: {reason}", artifact.name),
        });
    }
    // A typo in a contract-wide `--array-lengths` would leave the defaults unnoticed. The
    // tag is about the contract, so every test counts, the ones `--match-test` leaves out too.
    let misnamed = contract_overrides(artifact).ok().and_then(|contract| {
        let paths = paths_of(artifact, options, check_tests(artifact));
        contract
            .array_lengths
            .filter(|_| options.command_line.array_lengths.is_none())?
            .into_keys()
            .find(|name| !paths.contains(name))
    });
    // What setUp signed holds for every test, what one test signs for it alone.
    let signers = pool.signers().clone();
    for function in tests(artifact, options) {
        pool.signers_mut().clone_from(&signers);
        let started = Instant::now();
        let result = {
            let signature = function.signature();
            progress::test(&signature);
            options
                .solver
                .begin(&format!("{}::{signature}", artifact.name));
            let mut model_from = None;
            let mut race_fastest = false;
            let verdict = if let Some(name) = &misnamed {
                Verdict::Error(format!(
                    "the contract's `--array-lengths` names `{name}`, which isn't a dynamic \
                     argument of any of its tests"
                ))
            } else {
                match (&starts, &test_options(artifact, options, &signature)) {
                    (Ok((address, states, limits)), Ok(options)) => {
                        let test = Test {
                            artifact,
                            index,
                            address: *address,
                            function,
                        };
                        race_fastest = options.solver.races_fastest();
                        if rounding::is_rounding(function) {
                            rounding::rounding(&test, options)
                        } else if optimize::is_optimize(function) {
                            optimize::optimize(pool, &test, states, limits, options)?
                        } else {
                            let sampled = (options.sample > 0)
                                .then(|| sample::sample(&test, options))
                                .flatten();
                            if let Some(found) = sampled {
                                found
                            } else {
                                let hunted = hunt::check(options);
                                let verdict = run_test(
                                    pool,
                                    &test,
                                    states,
                                    limits,
                                    &hunted,
                                    &mut model_from,
                                )?;
                                if options.hunt.is_some() {
                                    hunt::not_found(verdict, 1)
                                } else {
                                    verdict
                                }
                            }
                        }
                    }
                    (Err(reason), _) | (Ok(_), Err(reason)) => Verdict::Error(reason.clone()),
                }
            };
            // A test that returned at a failure leaves the queries after it unasked.
            options.solver.discard_prefetched();
            let first_to_finish = (race_fastest || !options.deterministic) && may_differ(&verdict);
            let verdict = with_forgery(pool, verdict);
            TestResult {
                signature,
                verdict,
                states: Vec::new(),
                reverted_on: 0,
                assumed_away_on: 0,
                partial_depth: None,
                first_to_finish,
                model_from,
                default_senders: false,
                uncapped: None,
                repro: None,
            }
        };
        report(result, Some(started.elapsed()));
    }
    pool.signers_mut().clone_from(&signers);
    let again = |pool: &mut ExprPool| {
        seed_preimages(pool, index, artifact);
        test_options(artifact, options, "setUp()")
            .and_then(|options| set_up(pool, artifact, index, &options))
    };
    for result in hunted_invariants(pool, index, artifact, options, &starts, Some(&again))? {
        report(result, None);
    }
    Ok(())
}

/// The invariants' results, in rounds under `--hunt`, by as many workers as
/// [`Options::hunt_workers`] says if `again` can build what `starts` holds in a pool of its own.
fn hunted_invariants(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &Artifact,
    options: &Options,
    starts: &Starts,
    again: Option<&(dyn Fn(&mut ExprPool) -> Starts + Sync)>,
) -> Result<Vec<TestResult>, SolverError> {
    let run = |pool: &mut ExprPool, options: &Options, starts: &Starts| {
        let results = invariant::run_invariants(pool, index, artifact, options, starts)?;
        Ok(results
            .into_iter()
            .map(|result| TestResult {
                verdict: with_forgery(pool, result.verdict),
                ..result
            })
            .collect())
    };
    let Some(time) = options.hunt else {
        return run(pool, options, starts);
    };
    let workers = again.map_or(1, |_| options.hunt_workers);
    let hunt = hunt::Hunt::new(time, options.hunt_memory, workers);
    let Some(again) = again.filter(|_| workers > 1) else {
        hunt.work(pool, options, |pool, options| run(pool, options, starts))?;
        return Ok(hunt.results());
    };
    let warnings = Mutex::new(BTreeSet::new());
    let chosen_preimages = pool.chosen_preimages();
    let work = |pool: &ExprPool, starts: &Starts| {
        // Its own solvers, as ending a round gives up the queries it asked ahead.
        let options = Options {
            solver: options.solver.split(workers),
            ..options.clone()
        };
        let ended = hunt.work(pool, &options, |pool, options| run(pool, options, starts));
        (warnings.lock().unwrap_or_else(PoisonError::into_inner))
            .extend(options.solver.take_warnings());
        ended
    };
    let ended = std::thread::scope(|scope| {
        let others: Vec<_> = (1..workers)
            .filter_map(|_| {
                let worker = || {
                    let mut pool = ExprPool::new();
                    if chosen_preimages {
                        pool.allow_chosen_preimages();
                    }
                    let starts = again(&mut pool);
                    // A fork's RPC may fail one worker's; the main thread's stands.
                    if starts.is_err() {
                        return Ok(());
                    }
                    work(&pool, &starts)
                };
                // The main thread's size: some expressions are walked recursively.
                let thread = std::thread::Builder::new().stack_size(WORKER_STACK);
                thread.spawn_scoped(scope, worker).ok()
            })
            .collect();
        let mut ended = vec![work(pool, starts)];
        for other in others {
            ended.push(
                other
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
        ended
    });
    for warning in warnings
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner)
    {
        progress::event(&format!("warning: {warning}"));
    }
    ended.into_iter().collect::<Result<Vec<()>, _>>()?;
    Ok(hunt.results())
}

/// A hunting worker's stack.
const WORKER_STACK: usize = 8 << 20;

/// What `setUp()` left: the test contract's address, its states and the limits it met, or why
/// it failed.
type Starts = Result<(Address, Vec<State>, Vec<Limit>), String>;

/// `verdict`, limited by [`Limit::Forgery`] if a query assumed it.
fn with_forgery(pool: &ExprPool, verdict: Verdict) -> Verdict {
    if pool.signers().assumed() {
        limited(verdict, [Limit::Forgery])
    } else {
        verdict
    }
}

/// `verdict`, which holds within `by` too: a verdict that found no failure is BOUNDED, and
/// REVERT_ALL, VACUOUS and MAX name them.
fn limited(verdict: Verdict, by: impl IntoIterator<Item = Limit>) -> Verdict {
    let by: Vec<Limit> = by.into_iter().collect();
    if by.is_empty() {
        return verdict;
    }
    match verdict {
        Verdict::Pass { paths } => Verdict::Bounded {
            paths,
            limits: ordered(by),
        },
        Verdict::Bounded { paths, limits } => Verdict::Bounded {
            paths,
            limits: ordered(limits.into_iter().chain(by)),
        },
        Verdict::RevertAll { limits } => Verdict::RevertAll {
            limits: ordered(limits.into_iter().chain(by)),
        },
        Verdict::Vacuous { limits } => Verdict::Vacuous {
            limits: ordered(limits.into_iter().chain(by)),
        },
        Verdict::Fail { .. }
        | Verdict::ReplayMismatch { .. }
        | Verdict::Unknown { .. }
        | Verdict::Stuck(_)
        | Verdict::Error(_)
        | Verdict::NoFailure { .. }
        | Verdict::NotFound { .. }
        | Verdict::Rounding { .. } => verdict,
        Verdict::Max {
            value,
            inputs,
            open,
        } => Verdict::Max {
            value,
            inputs,
            open: open.or_else(|| Some(limits_text(&ordered(by)))),
        },
    }
}

/// Whether `verdict` can change with which solver answers first without
/// `--solver-race-deterministic`: a counterexample can, and so can a failure where the solvers
/// would have disagreed. An `unsat` decides a race in every mode, so a PASS can't.
pub(crate) fn may_differ(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::Fail { .. } | Verdict::ReplayMismatch { .. } | Verdict::Max { open: Some(_), .. }
    )
}

/// The stateless tests ([`is_check`]) of the contract, whether the options select them or not.
fn check_tests(artifact: &Artifact) -> impl Iterator<Item = &Function> {
    artifact
        .abi
        .functions()
        .filter(|function| is_check(function))
}

/// The stateless tests that `options` selects. A Chimera tester's excluded prefix is no test
/// either: Echidna's optimization mode names its objectives `optimize_`, which would
/// otherwise run as `optimize…` tests.
fn tests<'a>(artifact: &'a Artifact, options: &Options) -> impl Iterator<Item = &'a Function> {
    check_tests(artifact).filter(|function| {
        options.selects(function)
            && options.chimera.as_ref().is_none_or(|chimera| {
                !chimera
                    .excluded_prefixes
                    .iter()
                    .any(|prefix| function.name.starts_with(prefix.as_str()))
            })
    })
}

fn contract_overrides(artifact: &Artifact) -> Result<Overrides, String> {
    artifact
        .natspec
        .contract
        .as_deref()
        .map_or_else(|| Ok(Overrides::default()), Overrides::parse)
}

/// The options for the function `signature`: `options`, then the contract's tags, the
/// function's and the command line's, then what forge's inline config sets and what a hunt's
/// round allows. The lengths the function's own tag names must be its arguments.
pub(crate) fn test_options(
    artifact: &Artifact,
    options: &Options,
    signature: &str,
) -> Result<Options, String> {
    let contract = contract_overrides(artifact)?;
    let function = artifact
        .natspec
        .functions
        .get(signature)
        .map_or_else(|| Ok(Overrides::default()), |text| Overrides::parse(text))?;
    let required = function
        .array_lengths
        .iter()
        .flat_map(BTreeMap::keys)
        .cloned()
        .collect();
    let mut overridden =
        options.overridden(&contract.then(function).then(options.command_line.clone()));
    overridden.lengths.required = required;
    let name = signature.split('(').next().unwrap_or(signature);
    let natspec = &artifact.natspec;
    let function = natspec
        .function_config
        .get(name)
        .map_or(&[][..], Vec::as_slice);
    // The fuzzers a Chimera tester is written for don't isolate calls, whatever forge's
    // inline config says.
    if options.chimera.is_none()
        && let Some(isolate) = inline_isolate(function, &natspec.contract_config, &options.profile)?
    {
        overridden.config.isolate = isolate;
    }
    // As a halmos tag would, unless the command line gives lengths in order.
    if options.command_line.positional_lengths.is_none()
        && let Some(lengths) =
            inline_array_lengths(function, &natspec.contract_config, &options.profile)?
    {
        overridden.lengths.positional = lengths;
    }
    if let Some(round) = &options.round {
        overridden = round.applied(overridden);
    }
    Ok(overridden)
}

/// The paths of every dynamic argument of the contract's tests that `options` selects, as
/// `--array-lengths` names them, each test with its own options.
pub fn dynamic_paths(artifact: &Artifact, options: &Options) -> BTreeSet<String> {
    paths_of(artifact, options, tests(artifact, options))
}

/// The paths of every dynamic argument of `functions`, as in [`dynamic_paths`].
fn paths_of<'a>(
    artifact: &Artifact,
    options: &Options,
    functions: impl Iterator<Item = &'a Function>,
) -> BTreeSet<String> {
    functions
        .filter_map(|function| {
            let options = test_options(artifact, options, &function.signature()).ok()?;
            Some(abi::paths(function, &options.lengths))
        })
        .flatten()
        .collect()
}

/// The balances accounts start with once the test contract is deployed, before
/// `setUp()`: a Chimera tester's from the fuzzers' settings; in a forge contract, the library
/// deployer the test contract's balance, and with invariants or `--profit` the default senders
/// the same, as Echidna and Medusa fund theirs, so their calls can pay.
pub fn balances(artifact: &Artifact, options: &Options) -> Vec<(Address, U256)> {
    if let Some(chimera) = &options.chimera {
        return chimera.balances();
    }
    let mut balances = vec![(LIBRARY_DEPLOYER, INITIAL_BALANCE)];
    if options.profit || artifact.abi.functions().any(harness::is_invariant) {
        balances.extend(
            harness::DEFAULT_SENDERS
                .iter()
                .map(|&sender| (sender, INITIAL_BALANCE)),
        );
    }
    balances
}

/// The test contract's creation code with its libraries linked: in Chimera mode by name,
/// where `--compile-libraries` places them, and otherwise where forge does.
pub fn initcode(artifact: &Artifact, options: &Options) -> Result<Vec<u8>, String> {
    match &options.chimera {
        Some(chimera) => crate::artifacts::linked_by_name(artifact, &chimera.libraries),
        None => artifact.bytecode.clone().ok_or_else(|| {
            String::from(
                "the contract's libraries can't be linked: one has no artifact, or they need \
                 each other in a cycle",
            )
        }),
    }
}

/// The 320 zero bytes Echidna appends to each `deployContracts` initcode, so that a
/// constructor's arguments decode as zeros.
const DEPLOY_CONTRACTS_ZEROS: usize = 320;

/// What Echidna's `deployContracts` runs before the tester, in order, after the libraries
/// of [`Chimera::library_deployments`]: each address with the named contract's creation
/// code, its libraries linked as the tester's are, and Echidna's zero bytes after it.
pub fn chimera_installs(
    index: &Index,
    chimera: &Chimera,
) -> Result<Vec<(Address, Vec<u8>)>, String> {
    let libraries = chimera
        .library_deployments
        .iter()
        .map(|deployment| ("solcLibs` or `--compile-autolink", deployment));
    let contracts = chimera
        .deployments
        .iter()
        .map(|deployment| ("deployContracts", deployment));
    libraries
        .chain(contracts)
        .map(|(setting, (address, name))| {
            let artifact = index
                .by_echidna_name(name)
                .map_err(|error| format!("`{setting}`: {error}"))?;
            let mut initcode = crate::artifacts::linked_by_name(artifact, &chimera.libraries)?;
            initcode.resize(initcode.len() + DEPLOY_CONTRACTS_ZEROS, 0);
            Ok((*address, initcode))
        })
        .collect()
}

/// Runs `initcode` at `address` as hevm runs a create transaction Echidna makes there: the
/// account gets it as its code, with nonce 1, and a call from `deployer` with no calldata
/// runs it, after which what it returned is the account's code. The deployer's nonce stays
/// as it was, as with every call the engine makes.
fn install(
    pool: &mut ExprPool,
    state: &State,
    (deployer, address): (Address, Address),
    initcode: &[u8],
    options: &Options,
    host: &Artifacts<'_>,
) -> Result<State, String> {
    let what = format!("the `deployContracts` deployment at {address}");
    let mut state = state.clone();
    state.set_code(address, initcode);
    state.set_nonce(address, 1);
    let tx = TxInput {
        caller: Input::Concrete(deployer),
        origin: Input::Concrete(deployer),
        ..from_sender(To::Call {
            address,
            calldata: Calldata::Concrete(Vec::new()),
        })
    };
    let exploration = explore_tx(pool, &state, &tx, &options.config, host);
    let [path] = <[_; 1]>::try_from(exploration.paths)
        .map_err(|paths: Vec<_>| format!("{what} took {} paths", paths.len()))?;
    let code = match &path.outcome {
        Outcome::Halted(Halt::Return(data)) => data
            .bytes()
            .and_then(|bytes| {
                bytes
                    .iter()
                    .map(|byte| byte.concrete())
                    .collect::<Option<Vec<u8>>>()
            })
            .ok_or_else(|| format!("{what} returned symbolic code"))?,
        Outcome::Halted(Halt::Stop) => Vec::new(),
        // Echidna stops with `DeploymentFailed` on anything else.
        Outcome::Halted(halt) => return Err(format!("{what} ended with {halt:?}")),
        Outcome::Stuck(stuck) => {
            return Err(format!(
                "{what} is stuck at pc {}: {:?}",
                stuck.pc.get(),
                stuck.reason
            ));
        }
        Outcome::AssertionFailed { pc } => {
            return Err(format!("{what} failed an assertion at pc {}", pc.get()));
        }
        Outcome::AssumedAway => return Err(format!("{what} was assumed away")),
    };
    let mut state = path.state;
    state.set_code(address, &code);
    Ok(state)
}

/// Deploys the test contract and runs its `setUp()`: the address, the states the tests
/// start from, and what was left out or assumed on the way, which every test's verdict holds
/// only within.
pub fn set_up(
    pool: &mut ExprPool,
    artifact: &Artifact,
    index: &Index,
    options: &Options,
) -> Result<(Address, Vec<State>, Vec<Limit>), String> {
    let host = &Artifacts::new(index, &options.solver, &options.lengths, &options.env)
        .with_fork(options.fork.as_ref());
    let initcode = initcode(artifact, options)?;
    let mut genesis = genesis(pool, options.chimera.as_ref(), options.fork.as_deref());
    if let Some(chimera) = &options.chimera {
        for (address, initcode) in chimera_installs(index, chimera)? {
            genesis = install(
                pool,
                &genesis,
                (chimera.deployer, address),
                &initcode,
                options,
                host,
            )?;
        }
    } else {
        for library in index.libraries() {
            let deploy = TxInput {
                caller: Input::Concrete(LIBRARY_DEPLOYER),
                origin: Input::Concrete(LIBRARY_DEPLOYER),
                ..from_sender(To::Call {
                    address: CREATE2_DEPLOYER,
                    calldata: Calldata::Concrete(library_deployment(library)),
                })
            };
            let exploration = explore_tx(pool, &genesis, &deploy, &options.config, host);
            let [state] = <[State; 1]>::try_from(successes(exploration, "a library's deployment")?)
                .map_err(|states| format!("a library's deployment took {} paths", states.len()))?;
            genesis = state;
        }
    }
    let deploy = from_sender(To::Create { initcode });
    let deployed = explore_tx(pool, &genesis, &deploy, &options.config, host);
    // What every test's verdict rests on. A path starts from what the one before it made, so
    // the last ones have the libraries' too.
    let left_out = |paths: &[Path]| -> Vec<Limit> {
        paths
            .iter()
            .flat_map(|path| left_out(path, 0, options.config.reentry_depth))
            .collect()
    };
    let mut limits = left_out(&deployed.paths);
    let mut deployed = successes(deployed, "the deployment")?;
    // forge then gives the sender the same balance as the test contract, before setUp().
    let balances = balances(artifact, options);
    for state in &mut deployed {
        state.set_balance(SENDER, INITIAL_BALANCE);
        for &(address, balance) in &balances {
            state.set_balance(address, balance);
        }
    }
    let address = TEST_CONTRACT;
    let Some(set_up) = artifact
        .abi
        .function("setUp")
        .and_then(|overloads| overloads.first())
    else {
        limits.extend(host.offered());
        return Ok((address, deployed, ordered(limits)));
    };
    let call = from_sender(To::Call {
        address,
        calldata: Calldata::Concrete(set_up.selector().to_vec()),
    });
    let mut states = Vec::new();
    for state in &deployed {
        let exploration = explore_tx(pool, state, &call, &options.config, host);
        coverage::record(pool, &exploration.paths, options.asker())
            .map_err(|error| error.to_string())?;
        flamegraph::record(
            index,
            &format!("{};setUp()", artifact.name),
            &exploration.paths,
        );
        limits.extend(left_out(&exploration.paths));
        states.extend(successes(exploration, "setUp()")?);
    }
    limits.extend(host.offered());
    Ok((address, states, ordered(limits)))
}

/// One test function, and the contract it is in.
struct Test<'a> {
    artifact: &'a Artifact,
    index: &'a Index,
    address: Address,
    function: &'a Function,
}

/// How a path fails. A panic keeps the revert data, whose code the model gives.
enum Check {
    Assertion,
    Panic(Vec<Byte>),
    /// A frame below the transaction's own reverted with this panic.
    NestedPanic(Vec<Byte>),
    DsTest,
    /// The test reverted because an `expectRevert` or `expectEmit` was unmet.
    Unmet,
}

/// How one path of a test ended.
enum Ending {
    /// Fails, in this way, exactly when the condition holds on the path.
    Fails(ExprId, Check),
    Passes,
    Reverts,
    Stuck(Stuck),
    /// A `vm.assume` excluded these inputs: in an invariant, a state it never checks.
    AssumedAway,
}

/// A test's verdict; for a FAIL or MISMATCH whose model a rival gave, that rival
/// goes in `model_from`.
fn run_test(
    pool: &mut ExprPool,
    test: &Test<'_>,
    starts: &[State],
    set_up_limits: &[Limit],
    options: &Options,
    model_from: &mut Option<SolverKind>,
) -> Result<Verdict, SolverError> {
    let host = &Artifacts::new(test.index, &options.solver, &options.lengths, &options.env)
        .with_fork(options.fork.as_ref())
        .with_harness(test.address, test.artifact)
        .with_inner(starts, test.address, options);
    let calls = match abi::calldata(pool, test.function, &options.lengths) {
        Ok(calls) => calls,
        Err(error) => return Ok(Verdict::Error(error.to_string())),
    };
    let mut passes = 0;
    let (mut passing, mut reverting) = (Reached::default(), Reached::default());
    let mut stuck = Vec::new();
    let mut bounded = BTreeSet::new();
    let mut reentered = BTreeSet::new();
    // Whether a path's `executeFromHere` returned at once at the reentry bound.
    let mut reentry_cut = false;
    let mut assumptions = Vec::new();
    let mut unknown = None;
    let mut mismatch = None;
    for (call, state) in calls
        .calls
        .iter()
        .flat_map(|call| starts.iter().map(move |state| (call, state)))
    {
        let args = &call.args;
        let tx = from_sender(To::Call {
            address: test.address,
            calldata: Calldata::Bytes(call.calldata.clone()),
        });
        // Each path's query goes to the workers as the path ends, so the solvers work on
        // many at once, and a failing path is judged once its query is settled: judging
        // one still solving would hold up the exploration. Deterministic, the failing paths
        // are judged in path order and the verdict is the first FAIL; otherwise in the
        // order their answers come in, and any confirmed FAIL is the verdict. Either way
        // the FAIL stops the exploration.
        let mut tickets: Vec<Option<Ticket>> = Vec::new();
        let mut endings: Vec<Ending> = Vec::new();
        let mut judged: Vec<Option<Result<Judged, SolverError>>> = Vec::new();
        // Whether each path is judged, or needs no judging.
        let mut done: Vec<bool> = Vec::new();
        // A wrap `--unchecked-wraps` found on a path that returns, judged as the path ends.
        let mut wrap: Option<Result<Verdict, SolverError>> = None;
        // A wrap the solvers couldn't decide or the replay didn't confirm: the verdict only
        // if no path's wrap is confirmed, so the exploration goes on past it.
        let mut wrap_open: Option<Judged> = None;
        // The paths whose wraps wait for the solvers, judged again as their answers come in.
        let mut wrap_left: Vec<usize> = Vec::new();
        let mut wraps = WrapsAsked::default();
        let exploration = explore_tx_until(
            pool,
            state,
            &tx,
            &options.config,
            host,
            &mut |pool, paths| {
                if options.round.as_ref().is_some_and(|round| round.over()) {
                    return true;
                }
                // Judged as paths end, not at each fork between.
                if paths.len() == endings.len() {
                    return false;
                }
                for path in paths.iter().skip(endings.len()) {
                    let ending = test_ending(pool, path, &options.panic_codes);
                    if options.verbosity >= 4 {
                        progress::event(&format!(
                            "path {}: {} ({} constraints)",
                            endings.len() + 1,
                            invariant::ending_name(&ending),
                            path.state.constraints().len()
                        ));
                    }
                    if dump::paths_enabled() {
                        let name = invariant::ending_name(&ending);
                        let header = [format!("a path of {}: {name}", test.function.signature())];
                        dump::path(pool, path.state.constraints(), &name, &header);
                    }
                    tickets.push(prefetch_ending(pool, path, &ending, options.asker()));
                    let passes = matches!(ending, Ending::Passes);
                    endings.push(ending);
                    judged.push(None);
                    done.push(false);
                    if passes {
                        wrap_left.push(endings.len() - 1);
                    }
                }
                // A query the branch checker leaves open goes to the workers, and the path
                // is judged once they have answered it, so a hard query holds up no other
                // path.
                let mut index = 0;
                while let Some(&left) = wrap_left.get(index) {
                    let Some(path) = paths.get(left) else {
                        break;
                    };
                    match wrapped(pool, test, path, options, args, (&mut wraps, false)) {
                        Ok(None) => {
                            index += 1;
                            continue;
                        }
                        Ok(Some(Judged::Holds)) => {}
                        Ok(Some(Judged::Fail(found, _))) => wrap = Some(Ok(found)),
                        Ok(Some(open @ (Judged::Mismatch(..) | Judged::Unknown(_)))) => {
                            wrap_open.get_or_insert(open);
                        }
                        Err(error) => wrap = Some(Err(error)),
                    }
                    wrap_left.remove(index);
                    if wrap.is_some() {
                        return true;
                    }
                }
                for index in 0..endings.len() {
                    if done.get(index).copied().unwrap_or(true) {
                        continue;
                    }
                    let (Some(path), Some(ending)) = (paths.get(index), endings.get(index)) else {
                        break;
                    };
                    let Ending::Fails(condition, check) = ending else {
                        if let Some(done) = done.get_mut(index) {
                            *done = true;
                        }
                        continue;
                    };
                    let ticket = tickets.get(index).and_then(Option::as_ref);
                    if ticket.is_some_and(|ticket| !options.solver.settled(ticket)) {
                        if options.deterministic {
                            break;
                        }
                        continue;
                    }
                    let verdict = judge(
                        pool,
                        path,
                        *condition,
                        options,
                        |pool, model| counterexample(pool, model, args, path),
                        |pool, model| confirm(pool, test, path, model, args, check, options),
                    );
                    let stop = matches!(verdict, Ok(Judged::Fail(..)) | Err(_));
                    if let (Some(slot), Some(done)) = (judged.get_mut(index), done.get_mut(index)) {
                        *slot = Some(verdict);
                        *done = true;
                    }
                    if stop {
                        return true;
                    }
                }
                false
            },
        );
        if options.hunt.is_some() && exploration.dropped > 0 {
            assumptions.push(Limit::Hunt);
        }
        coverage::record(pool, &exploration.paths, options.asker())?;
        if diagnose::enabled() {
            let target = format!("{}.{}", test.artifact.name, test.function.name);
            record_inconclusive(pool, &exploration.inconclusive, &"-", &"-", &target);
        }
        flamegraph::record(
            test.index,
            &format!("{};{}", test.artifact.name, test.function.name),
            &exploration.paths,
        );
        if let Some(found) = wrap {
            return found;
        }
        match wrap_open {
            Some(Judged::Mismatch(verdict, rival)) => {
                mismatch.get_or_insert((verdict, rival));
            }
            Some(Judged::Unknown(verdict)) => {
                unknown.get_or_insert(verdict);
            }
            Some(Judged::Fail(..) | Judged::Holds) | None => {}
        }
        let seen = endings.len();
        // A FAIL judged out of path order is the verdict as it stands: the paths before
        // it, still solving, would only hold it up.
        if !options.deterministic
            && let Some(slot) = judged
                .iter_mut()
                .find(|judged| matches!(judged, Some(Ok(Judged::Fail(..)))))
            && let Some(Ok(Judged::Fail(verdict, rival))) = slot.take()
        {
            *model_from = rival;
            return Ok(verdict);
        }
        for path in exploration.paths.iter().skip(endings.len()) {
            let ending = test_ending(pool, path, &options.panic_codes);
            prefetch_ending(pool, path, &ending, options.asker());
            endings.push(ending);
        }
        for (index, (path, ending)) in exploration.paths.iter().zip(endings).enumerate() {
            reentry_cut |= reentry_bounded(path, 0);
            assumptions.extend(assumed(path, 0));
            match ending {
                Ending::Passes => {
                    if index >= seen || wrap_left.contains(&index) {
                        match wrapped(pool, test, path, options, args, (&mut wraps, true))?
                            .unwrap_or(Judged::Holds)
                        {
                            Judged::Fail(verdict, _) => return Ok(verdict),
                            Judged::Mismatch(verdict, rival) => {
                                mismatch.get_or_insert((verdict, rival));
                            }
                            Judged::Unknown(verdict) => {
                                unknown.get_or_insert(verdict);
                            }
                            Judged::Holds => {}
                        }
                    }
                    passes += 1;
                    passing.add(pool, path);
                }
                Ending::Reverts => reverting.add(pool, path),
                // A check test's `vm.assume` narrows its inputs, as it means to.
                Ending::AssumedAway => {}
                Ending::Stuck(Stuck {
                    pc,
                    reason: StuckReason::LoopBound,
                }) => {
                    bounded.insert(pc);
                }
                Ending::Stuck(Stuck {
                    pc,
                    reason: StuckReason::HarnessReentry,
                }) => {
                    reentered.insert(pc);
                }
                // The branch checker explores a side it can't rule out, so a stuck path
                // may be one no input reaches; only a reachable one leaves the test
                // incomplete.
                Ending::Stuck(at) => {
                    let reached = pool.bool_const(true);
                    match decide(pool, path, reached, None, options.asker())? {
                        Decision::Holds => {}
                        Decision::Fails { .. } | Decision::Unknown { .. } => stuck.push(at),
                    }
                }
                Ending::Fails(condition, check) => {
                    let judged = match judged.get_mut(index).and_then(Option::take) {
                        Some(judged) => judged?,
                        None => judge(
                            pool,
                            path,
                            condition,
                            options,
                            |pool, model| counterexample(pool, model, args, path),
                            |pool, model| confirm(pool, test, path, model, args, &check, options),
                        )?,
                    };
                    match judged {
                        Judged::Fail(verdict, rival) => {
                            *model_from = rival;
                            return Ok(verdict);
                        }
                        // Another path may still give a confirmed failure.
                        Judged::Mismatch(verdict, rival) => {
                            mismatch.get_or_insert((verdict, rival));
                        }
                        Judged::Unknown(verdict) => {
                            unknown.get_or_insert(verdict);
                        }
                        Judged::Holds => {}
                    }
                }
            }
        }
    }
    if let Some((verdict, rival)) = mismatch {
        *model_from = rival;
        return Ok(verdict);
    }
    if let Some(verdict) = unknown {
        return Ok(verdict);
    }
    if !stuck.is_empty() {
        return Ok(Verdict::Stuck(stuck));
    }
    let whole = bounded.is_empty() && reentered.is_empty();
    // The arguments' lengths, and those of every call `createCalldata` offered, limit
    // the verdict whatever the paths through them did.
    let limits = ordered(
        bounded
            .into_iter()
            .map(Limit::Loop)
            .chain(reentered.into_iter().map(Limit::HarnessReentry))
            .chain(set_up_limits.iter().cloned())
            .chain(
                calls
                    .lengths
                    .into_iter()
                    .map(|(name, candidates)| Limit::Lengths(name, candidates)),
            )
            .chain(host.offered())
            .chain(reentry_cut.then_some(Limit::Reentry(options.config.reentry_depth)))
            .chain(assumptions),
    );
    // A passing path the branch checker couldn't rule out may still be one no input
    // reaches; then the verdict rests on whether any input reaches a reverting one. A cut
    // loop or harness re-entry bounds the verdict whatever the paths did: past the cut is
    // behaviour no path explored, so even with every passing path unreachable the test is
    // BOUNDED, which already says it isn't a proof, rather than VACUOUS.
    if whole {
        match passing.any(pool, options.asker())? {
            Reach::Yes => {}
            Reach::Unknown(verdict) => return Ok(verdict),
            Reach::No => {
                return Ok(match reverting.any(pool, options.asker())? {
                    Reach::Yes => Verdict::RevertAll { limits },
                    // Every path was assumed away or can't be reached by any input.
                    Reach::No => Verdict::Vacuous { limits },
                    Reach::Unknown(verdict) => verdict,
                });
            }
        }
    }
    Ok(if limits.is_empty() {
        Verdict::Pass { paths: passes }
    } else {
        Verdict::Bounded {
            paths: passes,
            limits,
        }
    })
}

/// A failing path's verdict.
enum Judged {
    /// FAIL, confirmed by the replay, with the rival whose model it is when Bitwuzla
    /// reached its limit.
    Fail(Verdict, Option<SolverKind>),
    /// MISMATCH, with the rival whose model it is as for `Fail`.
    Mismatch(Verdict, Option<SolverKind>),
    /// UNKNOWN.
    Unknown(Verdict),
    /// No input reaches the path and fails.
    Holds,
}

/// Whether some input reaches `path` and makes `condition` hold, and if so whether the
/// `replay` of the inputs fails too. `counterexample` shows the inputs.
///
/// A model the replay rejects may rely on values of Keccak-256, `vm.addr`, `vm.sign` or
/// `ecrecover` that the real functions don't give: the query leaves them uninterpreted.
/// Each time, the applications it got wrong are pinned to the real values at its
/// arguments, and the query is solved again, at most `options.refinements` times. A query
/// that is unsat once pinned has no real counterexample, since the real functions satisfy
/// the pins. The slots of the fork's accounts that the model read but no path fetched are
/// pinned the same way, to the fork's values.
fn judge(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    options: &Options,
    counterexample: impl FnOnce(&ExprPool, &Model) -> Vec<(String, String)>,
    replay: impl Fn(&ExprPool, &Model) -> Result<Traces, replay::Disagreement>,
) -> Result<Judged, SolverError> {
    let fork = options.fork.as_deref();
    let fork_slot =
        |pool: &ExprPool, fun: FunId, args: &[(U256, Width)]| fork_slot(fork, pool, fun, args);
    let (solver, refinements) = (options.asker(), options.refinements);
    let mut decision = decide(pool, path, condition, None, solver)?;
    let mut pinned = None;
    let mut refined = 0;
    let (model, abstracted, rival, replayed) = loop {
        let (model, abstracted, rival) = match decision {
            Decision::Fails {
                model,
                abstracted,
                rival,
            } => (model, abstracted, rival),
            Decision::Holds => return Ok(Judged::Holds),
            Decision::Unknown { reason, query } => {
                return Ok(Judged::Unknown(Verdict::Unknown { reason, query }));
            }
        };
        let replayed = replay(pool, &model);
        if replayed.is_ok() || abstracted.is_some() || refined == refinements {
            break (model, abstracted, rival, replayed);
        }
        let query = with_constraints(pool, path, condition);
        let Ok(Some(pins)) = pins(pool, query, &model, &fork_slot) else {
            break (model, abstracted, rival, replayed);
        };
        let all = match pinned {
            None => pins,
            Some(earlier) => sorted(pool.and(earlier, pins)),
        };
        pinned = Some(all);
        refined += 1;
        // First at the inputs just pinned, so the pins bear on the next model; only a
        // hint, so anything but a model there asks again without it.
        decision = match held(pool, query, &model, &fork_slot) {
            Ok(Some(held)) => {
                let hinted = sorted(pool.and(all, held));
                match decide(pool, path, condition, Some(hinted), solver)? {
                    fails @ Decision::Fails { .. } => fails,
                    Decision::Holds | Decision::Unknown { .. } => {
                        decide(pool, path, condition, pinned, solver)?
                    }
                }
            }
            Ok(None) | Err(_) => decide(pool, path, condition, pinned, solver)?,
        };
    };
    let replayed = replayed.map_err(|disagreement| (disagreement, refined));
    Ok(judged(
        pool,
        path,
        &model,
        abstracted,
        rival,
        counterexample,
        replayed,
    ))
}

/// FAIL where an arithmetic instruction on `path`, which returns, can wrap
/// ([`ouroboros_evm::Config::wraps`]), named with its inputs; UNKNOWN where the solver can't
/// tell; `None` while the workers' answers wait, unless `now`. One query asks whether any of
/// the path's instructions wraps, and its model names one; up to [`SPLIT`] of them are asked
/// about one by one instead. Signed, an instruction whose unsigned wrap the path rules out is
/// dropped, and the query asked again without it: a guard checked it as unsigned, so its words
/// aren't signed. Unsigned words are often small enough not to wrap as signed ones, so a path that
/// rules that out says nothing. The wrap is a FAIL only once the test's replay with the model's
/// inputs returns having wrapped there; otherwise a MISMATCH.
fn wrapped(
    pool: &mut ExprPool,
    test: &Test<'_>,
    path: &Path,
    options: &Options,
    args: &[Arg],
    (asked, now): (&mut WrapsAsked, bool),
) -> Result<Option<Judged>, SolverError> {
    // A wrap the branch checker's cheapest stages rule out is left out of the query that
    // asks whether any fires: alone each is decided in milliseconds, but together Solady's
    // `sqrt` Newton steps keep all three solvers past their time limit.
    let witness = path.state.witness().cloned().unwrap_or_default();
    let mut live: Vec<Wrap> = Vec::new();
    for &wrap in &path.wraps {
        let key = with_constraints(pool, path, wrap.cond);
        let ruled_out = *asked.ruled_out.entry(key).or_insert_with(|| {
            let constraints = path.state.constraints();
            let checked = ouroboros_branch::check(pool, constraints, &witness, wrap.cond, CHEAP);
            matches!(checked, Feasibility::Infeasible)
        });
        if !ruled_out {
            live.push(wrap);
        }
    }
    loop {
        // Signed, an instruction a guard checks as unsigned is dropped once any path shows
        // it.
        if options.config.wraps == Some(Wraps::Signed) {
            live.retain(|wrap| asked.guarded.get(&(wrap.code, wrap.pc)) != Some(&true));
        }
        if live.is_empty() {
            return Ok(Some(Judged::Holds));
        }
        let model = if live.len() <= SPLIT {
            match each_wraps(pool, path, &live, options, (asked, now))? {
                Ok(model) => model,
                Err(judged) => return Ok(judged),
            }
        } else {
            let Some(any) =
                (live.iter().map(|wrap| wrap.cond)).reduce(|any, cond| sorted(pool.or(any, cond)))
            else {
                return Ok(Some(Judged::Holds));
            };
            let checked = match checked(pool, path, any, options, (&mut asked.queries, now), false)
            {
                Answer::Known(checked) => checked,
                Answer::Waiting(_) => return Ok(None),
            };
            match checked {
                Feasibility::Feasible(model) => model,
                Feasibility::Infeasible => return Ok(Some(Judged::Holds)),
                Feasibility::Inconclusive => {
                    match decide(pool, path, any, None, options.asker())? {
                        Decision::Fails { model, .. } => model,
                        Decision::Holds => return Ok(Some(Judged::Holds)),
                        Decision::Unknown { reason, query } => {
                            return Ok(Some(wraps_unknown(&reason, query)));
                        }
                    }
                }
            }
        };
        let firing: Vec<Wrap> = (live.iter().copied())
            .filter(|wrap| eval(pool, &model, wrap.cond) == Value::Bool(true))
            .collect();
        let Some(&first) = firing.first() else {
            return Ok(Some(Judged::Unknown(Verdict::Unknown {
                reason: String::from("a model that wraps no arithmetic instruction"),
                query: String::new(),
            })));
        };
        let wrap = if options.config.wraps == Some(Wraps::Signed) {
            // Every instruction the model wraps has its guard asked before any is waited
            // for, so the workers answer them together.
            let unguarded = loop {
                let mut pending = false;
                let mut unguarded = None;
                for &wrap in &firing {
                    match guard(pool, path, wrap, &model, options, asked)? {
                        Some(false) => {
                            unguarded.get_or_insert(wrap);
                        }
                        Some(true) => {}
                        None => pending = true,
                    }
                }
                if unguarded.is_some() || !pending {
                    break unguarded;
                }
                if !now {
                    return Ok(None);
                }
                std::thread::sleep(GUARD_POLL);
            };
            let Some(wrap) = unguarded else {
                live.retain(|kept| asked.guarded.get(&(kept.code, kept.pc)) != Some(&true));
                continue;
            };
            wrap
        } else {
            first
        };
        let mut counterexample = counterexample(pool, &model, args, path);
        let at = format!("{:?} at pc {:#x} of {}", wrap.op, wrap.pc.get(), wrap.code);
        counterexample.push((String::from("wraps"), at));
        let calls = vec![replay::Call::test(abi::concrete_calldata(
            pool,
            &model,
            test.function,
            args,
        ))];
        let env = &options.env;
        let mut inputs = replay_inputs(pool, &model, path, test.artifact, test.index, env, calls);
        let configured = configure_replay(&mut inputs, test.artifact, test.index, options)
            .map_err(replay::Disagreement::Setup);
        let at = replay::WrapAt {
            code: wrap.code,
            pc: u32::try_from(wrap.pc.get()).unwrap_or(u32::MAX),
            signed: options.config.wraps == Some(Wraps::Signed),
        };
        return Ok(Some(
            match configured.and_then(|()| replay::replay_wrap(inputs, at)) {
                Ok(()) => Judged::Fail(Verdict::Fail { counterexample }, None),
                Err(disagreement) => Judged::Mismatch(
                    Verdict::ReplayMismatch {
                        counterexample,
                        reason: disagreement.to_string(),
                    },
                    None,
                ),
            },
        ));
    }
}

/// UNKNOWN: the solvers couldn't tell whether an instruction wraps.
fn wraps_unknown(reason: &str, query: String) -> Judged {
    Judged::Unknown(Verdict::Unknown {
        reason: format!("whether an arithmetic instruction wraps: {reason}"),
        query,
    })
}

/// The most wraps [`wrapped`] asks about one by one rather than in one disjunction: the
/// disjunction of Solady's `sqrt` test's two last wraps keeps all three solvers past their
/// time limit, and each alone takes them 65 ms. One query a wrap would be thousands over
/// Curve's 70.
const SPLIT: usize = 8;

/// A model of `path` where one of `live` wraps, asking about each alone: `Err` with the
/// verdict when none can, or with `None` while the workers' answers wait. A wrap the
/// solvers show can't is remembered, so the path's next look doesn't ask again.
fn each_wraps(
    pool: &mut ExprPool,
    path: &Path,
    live: &[Wrap],
    options: &Options,
    (asked, now): (&mut WrapsAsked, bool),
) -> Result<Result<Model, Option<Judged>>, SolverError> {
    let mut pending = false;
    let mut unknown = None;
    for wrap in live {
        let queries = (&mut asked.queries, now);
        let decision = match checked(pool, path, wrap.cond, options, queries, false) {
            Answer::Known(Feasibility::Feasible(model)) => return Ok(Ok(model)),
            Answer::Known(Feasibility::Infeasible) => Decision::Holds,
            Answer::Known(Feasibility::Inconclusive) => {
                decide(pool, path, wrap.cond, None, options.asker())?
            }
            Answer::Waiting(_) => {
                pending = true;
                continue;
            }
        };
        match decision {
            Decision::Fails { model, .. } => return Ok(Ok(model)),
            Decision::Holds => {
                let key = with_constraints(pool, path, wrap.cond);
                asked.ruled_out.insert(key, true);
            }
            Decision::Unknown { reason, query } => {
                unknown.get_or_insert_with(|| wraps_unknown(&reason, query));
            }
        }
    }
    Ok(Err(if pending {
        None
    } else {
        Some(unknown.unwrap_or(Judged::Holds))
    }))
}

/// Whether a guard checks `wrap`'s instruction as unsigned, so its signed wrap isn't one:
/// whether `path` rules out its unsigned wrap, by the branch checker, then by the workers.
/// `None` while their answer waits; one not in after [`GUARD_WAIT`] doesn't rule it out.
/// The answer is the instruction's, so one path at a time asks for it.
fn guard(
    pool: &mut ExprPool,
    path: &Path,
    wrap: Wrap,
    model: &Model,
    options: &Options,
    asked: &mut WrapsAsked,
) -> Result<Option<bool>, SolverError> {
    let at = (wrap.code, wrap.pc);
    if let Some(&known) = asked.guarded.get(&at) {
        return Ok(Some(known));
    }
    let ruled = if eval(pool, model, wrap.other) == Value::Bool(true) {
        // A model that wraps as unsigned too shows the path doesn't rule that out.
        Some(false)
    } else {
        let key = with_constraints(pool, path, wrap.other);
        match asked.asking.get(&at) {
            // Another instruction's guard asked the same: one contract's copy of another's
            // code.
            _ if let Some(&ruled) = asked.answers.get(&key) => Some(ruled),
            Some(other) if *other != key => {
                let waited =
                    (asked.queries.get(other)).map_or(Duration::MAX, |(_, since)| since.elapsed());
                (waited >= GUARD_WAIT).then_some(false)
            }
            Some(_) | None => {
                asked.asking.insert(at, key);
                let queries = (&mut asked.queries, false);
                match checked(pool, path, wrap.other, options, queries, true) {
                    Answer::Known(Feasibility::Infeasible) => Some(true),
                    Answer::Known(Feasibility::Feasible(_)) => Some(false),
                    Answer::Known(Feasibility::Inconclusive) => {
                        let ruled = matches!(
                            decide(pool, path, wrap.other, None, options.asker())?,
                            Decision::Holds
                        );
                        asked.answers.insert(key, ruled);
                        Some(ruled)
                    }
                    Answer::Waiting(waited) => (waited >= GUARD_WAIT).then_some(false),
                }
            }
        }
    };
    if let Some(ruled) = ruled {
        asked.guarded.insert(at, ruled);
    }
    Ok(ruled)
}

/// How long the workers have to show a path rules out an instruction's unsigned wrap before
/// its signed wrap is judged as if it didn't; the question goes ahead of their prefetches,
/// and the replay still confirms the wrap. Uniswap's `getTickAtSqrtRatio` squares are shown
/// guarded inside it; Curve's `get_y` product went unanswered past three minutes.
const GUARD_WAIT: Duration = Duration::from_secs(10);

/// The branch checker without its model search or in-house solver.
const CHEAP: Budget = Budget {
    repairs: 0,
    exact: false,
    sweeps: false,
};

/// How often a guard's question is looked at while waiting for its answer.
const GUARD_POLL: Duration = Duration::from_millis(20);

/// What judging one test's wraps keeps between its paths.
#[derive(Default)]
struct WrapsAsked {
    /// The queries the branch checker left open, sent to the workers once, keyed by the
    /// path's constraints with the condition, and when.
    queries: FxHashMap<ExprId, (Option<Ticket>, Instant)>,
    /// Whether a path ruled out each instruction's unsigned wrap: a guard checking it as
    /// unsigned is the instruction's, not one path's.
    guarded: FxHashMap<(Address, Pc), bool>,
    /// The query that asks each instruction's guard while its answer waits.
    asking: FxHashMap<(Address, Pc), ExprId>,
    /// The solvers' answers to guards' queries, which the workers don't keep once taken.
    answers: FxHashMap<ExprId, bool>,
    /// Whether the branch checker's cheapest stages rule out each path's wrap, keyed by
    /// the path's constraints with its condition.
    ruled_out: FxHashMap<ExprId, bool>,
}

/// What [`checked`] knows of a query.
enum Answer {
    /// The branch checker's answer, or [`Feasibility::Inconclusive`] once the solvers' is in
    /// or is to be waited for.
    Known(Feasibility),
    /// Sent to the workers this long ago, and not answered yet.
    Waiting(Duration),
}

/// Whether `path` allows `cond`, by the branch checker first, as at a fork: its search
/// around the points where a product or divisor changes kind finds wraps a solver times
/// out on. A query it leaves open goes to the workers, once, ahead of their prefetches if
/// `urgent`, and is waited for if `now`.
fn checked(
    pool: &mut ExprPool,
    path: &Path,
    cond: ExprId,
    options: &Options,
    (asked, now): (&mut FxHashMap<ExprId, (Option<Ticket>, Instant)>, bool),
    urgent: bool,
) -> Answer {
    // Keyed by the path's constraints with `cond`: paths can share a condition.
    let key = with_constraints(pool, path, cond);
    let answer = |asked: &FxHashMap<ExprId, (Option<Ticket>, Instant)>| {
        let (ticket, since) = asked.get(&key)?;
        Some(match ticket {
            Some(ticket) if !now && !options.solver.settled(ticket) => {
                Answer::Waiting(since.elapsed())
            }
            Some(_) | None => Answer::Known(Feasibility::Inconclusive),
        })
    };
    if let Some(answer) = answer(asked) {
        return answer;
    }
    let witness = path.state.witness().cloned().unwrap_or_default();
    let budget = options.config.branch_budget;
    let checked = ouroboros_branch::check(pool, path.state.constraints(), &witness, cond, budget);
    if !matches!(checked, Feasibility::Inconclusive) || now {
        return Answer::Known(checked);
    }
    let ticket = prefetch(pool, path, cond, options.asker());
    if urgent && let Some(ticket) = &ticket {
        options.solver.hurry(ticket);
    }
    asked.insert(key, (ticket, Instant::now()));
    answer(asked).unwrap_or(Answer::Known(checked))
}

/// As [`judge`] with no solver: `None` unless the path's witness shows `condition`.
fn judge_by_witness(
    pool: &mut ExprPool,
    path: &Path,
    (condition, verbosity, fork): (ExprId, u8, Option<&ouroboros_fork::Fork>),
    counterexample: impl FnOnce(&ExprPool, &Model) -> Vec<(String, String)>,
    replay: impl FnOnce(&ExprPool, &Model) -> Result<Traces, replay::Disagreement>,
) -> Option<Judged> {
    let model = witness_fails(pool, path, condition, fork)?;
    if verbosity >= 4 {
        progress::event(&format!(
            "query ({}): sat by the path's witness",
            purpose(pool, condition)
        ));
    }
    record_decision(pool, condition, ("sat", "witness", Duration::ZERO), None);
    let replayed = replay(pool, &model).map_err(|disagreement| (disagreement, 0));
    Some(judged(
        pool,
        path,
        &model,
        None,
        None,
        counterexample,
        replayed,
    ))
}

/// What a model of a failing path shows, `replayed` being its replay's disagreement, if
/// any, and the times the model was refined before it: `abstracted` holds the query when
/// the model is one only under the EXP abstraction, and `rival` the solver it came from
/// when Bitwuzla reached its limit.
fn judged(
    pool: &ExprPool,
    path: &Path,
    model: &Model,
    abstracted: Option<String>,
    rival: Option<SolverKind>,
    counterexample: impl FnOnce(&ExprPool, &Model) -> Vec<(String, String)>,
    replayed: Result<Traces, (replay::Disagreement, usize)>,
) -> Judged {
    let counterexample = counterexample(pool, model);
    match (replayed, abstracted) {
        (Ok(traces), _) => Judged::Fail(
            Verdict::Fail {
                counterexample: traced(counterexample, traces),
            },
            rival,
        ),
        // Satisfiable only under the abstraction, and not for real.
        (Err((disagreement, _)), Some(query)) => Judged::Unknown(Verdict::Unknown {
            reason: format!(
                "satisfiable only with EXP uninterpreted, and the replay doesn't fail: \
                 {disagreement}"
            ),
            query,
        }),
        (Err((disagreement, refined)), None) => {
            let mut reason = disagreement.to_string();
            if refined > 0 {
                reason = format!(
                    "{reason}; the last of {} models, each with the real Keccak-256, vm.addr, \
                     vm.sign, ecrecover and fork slot values the one before got wrong pinned",
                    refined + 1
                );
            }
            if path.state.history_unconstrained() {
                reason.push_str(
                    "; a vm.roll between block numbers the engine couldn't tell apart left \
                     the EIP-2935 history contract's storage unknown, so the path may rely on \
                     hashes forge doesn't give",
                );
            }
            Judged::Mismatch(
                Verdict::ReplayMismatch {
                    counterexample,
                    reason,
                },
                rival,
            )
        }
    }
}

/// `counterexample` with each of `traces`' calls as a `trace` entry after its call's
/// `call N` entry and the entries under it, the traces of calls it numbers none for, such
/// as a test's own or the invariant's, at its end, and the setUp's, if kept, first.
fn traced(counterexample: Vec<(String, String)>, traces: Traces) -> Vec<(String, String)> {
    let entry = |lines: Vec<String>| (String::from("trace"), lines.join("\n"));
    let mut shown = Vec::with_capacity(counterexample.len());
    if !traces.set_up.is_empty() {
        shown.push((String::from("setUp trace"), traces.set_up.join("\n")));
    }
    let mut calls = traces.calls.into_iter();
    let mut pending = None;
    for (name, value) in counterexample {
        let numbered = name.starts_with("call ");
        if numbered || name == "then" || name == "failed" {
            shown.extend(pending.take().map(entry));
        }
        shown.push((name, value));
        if numbered {
            pending = calls.next();
        }
    }
    shown.extend(pending.map(entry));
    shown.extend(calls.map(entry));
    shown
}

/// At `-vv` and above, `inputs`' traces from a rerun, the setUp's from `-vvv`; none below.
pub(crate) fn traces(options: &Options, inputs: Option<replay::Inputs<'_>>) -> Traces {
    let Some(inputs) = inputs else {
        return Traces::default();
    };
    match replay::trace(inputs) {
        Ok(mut traces) => {
            if options.verbosity < 3 {
                traces.set_up.clear();
            }
            traces
        }
        Err(disagreement) => Traces {
            set_up: Vec::new(),
            calls: vec![vec![format!("no trace: {disagreement}")]],
        },
    }
}

/// What the replay checks for a path that fails as `check` says, under `model`.
fn failure(pool: &ExprPool, model: &Model, check: &Check) -> Failure {
    match check {
        Check::Panic(data) => Failure::Panic(panic_code(pool, model, data)),
        Check::NestedPanic(data) => Failure::NestedPanic(panic_code(pool, model, data)),
        Check::Assertion => Failure::Assertion,
        Check::DsTest => Failure::DsTest,
        Check::Unmet => Failure::Unmet,
    }
}

/// What [`Options::replay_hook`] runs.
pub type ReplayCheck =
    dyn Fn(&replay::Inputs<'_>, Failure, &Result<(), replay::Disagreement>) + Send + Sync;

/// [`Options::replay_hook`].
#[derive(Clone)]
pub struct ReplayHook(pub std::sync::Arc<ReplayCheck>);

impl std::fmt::Debug for ReplayHook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ReplayHook")
    }
}

/// Replays `inputs`, which must fail as `failure` says, then runs `options`' replay hook,
/// and at `-vv` reruns them for their traces.
pub(crate) fn replay(
    options: &Options,
    inputs: replay::Inputs<'_>,
    failure: Failure,
) -> Result<Traces, replay::Disagreement> {
    let traced = (options.verbosity >= 2).then(|| inputs.clone());
    let result = match &options.replay_hook {
        None => replay::replay(inputs, failure),
        Some(hook) => {
            let replayed = inputs.clone();
            let result = replay::replay(inputs, failure);
            (hook.0)(&replayed, failure, &result);
            result
        }
    };
    result?;
    Ok(traces(options, traced))
}

/// Replays a failing path's inputs, which `model` gives, on the concrete interpreter, which
/// must fail the same way.
fn confirm(
    pool: &ExprPool,
    test: &Test<'_>,
    path: &Path,
    model: &Model,
    args: &[Arg],
    check: &Check,
    options: &Options,
) -> Result<Traces, replay::Disagreement> {
    let calls = vec![replay::Call::test(abi::concrete_calldata(
        pool,
        model,
        test.function,
        args,
    ))];
    let env = &options.env;
    let mut inputs = replay_inputs(pool, model, path, test.artifact, test.index, env, calls);
    configure_replay(&mut inputs, test.artifact, test.index, options)
        .map_err(replay::Disagreement::Setup)?;
    replay(options, inputs, failure(pool, model, check))
}

/// Gives `inputs` what the run's `options` set up the test contract with: the balances, the
/// Chimera world with its `deployContracts` and its tester linked by name, and the
/// interpreter's settings. `Err` says why the code to deploy can't be linked.
pub(crate) fn configure_replay(
    inputs: &mut replay::Inputs<'_>,
    artifact: &Artifact,
    index: &Index,
    options: &Options,
) -> Result<(), String> {
    inputs.balances = balances(artifact, options);
    inputs.chimera = options.chimera.is_some();
    if let Some(chimera) = &options.chimera {
        inputs.initcode = initcode(artifact, options)?;
        inputs.installs = chimera_installs(index, chimera)?;
        inputs.deployer = chimera.deployer;
        inputs.start = chimera.start;
    }
    inputs.isolate = options.config.isolate;
    inputs.hardfork = options.config.hardfork;
    inputs.code_size_limit = options.config.code_size_limit;
    inputs.memory_limit = options.config.memory_limit.get();
    inputs.fork.clone_from(&options.fork);
    Ok(())
}

/// The replay of `calls` after the test contract's deployment and `setUp()`, with what
/// the svm cheats on `path` returned under `model`.
fn replay_inputs<'a>(
    pool: &ExprPool,
    model: &Model,
    path: &Path,
    artifact: &Artifact,
    index: &'a Index,
    env: &'a Vars,
    calls: Vec<replay::Call>,
) -> replay::Inputs<'a> {
    let created = path
        .state
        .created()
        .iter()
        .filter_map(|created| {
            Some(match created {
                // Not a cheat's value: the replay has nothing to take from it.
                ouroboros_evm::Created::GasAssumed(_)
                | ouroboros_evm::Created::PreimageAssumed(_) => return None,
                ouroboros_evm::Created::Var(id)
                | ouroboros_evm::Created::Bytes { array: id, .. } => match eval(pool, model, *id) {
                    Value::Bv { value, width: _ } => Created::Word(value),
                    Value::Array(array) => Created::Bytes(array),
                    Value::Bool(holds) => Created::Word(U256::from(u8::from(holds))),
                },
                ouroboros_evm::Created::Calldata { bytes, .. } => {
                    Created::Calldata(concrete_bytes(pool, model, bytes))
                }
                &ouroboros_evm::Created::StateSnapshot(id) => Created::Word(U256::from(id)),
                ouroboros_evm::Created::Reentry { call, .. } => Created::Reentry(
                    call.as_ref()
                        .map(|(_, bytes)| concrete_bytes(pool, model, bytes)),
                ),
                ouroboros_evm::Created::Random { value, .. }
                | ouroboros_evm::Created::StorageSnapshot(value) => match eval(pool, model, *value)
                {
                    Value::Bv { value, width: _ } => Created::Word(value),
                    Value::Array(array) => Created::Bytes(array),
                    Value::Bool(holds) => Created::Word(U256::from(u8::from(holds))),
                },
                &ouroboros_evm::Created::ArbitraryStorage {
                    address,
                    slot,
                    epoch,
                    values,
                } => {
                    let (slot, value) = arbitrary_value(pool, model, slot, values);
                    Created::ArbitraryStorage {
                        address,
                        slot,
                        epoch,
                        value,
                    }
                }
                ouroboros_evm::Created::Storage { array, kept } => Created::Storage {
                    array: match eval(pool, model, *array) {
                        Value::Array(array) => array,
                        Value::Bv { .. } | Value::Bool(_) => {
                            ArrayValue::constant(Width::WORD, Width::WORD, U256::ZERO)
                        }
                    },
                    // Under the model the replay's inputs come from, so a key written at a
                    // symbolic slot is the slot the replay writes.
                    kept: kept
                        .iter()
                        .map(|&key| match key {
                            Word::Concrete(key) => key,
                            Word::Symbolic(key) => match eval(pool, model, key) {
                                Value::Bv { value, width: _ } => value,
                                Value::Bool(_) | Value::Array(_) => U256::ZERO,
                            },
                        })
                        .collect(),
                },
            })
        })
        .collect();
    replay::Inputs {
        calls,
        created: Some(created),
        ..bare_inputs(artifact, index, env)
    }
}

/// The deployment of `artifact` with no calls after `setUp()`, before
/// [`configure_replay`] gives it the run's settings.
pub(crate) fn bare_inputs<'a>(
    artifact: &Artifact,
    index: &'a Index,
    env: &'a Vars,
) -> replay::Inputs<'a> {
    replay::Inputs {
        initcode: artifact.bytecode.clone().unwrap_or_default(),
        set_up: artifact
            .abi
            .function("setUp")
            .and_then(|overloads| overloads.first())
            .map(|set_up| set_up.selector().0),
        calls: Vec::new(),
        balances: Vec::new(),
        chimera: false,
        start: StartBlock::FORGE,
        installs: Vec::new(),
        deployer: Address::ZERO,
        created: None,
        index,
        env,
        isolate: false,
        hardfork: Hardfork::default(),
        code_size_limit: usize::MAX,
        memory_limit: MEMORY_LIMIT,
        fork: None,
    }
}

/// The arguments' values, then the calls `createCalldata` picked on `path` and what each
/// `executeFromHere` did, in the order the path made them, then the svm values, what each
/// `vm.random*` returned, each `snapshotStorage`'s value and the slots `setArbitraryStorage`
/// gave values ([`made`]). A random value in a counterexample is one forge's generator could draw,
/// not necessarily the one `forge test` draws; a storage snapshot's is the model's, which the
/// replay doesn't check.
fn counterexample(
    pool: &ExprPool,
    model: &Model,
    args: &[Arg],
    path: &Path,
) -> Vec<(String, String)> {
    let mut shown: Vec<(String, String)> = args
        .iter()
        .map(|arg| (arg.name.clone(), abi::show(pool, model, arg)))
        .collect();
    shown.extend(
        in_calls(pool, model, path)
            .into_iter()
            .map(|(_, entry)| entry),
    );
    shown.extend(made(pool, model, path));
    shown
}

/// The calls `createCalldata` picked on `path` and what each `executeFromHere` did, under
/// `model`, each with its place among what the path's svm cheats made: the calls each
/// happened in.
pub(crate) fn in_calls(
    pool: &ExprPool,
    model: &Model,
    path: &Path,
) -> Vec<(usize, (String, String))> {
    let (mut picked, mut reentered) = (0usize, 0usize);
    path.state
        .created()
        .iter()
        .enumerate()
        .filter_map(|(at, created)| {
            let entry = match created {
                ouroboros_evm::Created::Calldata { signature, bytes } => (
                    format!("createCalldata {}", next(&mut picked)),
                    format!(
                        "{signature} 0x{}",
                        alloy_primitives::hex::encode(concrete_bytes(pool, model, bytes))
                    ),
                ),
                ouroboros_evm::Created::Reentry { call, bounded } => (
                    format!("svm.executeFromHere {}", next(&mut reentered)),
                    match call {
                        Some((signature, bytes)) => format!(
                            "{signature} 0x{}",
                            alloy_primitives::hex::encode(concrete_bytes(pool, model, bytes))
                        ),
                        None if *bounded => {
                            String::from("returned at once: --reentry-depth reached")
                        }
                        None => String::from("returned at once"),
                    },
                ),
                ouroboros_evm::Created::Var(_)
                | ouroboros_evm::Created::Bytes { .. }
                | ouroboros_evm::Created::Storage { .. }
                | ouroboros_evm::Created::Random { .. }
                | ouroboros_evm::Created::StorageSnapshot(_)
                | ouroboros_evm::Created::StateSnapshot(_)
                | ouroboros_evm::Created::ArbitraryStorage { .. }
                | ouroboros_evm::Created::GasAssumed(_)
                | ouroboros_evm::Created::PreimageAssumed(_) => return None,
            };
            Some((at, entry))
        })
        .collect()
}

/// `counter`'s value, which it then counts past.
fn next(counter: &mut usize) -> usize {
    let value = *counter;
    *counter += 1;
    value
}

/// What `path`'s svm and `vm.random*` cheats made under `model`, besides [`in_calls`].
pub(crate) fn made(pool: &ExprPool, model: &Model, path: &Path) -> Vec<(String, String)> {
    let created = path.state.created();
    let symbols = created.iter().filter_map(|created| match created {
        ouroboros_evm::Created::Var(id) => Some((
            symbol(pool, *id),
            match eval(pool, model, *id) {
                Value::Bv { value, width } if width == Width::ADDRESS => format!("{value:#042x}"),
                Value::Bv { value, width } if width.bits() == 1 => (!value.is_zero()).to_string(),
                Value::Bv { value, width } if width.bits() < 256 => format!("{value:#x}"),
                Value::Bv { value, width: _ } => value.to_string(),
                Value::Bool(holds) => holds.to_string(),
                Value::Array(_) => String::from("an array"),
            },
        )),
        ouroboros_evm::Created::Bytes { array, size } => {
            let bytes: Vec<u8> = match eval(pool, model, *array) {
                Value::Array(array) => (0..*size)
                    .map(|index| u8::try_from(array.get(U256::from(index))).unwrap_or(0))
                    .collect(),
                Value::Bv { .. } | Value::Bool(_) => Vec::new(),
            };
            Some((
                symbol(pool, *array),
                format!("0x{}", alloy_primitives::hex::encode(bytes)),
            ))
        }
        ouroboros_evm::Created::Calldata { .. }
        | ouroboros_evm::Created::Storage { .. }
        | ouroboros_evm::Created::Random { .. }
        | ouroboros_evm::Created::StorageSnapshot(_)
        | ouroboros_evm::Created::StateSnapshot(_)
        | ouroboros_evm::Created::ArbitraryStorage { .. }
        | ouroboros_evm::Created::Reentry { .. }
        | ouroboros_evm::Created::GasAssumed(_)
        | ouroboros_evm::Created::PreimageAssumed(_) => None,
    });
    let random = created
        .iter()
        .filter_map(|created| match created {
            ouroboros_evm::Created::Random { cheat, value, len } => Some((cheat, value, len)),
            ouroboros_evm::Created::Var(_)
            | ouroboros_evm::Created::Bytes { .. }
            | ouroboros_evm::Created::Calldata { .. }
            | ouroboros_evm::Created::Storage { .. }
            | ouroboros_evm::Created::StorageSnapshot(_)
            | ouroboros_evm::Created::StateSnapshot(_)
            | ouroboros_evm::Created::ArbitraryStorage { .. }
            | ouroboros_evm::Created::Reentry { .. }
            | ouroboros_evm::Created::GasAssumed(_)
            | ouroboros_evm::Created::PreimageAssumed(_) => None,
        })
        .enumerate()
        .map(|(index, (cheat, value, len))| {
            let shown = match eval(pool, model, *value) {
                Value::Bv { value, width: _ } => show_random(cheat, value),
                Value::Bool(holds) => holds.to_string(),
                Value::Array(array) => {
                    let bytes: Vec<u8> = (0..len.unwrap_or(0))
                        .map(|index| u8::try_from(array.get(U256::from(index))).unwrap_or(0))
                        .collect();
                    format!("0x{}", alloy_primitives::hex::encode(bytes))
                }
            };
            (format!("vm.{cheat} {index}"), shown)
        });
    // Not checked by the replay, which takes them from the model.
    let snapshots = created
        .iter()
        .filter_map(|created| match created {
            ouroboros_evm::Created::StorageSnapshot(value) => Some(value),
            ouroboros_evm::Created::StateSnapshot(_)
            | ouroboros_evm::Created::Var(_)
            | ouroboros_evm::Created::Bytes { .. }
            | ouroboros_evm::Created::Calldata { .. }
            | ouroboros_evm::Created::Storage { .. }
            | ouroboros_evm::Created::Random { .. }
            | ouroboros_evm::Created::ArbitraryStorage { .. }
            | ouroboros_evm::Created::Reentry { .. }
            | ouroboros_evm::Created::GasAssumed(_)
            | ouroboros_evm::Created::PreimageAssumed(_) => None,
        })
        .enumerate()
        .map(|(index, value)| {
            let shown = match eval(pool, model, *value) {
                Value::Bv { value, width: _ } => value.to_string(),
                Value::Bool(holds) => holds.to_string(),
                Value::Array(_) => String::from("an array"),
            };
            (
                format!("svm.snapshotStorage {index} (from the model)"),
                shown,
            )
        });
    // A slot read twice under different names is shown once.
    let mut shown = BTreeSet::new();
    let arbitrary = created.iter().filter_map(move |created| match created {
        &ouroboros_evm::Created::ArbitraryStorage {
            address,
            slot,
            epoch,
            values,
        } => {
            let (slot, value) = arbitrary_value(pool, model, slot, values);
            shown.insert((epoch, address, slot)).then(|| {
                (
                    format!("vm.setArbitraryStorage mark {epoch}: {address} slot {slot}"),
                    value.to_string(),
                )
            })
        }
        ouroboros_evm::Created::Var(_)
        | ouroboros_evm::Created::Bytes { .. }
        | ouroboros_evm::Created::Calldata { .. }
        | ouroboros_evm::Created::Storage { .. }
        | ouroboros_evm::Created::Random { .. }
        | ouroboros_evm::Created::StorageSnapshot(_)
        | ouroboros_evm::Created::StateSnapshot(_)
        | ouroboros_evm::Created::Reentry { .. }
        | ouroboros_evm::Created::GasAssumed(_)
        | ouroboros_evm::Created::PreimageAssumed(_) => None,
    });
    symbols
        .chain(random)
        .chain(snapshots)
        .chain(arbitrary)
        .collect()
}

/// The name a test gave an svm variable, `id`, without the number the pool adds.
fn symbol(pool: &ExprPool, id: ExprId) -> String {
    let ouroboros_expr::Node::Var(var) = pool.node(id) else {
        return String::from("svm value");
    };
    let name = pool.var_name(*var);
    name.split_once('#')
        .map_or(name, |(name, _)| name)
        .to_owned()
}

/// The word a `vm.random*` cheat named `cheat` returned, as Solidity would write its type.
fn show_random(cheat: &str, value: U256) -> String {
    let bytes = value.to_be_bytes::<32>();
    match cheat {
        "randomInt" => alloy_primitives::I256::from_raw(value).to_string(),
        "randomAddress" => alloy_primitives::Address::from_word(value.into()).to_checksum(None),
        "randomBool" => (!value.is_zero()).to_string(),
        "randomBytes4" | "randomBytes8" => {
            let len = if cheat == "randomBytes4" { 4 } else { 8 };
            format!(
                "0x{}",
                alloy_primitives::hex::encode(bytes.get(..len).unwrap_or_default())
            )
        }
        _ => value.to_string(),
    }
}

#[expect(
    clippy::expect_used,
    reason = "the runner builds conditions only from bytes and words the engine produced"
)]
fn sorted(result: Result<ExprId, ouroboros_expr::SortError>) -> ExprId {
    result.expect("well-sorted operands")
}

/// The 32-bit value of four bytes, the first the highest.
pub(crate) fn concat_bytes(pool: &mut ExprPool, [a, b, c, d]: [ExprId; 4]) -> ExprId {
    let high = sorted(pool.concat(a, b));
    let low = sorted(pool.concat(c, d));
    sorted(pool.concat(high, low))
}

/// `bytes` under `model`.
fn concrete_bytes(pool: &ExprPool, model: &Model, bytes: &[Byte]) -> Vec<u8> {
    bytes
        .iter()
        .map(|&byte| match byte {
            Byte::Concrete(value) => value,
            Byte::Symbolic(id) => match eval(pool, model, id) {
                Value::Bv { value, width: _ } => value.byte(0),
                Value::Bool(_) | Value::Array(_) => 0,
            },
        })
        .collect()
}

fn byte_expr(pool: &mut ExprPool, byte: Byte) -> ExprId {
    match byte {
        Byte::Concrete(value) => sorted(pool.bv_const(U256::from(value), Width::BYTE)),
        Byte::Symbolic(id) => id,
    }
}

fn word_expr(pool: &mut ExprPool, word: Word) -> ExprId {
    match word {
        Word::Concrete(value) => pool.word(value),
        Word::Symbolic(id) => id,
    }
}

/// The condition under which `data` is `Panic(code)` for a code in `codes`: by default
/// `Panic(1)`, the revert of a failing `assert`.
fn is_failing_panic(pool: &mut ExprPool, data: &[Byte], codes: &PanicCodes) -> ExprId {
    if data.len() != 36 {
        return pool.bool_const(false);
    }
    let matches = |pool: &mut ExprPool, bytes: &[Byte], want: &[u8]| {
        let mut all = pool.bool_const(true);
        for (&byte, &want) in bytes.iter().zip(want) {
            let byte = byte_expr(pool, byte);
            let want = sorted(pool.bv_const(U256::from(want), Width::BYTE));
            let equal = sorted(pool.eq(byte, want));
            all = sorted(pool.and(all, equal));
        }
        all
    };
    let (selector, code) = data.split_at(4);
    let selected = matches(pool, selector, &PANIC);
    let coded = match codes {
        PanicCodes::Any => pool.bool_const(true),
        PanicCodes::Only(codes) => {
            let mut any = pool.bool_const(false);
            for want in codes {
                let equal = matches(pool, code, &want.to_be_bytes::<32>());
                any = sorted(pool.or(any, equal));
            }
            any
        }
    };
    sorted(pool.and(selected, coded))
}

/// The code of the `Panic(code)` revert `data` under `model`.
fn panic_code(pool: &ExprPool, model: &Model, data: &[Byte]) -> U256 {
    let mut code = [0u8; 32];
    for (out, &byte) in code.iter_mut().zip(data.iter().skip(4)) {
        *out = match byte {
            Byte::Concrete(value) => value,
            Byte::Symbolic(id) => match eval(pool, model, id) {
                Value::Bv { value, width: _ } => value.byte(0),
                Value::Bool(_) | Value::Array(_) => 0,
            },
        };
    }
    U256::from_be_bytes(code)
}

/// The condition under which DSTest's `failed` flag is set in the state `path` leaves.
fn dstest_failed(pool: &mut ExprPool, path: &Path) -> ExprId {
    let Some(storage) = path.state.storage(CHEATCODES) else {
        return pool.bool_const(false);
    };
    let mut slot = [0u8; 32];
    slot[..6].copy_from_slice(b"failed");
    let key = Word::Concrete(U256::from_be_bytes(slot));
    #[expect(
        clippy::expect_used,
        reason = "only a read at a symbolic key compares with the initial slots"
    )]
    let flag = storage
        .load(pool, key, &mut PathFacts::new(path.state.constraints()))
        .expect("the flag's key is concrete");
    let flag = word_expr(pool, flag);
    let zero = pool.word(U256::ZERO);
    let unset = sorted(pool.eq(flag, zero));
    let set = sorted(pool.not(unset));
    // A revert to a state snapshot restores the slot, but forge still fails the test.
    match path.state.snapshot_failure() {
        Some(failure) => sorted(pool.or(set, failure)),
        None => set,
    }
}

/// How a target call's `path` ends in an invariant run, where a failing panic in a frame
/// below the transaction's own fails it too: an `assert` that fails is a failure even when
/// a caller catches the revert, as when a callback asserts and the contract that called it
/// reverts on its failure. `check_` tests and invariant functions are judged by
/// [`outermost_ending`] instead, as forge and halmos judge them: one that catches a failed
/// `assert` passes.
fn ending(pool: &mut ExprPool, path: &Path, codes: &PanicCodes) -> Ending {
    let outermost = outermost_ending(pool, path, codes);
    let mut symbolic = None;
    for data in path.state.nested_panics() {
        let failing = is_failing_panic(pool, data, codes);
        match pool.bool_value(failing) {
            Some(true) => return Ending::Fails(failing, Check::NestedPanic(data.clone())),
            Some(false) => {}
            None => {
                symbolic.get_or_insert((failing, data));
            }
        }
    }
    // Panic data that is only symbolically a failing panic comes from a hand-built revert,
    // never from `assert`. It counts on a path that otherwise passes; on any other, the
    // path's own ending stands.
    match (outermost, symbolic) {
        (Ending::Passes, Some((failing, data))) => {
            Ending::Fails(failing, Check::NestedPanic(data.clone()))
        }
        (outermost, _) => outermost,
    }
}

/// How a `check_` test's `path` ends: as [`outermost_ending`] says, except that a revert
/// for an unmet `expectRevert` or `expectEmit` fails, as in forge. A target call in an
/// invariant run that reverts with it is a revert, which forge ignores too.
fn test_ending(pool: &mut ExprPool, path: &Path, codes: &PanicCodes) -> Ending {
    if let Outcome::Halted(Halt::Revert(data)) = &path.outcome
        && let Some(data) = data.bytes().and_then(|data| {
            data.iter()
                .map(|byte| byte.concrete())
                .collect::<Option<Vec<u8>>>()
        })
        && ouroboros_evm::expect::unmet(&data)
    {
        return Ending::Fails(pool.bool_const(true), Check::Unmet);
    }
    outermost_ending(pool, path, codes)
}

/// How `path` ends, from its outermost frame alone.
fn outermost_ending(pool: &mut ExprPool, path: &Path, codes: &PanicCodes) -> Ending {
    let condition = match &path.outcome {
        Outcome::Stuck(stuck) => return Ending::Stuck(stuck.clone()),
        Outcome::AssumedAway => return Ending::AssumedAway,
        Outcome::AssertionFailed { pc: _ } => (pool.bool_const(true), Check::Assertion),
        Outcome::Halted(Halt::Revert(data)) => {
            // A panic's data is 36 bytes: the selector and the code.
            let (has, data) = data.with_len(pool, 36);
            if pool.bool_value(has) == Some(false) {
                return Ending::Reverts;
            }
            let panics = is_failing_panic(pool, &data, codes);
            let condition = sorted(pool.and(has, panics));
            if pool.bool_value(condition) == Some(false) {
                return Ending::Reverts;
            }
            (condition, Check::Panic(data))
        }
        Outcome::Halted(Halt::Stop | Halt::Return(_)) => {
            let condition = dstest_failed(pool, path);
            if pool.bool_value(condition) == Some(false) {
                return Ending::Passes;
            }
            (condition, Check::DsTest)
        }
        Outcome::Halted(
            Halt::InvalidOpcode(_)
            | Halt::InvalidJump
            | Halt::StackUnderflow
            | Halt::StackOverflow
            | Halt::MemoryLimit
            | Halt::StateChangeInStaticCall
            | Halt::ReturnDataOutOfBounds
            | Halt::InitCodeSizeLimit
            | Halt::InvalidDeployedCode
            | Halt::CreateCollision,
        ) => return Ending::Reverts,
    };
    Ending::Fails(condition.0, condition.1)
}

enum Decision {
    /// These inputs reach the path and make it fail. With `abstracted`, the query that
    /// found them, which holds only with `EXP` left uninterpreted: only a replay can tell.
    Fails {
        model: Model,
        abstracted: Option<String>,
        /// The rival the model came from, when it was taken because Bitwuzla reached its limit.
        rival: Option<SolverKind>,
    },
    /// No input reaches the path and fails.
    Holds,
    Unknown {
        reason: String,
        query: String,
    },
}

/// Whether some input reaches one of a test's paths of one kind, worked out only as far as
/// needed: each path's witness when it is added, then the solver for the rest, only when
/// the verdict asks.
#[derive(Default)]
pub(crate) struct Reached {
    found: bool,
    /// The paths whose witnesses don't reach them, while none has been found.
    pending: Vec<Path>,
}

pub(crate) enum Reach {
    Yes,
    No,
    /// The solver couldn't decide some path, and none was found reachable.
    Unknown(Verdict),
}

impl Reached {
    pub(crate) fn add(&mut self, pool: &mut ExprPool, path: &Path) {
        if self.found {
            return;
        }
        let mut query = pool.bool_const(true);
        for &constraint in path.state.constraints() {
            query = sorted(pool.and(query, constraint));
        }
        if path
            .state
            .witness()
            .and_then(|witness| real_witness(pool, witness, query))
            .is_some()
        {
            self.found = true;
            self.pending.clear();
        } else {
            self.pending.push(path.clone());
        }
    }

    pub(crate) fn any(self, pool: &mut ExprPool, solver: Asker<'_>) -> Result<Reach, SolverError> {
        if self.found {
            return Ok(Reach::Yes);
        }
        let reached = pool.bool_const(true);
        for path in &self.pending {
            prefetch(pool, path, reached, solver);
        }
        let mut unknown = None;
        for path in &self.pending {
            match decide(pool, path, reached, None, solver)? {
                Decision::Fails { .. } => return Ok(Reach::Yes),
                Decision::Holds => {}
                Decision::Unknown { reason, query } => {
                    unknown.get_or_insert_with(|| Verdict::Unknown {
                        reason: format!("whether any input reaches the path: {reason}"),
                        query,
                    });
                }
            }
        }
        Ok(unknown.map_or(Reach::No, Reach::Unknown))
    }
}

/// The witness as a model of `query`, if it satisfies it with every hash the real
/// Keccak-256. The witness picks hash values freely, so two different inputs may share a
/// hash in it; with the real hash it is a counterexample whatever the solver assumes.
fn real_witness(pool: &ExprPool, witness: &Model, query: ExprId) -> Option<Model> {
    let model = witness.with_real_functions(pool);
    (eval(pool, &model, query) == Value::Bool(true)).then_some(model)
}

/// For `--diagnose`, a `slices` line: `conjuncts` split into groups that share no variable,
/// and the groups `witness` satisfies with the real hash functions, which a query wouldn't
/// need to send. After the query's hash and purpose: conjuncts, groups, groups satisfied,
/// their conjuncts, nodes in all, theirs, and the satisfied groups that apply a function,
/// whose values a model of the other groups would have to agree with.
fn slices_event(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    witness: Option<&Model>,
    (hash, purpose): (impl std::fmt::Display, &str),
) {
    let mut label: Vec<usize> = (0..conjuncts.len()).collect();
    let mut owner: BTreeMap<VarId, usize> = BTreeMap::new();
    for (i, &conjunct) in conjuncts.iter().enumerate() {
        for var in pool.free_vars(conjunct) {
            let first = *owner.entry(var).or_insert(i);
            let (Some(&mine), Some(&theirs)) = (label.get(i), label.get(first)) else {
                continue;
            };
            if mine != theirs {
                for l in &mut label {
                    if *l == theirs {
                        *l = mine;
                    }
                }
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<ExprId>> = BTreeMap::new();
    for (&l, &conjunct) in label.iter().zip(conjuncts) {
        groups.entry(l).or_default().push(conjunct);
    }
    let real = witness.map(|witness| witness.with_real_functions(pool));
    let (mut satisfied, mut satisfied_conjuncts, mut satisfied_nodes, mut applying) = (0, 0, 0, 0);
    let mut nodes = 0;
    for group in groups.values() {
        let reached = pool.reachable_all(group);
        nodes += reached.len();
        let holds = real.as_ref().is_some_and(|model| {
            group
                .iter()
                .all(|&c| eval(pool, model, c) == Value::Bool(true))
        });
        if holds {
            satisfied += 1;
            satisfied_conjuncts += group.len();
            satisfied_nodes += reached.len();
            if reached.iter().any(|&id| {
                matches!(
                    pool.node(id),
                    ouroboros_expr::Node::Apply { fun: _, args: _ }
                )
            }) {
                applying += 1;
            }
        }
    }
    let fields: [&dyn std::fmt::Display; 9] = [
        &hash,
        &purpose,
        &conjuncts.len(),
        &groups.len(),
        &satisfied,
        &satisfied_conjuncts,
        &nodes,
        &satisfied_nodes,
        &applying,
    ];
    diagnose::event("slices", &fields);
}

/// `condition` and every constraint of `path`.
fn with_constraints(pool: &mut ExprPool, path: &Path, condition: ExprId) -> ExprId {
    let mut query = condition;
    for &constraint in path.state.constraints() {
        query = sorted(pool.and(query, constraint));
    }
    query
}

/// The path's witness as a model, when it shows `condition` with the real hash functions.
/// A query that reads a fork's unfetched slots is checked with each slot the witness reads
/// at the `fork`'s value there instead of the witness's own, which may not be the chain's;
/// without a fork it gets no answer here. That holds for a `condition` of `true` too, which
/// asks for a failing path's input as well as a state's.
fn witness_fails(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    fork: Option<&ouroboros_fork::Fork>,
) -> Option<Model> {
    let query = with_constraints(pool, path, condition);
    let reads_fork = pool.reachable(query).into_iter().any(|term| {
        matches!(pool.node(term), &Node::Apply { fun, args: _ }
            if ouroboros_evm::fork_slots_account(pool, fun).is_some())
    });
    let witness = path.state.witness()?;
    if !reads_fork {
        return real_witness(pool, witness, query);
    }
    let fork = fork?;
    let slot = |pool: &ExprPool, fun: FunId, args: &[(U256, Width)]| {
        fork_slot(Some(fork), pool, fun, args)
    };
    let model = realized(pool, query, witness, &slot, FORK_WITNESS_ROUNDS).ok()??;
    (eval(pool, &model, query) == Value::Bool(true)).then_some(model)
}

/// How many times [`witness_fails`] sets a witness's fork slots to the chain's values: a
/// slot's value can move the key of a later read, which the next round fetches.
const FORK_WITNESS_ROUNDS: usize = 16;

/// The fork's value of the slot that an application of a
/// [`ouroboros_evm::fork_slots`] function reads, for [`ouroboros_smt::Unknown`]; `None`
/// for any other function, without a fork, or when the fetch fails.
fn fork_slot(
    fork: Option<&ouroboros_fork::Fork>,
    pool: &ExprPool,
    fun: FunId,
    args: &[(U256, Width)],
) -> Option<U256> {
    let account = ouroboros_evm::fork_slots_account(pool, fun)?;
    let &[(key, _)] = args else {
        return None;
    };
    fork?.slot(account, key).ok()
}

/// [`decide`]'s answer from evaluating the query at every assignment, when its variables
/// have few enough bits. Without the axioms, which only describe the real hash functions
/// that evaluation computes.
fn enumerated(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    pinned: Option<ExprId>,
) -> Option<Decision> {
    let conjuncts = enumerable(pool, path, condition, pinned);
    let started = Instant::now();
    let enumerated = enumerate::decide(pool, &conjuncts)?;
    if diagnose::enabled() {
        let verdict = match &enumerated {
            Enumerated::Sat(_) => "sat",
            Enumerated::Unsat => "unsat",
        };
        let took = started.elapsed().as_millis();
        let fields: [&dyn std::fmt::Display; 4] =
            [&"-", &purpose(pool, condition), &verdict, &took];
        diagnose::event("enumerate", &fields);
    }
    Some(match enumerated {
        Enumerated::Sat(model) => Decision::Fails {
            model,
            abstracted: None,
            rival: None,
        },
        Enumerated::Unsat => Decision::Holds,
    })
}

/// [`decide`]'s answer from eliminating the XOR relations among `conjuncts` (the path's
/// constraints, the condition and any pin, without the hash axioms), starting from the
/// path's witness. Its model holds on every conjunct with the real hash functions.
fn eliminated(pool: &ExprPool, path: &Path, conjuncts: &[ExprId]) -> Option<Decision> {
    let none = Model::new();
    let witness = path.state.witness().unwrap_or(&none);
    match xor::solve(pool, conjuncts, &[conjuncts], witness) {
        Solved::Unsat => Some(Decision::Holds),
        Solved::Sat(model) => Some(Decision::Fails {
            model,
            abstracted: None,
            rival: None,
        }),
        Solved::NotApplicable(_) => None,
    }
}

/// The conjuncts [`enumerated`] tries: the path's constraints, `condition` and `pinned`.
fn enumerable(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    pinned: Option<ExprId>,
) -> Vec<ExprId> {
    let mut query = with_constraints(pool, path, condition);
    if let Some(pinned) = pinned {
        query = sorted(pool.and(query, pinned));
    }
    conjuncts(pool, query)
}

/// Writes, for `--diagnose`, a `branch` line and a query for each side the branch checker
/// left undecided. `depth`, `parent` and `target` name the call it was in: an invariant
/// search's depth and parent node, `-` for a test's own call.
pub(crate) fn record_inconclusive(
    pool: &mut ExprPool,
    sides: &[Inconclusive],
    depth: &dyn std::fmt::Display,
    parent: &dyn std::fmt::Display,
    target: &str,
) {
    for side in sides {
        let Some(&condition) = side.side.last() else {
            continue;
        };
        let Ok(script) = core_script(pool, &side.side) else {
            continue;
        };
        let class = print(pool, condition).map_or_else(
            |_| "-".to_owned(),
            |own| diagnose::class_letters(own.class()),
        );
        let shapes: Vec<String> = (side.side.iter())
            .map(|&conjunct| snapshot::shape(pool, conjunct, SHAPE_DEPTH))
            .collect();
        let hash = query_hash(script.text());
        diagnose::branch_file(hash, &script, &shapes.join("\n"));
        let bytes = script.text().len();
        let location = format!("{}@{}", side.account, side.pc.get());
        let fields: [&dyn std::fmt::Display; 7] =
            [&hash, depth, parent, &target, &bytes, &class, &location];
        diagnose::event("branch", &fields);
    }
}

/// How many levels of operators a conjunct's shape keeps in `--diagnose`'s branch records.
const SHAPE_DEPTH: usize = 3;

/// The query for `side`, a path's constraints and then a condition, with each conjunct
/// asserted as `c<i>` so that a solver's unsat core names the ones it needed, and the hash
/// axioms its terms need unnamed.
fn core_script(pool: &mut ExprPool, side: &[ExprId]) -> Result<Script, PrintError> {
    let mut query = pool.bool_const(true);
    for &conjunct in side {
        query = sorted(pool.and(query, conjunct));
    }
    let keccak = sorted(keccak_axioms(pool, query));
    let with_keccak = sorted(pool.and(query, keccak));
    let crypto = sorted(crypto_axioms(pool, with_keccak));
    print_named(pool, side, &[keccak, crypto])
}

/// The final query [`decide`] sends the solver for `path` and `condition`, with `pinned`, if
/// any, from [`judge`]'s refinements or [`by_candidate`].
fn script(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    pinned: Option<ExprId>,
) -> Result<Script, PrintError> {
    let query = final_query(pool, path, condition, pinned);
    // The query asserts all of these, so what they bound stays bounded in its models.
    let mut asserted = path.state.constraints().to_vec();
    asserted.push(condition);
    asserted.extend(pinned);
    let pool: &ExprPool = pool;
    let mut bounds = Bounds::new(pool, &asserted);
    print_bounded(pool, query, &mut |id| bounds.upper(pool, id))
}

/// The assertion [`script`] prints: the path, the condition, `pinned` and the axioms.
fn final_query(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    pinned: Option<ExprId>,
) -> ExprId {
    let mut query = with_constraints(pool, path, condition);
    if let Some(pinned) = pinned {
        query = sorted(pool.and(query, pinned));
    }
    let query = with_constants(pool, query);
    // Solvers see `mulDiv`'s and the 512-bit product's arithmetic as what it computes.
    let query = pool.unoptimize(query).unwrap_or(query);
    let axioms = sorted(keccak_axioms(pool, query));
    let query = sorted(pool.and(query, axioms));
    let axioms = sorted(crypto_axioms(pool, query));
    sorted(pool.and(query, axioms))
}

/// `query` with the variables its conjuncts pin to constants replaced by them
/// ([`ExprPool::with_constants`]).
fn with_constants(pool: &mut ExprPool, query: ExprId) -> ExprId {
    let conjuncts = conjuncts(pool, query);
    let Ok(Some((substituted, _))) = pool.with_constants(&conjuncts, &[]) else {
        return query;
    };
    substituted
        .into_iter()
        .fold(pool.bool_const(true), |query, conjunct| {
            sorted(pool.and(query, conjunct))
        })
}

/// The top-level conjuncts of `query`.
fn conjuncts(pool: &ExprPool, query: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut stack = vec![query];
    while let Some(id) = stack.pop() {
        if let ouroboros_expr::Node::And(a, b) = *pool.node(id) {
            stack.extend([b, a]);
        } else {
            out.push(id);
        }
    }
    out
}

/// Has the solver's workers start on the query [`decide`] will send for `path` and
/// `condition`, if it sends one. The query is built whether or not there are workers, so
/// the pool, and with it every later query, is the same for any number of them; building
/// it again in [`decide`] adds nothing to the pool.
fn prefetch(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    asker: Asker<'_>,
) -> Option<Ticket> {
    if witness_fails(pool, path, condition, asker.fork).is_some() {
        return None;
    }
    if asker.round.is_some_and(|round| round.too_late()) {
        return None;
    }
    let enumerable = enumerable(pool, path, condition, None);
    if enumerate::applies(pool, &enumerable) || eliminated(pool, path, &enumerable).is_some() {
        return None;
    }
    let script = script(pool, path, condition, None).ok()?;
    let query = final_query(pool, path, condition, None);
    if asker.in_house && in_house_unsat(pool, &script, &conjuncts(pool, query)) {
        return None;
    }
    if diagnose::enabled() {
        let hash = query_hash(script.text());
        let bytes = script.text().len();
        diagnose::event("prefetch", &[&hash, &purpose(pool, condition), &bytes]);
        diagnose::query_file("queries", hash, &script);
    }
    asker.solver.prefetch(pool, &script)
}

/// Whether the in-house solver proves `conjuncts`, the final query `script` prints,
/// unsatisfiable. Only its `unsat` is used: its models are of a lifting that leaves
/// Keccak and storage reads free, which the race decides better. On 92 of Morpho's
/// nonlinear reachability queries it proved 35 unsat in 0.4 s, 16 of them ones whose
/// abstracted text has a spurious model, and gave up on the others in 1.5 s.
fn in_house_unsat(pool: &ExprPool, script: &Script, conjuncts: &[ExprId]) -> bool {
    if !script.class().nonlinear {
        return false;
    }
    let started = Instant::now();
    let (lifted, _) = lift::check(pool, conjuncts, exact_limits(pool, conjuncts));
    let unsat = matches!(lifted, Lifted::Unsat);
    if diagnose::enabled() {
        let verdict = match lifted {
            Lifted::Sat(_) => "sat",
            Lifted::Unsat => "unsat",
            Lifted::Unknown => "unknown",
            Lifted::Spurious => "spurious",
        };
        let hash = query_hash(script.text());
        let took = started.elapsed().as_millis();
        diagnose::event("in-house", &[&hash, &verdict, &took]);
    }
    unsat
}

/// A failing model found with the term bisection splits pinned to the one value it ended
/// on ([`ouroboros_branch::bisection_candidate`]), if any. Bit tests of one input, as
/// TickMath's twenty, leave the solvers too many combinations: TickMath v4's strict check
/// timed out in all three at 60 s, while stage 1 alone narrows the tick to one value. A
/// model of the pinned query is one of the query itself; its `unsat` says nothing about the
/// other values, so anything but a failing model goes on to the solvers as before.
fn by_candidate(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    conjuncts: &[ExprId],
    asker: Asker<'_>,
) -> Result<Option<Decision>, SolverError> {
    let Some((term, value)) = ouroboros_branch::bisection_candidate(pool, conjuncts) else {
        return Ok(None);
    };
    let ouroboros_expr::Sort::BitVec(width) = pool.sort(term) else {
        return Ok(None);
    };
    let Ok(pin) = pool
        .bv_const(value, width)
        .and_then(|value| pool.eq(term, value))
    else {
        return Ok(None);
    };
    let decision = decide(pool, path, condition, Some(pin), asker)?;
    let found = matches!(
        decision,
        Decision::Fails {
            model: _,
            abstracted: None,
            rival: _,
        }
    );
    diagnose::event(
        "candidate",
        &[
            &"-",
            &purpose(pool, condition),
            &if found { "fails" } else { "open" },
        ],
    );
    Ok(found.then_some(decision))
}

/// What a query asks, as `-v`, the dumps and `--diagnose` name it: whether the path is reached at
/// all, or whether it fails.
fn purpose(pool: &ExprPool, condition: ExprId) -> &'static str {
    if pool.bool_value(condition) == Some(true) {
        "reach"
    } else {
        "fails"
    }
}

/// [`prefetch`] for the query judging a path that ends in `ending` needs, if any.
fn prefetch_ending(
    pool: &mut ExprPool,
    path: &Path,
    ending: &Ending,
    solver: Asker<'_>,
) -> Option<Ticket> {
    match ending {
        Ending::Fails(condition, _) => prefetch(pool, path, *condition, solver),
        Ending::Stuck(stuck)
            if !matches!(
                stuck.reason,
                StuckReason::LoopBound | StuckReason::HarnessReentry
            ) =>
        {
            let reached = pool.bool_const(true);
            prefetch(pool, path, reached, solver)
        }
        Ending::Stuck(_) | Ending::Passes | Ending::Reverts | Ending::AssumedAway => None,
    }
}

/// Whether some input both reaches `path` and makes `condition` hold, with `pinned`, if
/// any. The path's witness answers without the solver when it already satisfies the
/// condition and nothing is pinned: it is what pinning refines.
fn decide(
    pool: &mut ExprPool,
    path: &Path,
    condition: ExprId,
    pinned: Option<ExprId>,
    asker: Asker<'_>,
) -> Result<Decision, SolverError> {
    let solver = asker.solver;
    if pinned.is_none()
        && let Some(model) = witness_fails(pool, path, condition, asker.fork)
    {
        diagnose::event("decide", &[&"-", &purpose(pool, condition), &"witness"]);
        decided_without_solver(asker, pool, condition, "sat by the path's witness");
        record_decision(pool, condition, ("sat", "witness", Duration::ZERO), None);
        return Ok(Decision::Fails {
            model,
            abstracted: None,
            rival: None,
        });
    }
    if asker.round.is_some_and(|round| round.too_late()) {
        return Ok(Decision::Unknown {
            reason: String::from(hunt::TIME_UP),
            query: String::new(),
        });
    }
    if let Some(enumerated) = enumerated(pool, path, condition, pinned) {
        let verdict = if matches!(enumerated, Decision::Holds) {
            "unsat"
        } else {
            "sat"
        };
        decided_without_solver(asker, pool, condition, &format!("{verdict} by enumeration"));
        record_decision(
            pool,
            condition,
            (verdict, "enumeration", Duration::ZERO),
            None,
        );
        return Ok(enumerated);
    }
    let relations = enumerable(pool, path, condition, pinned);
    if let Some(eliminated) = eliminated(pool, path, &relations) {
        let verdict = if matches!(eliminated, Decision::Holds) {
            "unsat"
        } else {
            "sat"
        };
        diagnose::event(
            "decide",
            &[&"-", &purpose(pool, condition), &verdict, &"xor"],
        );
        decided_without_solver(asker, pool, condition, &format!("{verdict} by elimination"));
        record_decision(
            pool,
            condition,
            (verdict, "elimination", Duration::ZERO),
            None,
        );
        return Ok(eliminated);
    }
    let script = match script(pool, path, condition, pinned) {
        Ok(script) => script,
        Err(error) => {
            return Ok(Decision::Unknown {
                reason: format!("could not print the query: {error}"),
                query: String::new(),
            });
        }
    };
    let unknown = |reason: String| Decision::Unknown {
        reason,
        query: script.text().to_owned(),
    };
    let query = final_query(pool, path, condition, pinned);
    let conjuncts = conjuncts(pool, query);
    if diagnose::enabled() {
        let hash = query_hash(script.text());
        slices_event(
            pool,
            &conjuncts,
            path.state.witness(),
            (hash, purpose(pool, condition)),
        );
    }
    // A held prefetch means `prefetch` tried the in-house solver already.
    let ahead = solver.prefetched(pool, &script);
    if asker.in_house && !ahead && in_house_unsat(pool, &script, &conjuncts) {
        let hash = query_hash(script.text());
        diagnose::event(
            "decide",
            &[&hash, &purpose(pool, condition), &"unsat", &"in-house"],
        );
        decided_without_solver(asker, pool, condition, "unsat by the branch checker");
        let decided = ("unsat", "the branch checker", Duration::ZERO);
        record_decision(pool, condition, decided, Some(&script));
        return Ok(Decision::Holds);
    }
    if asker.in_house
        && pinned.is_none()
        && let Some(found) = by_candidate(pool, path, condition, &conjuncts, asker)?
    {
        return Ok(found);
    }
    let pool: &ExprPool = pool;
    let asked = Instant::now();
    let (checked, cut, raced) = checked_with_cuts(pool, &script, &conjuncts, asker, ahead);
    let checked = checked?;
    let waited = asked.elapsed();
    let (verdict, by) = decided_by(&checked, cut.as_ref(), raced.as_ref());
    record_decision(pool, condition, (verdict, &by, waited), Some(&script));
    if asker.verbosity >= 4 || (asker.verbosity >= 1 && waited >= SLOW_QUERY) {
        progress::event(&query_line(
            purpose(pool, condition),
            (verdict, &by),
            (waited, checked.ahead),
            script.text().len(),
        ));
    }
    if diagnose::enabled() {
        let waited = waited.as_millis();
        let hash = query_hash(script.text());
        let fields: [&dyn std::fmt::Display; 5] =
            [&hash, &purpose(pool, condition), &verdict, &by, &waited];
        diagnose::event("decide", &fields);
    }
    let rival = checked.fallback.then_some(checked.by);
    Ok(match checked.verdict {
        SolverVerdict::Sat(model) => Decision::Fails {
            model,
            abstracted: None,
            rival,
        },
        SolverVerdict::Unsat => Decision::Holds,
        // The replay decides whether the abstraction's model is real.
        SolverVerdict::SatAbstracted(model) => Decision::Fails {
            model,
            abstracted: Some(script.text().to_owned()),
            rival,
        },
        // Cuts aren't stopped on `unknown`, so they ran to the end, or to a strict limit's; nor
        // is the race on a query solved ahead, up to [`RACE_AFTER_UNKNOWN`].
        SolverVerdict::Unknown { reason } => {
            if diagnose::enabled() {
                let hash = query_hash(script.text());
                if let Some((outcome, took)) = &cut {
                    let took = took.as_millis();
                    diagnose::event("cuts", &[&hash, &format!("{outcome:?}"), &took]);
                }
                if let Some((answer, took)) = &raced {
                    let answer = match answer {
                        nia::Answer::Sat(_, racer) => format!("sat {racer:?}"),
                        nia::Answer::Unsat(racer) => format!("unsat {racer:?}"),
                        nia::Answer::Unknown => "unknown".to_owned(),
                    };
                    let took = took.as_millis();
                    diagnose::event("nia", &[&hash, &answer, &took]);
                }
            }
            match (cut, raced) {
                (Some((cuts::Outcome::Proved { .. }, _)), _)
                | (_, Some((nia::Answer::Unsat(_), _))) => Decision::Holds,
                // The replay decides, as for every model.
                (_, Some((nia::Answer::Sat(model, _), _))) => Decision::Fails {
                    model,
                    abstracted: None,
                    rival: None,
                },
                (
                    Some((cuts::Outcome::NotProved { .. }, _)) | None,
                    Some((nia::Answer::Unknown, _)) | None,
                ) => unknown(reason),
            }
        }
    })
}

/// What ran beside the solver, if it ran, and how long it took.
type Timed<T> = Option<(T, Duration)>;

/// The answer to a final query and what gave it: the cuts or the integer race when they
/// decided what `checked`'s solver left unknown, in the order [`decide`] takes them, or else
/// the solver.
fn decided_by(
    checked: &Checked,
    cut: Option<&(cuts::Outcome, Duration)>,
    raced: Option<&(nia::Answer, Duration)>,
) -> (&'static str, String) {
    if let SolverVerdict::Unknown { reason: _ } = checked.verdict {
        match (cut, raced) {
            (Some((cuts::Outcome::Proved { .. }, _)), _) => return ("unsat", "cuts".to_owned()),
            (_, Some((nia::Answer::Unsat(racer), _))) => return ("unsat", racer.name().to_owned()),
            (_, Some((nia::Answer::Sat(_, racer), _))) => return ("sat", racer.name().to_owned()),
            (
                Some((cuts::Outcome::NotProved { .. }, _)) | None,
                Some((nia::Answer::Unknown, _)) | None,
            ) => {}
        }
    }
    let verdict = match &checked.verdict {
        SolverVerdict::Sat(_) => "sat",
        SolverVerdict::SatAbstracted(_) => "sat-abstracted",
        SolverVerdict::Unsat => "unsat",
        SolverVerdict::Unknown { reason: _ } => "unknown",
    };
    let by = if checked.abstracted {
        format!("{}-abstracted", checked.by)
    } else {
        checked.by.to_string()
    };
    (verdict, by)
}

/// A final query's progress line. `ahead` is the solvers' time on it before it was asked
/// for, from a prefetch, which `waited` leaves out.
fn query_line(
    purpose: &str,
    (verdict, by): (&str, &str),
    (waited, ahead): (Duration, Duration),
    bytes: usize,
) -> String {
    let prefetched = if ahead.is_zero() {
        String::new()
    } else {
        format!(" (+{:.1} s prefetched)", ahead.as_secs_f64())
    };
    format!(
        "query ({purpose}): {verdict} by {by} in {:.1} s{prefetched}, {bytes} bytes",
        waited.as_secs_f64()
    )
}

/// `script` checked by `asker`'s solver, with cuts proving `conjuncts` and Z3's integer race
/// ([`nia`]) beside it, and what they made of it. Both run beside the
/// solver, as cuts once ran after it: on Test115 Bitwuzla gave up after 60 s and cuts then took
/// 93 s more. Either's answer gives up the solver's check, which answers `unknown` then: on
/// overflow-bench the race answered in under 0.2 s queries Bitwuzla ran 60 s on. Their answers
/// are sound, so the verdict is the solver's or theirs, whichever comes first; the grace only
/// keeps them off quick queries. A model is another matter: where the solver doesn't take the
/// first one given, the race's waits for the solver to give up, so the counterexample is the
/// solver's own whenever it has one, however loaded the machine is.
fn checked_with_cuts(
    pool: &ExprPool,
    script: &Script,
    conjuncts: &[ExprId],
    asker: Asker<'_>,
    ahead: bool,
) -> (
    Result<Checked, SolverError>,
    Timed<cuts::Outcome>,
    Timed<nia::Answer>,
) {
    let stop = cuts::Stop::default();
    // The race's own stop: it runs only beside the solver, since a racer can spend minutes in
    // one step its work budget doesn't count. A query solved `ahead` had its solver running
    // long before this call, so its `unknown` comes at once here and would stop the race
    // unstarted, as it did on Uniswap's mulDivRoundingUp: there the race runs on, for at most
    // `RACE_AFTER_UNKNOWN`. Elsewhere it had the solver's whole run, and running on past it
    // tripled an invariant search's time for no new proof. The cuts keep running past an
    // unknown, except under a strict limit: a hunt wants no proofs, and on PuppetBlind it
    // spent minutes a query on them.
    let strict = asker.solver.strict_limit();
    let race_stop = cuts::Stop::default();
    let cancel = Cancel::default();
    std::thread::scope(|scope| {
        let cutting = scope.spawn(|| {
            (!stop.stopped_within(CUTS_GRACE)).then(|| {
                let started = Instant::now();
                let outcome = cuts::prove(pool, conjuncts, &stop);
                if matches!(outcome, cuts::Outcome::Proved { .. }) {
                    cancel.cancel();
                }
                (outcome, started.elapsed())
            })
        });
        let racing = scope.spawn(|| {
            (!race_stop.stopped_within(race_grace(script.class()))).then(|| {
                let started = Instant::now();
                let answer = nia::check(pool, conjuncts, &race_stop);
                let decides = match &answer {
                    nia::Answer::Sat(..) => asker.solver.takes_first_model(),
                    nia::Answer::Unsat(_) => true,
                    nia::Answer::Unknown => false,
                };
                if decides {
                    cancel.cancel();
                    stop.stop();
                }
                (answer, started.elapsed())
            })
        });
        let checked = asker.solver.check_until(pool, script, &cancel);
        let unknown = matches!(
            &checked,
            Ok(Checked {
                verdict: SolverVerdict::Unknown { reason: _ },
                by: _,
                fallback: _,
                abstracted: _,
                ahead: _,
            })
        );
        if !unknown || !ahead {
            race_stop.stop();
        }
        if !unknown || strict.is_some() {
            stop.stop();
        }
        let longest = strict.map_or(RACE_AFTER_UNKNOWN, |limit| limit.min(RACE_AFTER_UNKNOWN));
        if unknown && ahead && !race_stop.stopped_within(longest) {
            race_stop.stop();
        }
        let cut = cutting
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        let raced = racing
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (checked, cut, raced)
    })
}

/// The slot a `setArbitraryStorage` value was generated for and the value, under the model
/// the replay's inputs come from, so a symbolic slot is the slot the replay reads.
fn arbitrary_value(pool: &ExprPool, model: &Model, slot: Word, values: ExprId) -> (U256, U256) {
    let slot = match slot {
        Word::Concrete(slot) => slot,
        Word::Symbolic(slot) => match eval(pool, model, slot) {
            Value::Bv { value, width: _ } => value,
            Value::Bool(_) | Value::Array(_) => U256::ZERO,
        },
    };
    let value = match eval(pool, model, values) {
        Value::Array(values) => values.get(slot),
        Value::Bv { .. } | Value::Bool(_) => U256::ZERO,
    };
    (slot, value)
}

/// The targets and senders the invariant search takes from `artifact`'s setUp state: what
/// [`crate::fuzz::plan`] must agree with.
pub fn plan(
    pool: &mut ExprPool,
    artifact: &Artifact,
    index: &Index,
    options: &Options,
) -> Result<harness::Plan, String> {
    let options = test_options(artifact, options, "setUp()")?;
    let (_, states, _) = set_up(pool, artifact, index, &options)?;
    invariant::plan(pool, index, artifact, &options, &states)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_calls_trace_follows_the_entries_under_it() {
        let entry = |name: &str, value: &str| (name.to_owned(), value.to_owned());
        let lines = |lines: &[&str]| lines.iter().map(ToString::to_string).collect();
        let shown = traced(
            vec![
                entry("call 1", "A.f()"),
                entry("svm.executeFromHere 0", "g()"),
                entry("call 2", "A.h()"),
                entry("then", "invariant()"),
            ],
            Traces {
                set_up: lines(&["→ create"]),
                calls: vec![lines(&["a"]), lines(&["b"]), lines(&["c", "d"])],
            },
        );
        assert_eq!(
            shown,
            [
                entry("setUp trace", "→ create"),
                entry("call 1", "A.f()"),
                entry("svm.executeFromHere 0", "g()"),
                entry("trace", "a"),
                entry("call 2", "A.h()"),
                entry("trace", "b"),
                entry("then", "invariant()"),
                entry("trace", "c\nd"),
            ]
        );
    }

    fn word_var(pool: &mut ExprPool, name: &str) -> (VarId, ExprId) {
        let id = pool.fresh_var(name, Sort::BitVec(Width::WORD));
        let &Node::Var(var) = pool.node(id) else {
            panic!("a fresh variable is a variable");
        };
        (var, id)
    }

    /// `keccak256` of the 32-byte word `word`.
    fn hash(pool: &mut ExprPool, word: ExprId) -> ExprId {
        let bytes: Vec<ExprId> = (0..32u16)
            .rev()
            .map(|byte| pool.extract(byte * 8 + 7, byte * 8, word).unwrap())
            .collect();
        pool.keccak(&bytes).unwrap()
    }

    /// The query `x < 2^128, y < 2^128` and `goal`, with the in-house solver's and
    /// Bitwuzla's answers on it.
    fn in_house_and_bitwuzla(
        pool: &mut ExprPool,
        goal: impl FnOnce(&mut ExprPool, ExprId, ExprId) -> ExprId,
    ) -> (bool, SolverVerdict) {
        let (_, x) = word_var(pool, "x");
        let (_, y) = word_var(pool, "y");
        let limit = pool.word(U256::from(1u8) << 128usize);
        let mut query = goal(pool, x, y);
        for small in [x, y] {
            let below = pool.ult(small, limit).unwrap();
            query = pool.and(query, below).unwrap();
        }
        let script = print(pool, query).unwrap();
        assert!(script.class().nonlinear);
        let unsat = in_house_unsat(pool, &script, &conjuncts(pool, query));
        (unsat, Solver::default().check(pool, &script).unwrap())
    }

    /// Products of two unknowns that can't wrap, as Morpho's share conversions multiply
    /// 128-bit amounts: the in-house solver proves the query, and Bitwuzla agrees.
    #[test]
    fn the_in_house_solver_proves_a_product_that_cannot_wrap_at_least_its_factor() {
        let mut pool = ExprPool::new();
        let (unsat, verdict) = in_house_and_bitwuzla(&mut pool, |pool, x, y| {
            let product = pool.bin(ouroboros_expr::BinOp::Mul, x, y).unwrap();
            let zero = pool.word(U256::ZERO);
            let y_zero = pool.eq(y, zero).unwrap();
            let y_nonzero = pool.not(y_zero).unwrap();
            let shrinks = pool.ult(product, x).unwrap();
            pool.and(shrinks, y_nonzero).unwrap()
        });
        assert!(unsat);
        assert!(matches!(verdict, SolverVerdict::Unsat), "{verdict:?}");
    }

    /// A query that holds is never proved: the in-house answer is `unsat` only.
    #[test]
    fn the_in_house_solver_does_not_prove_a_satisfiable_product() {
        let mut pool = ExprPool::new();
        let (unsat, verdict) = in_house_and_bitwuzla(&mut pool, |pool, x, y| {
            let product = pool.bin(ouroboros_expr::BinOp::Mul, x, y).unwrap();
            let six = pool.word(U256::from(6u8));
            let one = pool.word(U256::from(1u8));
            let is_six = pool.eq(product, six).unwrap();
            let above = pool.ult(one, x).unwrap();
            pool.and(is_six, above).unwrap()
        });
        assert!(!unsat);
        assert!(matches!(verdict, SolverVerdict::Sat(_)), "{verdict:?}");
    }

    /// The product query of [`the_in_house_solver_proves_a_product_that_cannot_wrap_at_least_its_factor`],
    /// checked by a Bitwuzla given 1 ms, with cuts and the race beside it, as a query solved
    /// `ahead` or not.
    fn cut_product(
        solver: &Solver,
        ahead: bool,
    ) -> (SolverVerdict, Option<cuts::Outcome>, Option<nia::Answer>) {
        let mut pool = ExprPool::new();
        let (_, x) = word_var(&mut pool, "x");
        let (_, y) = word_var(&mut pool, "y");
        let limit = pool.word(U256::from(1u8) << 128usize);
        let product = pool.bin(ouroboros_expr::BinOp::Mul, x, y).unwrap();
        let zero = pool.word(U256::ZERO);
        let y_zero = pool.eq(y, zero).unwrap();
        let y_nonzero = pool.not(y_zero).unwrap();
        let shrinks = pool.ult(product, x).unwrap();
        let mut query = pool.and(shrinks, y_nonzero).unwrap();
        for small in [x, y] {
            let below = pool.ult(small, limit).unwrap();
            query = pool.and(query, below).unwrap();
        }
        let script = print(&pool, query).unwrap();
        let asker = Asker {
            solver,
            in_house: false,
            verbosity: 0,
            fork: None,
            round: None,
        };
        let (checked, cut, raced) =
            checked_with_cuts(&pool, &script, &conjuncts(&pool, query), asker, ahead);
        (
            checked.unwrap().verdict,
            cut.map(|(outcome, _)| outcome),
            raced.map(|(answer, _)| answer),
        )
    }

    /// The cuts run on past the solver's unknown and prove it; the race runs only beside the
    /// solver, so one that gave up leaves it unstarted, or stopped where a loaded machine took
    /// longer over that than the grace.
    #[test]
    fn cuts_prove_what_the_solver_gave_up_on_without_the_race() {
        let (verdict, cut, raced) = cut_product(&Solver::default().with_time_limit_ms(1), false);
        assert!(
            matches!(verdict, SolverVerdict::Unknown { .. }),
            "{verdict:?}"
        );
        assert!(matches!(cut, Some(cuts::Outcome::Proved { .. })), "{cut:?}");
        assert!(
            matches!(raced, None | Some(nia::Answer::Unknown)),
            "{raced:?}"
        );
    }

    #[test]
    fn a_strict_limit_ends_the_cuts_with_the_solver() {
        let (verdict, cut, _) =
            cut_product(&Solver::default().with_time_limit_at_most_ms(1), false);
        assert!(
            matches!(verdict, SolverVerdict::Unknown { .. }),
            "{verdict:?}"
        );
        assert!(
            matches!(cut, None | Some(cuts::Outcome::NotProved { .. })),
            "{cut:?}"
        );
    }

    /// On a query solved ahead, whose solver's unknown comes at once, the race runs on past it
    /// and proves it; a race that ends is not waited for up to its cap.
    #[test]
    fn the_race_runs_on_past_an_unknown_solved_ahead() {
        let started = Instant::now();
        let (verdict, _, raced) = cut_product(&Solver::default().with_time_limit_ms(1), true);
        assert!(
            started.elapsed() < RACE_AFTER_UNKNOWN / 2,
            "{:?}",
            started.elapsed()
        );
        assert!(
            matches!(verdict, SolverVerdict::Unknown { .. }),
            "{verdict:?}"
        );
        assert!(matches!(raced, Some(nia::Answer::Unsat(_))), "{raced:?}");
    }

    /// A solver that runs `before` as shell code and then `exec`s Bitwuzla on its input.
    fn held_back(name: &str, before: &str) -> Solver {
        let dir = std::env::temp_dir().join(format!("race-grace-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        // Written by a child, since a descriptor open for writing here could be inherited by
        // another test's fork, and running the file would then fail with ETXTBSY.
        let written = std::process::Command::new("sh")
            .args([
                "-c",
                "printf '%s' \"$2\" > \"$1\" && chmod 755 \"$1\"",
                "sh",
            ])
            .arg(&path)
            .arg(format!("#!/bin/sh\n{before}\nexec bitwuzla \"$@\"\n"))
            .status()
            .unwrap();
        assert!(written.success());
        Solver::new(path)
    }

    /// `x * y == 391` for `x` and `y` above 1, or `x + y == 391` unless `nonlinear`, checked
    /// by `solver` with the race beside it.
    fn raced(solver: &Solver, nonlinear: bool) -> (SolverVerdict, Option<nia::Answer>) {
        let mut pool = ExprPool::new();
        let (_, x) = word_var(&mut pool, "x");
        let (_, y) = word_var(&mut pool, "y");
        let op = if nonlinear {
            ouroboros_expr::BinOp::Mul
        } else {
            ouroboros_expr::BinOp::Add
        };
        let result = pool.bin(op, x, y).unwrap();
        let target = pool.word(U256::from(391u16));
        let mut query = pool.eq(result, target).unwrap();
        let (one, limit) = (
            pool.word(U256::from(1u8)),
            pool.word(U256::from(1u8) << 64usize),
        );
        for word in [x, y] {
            let above = pool.ult(one, word).unwrap();
            let below = pool.ult(word, limit).unwrap();
            query = pool.and(query, above).unwrap();
            query = pool.and(query, below).unwrap();
        }
        let script = print(&pool, query).unwrap();
        assert_eq!(script.class().nonlinear, nonlinear);
        let asker = Asker {
            solver,
            in_house: false,
            verbosity: 0,
            fork: None,
            round: None,
        };
        let (checked, _, raced) =
            checked_with_cuts(&pool, &script, &conjuncts(&pool, query), asker, false);
        (checked.unwrap().verdict, raced.map(|(answer, _)| answer))
    }

    /// The race starts sooner beside a solver on a nonlinear query than on another: one that
    /// ends after half a second meets it on the first alone.
    #[test]
    fn the_race_starts_sooner_on_a_nonlinear_query() {
        assert!(
            race_grace(QueryClass {
                nonlinear: true,
                ..QueryClass::default()
            }) < CUTS_GRACE
        );
        let ends = held_back("ends-early", "sleep 0.5; echo unknown; exit 0");
        let (_, nonlinear) = raced(&ends, true);
        assert!(nonlinear.is_some());
        let (_, linear) = raced(&ends, false);
        assert!(linear.is_none(), "{linear:?}");
    }

    /// Where the first model doesn't decide, a race that has one before the solver leaves the
    /// solver to give its own; where it does, the race's ends the check.
    #[test]
    fn the_races_model_waits_for_the_solvers_unless_the_first_one_decides() {
        let late = held_back("late", "sleep 3");
        let (verdict, answer) = raced(&late, true);
        assert!(matches!(verdict, SolverVerdict::Sat(_)), "{verdict:?}");
        assert!(matches!(answer, Some(nia::Answer::Sat(..))), "{answer:?}");
        let (verdict, answer) = raced(&late.with_race_fastest(true), true);
        assert!(
            matches!(verdict, SolverVerdict::Unknown { .. }),
            "{verdict:?}"
        );
        assert!(matches!(answer, Some(nia::Answer::Sat(..))), "{answer:?}");
    }

    /// A race's model stands in for a solver that gives up.
    #[test]
    fn the_races_model_is_kept_when_the_solver_gives_up() {
        let gives_up = held_back("gives-up", "sleep 2; echo unknown; exit 0");
        let (verdict, answer) = raced(&gives_up, true);
        assert!(
            matches!(verdict, SolverVerdict::Unknown { .. }),
            "{verdict:?}"
        );
        assert!(matches!(answer, Some(nia::Answer::Sat(..))), "{answer:?}");
    }

    #[test]
    fn the_memory_cap_is_the_most_memory_the_gas_pays_for() {
        let cost = |words: u64| 3 * words + words * words / 512;
        let words = u64::try_from(MEMORY_LIMIT / 32).unwrap();
        assert_eq!(MEMORY_LIMIT % 32, 0);
        assert!(cost(words) <= GAS_LIMIT);
        assert!(cost(words + 1) > GAS_LIMIT);
        assert_eq!(Options::default().config.memory_limit.get(), MEMORY_LIMIT);
    }

    #[test]
    fn the_fallback_never_gets_a_function_selector() {
        let mut pool = ExprPool::new();
        let mut abi = JsonAbi::parse(["function one() returns (uint256)"]).unwrap();
        abi.fallback = Some(alloy_json_abi::Fallback {
            state_mutability: StateMutability::NonPayable,
        });
        let (choices, limits) = calldata_choices(
            &mut pool,
            (&abi, Source::Compiled),
            "C",
            &abi::Lengths::default(),
            false,
            For::CreateCalldata,
            "c0_",
        )
        .unwrap();
        // Other lengths of the fallback's calldata aren't explored.
        assert_eq!(
            limits,
            [Limit::Lengths(
                String::from("createCalldata C.fallback calldata"),
                vec![4, 69, 1028]
            )]
        );
        let shapes: Vec<(&str, usize)> = choices
            .iter()
            .map(|choice| (&*choice.signature, choice.bytes.len()))
            .collect();
        // With no `receive`, empty calldata reaches the fallback too.
        assert_eq!(
            shapes,
            [
                ("one()", 4),
                ("fallback()", 0),
                ("fallback()", 4),
                ("fallback()", 69),
                ("fallback()", 1028)
            ]
        );
        let fallback = &choices[3];
        let condition = fallback.condition.unwrap();
        let selector = |pool: &ExprPool, value: [u8; 4]| {
            let mut model = Model::new();
            for (byte, value) in fallback.bytes.iter().zip(value) {
                let &Byte::Symbolic(id) = byte else {
                    panic!("a symbolic selector");
                };
                let &Node::Var(var) = pool.node(id) else {
                    panic!("a variable per byte");
                };
                model
                    .assign(
                        pool,
                        var,
                        Value::Bv {
                            value: U256::from(value),
                            width: Width::BYTE,
                        },
                    )
                    .unwrap();
            }
            eval(pool, &model, condition)
        };
        let one = abi.functions().next().unwrap().selector().0;
        assert_eq!(selector(&pool, one), Value::Bool(false));
        assert_eq!(selector(&pool, [0, 0, 0, 0]), Value::Bool(true));
    }

    #[test]
    fn a_recovered_abi_gets_raw_calls_whose_selector_is_no_recovered_one() {
        let mut pool = ExprPool::new();
        let mut abi = JsonAbi::parse(["function f(address)"]).unwrap();
        let mut function = abi.functions.remove("f").unwrap().remove(0);
        function.name = format!("{}5d098b38", crate::bytecode::RECOVERED);
        abi.functions.insert(function.name.clone(), vec![function]);
        let lengths = abi::Lengths {
            bytes: vec![32],
            ..abi::Lengths::default()
        };
        let (choices, _) = calldata_choices(
            &mut pool,
            (&abi, Source::Recovered),
            "<recovered>",
            &lengths,
            false,
            For::CreateCalldata,
            "c0_",
        )
        .unwrap();
        let shapes: Vec<(&str, usize)> = choices
            .iter()
            .map(|choice| (&*choice.signature, choice.bytes.len()))
            .collect();
        assert_eq!(
            shapes,
            [
                ("fn@5d098b38(address)", 36),
                ("receive()", 0),
                ("fallback()", 36)
            ]
        );
        let fallback = &choices[2];
        let mut model = Model::new();
        for (byte, value) in fallback.bytes.iter().zip([0x5d, 0x09, 0x8b, 0x38]) {
            let &Byte::Symbolic(id) = byte else {
                panic!("a symbolic selector");
            };
            let &Node::Var(var) = pool.node(id) else {
                panic!("a variable per byte");
            };
            model
                .assign(
                    &pool,
                    var,
                    Value::Bv {
                        value: U256::from(value),
                        width: Width::BYTE,
                    },
                )
                .unwrap();
        }
        // The dispatcher's selector, not the hash of the placeholder name.
        assert_eq!(
            eval(&pool, &model, fallback.condition.unwrap()),
            Value::Bool(false)
        );
    }

    #[test]
    fn a_compiled_abi_without_fallback_or_receive_gets_no_raw_call() {
        let mut pool = ExprPool::new();
        let abi = JsonAbi::parse(["function one()"]).unwrap();
        let (choices, limits) = calldata_choices(
            &mut pool,
            (&abi, Source::Compiled),
            "C",
            &abi::Lengths::default(),
            false,
            For::CreateCalldata,
            "c0_",
        )
        .unwrap();
        assert_eq!(choices.len(), 1);
        assert_eq!(limits, []);
    }

    #[test]
    fn a_witness_counts_only_with_the_real_hash() {
        let mut pool = ExprPool::new();
        let ((x_var, x), (y_var, y)) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let (hash_x, hash_y) = (hash(&mut pool, x), hash(&mut pool, y));
        // Both equal to `h`: the pool folds `hash_x == hash_y` to `x == y`.
        let (h_var, h) = word_var(&mut pool, "h");
        let (x_is_h, y_is_h) = (pool.eq(hash_x, h).unwrap(), pool.eq(hash_y, h).unwrap());
        let same_hash = pool.and(x_is_h, y_is_h).unwrap();
        let same_input = pool.eq(x, y).unwrap();
        let different_input = pool.not(same_input).unwrap();
        let collision = pool.and(same_hash, different_input).unwrap();
        // A witness whose free hash table sends 1 and 2 to the same value.
        let (one, two) = (Value::word(U256::from(1u8)), Value::word(U256::from(2u8)));
        let mut witness = Model::new();
        witness.assign(&pool, x_var, one.clone()).unwrap();
        witness.assign(&pool, y_var, two.clone()).unwrap();
        let Node::Apply { fun, .. } = *pool.node(hash_x) else {
            panic!("a symbolic hash is an application");
        };
        let zero = Value::word(U256::ZERO);
        witness.define(&pool, fun, vec![one], zero.clone()).unwrap();
        witness.define(&pool, fun, vec![two], zero.clone()).unwrap();
        witness.assign(&pool, h_var, zero).unwrap();
        assert_eq!(eval(&pool, &witness, collision), Value::Bool(true));
        assert_eq!(real_witness(&pool, &witness, collision), None);
        let distinct = pool.not(same_hash).unwrap();
        assert!(real_witness(&pool, &witness, distinct).is_some());
    }

    fn checked(verdict: SolverVerdict) -> Checked {
        Checked {
            verdict,
            by: SolverKind::Bitwuzla,
            fallback: false,
            abstracted: false,
            ahead: Duration::ZERO,
        }
    }

    fn unknown() -> Checked {
        checked(SolverVerdict::Unknown {
            reason: "given up: answered beside the solver".to_owned(),
        })
    }

    const PROVED: cuts::Outcome = cuts::Outcome::Proved {
        cuts: 1,
        checks: 1,
        steps: 1,
    };

    const NOT_PROVED: cuts::Outcome = cuts::Outcome::NotProved {
        cuts: 1,
        checks: 1,
        steps: 1,
    };

    /// What decided the query is what the line names: a cut proof or the race's answer over
    /// the solver it stopped, in the order `decide` takes them.
    #[test]
    fn a_query_decided_beside_the_solver_is_named_for_what_decided_it() {
        let second = Duration::from_secs(1);
        let unsat = (nia::Answer::Unsat(nia::Racer::Nlsat), second);
        let sat = (nia::Answer::Sat(Model::new(), nia::Racer::Smt), second);
        let gave_up = (nia::Answer::Unknown, second);
        let decided = |cut: Option<&(cuts::Outcome, Duration)>, raced| {
            let (verdict, by) = decided_by(&unknown(), cut, raced);
            (verdict, by)
        };
        assert_eq!(
            decided(Some(&(PROVED, second)), Some(&sat)),
            ("unsat", "cuts".to_owned())
        );
        assert_eq!(
            decided(Some(&(NOT_PROVED, second)), Some(&unsat)),
            ("unsat", "z3-nlsat".to_owned())
        );
        assert_eq!(decided(None, Some(&sat)), ("sat", "z3-smt".to_owned()));
        assert_eq!(
            decided(Some(&(NOT_PROVED, second)), Some(&gave_up)),
            ("unknown", "bitwuzla".to_owned())
        );
        assert_eq!(decided(None, None), ("unknown", "bitwuzla".to_owned()));
    }

    /// The solver's own answer stands, whatever ran beside it.
    #[test]
    fn a_query_the_solver_decided_is_named_for_the_solver() {
        let raced = (nia::Answer::Unsat(nia::Racer::Default), Duration::ZERO);
        let unsat = checked(SolverVerdict::Unsat);
        assert_eq!(
            decided_by(&unsat, Some(&(PROVED, Duration::ZERO)), Some(&raced)),
            ("unsat", "bitwuzla".to_owned())
        );
        let abstracted = Checked {
            by: SolverKind::Yices,
            abstracted: true,
            ..checked(SolverVerdict::Sat(Model::new()))
        };
        assert_eq!(
            decided_by(&abstracted, None, None),
            ("sat", "yices-abstracted".to_owned())
        );
    }

    #[test]
    fn a_query_line_adds_the_time_prefetched_only_when_there_was_some() {
        let waited = Duration::from_millis(9_241);
        assert_eq!(
            query_line(
                "reach",
                ("unknown", "bitwuzla"),
                (waited, Duration::ZERO),
                18_663
            ),
            "query (reach): unknown by bitwuzla in 9.2 s, 18663 bytes"
        );
        assert_eq!(
            query_line(
                "reach",
                ("unknown", "bitwuzla"),
                (waited, Duration::from_millis(96_907)),
                18_663
            ),
            "query (reach): unknown by bitwuzla in 9.2 s (+96.9 s prefetched), 18663 bytes"
        );
    }
}
