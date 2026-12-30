//! `ouroboros [OPTIONS]` runs a Foundry project's `check`, `prove` and invariant tests and
//! prints a verdict for each, as soon as each test has one. `ouroboros --help` lists the
//! options, grouped as the manual groups them.
//!
//! `ouroboros fuzz [OPTIONS]`, with the fuzzer's own options and the same ones,
//! fuzzes each test contract's invariants on the concrete interpreter instead ([`fuzz`]):
//! the same harness, from kept states, `--calls` calls for each contract (50,000 by default)
//! from `--seed` (the time by default). A failure is reported with its calls once a replay from
//! a fresh deployment fails the same way, shrunk within `--shrink-limit` more replays (5000
//! by default, as Echidna and Medusa). `--timeout` stops starting calls after that many seconds,
//! as Echidna's, and shrinking a tenth of that later. Each objective has calls and a timeout
//! of its own. `--jobs N` runs N campaigns at once (by default one per CPU the process may use,
//! less one, or one when `--seed` or Echidna's `seed` is given), each on a thread of
//! its own from its own seed (the first from `--seed`), sharing the calls and the failures: an invariant one fails
//! the others stop checking, and the shortest counterexample any found is reported. Only the
//! first runs `--symbolic-worker` and `--domains` and reports progress; each tree of states gets
//! `--max-tree-mb` / N, and a run with more than one doesn't repeat from its seed.
//! `--symbolic-worker`
//! runs a depth-first descent beside the campaign, on a helper thread, as Echidna's and
//! Foundry's symbolic workers run beside theirs: from a kept state that reached something
//! new (setUp's once no other waits), the engine is asked for one call of a handler, its arguments and
//! sender symbolic, that takes a branch side no kept call took or changes a slot none
//! changed (or, with none such, changes storage at all); the campaign runs it first, and from
//! the state it keeps, if no descent has been in its storage, the descent goes on, 8 calls
//! deep at most and 10 s a descent, each request within 2 s. It also asks, from the state of
//! the closest call, for the inputs that take each branch side no call took.
//! `--domains` has the engine explore a state-changing handler that takes arguments, with
//! only its inputs symbolic, once the handler has stalled (at least 16 of its last 32 undirected
//! calls reverted) and is called from state its guards haven't read before; half its fresh calls
//! then draw each argument inside the range a path of it allows, while it stays stalled. The engine runs on a helper thread, one request at a time, each within 2 s and
//! each solver query within 1 s; the campaign holds the asked state and takes the answer at
//! the first chain start once the answer is in, never waiting for it, so runs with
//! `--domains` don't repeat from their seed. `--domains-branch-only` does the same without the
//! solver: a witness or an exactness check the branch checker can't settle makes the domain a
//! hint. `--unblock P` spends P percent of the calls (20 by default, fewer while it gets
//! nowhere) on calls that revert: each is rerun to find the storage read or argument that
//! stopped it, then tried with other arguments or ether, another sender, a wait, or a call that writes
//! that storage made first. Chains start from at most `--max-states` states (10,000 by default), and the
//! tree that holds them takes at most `--max-tree-mb` MiB (1024 by default): past either, the
//! weakest states are evicted. In Chimera mode the settings file's `testLimit`,
//! `shrinkLimit` and (Echidna's) `seed` stand in for flags not given; an invariant that never fails is `NO_FAILURE`,
//! with the calls made, the states kept and the seed, and the run exits 0 as with a pass.
//!
//! While it runs, a status line at the bottom of a terminal shows the contract and test,
//! the time each has taken, an invariant search's depth, state and target, the paths
//! ended and waiting, and the solvers' queries; when stderr isn't a terminal, the same
//! goes to stderr as a `status:` line every 30 seconds. A fuzz campaign's goes there as a
//! `fuzz:` line, in Medusa's shape: the calls and their rate since the line before, the
//! paths its kept calls ran, the states kept and the failures. `--no-status` turns both off.
//!
//! `-vv` shows, under each call of a counterexample, its trace from a rerun of the replay:
//! the calls it made, the events it emitted, the storage it wrote and how each frame ended.
//! `-vvvv` writes every path's ending as the path ends, a check test's with its constraint
//! count, and every query's answer.
//!
//! `--dump-smt-queries DIR` writes each final query whose answer the run used, and
//! `--dump-path-conditions DIR` each path's constraints, as SMT-LIB files a solver can run
//! ([`runner::dump`]).
//!
//! `--corpus DIR` writes, for every state an invariant search kept, the concrete call
//! sequence that reaches it, as JSON in Medusa's call shape ([`runner::corpus`]). A fuzz run
//! writes each state its chains start from the same way, with the source of the call that
//! made it and the paths and slots that call added.
//!
//! `--coverage DIR` writes the source lines, branches and functions that paths some input
//! is shown to reach ran, as `DIR/lcov.info`, and what was missed and why to
//! `DIR/missed.txt` ([`runner::coverage`]); a fuzz run adds each target function's reverts to
//! `DIR/reverts.json` ([`fuzz::reverts`]) and each entered function's path funnel to
//! `DIR/paths.json` and `DIR/paths.html` ([`fuzz::paths`]). `--flamegraph DIR` writes flame graphs of the
//! calls paths made, one counting paths by where and how they ended and one counting the
//! instructions they ran in each call ([`runner::flamegraph`]). `--timings FILE` writes each
//! check test's time from the end of setUp to its verdict, the span forge's own per-test
//! `duration` covers, as tab-separated `contract test verdict seconds` lines, so a comparison
//! can tell solving time from start-up.
//!
//! With `--match-test` (or `--mt`), only the tests whose function names the regex matches
//! somewhere run, as with forge. An invariant that doesn't match isn't checked on the
//! states the others search, and a run in which no test matches is an error.
//!
//! In a project with an `echidna.yaml` or, failing that, a `medusa.json`, the tester the
//! fuzzers deploy runs in Chimera mode: the contract `--contract` names, or `CryticTester`,
//! if it has no `check` or `prove` tests, which run as usual; a forge test can be one, as
//! Recon's often is. In a symbolic run a project's `OuroborosTester`, a tester only
//! ouroboros runs (typically `CryticTester` with its clamps as `vm.assume`s, which don't
//! fork), runs in its place; `fuzz` keeps the tester and the clamps the fuzzers run. The settings' function filters name `CryticTester`, and apply to an
//! `OuroborosTester` whether `--contract` names it or not. The tester's own functions are
//! the targets, called from the configured senders, each call first waiting a symbolic
//! delay within the configured maximums, as the fuzzers wait. Each target gets a verdict of
//! its own, FAIL when an assertion in a call of it is reachable, as in Echidna's and
//! Medusa's assertion modes; its no-argument `invariant` and `property` functions are
//! checked after every call, failed only by their own calls. The tester is deployed at forge's test-contract address, where Recon's
//! settings put it; settings that put it elsewhere give every test an ERROR. Forge tests,
//! such as Recon's `CryticToFoundry`, run as usual.
//!
//! `svm.executeFromHere()`, a cheat of ours, explores what the contract that calls it could
//! do from where it is: typically a handler's `receive` or `fallback`, which a target calls back
//! during a transaction. On one path it returns at once; on one path for each function an
//! invariant search would call on the handler, the handler calls that function on itself
//! with symbolic arguments, and the cheat returns once it has, whether or not it reverted.
//! At most `--reentry-depth` (default 1) of these calls run inside one another; one deeper
//! only returns, and the test is BOUNDED unless it fails.
//!
//! `--width N`, halmos's name, sets how many paths one transaction's exploration follows.
//! As in halmos there is no limit by default, and `--width 0` asks for none. Past it, a fork follows only the side that doesn't jump, and the other
//! is a stuck path (`PathLimit`), so the test is STUCK rather than PASS.
//!
//! Calls run as forge runs them under the project's `isolate` setting, which `forge config`
//! reports and forge turns on by default: each `CALL` a transaction's own frame makes, such
//! as the test's calls or a handler's in an invariant's sequence, is a transaction of its
//! own. It moves its sender's nonce, starts with no transient storage and every slot cold,
//! and what it writes to transient storage is gone once it returns. A `CREATE` or
//! `deployCode` from that frame starts the same way. A contract's or test's inline
//! `forge-config: <profile>.isolate = <bool>` line overrides the setting, as in forge: for
//! the profile `FOUNDRY_PROFILE` names, else `default`. The test's `setUp()` runs under its
//! contract's setting, once for all its tests. Chimera mode runs without isolation, as the
//! fuzzers do.
//!
//! Before each call of an invariant's sequence the chain moves on by a symbolic delay, as
//! Echidna and Medusa move it by default: either neither time nor blocks move or both do,
//! with no more blocks than seconds (what both fuzzers allow). forge itself moves nothing
//! by default. Under forge's `invariant.max_time_delay` or `max_block_delay`, as `forge
//! config` reports them, time and blocks instead move each on its own, as forge's fuzzer
//! moves them, and only those whose maximum is set and above 1; setting both to 0 keeps
//! the chain where `setUp()` left it. Unlike the fuzzers, and as halmos, hevm and Certora
//! leave time, no delay has a maximum, and the invariant's line names the cap it doesn't
//! apply: a state the delays alone moved then reaches the same times however many moved
//! it, so states that differ only in their clock are one state. A counterexample may wait
//! longer than a fuzzer would; its replay still runs it. An invariant whose calls
//! come from the default senders, because the test names none with `targetSender`, says
//! so on its line.
//!
//! The fork is the project's `evm_version`, as `forge config` reports it: an instruction the
//! fork doesn't have halts as `INVALID` does, and a call to a precompile it doesn't have
//! calls an empty account. Every fork from Homestead to Osaka is supported.
//!
//! A project's `code_size_limit` bounds the code a create may deploy, and twice it the init
//! code (from Shanghai); unset, there is no limit, as forge has none in tests. Its
//! `memory_limit` bounds each frame's memory, as forge bounds a transaction's own frame;
//! forge 1.8.6 counts the frames that frame calls together, from where their callers'
//! memory ends, which only a limit small enough for nested calls to reach tells apart.
//!
//! Gas isn't modelled, so a loop that never exits is ended by `--step-limit` (default
//! 500,000,000; also a natspec tag): the instructions one path of a transaction may execute,
//! counted afresh for each transaction, `setUp` and each call of an invariant's sequence
//! alike. A path that reaches it is stuck. No transaction that fits in a block comes near
//! it, since almost every instruction costs at least 2 gas; test code, which forge runs
//! with no real gas limit, can.
//!
//! A test fails on an assertion: `assert` (`Panic(0x01)`, or the codes `--panic-error-codes`
//! or a `@custom:halmos --panic-error-codes` tag names), a failing `vm.assert*`, or the
//! ds-test fail flag, and under `--unchecked-wraps` arithmetic that wraps on a path that
//! returns. Other reverts don't fail it. For an invariant this differs from forge
//! 1.8.5, which also fails one that reverts; it follows halmos and Echidna's and Medusa's
//! assertion modes. An invariant's line counts the states it reverted on, and one that
//! reverts on every state is REVERT_ALL. Likewise a `vm.assume` in an invariant doesn't fail it where its condition
//! is false, as it does in forge, but the line counts the states it assumed away, which the
//! invariant never checked; one that assumes every state away is VACUOUS. In target calls and
//! check tests, `vm.assume` narrows the inputs as intended. Code from solc before 0.8.0 compiles `assert` to the `INVALID` opcode,
//! which counts as a revert, as in halmos, so such an assertion never fails a test.
//!
//! With `--early-exit`, an invariant's search stops at its first confirmed failure, and
//! its line marks the last depth's count partial. Failures a path's own witness shows are
//! confirmed as states are kept; those only the solver shows wait for the end of the
//! depth. So the counterexample can differ from a run without the flag, though it is the
//! same from run to run.
//!
//! With `--early-exit-fastest`, which implies `--early-exit`, an invariant takes whichever
//! failure the solvers confirm first, as halmos does, checking for answers while each
//! depth is built. Its line says so: which failure, and the counts beside it, may differ
//! between runs. The counterexample is still replayed, so it reproduces on its own.
//!
//! With `--profit`, or `@custom:halmos --profit` on the test contract, an invariant search
//! also checks `profit()` on every state it keeps: that the senders, less the test contract
//! and the addresses `setUp` labelled, hold together no more native value than they did
//! after `setUp`, by more than `--profit-threshold` wei (0 by default), with every call made
//! by one of them in the same block. Its counterexample gives the sequence and the gain,
//! which a replay on the concrete interpreter confirms. The first gain found is then raised
//! toward the most the same calls can make, to within 0.1%, and the line says what is known
//! of that most. It covers only the native token, those senders, the depth searched, and no
//! other user's transactions in between.
//!
//! `--profit-max` implies `--profit` and searches on past the first FAIL, to the depth
//! limit, for the most any sequence gains: each later state, those whose witnesses gain most
//! first, must beat the best gain so far, which a FAIL replaces. The search ends early once
//! a gain takes all the native value the contracts other than the test contract held after
//! `setUp` (not on a fork, where untouched accounts hold value too).
//!
//! `--target <addr>` needs no project: with `--fork-url`/`--fork-block` it reads the address's
//! deployed code from the fork and its verified ABI from Etherscan (key `ETHERSCAN_API_KEY`,
//! chain the fork's), then runs the profit search against it, the default senders as
//! attackers. Pass `--profit` or `--profit-max` to say which. Without a verified ABI (no key,
//! an unverified contract, a failed request) the ABI is recovered from the bytecode with
//! evmole, each function named `fn@<selector>`; code it recovers nothing from is an ERROR. A
//! proxy (a clone, an EIP-1967 slot, an EIP-7702 delegation) is called with its
//! implementation's ABI; beacon and diamond proxies keep their own.
//!
//! By default the states one target call's paths leave that
//! hold the same expressions are kept as one, whose condition is the disjunction of
//! theirs: fewer states for the next depth, each with a larger condition. So is a state
//! that is another with some inputs fixed to constants, as when a guard returns early at
//! 0 and the other side writes, at 0, what each slot already holds: shown by substituting
//! the constants, or else by the branch checker, as for a call that changes nothing.
//! `--no-merge-siblings` keeps every such state apart.
//!
//! A fork at a `JUMPI` whose two sides only compute stack words before they meet again, as
//! `a && b` and `c ? x : y` compile, goes on as one path whose differing words are `ite`s on
//! the condition. Sides that leave two different constants in a slot still fork, and so
//! does every fork under `--diagnose`, `--dataflow`, `--coverage` or `--flamegraph`, which
//! record each path's own branches or code. So do sides whose differing words later code
//! may multiply, divide, use as a memory or storage location, or pass to a call, as the
//! contextual control-flow graph's value flow finds: an `ite` there, as
//! `if (a > b) (a, b) = (b, a)` before a `mulDiv` would leave, can make solver queries far
//! slower than the paths it saves. The exception is a test of one bit whose sides scale a
//! word or keep it, an exponent step such as TickMath's. `--no-merge-diamonds` forks at
//! every one.
//!
//! With `--sample N` (experimental), each check test first runs on the concrete interpreter
//! with N argument draws from the fuzzer's dictionary and digit-times-power-of-ten amounts
//! sharing a scale; a draw that fails it is the verdict, and otherwise the symbolic run
//! judges it.
//!
//! With `--concrete-first` (experimental), an invariant search extends one state at a
//! time instead of a depth at a time: the one with the fewest symbolic values, then the
//! deepest. Concrete states are followed to every depth before any symbolic one is
//! extended, and every state is extended in the end, so the states reached are the same;
//! but a failure that a sequence of concrete states leads to is found without first
//! building every symbolic state at each shallower depth. With `--early-exit`, the
//! failure found first may then not be the shallowest.
//!
//! With `--dataflow PARTS` (experimental), a comma-separated list of `value`, `novelty`,
//! `distance` and `raw`, the state extended next is chosen by what the calls did instead:
//! first a state whose call left a token balance of an account no sender holds below its
//! start and its parent state's, with `value`; then one whose call took a `JUMPI` side
//! no call took before, with `novelty`; then one whose call came closer than any before
//! to a comparison's outcome no call has had, with `distance`; then one whose call wrote
//! storage more target functions read, with `raw`; then the deepest, then by the state's content, never by names. It takes the
//! place of `--concrete-first`, and reaches the same states.
//!
//! A Keccak-256, SHA-256 or RIPEMD-160 hash of an input that isn't concrete is assumed
//! equal to a constant only if the run has seen an input of that length hash to it, or the
//! code names one: finding an input for a constant the code holds is a preimage search.
//! `--allow-chosen-preimages` drops the assumption, for code whose constants are hashes of
//! inputs it doesn't contain but a caller could know. A test whose paths took a comparison as
//! false on this assumption is BOUNDED, naming the comparison's pc.
//!
//! A counterexample the replay rejects because its model got such a hash, or a signature,
//! wrong is solved again with the real values at the model's inputs pinned, up to
//! `--refinements N` times (default 8), before it is reported as MISMATCH. A condition
//! that a hash meets for one input in a few dozen often needs more rounds; each round
//! costs more than the one before, as its query carries every earlier round's pins.
//!
//! A branch side the checker's first stage can't decide, whose variables have few values
//! left within the path's bounds, is decided by evaluating it at each of them.
//!
//! A side still undecided that multiplies or divides by an unknown goes to the in-house
//! solver, on an integer lifting that needs no circuit for such arithmetic: Unsat drops the
//! side, and a model that holds becomes its witness. What it can't decide stays undecided,
//! and the side is explored; no branch check calls an external solver. Its limits count
//! work, not time, so the answers are the same on every run. Queries over 1,000 nodes are
//! left undecided.
//! On Test77's `x ** 4` the sides it drops took 6 paths and 139 s, most of it in final
//! queries Bitwuzla gave up on at its time limit; it now passes in 0.6 s.
//!
//! A final query with such arithmetic goes to the in-house solver too, where only an
//! Unsat answer decides; then to the external solvers with every product and quotient of
//! two unknowns uninterpreted, where Unsat decides, as does a model the real query holds
//! under; and only then to them on the real query. On 92 of Morpho's reachability
//! queries the external solvers took 211.9 s on the real query alone, 44.5 s with the
//! uninterpreted one first, and 8.5 s with the in-house solver before both.
//! `--no-branch-solver` turns the in-house solver off, for branches and final queries.
//!
//! Up to `--solver-threads` solver processes run at once (default: one fewer than the
//! CPUs, at least 1), on queries the search will ask about, so their answers are ready when
//! it does. Verdicts are the same for any number. Each process may use
//! `--solver-memory` MB (default: half the machine's memory shared among them, at least
//! 256 MB): its address space is capped at twice that, and a Bitwuzla that reaches the cap
//! answers unknown, as at the timeout.
//!
//! Final queries are raced among Bitwuzla and the `--solver-race` solvers (default
//! `cvc5,yices`: cvc5 1.4 with `--solve-bv-as-int=iand`, and `yices-smt2`, found on PATH).
//! cvc5 sits out queries with arrays, where it was far slower than Bitwuzla, and Yices
//! those with a constant array, which Yices 2.7 can't parse. The solver that has done
//! best on a test's queries of the same kind starts first, and the others join if it
//! hasn't answered within 0.25 s, or at once on a query with such arithmetic.
//! The first `sat` or `unsat` decides, whichever solver answers it, so a disagreement
//! between solvers goes unseen, and a FAIL's line says that its counterexample may differ
//! between runs. Every counterexample is replayed on the concrete interpreter, so a wrong model can't
//! give a FAIL. A rival that can't run is left out with a warning. Racing needs
//! `--solver-threads` above 1. A rival that reaches its address-space cap fails and drops
//! out of that race.
//!
//! With `--solver-race-deterministic` (also a natspec tag), a rival's `sat` waits for
//! Bitwuzla's model, so the counterexample is the one Bitwuzla alone gives; only when
//! Bitwuzla reaches its limit is the rival's model used, and the line says whose it is.
//! Solvers that disagree then give UNKNOWN, never PASS or FAIL.
//!
//! A final query that runs past the solver timeout gives the test UNKNOWN, with the query,
//! never PASS or FAIL; near the limit, which tests get UNKNOWN depends on the machine's
//! load.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Duration;

use alloy_primitives::Address;
use clap::error::{ContextKind, ContextValue, ErrorKind};
use clap::{ArgAction, Parser};
use ouroboros_evm::{Config, Wraps};
use ouroboros_expr::ExprPool;
use ouroboros_forge::artifacts::{self, Artifact, Index};
use ouroboros_forge::chimera;
use ouroboros_forge::diagnose;
use ouroboros_forge::fuzz;
use ouroboros_forge::natspec::{self, Overrides};
use ouroboros_forge::progress;
use ouroboros_forge::repro::{self, InForge};
use ouroboros_forge::runner::domain::Budget;
use ouroboros_forge::runner::{self, Options, TestResult, Verdict, show};
use ouroboros_smt::SolverKind;
use regex::Regex;

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

struct Args {
    root: PathBuf,
    contract: Option<String>,
    match_test: Option<Regex>,
    build: bool,
    /// The options `@custom:halmos` tags can set too, when given, and those set the same way.
    options: Overrides,
    /// `--hunt`.
    hunt: Option<Duration>,
    solver_threads: Option<usize>,
    solver_memory: SolverMemory,
    /// Raced against Bitwuzla.
    solver_race: Vec<SolverKind>,
    /// Where `--diagnose` writes its record.
    diagnose: Option<PathBuf>,
    /// Which unchecked arithmetic fails a test when it wraps, from `--unchecked-wraps`.
    wraps: Option<Wraps>,
    /// Whether to show what the run is doing while it runs; `--no-status` turns it off.
    status: bool,
    /// Where `--coverage` writes its report.
    coverage: Option<PathBuf>,
    /// Where `--corpus` writes the kept states' sequences.
    corpus: Option<PathBuf>,
    /// Where `--dump-smt-queries` writes the final queries.
    dump_queries: Option<PathBuf>,
    /// Where `--dump-path-conditions` writes the paths' constraints.
    dump_paths: Option<PathBuf>,
    /// Where `--flamegraph` writes its graphs.
    flamegraph: Option<PathBuf>,
    /// Where `--timings` writes each check test's time.
    timings: Option<PathBuf>,
    /// `--allow-chosen-preimages`.
    chosen_preimages: bool,
    /// After a leading `fuzz`, the campaign each invariant contract gets in place of the
    /// symbolic search, with the fuzzer's own flags but `--repro`.
    fuzz: Option<fuzz::Settings>,
    /// Which of `--calls`, `--seed`, `--jobs`, `--timeout`, `--shrink-limit`, `--max-states`
    /// and `--max-tree-mb` were given, which Echidna's or Medusa's settings don't override.
    fuzz_flags: BTreeSet<String>,
    /// Where `--repro` writes each fuzzer FAIL as a forge test.
    repro: Option<PathBuf>,
    /// `--fork-url`.
    fork_url: Option<String>,
    /// `--fork-block`; the endpoint's latest block, pinned at the start, if not given.
    fork_block: Option<u64>,
    /// `--target <addr>`: run the profit search against a live fork address, no project, its
    /// ABI fetched from Etherscan.
    target: Option<Address>,
    /// How many `-v`s were given, counting each `v` of `-vv` and so on.
    verbosity: u8,
}

/// `--solver-memory`.
#[derive(Clone, Copy)]
enum SolverMemory {
    Default,
    Unlimited,
    Mb(u64),
}

/// `ouroboros missed`'s time per query when `--solver-timeout` isn't given.
const MISSED_TIMEOUT_MS: u64 = 10_000;

/// The solvers raced against Bitwuzla when `--solver-race` isn't given.
const DEFAULT_RIVALS: [SolverKind; 2] = [SolverKind::Cvc5, SolverKind::Yices];

/// Symbolic execution and snapshot fuzzing for EVM smart contracts.
///
/// Runs a Foundry project's check, prove and invariant tests; `ouroboros fuzz` fuzzes invariants.
///
/// The manual, crates/forge/README.md, explains every option.
#[derive(Parser)]
#[command(
    name = "ouroboros",
    version,
    args_conflicts_with_subcommands = true,
    args_override_self = true,
    allow_negative_numbers = true
)]
struct Cli {
    #[command(subcommand)]
    command: Option<Subcommand>,
    #[command(flatten)]
    run: RunArgs,
}

#[derive(clap::Subcommand)]
enum Subcommand {
    /// Fuzz each test contract's invariants on the concrete interpreter.
    #[command(args_override_self = true, allow_negative_numbers = true)]
    Fuzz(Box<FuzzArgs>),
    /// Race the solvers on the branch sides a `--diagnose DIR` run left undecided.
    #[command(args_override_self = true, allow_negative_numbers = true)]
    Missed(MissedArgs),
}

/// The options of a run, symbolic or fuzzed.
#[derive(clap::Args)]
struct RunArgs {
    /// Project root [default: .].
    #[arg(
        long,
        value_name = "DIR",
        default_value = ".",
        hide_default_value = true,
        help_heading = "Build and selection"
    )]
    root: PathBuf,
    /// Keep one test contract.
    #[arg(long, value_name = "NAME", help_heading = "Build and selection")]
    contract: Option<String>,
    /// Keep the tests whose function name the regex matches.
    #[arg(
        long,
        visible_alias = "mt",
        value_name = "REGEX",
        help_heading = "Build and selection"
    )]
    match_test: Option<Regex>,
    /// Use out/ as it is, without building.
    #[arg(long, help_heading = "Build and selection")]
    no_build: bool,

    /// Loop unrolling bound [default: 2].
    #[arg(long = "loop", value_name = "N|none", value_parser = or_none::<u32>, help_heading = "Symbolic execution")]
    loop_bound: Option<OrNone<u32>>,
    /// Paths one transaction follows; 0 is no limit [default: none].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("width", value), help_heading = "Symbolic execution")]
    width: Option<Overrides>,
    /// Instructions per path of a transaction [default: 500000000].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("step-limit", value), help_heading = "Symbolic execution")]
    step_limit: Option<Overrides>,
    /// Lengths for one named dynamic parameter.
    #[arg(long, value_name = "NAME=SIZES,...", value_parser = |value: &str| natspec_option("array-lengths", value), help_heading = "Symbolic execution")]
    array_lengths: Option<Overrides>,
    /// Lengths for dynamic arrays [default: 0,1,2].
    #[arg(long, value_name = "N,...", value_parser = |value: &str| natspec_option("default-array-lengths", value), help_heading = "Symbolic execution")]
    default_array_lengths: Option<Overrides>,
    /// Lengths for bytes and string [default: 0,65,1024].
    #[arg(long, value_name = "N,...", value_parser = |value: &str| natspec_option("default-bytes-lengths", value), help_heading = "Symbolic execution")]
    default_bytes_lengths: Option<Overrides>,
    /// Length combinations a test may have [default: 256].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("max-length-combinations", value), help_heading = "Symbolic execution")]
    max_length_combinations: Option<Overrides>,
    /// Nesting of svm.executeFromHere callbacks [default: 1].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("reentry-depth", value), help_heading = "Symbolic execution")]
    reentry_depth: Option<Overrides>,
    /// Let the solver choose hash preimages.
    #[arg(long, help_heading = "Symbolic execution")]
    allow_chosen_preimages: bool,
    /// Fail a test where an ADD, SUB or MUL can wrap (a prototype).
    #[arg(long, value_name = "unsigned|signed", value_parser = unchecked_wraps, help_heading = "Symbolic execution")]
    unchecked_wraps: Option<Wraps>,
    /// Panic codes that fail a test, or * for all [default: 0x01].
    #[arg(long, value_name = "CODE,...|*", value_parser = |value: &str| natspec_option("panic-error-codes", value), help_heading = "Symbolic execution")]
    panic_error_codes: Option<Overrides>,
    /// Run a check test on N drawn arguments first (experimental).
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("sample", value), help_heading = "Symbolic execution")]
    sample: Option<Overrides>,
    /// Experimental: seconds an optimize test may search, draws included [default: 120].
    #[arg(long, value_name = "S", value_parser = |value: &str| natspec_option("optimize-time", value), help_heading = "Symbolic execution")]
    optimize_time: Option<Overrides>,

    /// Longest call sequence explored [default: 2].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("invariant-depth", value), help_heading = "Invariants")]
    invariant_depth: Option<Overrides>,
    /// States a search keeps, over all depths; past it the test is STUCK [default: 4096].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("invariant-max-states", value), help_heading = "Invariants")]
    invariant_max_states: Option<Overrides>,
    /// Stop at the first confirmed failure.
    #[arg(long, help_heading = "Invariants")]
    early_exit: bool,
    /// Take whichever failure the solvers confirm first; it may differ between runs.
    #[arg(long, help_heading = "Invariants")]
    early_exit_fastest: bool,
    /// Hunt failures S seconds a check test or invariant contract; proves nothing [default: 600].
    #[arg(long, value_name = "S", num_args = 0..=1, default_missing_value = "600", value_parser = clap::value_parser!(u64).range(1..), help_heading = "Invariants")]
    hunt: Option<u64>,
    /// Keep apart the states one call leaves that hold the same expressions.
    #[arg(long, help_heading = "Invariants")]
    no_merge_siblings: bool,
    /// Experimental: extend the most concrete state first.
    #[arg(long, help_heading = "Invariants")]
    concrete_first: bool,
    /// Experimental: choose the next state by what its call did.
    #[arg(long, value_name = "value,novelty,distance,raw", value_parser = |value: &str| natspec_option("dataflow", value), help_heading = "Invariants")]
    dataflow: Option<Overrides>,
    /// Fork at every if/else diamond rather than joining its sides into ite words.
    #[arg(long, help_heading = "Invariants")]
    no_merge_diamonds: bool,

    /// Also check that the senders gain no native value.
    #[arg(long, help_heading = "Profit search")]
    profit: bool,
    /// Search past the first gain for the largest; implies --profit.
    #[arg(long, help_heading = "Profit search")]
    profit_max: bool,
    /// Gain in wei the profit check allows [default: 0].
    #[arg(long, value_name = "WEI", value_parser = |value: &str| natspec_option("profit-threshold", value), help_heading = "Profit search")]
    profit_threshold: Option<Overrides>,

    /// Time per final query; past it, UNKNOWN [default: 60000].
    #[arg(long, value_name = "MS|none", value_parser = or_none::<u64>, help_heading = "Solvers")]
    solver_timeout: Option<OrNone<u64>>,
    /// Solver processes at once [default: CPUs - 1].
    #[arg(long, value_name = "N", value_parser = count_above_zero, help_heading = "Solvers")]
    solver_threads: Option<usize>,
    /// Memory per solver [default: half the machine's, shared].
    #[arg(long, value_name = "MB|none", value_parser = solver_memory, help_heading = "Solvers")]
    solver_memory: Option<SolverMemory>,
    /// Rivals raced against Bitwuzla [default: cvc5,yices].
    #[arg(long, value_name = "SOLVERS|none", value_parser = solver_race, help_heading = "Solvers")]
    solver_race: Option<Rivals>,
    /// A rival's sat waits for Bitwuzla's model.
    #[arg(long, help_heading = "Solvers")]
    solver_race_deterministic: bool,
    /// One counterexample every run (and a deterministic race).
    #[arg(long, help_heading = "Solvers")]
    deterministic: bool,
    /// Turn the in-house solver off, for branches and final queries.
    #[arg(long, help_heading = "Solvers")]
    no_branch_solver: bool,
    /// Re-solves of a counterexample a hash got wrong [default: 8].
    #[arg(long, value_name = "N", value_parser = |value: &str| natspec_option("refinements", value), help_heading = "Solvers")]
    refinements: Option<Overrides>,

    /// Run against a chain's state, read over JSON-RPC.
    #[arg(long, value_name = "URL", help_heading = "Fork")]
    fork_url: Option<String>,
    /// The fork's block [default: the latest].
    #[arg(long, value_name = "N", requires = "fork_url", value_parser = |value: &str| value.parse::<u64>().map_err(|_| "isn't a block number"), help_heading = "Fork")]
    fork_block: Option<u64>,
    /// Profit-search a live contract, with no project; needs --fork-url.
    #[arg(long, value_name = "ADDR", value_parser = |value: &str| value.parse::<Address>().map_err(|_| "isn't an address"), help_heading = "Fork")]
    target: Option<Address>,

    /// -vv traces counterexamples' calls, -vvvv every path and query.
    #[arg(short, action = ArgAction::Count, help_heading = "Output and diagnostics")]
    verbosity: u8,
    /// Don't show what the run is doing while it runs.
    #[arg(long, help_heading = "Output and diagnostics")]
    no_status: bool,
    /// Write lcov.info and missed.txt: what paths ran and missed.
    #[arg(long, value_name = "DIR", help_heading = "Output and diagnostics")]
    coverage: Option<PathBuf>,
    /// Write each kept state's call sequence, in Medusa's shape.
    #[arg(long, value_name = "DIR", help_heading = "Output and diagnostics")]
    corpus: Option<PathBuf>,
    /// Write flame graphs of the calls paths made.
    #[arg(long, value_name = "DIR", help_heading = "Output and diagnostics")]
    flamegraph: Option<PathBuf>,
    /// Write each check test's time to its verdict.
    #[arg(long, value_name = "FILE", help_heading = "Output and diagnostics")]
    timings: Option<PathBuf>,
    /// Write each final query whose answer the run used, as SMT-LIB.
    #[arg(long, value_name = "DIR", help_heading = "Output and diagnostics")]
    dump_smt_queries: Option<PathBuf>,
    /// Write each path's constraints, as SMT-LIB.
    #[arg(long, value_name = "DIR", help_heading = "Output and diagnostics")]
    dump_path_conditions: Option<PathBuf>,
    /// Write what invariant searches did, for `ouroboros missed`.
    #[arg(long, value_name = "DIR", help_heading = "Output and diagnostics")]
    diagnose: Option<PathBuf>,
}

/// `ouroboros fuzz`'s own options.
#[derive(clap::Args)]
struct FuzzArgs {
    /// Calls per contract and objective [default: 50000].
    #[arg(long, value_name = "N", value_parser = whole_number, help_heading = "Fuzzer")]
    calls: Option<u64>,
    /// Seed of the first campaign [default: the time].
    #[arg(long, value_name = "N", value_parser = whole_number, help_heading = "Fuzzer")]
    seed: Option<u64>,
    /// Campaigns at once, sharing calls [default: CPUs - 1, 1 with --seed].
    #[arg(long, value_name = "N", value_parser = count_above_zero, help_heading = "Fuzzer")]
    jobs: Option<usize>,
    /// Stop calls after S seconds, per contract and objective [default: none].
    #[arg(long, value_name = "S", value_parser = whole_number, help_heading = "Fuzzer")]
    timeout: Option<u64>,
    /// Replays spent shrinking a failure [default: 5000].
    #[arg(long, value_name = "N", value_parser = whole_number, help_heading = "Fuzzer")]
    shrink_limit: Option<u64>,
    /// States chains start from; past it, evict the weakest [default: 10000].
    #[arg(long, value_name = "N", value_parser = count_above_zero, help_heading = "Fuzzer")]
    max_states: Option<usize>,
    /// Memory for the state tree, in MiB [default: 1024].
    #[arg(long, value_name = "N", value_parser = mib_above_zero, help_heading = "Fuzzer")]
    max_tree_mb: Option<usize>,
    /// Percent of calls spent unblocking reverted calls [default: 20].
    #[arg(long, value_name = "P", value_parser = percent, help_heading = "Fuzzer")]
    unblock: Option<u64>,
    /// Write each failure as a forge test in DIR, and run it with `forge test`.
    #[arg(long, value_name = "DIR", help_heading = "Fuzzer")]
    repro: Option<PathBuf>,
    /// Run a depth-first symbolic descent beside the campaign.
    #[arg(long, help_heading = "Fuzzer")]
    symbolic_worker: bool,
    /// Draw a stalled handler's arguments from the ranges its paths allow.
    #[arg(long, help_heading = "Fuzzer")]
    domains: bool,
    /// --domains without the SMT solver, with only the in-house branch checker.
    #[arg(long, help_heading = "Fuzzer")]
    domains_branch_only: bool,
    #[command(flatten)]
    run: RunArgs,
}

/// `ouroboros missed`'s options.
#[derive(clap::Args)]
struct MissedArgs {
    /// The directory a `--diagnose DIR` run wrote.
    #[arg(value_name = "DIR")]
    dir: PathBuf,
    /// Time per query [default: 10000].
    #[arg(long, value_name = "MS", value_parser = whole_number)]
    solver_timeout: Option<u64>,
    /// Solver processes at once [default: CPUs].
    #[arg(long, value_name = "N", value_parser = count_above_zero)]
    solver_threads: Option<usize>,
    /// Rivals raced against Bitwuzla [default: cvc5,yices].
    #[arg(long, value_name = "SOLVERS|none", value_parser = solver_race)]
    solver_race: Option<Rivals>,
}

/// A value that may be `none`, for no limit.
#[derive(Clone, Copy)]
struct OrNone<T>(Option<T>);

/// `--solver-race`'s rivals.
#[derive(Clone)]
struct Rivals(Vec<SolverKind>);

/// The fuzz-only flags, with how each is written, for the hint a run without `fuzz` gets.
const FUZZ_FLAGS: [&str; 12] = [
    "--calls N",
    "--seed N",
    "--jobs N",
    "--timeout S",
    "--shrink-limit N",
    "--max-states N",
    "--max-tree-mb N",
    "--unblock P",
    "--repro DIR",
    "--symbolic-worker",
    "--domains",
    "--domains-branch-only",
];

/// `--unchecked-wraps`: which words an `ADD`, `SUB` or `MUL` wraps.
fn unchecked_wraps(value: &str) -> Result<Wraps, String> {
    match value {
        "unsigned" => Ok(Wraps::Unsigned),
        "signed" => Ok(Wraps::Signed),
        _ => Err(String::from("is neither unsigned nor signed")),
    }
}

fn or_none<T: std::str::FromStr>(value: &str) -> Result<OrNone<T>, String> {
    if value == "none" {
        return Ok(OrNone(None));
    }
    value
        .parse()
        .map(|value| OrNone(Some(value)))
        .map_err(|_| String::from("isn't a whole number or `none`"))
}

fn percent(value: &str) -> Result<u64, String> {
    whole_number(value)
        .ok()
        .filter(|&percent| percent <= 100)
        .ok_or_else(|| String::from("isn't a percentage from 0 to 100"))
}

fn whole_number(value: &str) -> Result<u64, String> {
    value
        .parse()
        .map_err(|_| String::from("isn't a whole number"))
}

fn count_above_zero(value: &str) -> Result<usize, String> {
    value
        .parse()
        .ok()
        .filter(|&count: &usize| count > 0)
        .ok_or_else(|| String::from("isn't a count above 0"))
}

/// `--max-tree-mb`'s value, in bytes.
fn mib_above_zero(value: &str) -> Result<usize, String> {
    value
        .parse()
        .ok()
        .filter(|&mb: &usize| mb > 0)
        .and_then(|mb| mb.checked_mul(1 << 20))
        .ok_or_else(|| String::from("isn't a size in MiB above 0"))
}

fn solver_memory(value: &str) -> Result<SolverMemory, String> {
    if value == "none" {
        return Ok(SolverMemory::Unlimited);
    }
    value
        .parse()
        .ok()
        .filter(|&mb: &u64| mb > 0)
        .map(SolverMemory::Mb)
        .ok_or_else(|| String::from("isn't MB above 0; `none` sets no limit"))
}

/// An option `@custom:halmos` tags take too, read as a tag reads it.
fn natspec_option(name: &str, value: &str) -> Result<Overrides, String> {
    let given = format!("--{name} {value}");
    Overrides::parse(&given).map_err(|error| {
        // The flag and value lead clap's message already.
        match error.strip_prefix(&format!("`{given}` ")) {
            Some(reason) => reason.to_owned(),
            None => error,
        }
    })
}

/// `--solver-race`'s value: rivals by name, separated by commas, or `none`.
fn solver_race(value: &str) -> Result<Rivals, String> {
    if value == "none" {
        return Ok(Rivals(Vec::new()));
    }
    let mut rivals = Vec::new();
    for name in value.split(',') {
        let kind = match SolverKind::parse(name) {
            Some(SolverKind::Bitwuzla) => {
                return Err(String::from("bitwuzla runs on every query already"));
            }
            Some(kind) => kind,
            None => {
                return Err(format!(
                    "`{name}` isn't cvc5 or yices; `none` races nothing"
                ));
            }
        };
        if rivals.contains(&kind) {
            return Err(format!("names {kind} twice"));
        }
        rivals.push(kind);
    }
    Ok(Rivals(rivals))
}

/// The command line, or the error clap prints and exits with: 2 for a wrong one, 0 after
/// `--help` or `--version`. A fuzz-only flag without `fuzz` gets a hint instead.
fn parse_cli() -> Result<Cli, String> {
    Cli::try_parse().or_else(|error| {
        if error.kind() == ErrorKind::UnknownArgument
            && let Some(ContextValue::String(arg)) = error.get(ContextKind::InvalidArg)
        {
            let flag = arg.split('=').next().unwrap_or(arg);
            if let Some(usage) = FUZZ_FLAGS
                .iter()
                .find(|usage| usage.split(' ').next() == Some(flag))
            {
                return Err(if flag == "--repro" {
                    format!("`{flag}` writes the fuzzer's failures: `ouroboros fuzz {usage}`")
                } else {
                    format!("`{flag}` sets the fuzzer: `ouroboros fuzz {usage}`")
                });
            }
        }
        error.exit()
    })
}

/// `ouroboros missed DIR`: races Bitwuzla and the rivals on which of the sides a
/// `--diagnose DIR` run left undecided were infeasible, and prints the summary.
fn missed(args: MissedArgs) -> Result<bool, String> {
    let limit = args.solver_timeout.unwrap_or(MISSED_TIMEOUT_MS);
    let threads = args
        .solver_threads
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |cpus| cpus.get()));
    let rivals = args
        .solver_race
        .map_or_else(|| DEFAULT_RIVALS.to_vec(), |rivals| rivals.0);
    let solvers: Vec<(SolverKind, PathBuf)> = std::iter::once(SolverKind::Bitwuzla)
        .chain(rivals)
        .map(|kind| (kind, PathBuf::from(kind.program())))
        .collect();
    let summary = ouroboros_forge::missed::report(&args.dir, &solvers, limit, threads)
        .map_err(|error| format!("ouroboros missed {}: {error}", args.dir.display()))?;
    let _ = write!(std::io::stdout(), "{summary}");
    Ok(true)
}

/// `ouroboros fuzz`'s calls per contract when `--calls` isn't given: Echidna's `testLimit`.
const DEFAULT_CALLS: u64 = 50_000;

/// `ouroboros fuzz`'s states to start chains from when `--max-states` isn't given, until a
/// sweep of it picks one.
const DEFAULT_MAX_STATES: usize = 10_000;

/// `ouroboros fuzz`'s memory for its tree of states, in MiB, when `--max-tree-mb` isn't given:
/// [`ouroboros_concrete::Tree::bytes`] gave 5 to 7 KB per state on Centrifuge and Morpho,
/// most of it the code of contracts their calls created, so this holds about 150,000 to
/// 200,000.
const DEFAULT_MAX_TREE_MB: usize = 1024;

/// `ouroboros fuzz`'s replays to shrink a counterexample when `--shrink-limit` isn't given:
/// Echidna's and Medusa's `shrinkLimit`.
const DEFAULT_SHRINK_LIMIT: u64 = 5_000;

/// `ouroboros fuzz`'s percent of calls spent getting reverted calls further when `--unblock`
/// isn't given.
const DEFAULT_UNBLOCK: u64 = 20;

/// A seed from the clock when `--seed` isn't given; the verdicts print it, so a run repeats
/// with `--seed`.
fn time_seed() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(1, |since| {
            u64::try_from(since.as_nanos() % u128::from(u64::MAX)).unwrap_or(1)
        })
}

/// Each solver process's memory limit when `--solver-memory` isn't given and the machine's
/// memory can't be read: no other platform shows it the way Linux does.
const FALLBACK_SOLVER_MEMORY_MB: u64 = 4096;

/// The least default memory limit, so that one computed on a small machine never rounds
/// to 0, which Bitwuzla reads as no limit.
const MIN_SOLVER_MEMORY_MB: u64 = 256;

impl FuzzArgs {
    /// The campaign settings, and which of the flags were given, which Echidna's or Medusa's
    /// settings don't override.
    fn settings(&self) -> (fuzz::Settings, BTreeSet<String>) {
        let given = [
            ("--calls", self.calls.is_some()),
            ("--seed", self.seed.is_some()),
            ("--jobs", self.jobs.is_some()),
            ("--timeout", self.timeout.is_some()),
            ("--shrink-limit", self.shrink_limit.is_some()),
            ("--max-states", self.max_states.is_some()),
            ("--max-tree-mb", self.max_tree_mb.is_some()),
        ]
        .into_iter()
        .filter(|&(_, given)| given)
        .map(|(flag, _)| String::from(flag))
        .collect();
        let domains = if self.domains_branch_only {
            Some(fuzz::Domains {
                budget: Budget {
                    solver: false,
                    ..Budget::default()
                },
                ..fuzz::Domains::default()
            })
        } else {
            self.domains.then(fuzz::Domains::default)
        };
        let settings = fuzz::Settings {
            calls: self.calls.unwrap_or(DEFAULT_CALLS),
            seed: self.seed.unwrap_or_else(time_seed),
            max_states: self.max_states.unwrap_or(DEFAULT_MAX_STATES),
            shrink_limit: self.shrink_limit.unwrap_or(DEFAULT_SHRINK_LIMIT),
            max_chain: fuzz::MAX_CHAIN,
            timeout: self.timeout.map(Duration::from_secs),
            max_tree_bytes: self.max_tree_mb.unwrap_or(DEFAULT_MAX_TREE_MB << 20),
            unblock: self.unblock.unwrap_or(DEFAULT_UNBLOCK),
            symbolic_worker: self.symbolic_worker,
            domains,
            jobs: self.jobs.unwrap_or(1),
        };
        (settings, given)
    }
}

impl RunArgs {
    /// The run's arguments, with `fuzz`'s settings when it fuzzes.
    fn into_args(self, fuzz: Option<(fuzz::Settings, BTreeSet<String>, Option<PathBuf>)>) -> Args {
        let flags = Overrides {
            loop_bound: self.loop_bound.map(|bound| bound.0),
            solver_timeout: self.solver_timeout.map(|timeout| timeout.0),
            early_exit: self.early_exit.then_some(true),
            early_exit_fastest: self.early_exit_fastest.then_some(true),
            profit: (self.profit || self.profit_max).then_some(true),
            profit_max: self.profit_max.then_some(true),
            merge_siblings: self.no_merge_siblings.then_some(false),
            merge_diamonds: self.no_merge_diamonds.then_some(false),
            branch_solver: self.no_branch_solver.then_some(false),
            concrete_first: self.concrete_first.then_some(true),
            solver_race_deterministic: (self.solver_race_deterministic || self.deterministic)
                .then_some(true),
            deterministic: self.deterministic.then_some(true),
            ..Overrides::default()
        };
        // Each of these sets fields of its own, so the order they are taken in doesn't matter.
        let options = [
            self.width,
            self.step_limit,
            self.array_lengths,
            self.default_array_lengths,
            self.default_bytes_lengths,
            self.max_length_combinations,
            self.reentry_depth,
            self.panic_error_codes,
            self.sample,
            self.optimize_time,
            self.invariant_depth,
            self.invariant_max_states,
            self.dataflow,
            self.profit_threshold,
            self.refinements,
        ]
        .into_iter()
        .flatten()
        .fold(flags, Overrides::then);
        let (fuzz, fuzz_flags, repro) = match fuzz {
            Some((settings, flags, repro)) => (Some(settings), flags, repro),
            None => (None, BTreeSet::new(), None),
        };
        Args {
            root: self.root,
            contract: self.contract,
            match_test: self.match_test,
            build: !self.no_build,
            options,
            hunt: self.hunt.map(Duration::from_secs),
            solver_threads: self.solver_threads,
            solver_memory: self.solver_memory.unwrap_or(SolverMemory::Default),
            solver_race: self
                .solver_race
                .map_or_else(|| DEFAULT_RIVALS.to_vec(), |rivals| rivals.0),
            diagnose: self.diagnose,
            wraps: self.unchecked_wraps,
            status: !self.no_status,
            coverage: self.coverage,
            corpus: self.corpus,
            dump_queries: self.dump_smt_queries,
            dump_paths: self.dump_path_conditions,
            flamegraph: self.flamegraph,
            timings: self.timings,
            chosen_preimages: self.allow_chosen_preimages,
            fuzz,
            fuzz_flags,
            repro,
            fork_url: self.fork_url,
            fork_block: self.fork_block,
            target: self.target,
            verbosity: self.verbosity,
        }
    }
}

/// How many searches a hunt runs at once at most, each with solvers and memory of its own.
const HUNT_WORKERS: usize = 4;

/// Half the machine's memory shared among `threads` processes, since each one's address
/// space is capped at twice its limit.
fn default_solver_memory_mb(machine_mb: Option<u64>, threads: usize) -> u64 {
    machine_mb.map_or(FALLBACK_SOLVER_MEMORY_MB, |mb| {
        let threads = u64::try_from(threads).unwrap_or(u64::MAX);
        (mb / threads.saturating_mul(2)).max(MIN_SOLVER_MEMORY_MB)
    })
}

/// `forge` with `command`, which builds the project at `root` as the run reads it.
fn forge(command: &str, root: &Path) -> Command {
    let mut forge = Command::new("forge");
    forge
        .args([command, "--extra-output", "storageLayout", "metadata"])
        // Tests linked statically, whatever the project sets, so every source on disk is what
        // solc compiled and no full build info is needed. A dynamically linked test's text
        // could only come from the full build info, and asking for it makes forge select its
        // generated `foundry-pp/` helpers, which solc reaches first and then fails on some
        // import cycles (argotorg/solidity#13985). These outputs already keep this build
        // apart from the project's own. A variable rather than `--no-dynamic-test-linking`,
        // which a forge before 1.0 would reject.
        .env("FOUNDRY_DYNAMIC_TEST_LINKING", "false")
        .current_dir(root);
    forge
}

fn build(root: &Path) -> Result<(), String> {
    let status = forge("build", root)
        .status()
        .map_err(|error| format!("could not run forge: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("forge build failed: {status}"))
    }
}

/// Whether the run still exits 0 after `verdict`. A BOUNDED test holds within the limits
/// it lists, which the user chose not to count as a failure, and a fuzzed NO_FAILURE only
/// in the calls made, as a hunt's NOT_FOUND does in the paths it followed; the summary line
/// counts all three.
fn passed(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Pass { .. }
        | Verdict::Bounded { .. }
        | Verdict::NoFailure { .. }
        | Verdict::NotFound { .. }
        | Verdict::Max { .. }
        | Verdict::Rounding { .. } => true,
        Verdict::Fail { .. }
        | Verdict::ReplayMismatch { .. }
        | Verdict::Unknown { .. }
        | Verdict::Stuck(_)
        | Verdict::RevertAll { .. }
        | Verdict::Vacuous { .. }
        | Verdict::Error(_) => false,
    }
}

/// The last line when any result was BOUNDED, NO_FAILURE or NOT_FOUND, so that an exit of 0 shows
/// what it rests on.
fn summary(verdicts: &[Verdict]) -> Option<String> {
    let count =
        |kind: fn(&Verdict) -> bool| verdicts.iter().filter(|verdict| kind(verdict)).count();
    let bounded = count(|verdict| matches!(verdict, Verdict::Bounded { .. }));
    let fuzzed = count(|verdict| matches!(verdict, Verdict::NoFailure { .. }));
    let hunted = count(|verdict| matches!(verdict, Verdict::NotFound { .. }));
    let total = verdicts.len();
    let parts: Vec<String> = [
        (
            bounded,
            "BOUNDED: each holds only within the limits it lists",
        ),
        (fuzzed, "NO_FAILURE: fuzzed, not proved"),
        (hunted, "NOT_FOUND: hunted, not proved"),
    ]
    .into_iter()
    .filter(|&(count, _)| count > 0)
    .map(|(count, means)| format!("{count} of {total} results {means}"))
    .collect();
    (!parts.is_empty()).then(|| parts.join("; "))
}

fn run() -> Result<bool, String> {
    let cli = parse_cli()?;
    let args = match cli.command {
        Some(Subcommand::Missed(missed_args)) => return missed(missed_args),
        Some(Subcommand::Fuzz(fuzz_args)) => {
            let (settings, given) = fuzz_args.settings();
            let FuzzArgs { repro, run, .. } = *fuzz_args;
            run.into_args(Some((settings, given, repro)))
        }
        None => cli.run.into_args(None),
    };
    if let Some(dir) = &args.diagnose {
        diagnose::enable(dir).map_err(|error| format!("--diagnose {}: {error}", dir.display()))?;
    }
    if args.build && args.target.is_none() {
        build(&args.root)?;
    }
    // A `--target` run has no project to build or load: its one artifact is synthesized from
    // the fork's code and Etherscan's ABI inside `run_target`.
    let index = if args.target.is_some() {
        Index::new(Vec::new())
    } else {
        Index::new(
            artifacts::load(&args.root.join("out"), &args.root)
                .map_err(|error| error.to_string())?,
        )
        .with_root(&args.root)
    };
    let cwd = std::env::current_dir().map_err(|error| error.to_string())?;
    // As forge reads them; values that aren't valid Unicode read as unset.
    let vars = std::env::vars_os()
        .filter_map(|(name, value)| Some((name.into_string().ok()?, value.into_string().ok()?)));
    let (env, warnings) = ouroboros_forge::env::load(vars, &args.root, &cwd);
    for warning in warnings {
        let _ = writeln!(std::io::stderr(), "warning: {warning}");
    }
    let threads = args.solver_threads.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map_or(1, |cpus| cpus.get().saturating_sub(1))
            .max(1)
    });
    let machine_mb = ouroboros_forge::memory::machine_mb();
    let memory = match args.solver_memory {
        SolverMemory::Default => Some(default_solver_memory_mb(machine_mb, threads)),
        SolverMemory::Unlimited => None,
        SolverMemory::Mb(mb) => Some(mb),
    };
    if threads == 1 && !args.solver_race.is_empty() {
        let _ = writeln!(
            std::io::stderr(),
            "warning: with one solver thread nothing is raced: Bitwuzla solves alone"
        );
    }
    let rivals = args
        .solver_race
        .iter()
        .map(|&kind| (kind, PathBuf::from(kind.program())))
        .collect();
    let hunt_workers = std::thread::available_parallelism()
        .map_or(1, |cpus| (cpus.get() / 2).clamp(1, HUNT_WORKERS));
    let defaults = Options::default();
    let options = Options {
        hunt: args.hunt,
        hunt_workers,
        // The half the solvers don't have.
        hunt_memory: machine_mb.map_or(u64::MAX, |mb| (mb << 20) / 2),
        solver: defaults
            .solver
            .with_memory_limit_mb(memory)
            .with_rivals(rivals)
            .with_threads(threads),
        command_line: args.options,
        env,
        match_test: args.match_test,
        verbosity: args.verbosity,
        // forge's profile, as forge picks it.
        profile: std::env::var("FOUNDRY_PROFILE")
            .ok()
            .filter(|profile| !profile.is_empty())
            .unwrap_or_else(|| defaults.profile.clone()),
        ..defaults
    };
    if args.diagnose.is_some() {
        options.solver.log_races();
    }
    let mut options = options;
    ouroboros_forge::settings::load(&args.root, &mut options)?;
    options.config.record_inconclusive = args.diagnose.is_some();
    options.config.access = args.diagnose.is_some();
    options.config.wraps = args.wraps;
    if let Some(url) = &args.fork_url {
        let fork = ouroboros_fork::Fork::open(url, args.fork_block, fork_cache_dir().as_deref())
            .map_err(|error| format!("--fork-url: {error}"))?;
        // Not the URL, which may hold an API key.
        let block = fork.block();
        let _ = writeln!(
            std::io::stderr(),
            "fork: chain {} at block {}",
            block.chain_id,
            block.number
        );
        options.fork = Some(std::sync::Arc::new(fork));
    }
    if let Some(dir) = &args.dump_queries {
        runner::dump::enable_queries(dir)?;
    }
    if let Some(dir) = &args.dump_paths {
        runner::dump::enable_paths(dir)?;
    }
    if args.corpus.is_some() {
        runner::corpus::enable();
    }
    if args.coverage.is_some() {
        runner::coverage::enable();
        options.config.trail = true;
    }
    if args.flamegraph.is_some() {
        runner::flamegraph::enable(&index, &args.root.join("out"))?;
        options.config.trail = true;
    }
    let display = progress::Display::start(options.solver.clone(), !args.status);
    let print = |text: &str| display.println(text).map_err(|error| error.to_string());
    let mut all_passed = true;
    let mut verdicts = Vec::new();
    // Every fuzz campaign's revert tallies, for `--coverage`.
    let mut reverts = fuzz::reverts::Reverts::default();
    // And their path funnels.
    let mut funnels = fuzz::paths::Paths::default();
    let mut timings = Vec::new();
    let mut paths = BTreeSet::new();
    let mut ran = false;
    // In a project with Echidna's or Medusa's settings, the tester they fuzz runs as they
    // run it, or an `OuroborosTester` in its place.
    let mut chimera = chimera::load(&args.root)?;
    if let Some(chimera) = &mut chimera {
        chimera::fuzzed(args.contract.as_deref()).clone_into(&mut chimera.fuzzed);
        chimera.link(&index)?;
    }
    // An `OuroborosTester`'s assumptions are for the symbolic search; a fuzz run keeps the
    // clamps the fuzzers run.
    let has_own = args.fuzz.is_none()
        && index.artifacts().iter().any(|artifact| {
            artifact.name == "OuroborosTester" && chimera::is_tester(artifact, false)
        });
    let tester = chimera::tester(args.contract.as_deref(), has_own);
    if let Some(target) = args.target {
        ran = true;
        progress::contract(&target.to_string());
        let mut pool = ExprPool::new();
        let mut printed = Ok(());
        runner::run_target(&mut pool, target, &options, &mut |result, _| {
            all_passed &= passed(&result.verdict);
            if printed.is_ok() {
                printed = print(&result_line(&result));
            }
            verdicts.push(result.verdict);
        })
        .map_err(|error| error.to_string())?;
        printed?;
        diagnose::races(&options.solver);
        for warning in options.solver.take_warnings() {
            display.eprintln(&format!("warning: {warning}"));
        }
    }
    for artifact in index.artifacts().iter().filter(|_| args.target.is_none()) {
        let chimera = chimera.as_ref().filter(|_| {
            artifact.name == tester && chimera::is_tester(artifact, args.fuzz.is_some())
        });
        let runs = if args.fuzz.is_some() {
            fuzz::fuzzes(artifact, &options)
        } else {
            runner::runs_tests(artifact, &options)
        };
        if chimera.is_none()
            && (!runs
                || args
                    .contract
                    .as_ref()
                    .is_some_and(|name| *name != artifact.name))
        {
            continue;
        }
        ran = true;
        progress::contract(&artifact.name);
        let options = if let Some(chimera) = chimera {
            let source = chimera.source.as_ref().map_or_else(
                || String::from("Echidna's defaults"),
                |path| format!("the settings in {}", path.display()),
            );
            let instead = if artifact.name == chimera.fuzzed {
                String::new()
            } else {
                format!(", in place of {}", chimera.fuzzed)
            };
            print(&format!(
                "Running {} in Chimera mode{instead}, with {source}",
                artifact.id()
            ))?;
            Options {
                panic_codes: chimera.panic_codes.clone(),
                chimera: Some(chimera.clone()),
                // The fuzzers run each call in the transaction it is part of.
                config: Config {
                    isolate: false,
                    ..options.config
                },
                ..options.clone()
            }
        } else {
            print(&format!("Running {}", artifact.id()))?;
            options.clone()
        };
        // A tag that doesn't parse gives its tests an ERROR, which names it.
        let skipped: BTreeSet<String> = artifact
            .natspec
            .contract
            .iter()
            .chain(artifact.natspec.functions.values())
            .filter_map(|text| Overrides::parse_reporting(text).ok())
            .flat_map(|(_, skipped)| skipped)
            .collect();
        if !skipped.is_empty() {
            let names: Vec<String> = skipped.iter().map(|name| format!("--{name}")).collect();
            print(&format!(
                "warning: the runner doesn't read these @custom:halmos options, so they're \
                 ignored: {}",
                names.join(", ")
            ))?;
        }
        let ignored = natspec::ignored_symbolic_keys(
            artifact
                .natspec
                .contract_config
                .iter()
                .chain(artifact.natspec.function_config.values().flatten()),
        );
        if !ignored.is_empty() {
            let keys: Vec<&str> = ignored.iter().map(String::as_str).collect();
            print(&format!(
                "warning: the runner doesn't read these forge-config settings, so they're \
                 ignored: {}",
                keys.join(", ")
            ))?;
        }
        paths.extend(runner::dynamic_paths(artifact, &options));
        let mut pool = ExprPool::new();
        if args.chosen_preimages {
            pool.allow_chosen_preimages();
        }
        if let Some(settings) = args.fuzz {
            let settings = chimera
                .map_or(settings, |chimera| {
                    settings.with_chimera(chimera, &args.fuzz_flags)
                })
                .with_default_jobs(
                    &args.fuzz_flags,
                    chimera,
                    std::thread::available_parallelism().ok(),
                );
            let run = fuzz::run(artifact, &index, &options, settings);
            reverts.merge(&run.reverts);
            funnels.merge(&run.paths);
            for warning in &run.warnings {
                let _ = writeln!(std::io::stderr(), "warning: {warning}");
            }
            let _ = writeln!(std::io::stderr(), "coverage by source: {}", run.found);
            if let Some(stats) = run.symbolic {
                let _ = writeln!(
                    std::io::stderr(),
                    "symbolic worker: {} jobs, {} requests and {} gaps in {:.1} s ({} novel, {} new state, {} errors), {} run, {} kept ({} in storage seen), {} deep at most, {} failed",
                    stats.jobs,
                    stats.requests,
                    stats.gaps,
                    stats.busy.as_secs_f64(),
                    stats.novel,
                    stats.fallback,
                    stats.errors,
                    stats.run,
                    stats.kept,
                    stats.seen,
                    stats.deepest,
                    stats.failed
                );
                let _ = writeln!(std::io::stderr(), "symbolic requests: {}", stats.total());
                let mut asked: Vec<_> = stats
                    .handlers
                    .iter()
                    .filter(|(_, endings)| endings.asked > 0)
                    .collect();
                asked.sort_by_key(|(_, endings)| std::cmp::Reverse(endings.asked));
                for (name, endings) in asked {
                    let _ = writeln!(std::io::stderr(), "  {name}: {endings}");
                }
            }
            if let Some(stats) = run.domains {
                let [exact, hint] = stats.drawn_by_label;
                let _ = writeln!(
                    std::io::stderr(),
                    "domains: {} requests ({} answers dropped), {} domains, {} drawn calls ({} succeeded; exact {}/{} succeeded, {} on path; hint {}/{} succeeded, {} on path), {} other fresh calls ({} succeeded)",
                    stats.requests,
                    stats.dropped,
                    stats.domains,
                    stats.drawn,
                    stats.drawn_succeeded,
                    exact.succeeded,
                    exact.calls,
                    exact.on_path,
                    hint.succeeded,
                    hint.calls,
                    hint.on_path,
                    stats.fresh,
                    stats.fresh_succeeded
                );
            }
            for result in run.results {
                all_passed &= passed(&result.verdict);
                print(&result_line(&result))?;
                if let (Some(dir), Some(repro)) = (&args.repro, &result.repro) {
                    let line = write_repro(
                        dir,
                        (&args.root, args.fork_url.as_deref()),
                        (artifact, &options),
                        &result,
                        repro,
                    )?;
                    print(&line)?;
                }
                verdicts.push(result.verdict);
            }
            continue;
        }
        // Each line as its test ends; the first failure to write stops the printing.
        let mut printed = Ok(());
        runner::run_contract_reporting(
            &mut pool,
            &index,
            artifact,
            &options,
            &mut |result, duration| {
                all_passed &= passed(&result.verdict);
                if printed.is_ok() {
                    printed = print(&result_line(&result));
                }
                if let Some(duration) = duration {
                    let (label, _) = show(&result.verdict);
                    timings.push(format!(
                        "{}\t{}\t{label}\t{:.6}\n",
                        artifact.name,
                        result.signature,
                        duration.as_secs_f64()
                    ));
                }
                verdicts.push(result.verdict);
            },
        )
        .map_err(|error| error.to_string())?;
        printed?;
        diagnose::races(&options.solver);
        for warning in options.solver.take_warnings() {
            display.eprintln(&format!("warning: {warning}"));
        }
    }
    // A typo would leave the default lengths, under a PASS that names them.
    for name in options
        .command_line
        .array_lengths
        .iter()
        .flat_map(|named| named.keys())
        .filter(|name| !paths.contains(*name))
    {
        print(&format!(
            "warning: `--array-lengths` names `{name}`, which isn't a dynamic argument of any \
             test that ran"
        ))?;
    }
    if let Some(pattern) = options.match_test.as_ref().filter(|_| verdicts.is_empty()) {
        return Err(format!("no test matches `--match-test {pattern}`"));
    }
    if let Some(line) = summary(&verdicts) {
        print(&line)?;
    }
    if let Some(path) = &args.timings {
        std::fs::write(path, timings.concat())
            .map_err(|error| format!("--timings {}: {error}", path.display()))?;
    }
    if let Some(dir) = &args.coverage
        && let Some(line) =
            runner::coverage::write(dir, &index, &args.root, &args.root.join("out"))?
    {
        print(&line)?;
    }
    if let Some(dir) = &args.coverage
        && args.fuzz.is_some()
    {
        print(&reverts.write(dir, &index)?)?;
        let out = args.root.join("out");
        let mut lines = runner::coverage::SourceLines::new(&args.root, &out)?;
        print(&funnels.write(dir, Some((&mut lines, &index)))?)?;
    }
    if let Some(dir) = &args.corpus
        && let Some(line) = runner::corpus::write(dir)?
    {
        print(&line)?;
    }
    if let Some(dir) = &args.flamegraph
        && let Some(line) = runner::flamegraph::write(dir)?
    {
        print(&line)?;
    }
    drop(display);
    if let Some(fork) = &options.fork {
        fork.save()
            .map_err(|error| format!("--fork-url: {error}"))?;
    }
    let env_read = diagnose::finish().map_err(|error| format!("--diagnose: {error}"))?;
    if !env_read.is_empty() {
        let _ = writeln!(
            std::io::stderr(),
            "warning: --diagnose wrote no state, branch or query files, and no events that name \
             slots or values, once the tests read the environment variables {}, whose values \
             they could hold",
            env_read.join(", ")
        );
    }
    // A run that checked nothing must not pass for one that found nothing wrong.
    if !ran {
        return Err(match &args.contract {
            Some(name) if args.fuzz.is_some() => {
                format!("no contract named {name} has an invariant to fuzz")
            }
            Some(name) => format!("no test contract named {name}"),
            None if args.fuzz.is_some() => {
                "no test contracts: none has an invariant to fuzz".to_owned()
            }
            None => "no test contracts: none has a check, prove or invariant function".to_owned(),
        });
    }
    Ok(all_passed)
}

/// A test's line: its verdict, then for an invariant its states by depth.
fn result_line(result: &runner::TestResult) -> String {
    let (label, detail) = show(&result.verdict);
    let mut lines = Vec::new();
    if let Verdict::Fail { counterexample } = &result.verdict {
        lines.push(format!("[{label}] {}", result.signature));
        lines.extend(counterexample_lines(counterexample));
    } else if let Verdict::Rounding { above, below } = &result.verdict {
        lines.push(format!("[{label}] {} {detail}", result.signature));
        for (rounded, word) in [(above, "above"), (below, "below")] {
            let Some(rounded) = rounded else {
                continue;
            };
            lines.push(format!(
                "  most {word}: returns {}, exact {}, error {}",
                rounded.returned, rounded.exact, rounded.error
            ));
            lines.extend(
                rounded
                    .inputs
                    .iter()
                    .map(|(name, value)| format!("    {name} = {value}")),
            );
        }
    } else if let Verdict::Max { value, inputs, .. } = &result.verdict
        && let Some((_, called)) = inputs.last().filter(|(name, _)| name == "then")
    {
        lines.push(format!("[{label}] {} {detail}", result.signature));
        let calls = inputs.len() - 1;
        lines.push(if calls == 0 {
            String::from("  No calls: setUp() leaves the largest value found.")
        } else {
            format!("  Call sequence ({}):", progress::calls(calls))
        });
        // The same call many times over is one line.
        let mut at = 1;
        for same in inputs
            .get(..calls)
            .unwrap_or_default()
            .chunk_by(|a, b| a.1 == b.1)
        {
            let Some((_, call)) = same.first() else {
                continue;
            };
            lines.push(match same.len() {
                1 => format!("    {at}) {call}"),
                times => format!("    {at}-{}) {call}, {times} times", at + times - 1),
            });
            at += same.len();
        }
        lines.push(format!("  then {called} returns {value}"));
    } else if let Verdict::Max { inputs, .. } = &result.verdict {
        lines.push(format!("[{label}] {} {detail}", result.signature));
        lines.push(String::from("  Inputs:"));
        lines.extend(
            inputs
                .iter()
                .map(|(name, value)| format!("    {name} = {value}")),
        );
    } else if let Verdict::ReplayMismatch {
        counterexample,
        reason,
    } = &result.verdict
    {
        lines.push(format!("[{label}] {}", result.signature));
        lines.extend(counterexample_lines(counterexample));
        lines.push(format!("  the replay disagrees: {reason}"));
    } else {
        lines.push(format!("[{label}] {} {detail}", result.signature));
    }
    if !result.states.is_empty() {
        let counts: Vec<String> = result.states.iter().map(ToString::to_string).collect();
        let total: usize = result.states.iter().sum();
        let reverted = match result.reverted_on {
            0 => String::new(),
            reverted => format!("; reverted on {reverted} of {total} states"),
        };
        let assumed = match result.assumed_away_on {
            0 => String::new(),
            assumed => format!("; assumed away on {assumed} of {total} states"),
        };
        let partial = if result.partial_depth.is_some() {
            " partial"
        } else {
            ""
        };
        lines.push(format!(
            "  states by depth: {}{partial}{reverted}{assumed}",
            counts.join(", ")
        ));
    }
    if result.default_senders {
        lines.push(String::from(
            "  senders: the defaults 0x10000, 0x20000 and 0x30000, the test contract and the \
             addresses setUp labelled, as the test names none",
        ));
    }
    // A maximum of 0 keeps that part of the chain still, so it caps nothing.
    if let Some((time, blocks)) = result.uncapped {
        let caps: Vec<String> = [(time, "s"), (blocks, "blocks")]
            .into_iter()
            .filter(|&(max, _)| max > 0)
            .map(|(max, unit)| format!("{max} {unit}"))
            .collect();
        lines.push(format!(
            "  delays not capped: the configuration allowed at most {}",
            caps.join(" and ")
        ));
    }
    if let Some(rival) = result.model_from {
        lines.push(format!("  model from {rival}: bitwuzla reached its limit"));
    }
    if result.first_to_finish {
        lines.push(String::from("  first to finish; may differ between runs"));
    }
    lines.join("\n")
}

/// A counterexample as indented lines: an invariant's calls numbered one per line, what each
/// made (an `executeFromHere` call, a `createCalldata` pick) under it, then what failed; a
/// check test's values one per line.
fn counterexample_lines(counterexample: &[(String, String)]) -> Vec<String> {
    let calls = counterexample
        .iter()
        .filter(|(name, _)| name.starts_with("call "))
        .count();
    let mut lines = Vec::new();
    if let Some((_, set_up)) = counterexample
        .iter()
        .find(|(name, _)| name == "setUp trace")
    {
        lines.push(String::from("  setUp:"));
        lines.extend(set_up.lines().map(|line| format!("    {line}")));
    }
    let counterexample = counterexample
        .iter()
        .filter(|(name, _)| name != "setUp trace");
    if calls == 0 {
        lines.push(String::from("  Counterexample:"));
        for (name, value) in counterexample {
            if name == "trace" {
                lines.push(String::from("  Trace:"));
                lines.extend(value.lines().map(|line| format!("    {line}")));
            } else {
                lines.push(format!("    {name} = {value}"));
            }
        }
        return lines;
    }
    lines.push(format!(
        "  Call sequence ({calls} call{}):",
        if calls == 1 { "" } else { "s" }
    ));
    let mut numbered = 0;
    let mut ended = false;
    for (name, value) in counterexample {
        match name.as_str() {
            "then" => {
                ended = true;
                lines.push(format!("  then {value} fails"));
            }
            "failed" => {
                ended = true;
                lines.push(format!("  failed {value}"));
            }
            _ if name.starts_with("call ") => {
                numbered += 1;
                lines.push(format!("    {numbered}) {value}"));
            }
            "trace" => {
                let indent = if ended { "    " } else { "         " };
                lines.extend(value.lines().map(|line| format!("{indent}{line}")));
            }
            _ if ended => lines.push(format!("  {name} = {value}")),
            _ => lines.push(format!("       {name} = {value}")),
        }
    }
    lines
}

/// Where fetched fork state is kept between runs: `$XDG_CACHE_HOME/ouroboros/fork`, else
/// `~/.cache/ouroboros/fork`; none if neither is set.
fn fork_cache_dir() -> Option<PathBuf> {
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|dir| !dir.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))?;
    Some(base.join("ouroboros").join("fork"))
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            // Nowhere left to report a failure to write the error.
            let _ = writeln!(std::io::stderr(), "{error}");
            ExitCode::from(2)
        }
    }
}

/// Writes `repro`, a FAIL of `artifact` in a run with `options`, as a forge test in `dir`:
/// `Repro_<contract>_<function>.t.sol`, with a number after the name where a file there is of
/// another test or isn't a repro. Runs it in forge, on the fork at `fork_url` if the run was on
/// one, and gives the line that says how it ended there, as the file's first lines do. One that
/// doesn't compile would break the project's build, so it is kept as `.t.sol.txt`.
fn write_repro(
    dir: &Path,
    (root, fork_url): (&Path, Option<&str>),
    (artifact, options): (&Artifact, &Options),
    result: &TestResult,
    repro: &repro::Repro,
) -> Result<String, String> {
    let function = result.signature.split('(').next().unwrap_or_default();
    let source = std::fs::read_to_string(root.join(&artifact.source)).unwrap_or_default();
    // A Chimera tester's calls aren't isolated, whatever its inline config says.
    let isolate = if options.chimera.is_some() {
        None
    } else {
        natspec::inline_isolate(&[], &artifact.natspec.contract_config, &options.profile)?
    };
    let mut origin = repro::Origin {
        source: &artifact.source,
        contract: &artifact.name,
        function,
        pragma: &repro::pragma(&source),
        isolate: isolate.map(|isolate| (options.profile.as_str(), isolate)),
        signature: &result.signature,
        fork: options.fork.as_ref().map(|fork| fork.block().number),
        copy: 1,
    };
    std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    let mut path = dir.join(format!("{}.t.sol", origin.name()));
    while path.exists() && !std::fs::read_to_string(&path).is_ok_and(|text| origin.wrote(&text)) {
        origin.copy += 1;
        path = dir.join(format!("{}.t.sol", origin.name()));
    }
    let write = |claim| {
        std::fs::write(&path, repro::forge_test(origin, repro, claim))
            .map_err(|error| format!("{}: {error}", path.display()))
    };
    let expected = if repro.fails_in_forge() {
        repro::Claim::Fails
    } else {
        repro::Claim::MayPass
    };
    write(expected)?;
    let mut forge = forge("test", root);
    if let (Some(url), Some(fork)) = (fork_url, &options.fork) {
        // Not as arguments, which other users can list: the URL may hold an API key.
        forge
            .env("FOUNDRY_ETH_RPC_URL", url)
            .env("FOUNDRY_FORK_BLOCK_NUMBER", fork.block().number.to_string());
    }
    let ended = repro::run(&mut forge, root, &path, origin);
    let claim = match ended {
        InForge::Fails => repro::Claim::Fails,
        InForge::Passes | InForge::Diverges(_) => repro::Claim::Passes,
        InForge::NotCompiled(_) | InForge::NotRun(_) => repro::Claim::NotRun,
    };
    if claim != expected {
        write(claim)?;
    }
    let mut kept = path.clone();
    if let InForge::NotCompiled(_) = ended {
        kept.as_mut_os_string().push(".txt");
        std::fs::rename(&path, &kept).map_err(|error| format!("{}: {error}", kept.display()))?;
    }
    let on_fork = origin.fork.map_or_else(String::new, |block| {
        format!(" on the fork at block {block}, which it needs `--fork-url` for")
    });
    let note = match ended {
        InForge::Fails => format!("`forge test` fails it{on_fork}"),
        InForge::Passes => String::from("`forge test` passes it: see its first lines"),
        InForge::Diverges(how) => {
            format!("doesn't reproduce in `forge test`, where {how}: see its first lines")
        }
        InForge::NotCompiled(why) => format!("forge doesn't compile it, so it isn't a .sol: {why}"),
        InForge::NotRun(why) => format!("not run in forge: {why}"),
    };
    Ok(format!("    repro: {} ({note})", kept.display()))
}

#[cfg(test)]
mod tests {
    use ouroboros_evm::{Pc, Program, Stuck, StuckReason};
    use ouroboros_forge::runner::Limit;

    use super::*;

    /// The pc of the byte at `offset`, in code of single-byte instructions.
    fn pc(offset: usize) -> Pc {
        Program::decode(&[0x5b; 16]).instrs()[offset].pc
    }

    fn bounded(limits: Vec<Limit>) -> Verdict {
        Verdict::Bounded { paths: 3, limits }
    }

    #[test]
    fn solver_race_names_rivals_once_each() {
        let rivals = |value| solver_race(value).map(|rivals| rivals.0);
        assert_eq!(
            rivals("yices,cvc5"),
            Ok(vec![SolverKind::Yices, SolverKind::Cvc5])
        );
        assert_eq!(rivals("none"), Ok(Vec::new()));
        for wrong in ["bitwuzla", "z3", "cvc5,cvc5", "", "cvc5,"] {
            assert!(solver_race(wrong).is_err(), "{wrong}");
        }
    }

    #[test]
    fn only_pass_and_bounded_exit_zero() {
        let stuck = Stuck {
            pc: Pc::START,
            reason: StuckReason::LoopBound,
        };
        for verdict in [Verdict::Pass { paths: 1 }, bounded(vec![Limit::Depth(2)])] {
            assert!(passed(&verdict), "{verdict:?}");
        }
        for verdict in [
            Verdict::Fail {
                counterexample: Vec::new(),
            },
            Verdict::ReplayMismatch {
                counterexample: Vec::new(),
                reason: String::new(),
            },
            Verdict::Unknown {
                reason: String::new(),
                query: String::new(),
            },
            Verdict::Stuck(vec![stuck]),
            Verdict::RevertAll { limits: Vec::new() },
            Verdict::Vacuous { limits: Vec::new() },
            Verdict::Error(String::new()),
        ] {
            assert!(!passed(&verdict), "{verdict:?}");
        }
    }

    #[test]
    fn a_counterexample_prints_one_call_per_line_and_a_mismatch_its_reason() {
        let entry = |name: &str, value: &str| (name.to_owned(), value.to_owned());
        let counterexample = vec![
            entry("call 1", "Bank.deposit() sender=0x10000 value=5"),
            entry("trace", "→ Token.mint(5)\n  ← ok"),
            entry("call 2", "Bank.withdraw() sender=0x20000"),
            entry("then", "invariant_backed()"),
        ];
        let result = |verdict| runner::TestResult {
            signature: String::from("invariant_backed()"),
            verdict,
            states: vec![1, 2],
            reverted_on: 0,
            assumed_away_on: 0,
            partial_depth: None,
            first_to_finish: false,
            model_from: None,
            default_senders: false,
            uncapped: None,
            repro: None,
        };
        let calls = "  Call sequence (2 calls):\n    \
                     1) Bank.deposit() sender=0x10000 value=5\n         \
                     → Token.mint(5)\n           ← ok\n    \
                     2) Bank.withdraw() sender=0x20000\n  \
                     then invariant_backed() fails\n";
        assert_eq!(
            result_line(&result(Verdict::Fail {
                counterexample: counterexample.clone()
            })),
            format!("[FAIL] invariant_backed()\n{calls}  states by depth: 1, 2")
        );
        assert_eq!(
            result_line(&result(Verdict::ReplayMismatch {
                counterexample,
                reason: String::from("it succeeds"),
            })),
            format!(
                "[MISMATCH] invariant_backed()\n{calls}  the replay disagrees: it succeeds\n  \
                 states by depth: 1, 2"
            )
        );
    }

    #[test]
    fn bounded_lists_each_limit_in_order() {
        assert_eq!(
            show(&Verdict::Pass { paths: 2 }),
            ("PASS", String::from("(paths: 2)"))
        );
        let all = bounded(vec![
            Limit::Loop(pc(7)),
            Limit::Loop(pc(9)),
            Limit::Lengths(String::from("data"), vec![0, 1, 65]),
            Limit::Lengths(String::from("C.f.xs"), vec![2]),
            Limit::Depth(2),
        ]);
        assert_eq!(
            show(&all),
            (
                "BOUNDED",
                String::from(
                    "(paths: 3; cut at the loop bound at pc 7, 9; only lengths data in \
                     {0,1,65}, C.f.xs in {2}; only sequences of up to 2 calls)"
                )
            )
        );
        assert_eq!(
            show(&bounded(vec![Limit::Depth(1)])).1,
            "(paths: 3; only sequences of up to 1 calls)"
        );
        assert_eq!(
            show(&bounded(vec![Limit::Lengths(String::from("b"), vec![4])])).1,
            "(paths: 3; only lengths b in {4})"
        );
        let preimages = bounded(vec![
            Limit::Preimage(pc(5)),
            Limit::Preimage(pc(8)),
            Limit::Lengths(String::from("b"), vec![4]),
        ]);
        assert_eq!(
            show(&preimages).1,
            "(paths: 3; assumed no input hashes to the constant compared at pc 5, 8 \
             (--allow-chosen-preimages); only lengths b in {4})"
        );
    }

    #[test]
    fn the_default_memory_limit_is_shared_and_never_0() {
        assert_eq!(default_solver_memory_mb(Some(32_000), 8), 2000);
        assert_eq!(default_solver_memory_mb(Some(1000), 8), 256);
        assert_eq!(default_solver_memory_mb(Some(0), 1), 256);
        assert_eq!(default_solver_memory_mb(None, 8), 4096);
    }

    #[test]
    fn the_summary_counts_bounded_results() {
        let pass = || Verdict::Pass { paths: 1 };
        assert_eq!(
            summary(&[pass(), Verdict::RevertAll { limits: Vec::new() }]),
            None
        );
        let verdicts = [
            pass(),
            bounded(vec![Limit::Depth(2)]),
            Verdict::Vacuous { limits: Vec::new() },
            bounded(vec![Limit::Depth(1)]),
            pass(),
        ];
        assert_eq!(
            summary(&verdicts).as_deref(),
            Some("2 of 5 results BOUNDED: each holds only within the limits it lists")
        );
        let hunted = Verdict::NotFound {
            rounds: 3,
            left: String::new(),
        };
        assert_eq!(
            summary(&[hunted, bounded(vec![Limit::Depth(2)])]).as_deref(),
            Some(
                "1 of 2 results BOUNDED: each holds only within the limits it lists; \
                 1 of 2 results NOT_FOUND: hunted, not proved"
            )
        );
    }
}
