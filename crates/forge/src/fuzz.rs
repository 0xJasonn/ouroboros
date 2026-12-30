//! The snapshot fuzzer: invariant runs on the concrete interpreter from the same harness the
//! symbolic search takes (`crate::harness`).
//!
//! A campaign keeps the states its calls reach in a [`Tree`] over one interpreter. Each pick
//! of a kept state runs a chain of calls from it (`Picks`, `chain_length`): each waits as
//! the delays allow (a state of its own, [`Tree::wait`]), then goes to a target from a
//! sender with drawn arguments and, if payable, a value, and its state is checked against
//! every invariant not yet failed. A chain is kept only if one of its calls ran a viable
//! path, changed a slot or made a combination of mapping entries that no kept call did, or
//! came closer to a comparison's other outcome ([`Coverage`], `signature`), or if an
//! objective's search keeps its state (`objective`). A target call that fails fails every
//! invariant, as in forge; in Chimera mode it fails only its own function's check, as in Echidna's
//! and Medusa's assertion mode, and a property fails when its call doesn't end as its goal says
//! (`replay::property_failure`), as in their property mode. A failure is reported only once the replay ([`replay::replay`]) fails the
//! same way from a fresh deployment, then shrunk within `shrink_limit` more replays: calls
//! dropped, arguments, values and waits simplified, each candidate replayed (`shrink`).

pub(crate) mod climb;
mod closest;
mod compound;
mod descent;
pub(crate) mod dictionary;
pub mod domains;
mod entries;
mod formula;
pub mod found;
mod kept;
mod keys;
mod objective;
mod parallel;
pub mod paths;
mod reads;
pub mod reverts;
mod signature;
mod unblock;
mod worker;
mod writers;

use std::collections::{BTreeSet, VecDeque};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::num::NonZeroUsize;
use std::time::{Duration, Instant};

use alloy_json_abi::{Function, StateMutability};
use alloy_primitives::{Address, U256};
use fixedbitset::FixedBitSet;
use ouroboros_concrete::input::{self, Domain, Rng};
use ouroboros_concrete::track::Flip;
use ouroboros_concrete::{
    Coverage, Halt, Interp, Origins, Outcome, Recorder, State, To, Trace, Tree, Tx, TxLists, World,
    setup,
};
use ouroboros_evm::abi::{self, ArgValue, Scalar, Type};
use ouroboros_evm::forge_env::{GAS_LIMIT, SENDER, StartBlock, TEST_CONTRACT};

use crate::abi::real_selector;
use crate::artifacts::{Artifact, Index};
use crate::chimera::{Chimera, DelayLink, Delays};
use crate::diagnose;
use crate::harness::{self, Filters, Plan, Target, Views, chimera_filters, read_filters};
use crate::natspec::PanicCodes;
use crate::progress::{self, Note};
use crate::replay::{self, Call, Disagreement, Failure};
use crate::repro::{Ending, Form, Repro, is_repro};
use crate::runner::domain::{Budget, Label};
use crate::runner::{self, Options, TestResult, Verdict};
use climb::Setting;
use closest::Closest;
use entries::Entries;
use keys::Keys;
use objective::Search;
use reads::Reads;
use rustc_hash::FxHashMap;
use unblock::{Pursuit, Unblock};
use worker::{Jobs, Preimages};
use writers::Writers;

pub use descent::{Endings as SymbolicEndings, Stats as SymbolicStats};

/// How long a campaign runs and where its randomness starts.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// The target calls to make, in all.
    pub calls: u64,
    pub seed: u64,
    /// The most states chains start from, the setUp state among them: past it, the weakest
    /// state leaves them (`Picks::weakest`), and the tree too once nothing
    /// kept starts from it.
    pub max_states: usize,
    /// The most replays shrinking a counterexample may run, as Echidna's and Medusa's
    /// `shrinkLimit` (5000 by default in both).
    pub shrink_limit: u64,
    /// The most calls one chain from a kept state makes: [`MAX_CHAIN`], or fewer under a
    /// Chimera file's sequence length. A chain that starts with the calls that got a stopped
    /// call further (`unblock`) makes those besides.
    pub max_chain: usize,
    /// How long the campaign's calls may run, as Echidna's `timeout`: no call starts once
    /// it has passed, and shrinking ends soon after.
    pub timeout: Option<Duration>,
    /// The most bytes the tree of states may hold ([`Tree::bytes`]): past it, the weakest
    /// state that is a leaf leaves the states to pick and the tree, as Agamotto bounds its
    /// snapshots by memory and evicts only leaves.
    pub max_tree_bytes: usize,
    /// The percent of the calls spent getting calls that revert past what stops them
    /// (`unblock`), or fewer while that gets nowhere; none at 0.
    pub unblock: u64,
    /// Whether the symbolic worker runs beside the campaign (`descent`): on a helper thread,
    /// the engine asked for calls that add coverage, descending from kept states, and for the
    /// branch sides no call took. Its answers come back whenever they are done, so a
    /// run with it doesn't repeat exactly.
    pub symbolic_worker: bool,
    /// Whether fresh calls of a function that changes state and takes arguments draw them
    /// from the input domains the engine finds for its handler in the state they run from
    /// (`domains`), and how the engine is asked.
    pub domains: Option<Domains>,
    /// How many campaigns run at once, each on a thread of its own, sharing the calls and
    /// the verdicts (`parallel`). One repeats from its seed; more don't.
    pub jobs: usize,
}

/// How a campaign asks the engine for domains: what each request may spend, and whether the
/// campaign waits for each answer. The engine answers on a thread of its own, one request at
/// a time, and the campaign takes an answer at the first chain it starts once the answer is
/// in. A run repeats only when it `wait`s, at the next chain; otherwise it never stops for
/// the engine, whose request on Aave once took 197 s while the campaign made no call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Domains {
    pub budget: Budget,
    pub wait: bool,
}

impl Settings {
    /// These settings with the Chimera file's `testLimit`, `shrinkLimit` and `seed` in
    /// place of those the command line didn't set (`given` names the flags it did), and
    /// chains no longer than its sequence length.
    #[must_use]
    pub fn with_chimera(self, chimera: &Chimera, given: &BTreeSet<String>) -> Self {
        let pick = |flag: &str, own: u64, file: Option<u64>| {
            file.filter(|_| !given.contains(flag)).unwrap_or(own)
        };
        Self {
            calls: pick("--calls", self.calls, chimera.test_limit),
            seed: pick("--seed", self.seed, chimera.seed),
            shrink_limit: pick("--shrink-limit", self.shrink_limit, chimera.shrink_limit),
            max_chain: chimera.seq_len.map_or(self.max_chain, |length| {
                usize::try_from(length).map_or(self.max_chain, |length| length.min(self.max_chain))
            }),
            ..self
        }
    }

    /// These settings with as many campaigns as `cpus`, the CPUs the process may use, less
    /// one for the engine's helper threads and the rest of the machine, unless `--jobs` set
    /// them (`given` names the flags that were). A run given a seed, by `--seed` or by the
    /// `chimera` file, keeps one campaign: only one repeats from its seed.
    #[must_use]
    pub fn with_default_jobs(
        self,
        given: &BTreeSet<String>,
        chimera: Option<&Chimera>,
        cpus: Option<NonZeroUsize>,
    ) -> Self {
        let seeded = given.contains("--seed") || chimera.is_some_and(|c| c.seed.is_some());
        if given.contains("--jobs") || seeded {
            return self;
        }
        Self {
            jobs: cpus.map_or(1, |cpus| cpus.get().saturating_sub(1).max(1)),
            ..self
        }
    }
}

/// The getters on a concrete world after `setUp()`, each call undone by the tree, so that
/// none changes the state the campaign starts from (such as by using up a prank `setUp`
/// left).
struct TreeViews<'i, 'a, R> {
    interp: &'i mut Interp<'a, R>,
    tree: &'i Tree,
}

impl<R: Recorder> Views for TreeViews<'_, '_, R> {
    fn call(&mut self, name: &str, selector: [u8; 4]) -> Result<Vec<u8>, String> {
        let tx = Tx {
            caller: SENDER,
            origin: SENDER,
            to: To::Call(TEST_CONTRACT),
            value: U256::ZERO,
            input: selector.to_vec(),
            gas_price: U256::ZERO,
            gas_limit: GAS_LIMIT,
            lists: TxLists::default(),
        };
        let outcome = self.interp.transact_free(&tx);
        self.tree.discard(self.interp);
        match outcome {
            Outcome::Halted(Halt::Return(data)) => Ok(data),
            Outcome::Halted(_)
            | Outcome::Unsupported { .. }
            | Outcome::JumpLimit
            | Outcome::Rejected(_)
            | Outcome::AssertionFailed
            | Outcome::AssumedAway
            | Outcome::Diverged(_)
            | Outcome::Fork(_) => Err(format!("{name}() doesn't return")),
        }
    }

    fn labels(&self) -> Vec<Address> {
        self.interp.labels().collect()
    }
}

/// The targets and senders the fuzzer takes from `artifact`'s setUp state, on the concrete
/// interpreter: what [`runner::plan`] gives on the engine.
pub fn plan(artifact: &Artifact, index: &Index, options: &Options) -> Result<Plan, String> {
    let options = runner::test_options(artifact, options, "setUp()")?;
    let mut inputs = runner::bare_inputs(artifact, index, &options.env);
    runner::configure_replay(&mut inputs, artifact, index, &options)?;
    let mut interp = replay::start(&inputs, ());
    replay::deploy(&mut interp, &inputs).map_err(|error| error.to_string())?;
    let tree = Tree::new(&interp);
    let mut recovered = None;
    let (filters, targets) = harness_at(
        &mut interp,
        &tree,
        artifact,
        index,
        &mut recovered,
        &options,
        &inputs,
    )?;
    Ok(Plan::new(&targets, &filters))
}

/// The filters `artifact`'s getters give in the loaded state of `tree`, and the targets they
/// leave. A named target no artifact matches gets one recovered from its bytecode, held in
/// `recovered` (see [`harness::recovered`]).
fn harness_at<'a, R: Recorder>(
    interp: &mut Interp<'_, R>,
    tree: &Tree,
    artifact: &Artifact,
    index: &'a Index,
    recovered: &'a mut Option<Index>,
    options: &Options,
    inputs: &replay::Inputs<'_>,
) -> Result<(Filters, Vec<Target<'a>>), String> {
    let filters = match &options.chimera {
        Some(chimera) => chimera_filters(artifact, chimera),
        None => read_filters(&mut TreeViews { interp, tree }, artifact)?,
    };
    // Echidna calls a tester's fallback when it has nothing else to call (`filterFallbacks`);
    // without a `fallback` or `receive` each such call reverts and changes nothing, so the
    // checks of the deployed state are the whole run.
    if let Some(chimera) = &options.chimera
        && harness::chimera_targets(artifact, chimera).is_empty()
        && artifact.abi.fallback.is_none()
        && artifact.abi.receive.is_none()
    {
        return Ok((filters, Vec::new()));
    }
    let (genesis, _) = setup::genesis(&interp.config, inputs.chimera, inputs.start);
    let in_genesis: BTreeSet<Address> = genesis
        .accounts
        .iter()
        .filter(|(_, account)| !account.code.bytes().is_empty())
        .map(|(&address, _)| address)
        .collect();
    // A named target setUp never touched isn't in the world yet; the first call to it fetches
    // it from the fork, as it does any fork account.
    let fetched: Vec<(Address, Vec<u8>)> = match options.fork.as_deref() {
        Some(fork) => harness::named_targets(&filters)
            .into_iter()
            .filter(|address| !interp.world.accounts.contains_key(address))
            .map(|address| {
                fork.account(address)
                    .map(|remote| (address, remote.code.to_vec()))
                    .map_err(|error| format!("couldn't read {address} from the fork: {error}"))
            })
            .collect::<Result<_, _>>()?,
        None => Vec::new(),
    };
    let accounts = || {
        interp
            .world
            .accounts
            .iter()
            .map(|(&address, account)| (address, account.code.bytes()))
            .chain(
                fetched
                    .iter()
                    .map(|(address, code)| (*address, code.as_slice())),
            )
    };
    *recovered = harness::recovered(index, accounts(), &filters, options)?;
    let recovered: &'a Option<Index> = recovered;
    let index = recovered.as_ref().unwrap_or(index);
    let targets = harness::targets(accounts(), |_| false, &filters, index, &in_genesis)?;
    Ok((filters, targets))
}

/// One check of the campaign: an invariant, called after each call, or in Chimera mode a
/// target function, which its own calls fail, as in Echidna's and Medusa's assertion mode,
/// or a property, called after each call as an invariant is.
#[derive(Clone)]
struct Check<'a> {
    function: &'a Function,
    /// The target function's selector, for a check its own calls decide.
    target: Option<[u8; 4]>,
    /// A property's goal and who calls it; an invariant is called from forge's sender and
    /// judged by [`replay::invariant_failure`].
    property: Option<(replay::Goal, Address)>,
    /// For an objective, who calls it. It never fails: its campaign, its own, looks for the
    /// most it returns ([`objective`]).
    objective: Option<Address>,
    codes: PanicCodes,
    verdict: Option<Verdict>,
    /// A FAIL's calls, for [`TestResult::repro`].
    repro: Option<Repro>,
    /// Whether another worker of the run failed it, so this one checks it no more.
    elsewhere: bool,
}

impl<'a> Check<'a> {
    /// An invariant's check, open.
    fn new(function: &'a Function) -> Self {
        Self {
            function,
            target: None,
            property: None,
            objective: None,
            codes: PanicCodes::default(),
            verdict: None,
            repro: None,
            elsewhere: false,
        }
    }

    /// Whether the campaign still checks it.
    fn open(&self) -> bool {
        self.verdict.is_none() && !self.elsewhere
    }

    /// Whether the run has failed it: this worker or, with `--jobs`, another.
    fn failed(&self) -> bool {
        self.elsewhere || matches!(self.verdict, Some(Verdict::Fail { .. }))
    }
}

/// A target with its argument types.
struct Callee<'a> {
    target: Target<'a>,
    types: Vec<Type>,
    names: Vec<String>,
}

/// A target call the campaign made: what the replay runs, and the callee and arguments the
/// counterexample shows and shrinking simplifies.
#[derive(Clone)]
struct Step {
    call: Call,
    /// Its index among the campaign's callees.
    callee: usize,
    args: Vec<ArgValue<U256>>,
}

impl Step {
    /// Its arguments' leaves, numbered as `ArgValue::map` visits them.
    fn leaves(&self) -> Vec<U256> {
        input::leaves(&self.args)
            .into_iter()
            .map(|(_, word)| word)
            .collect()
    }

    /// The leaf whose word starts at calldata byte `offset`.
    fn leaf_at(&self, offset: u32) -> Option<usize> {
        let word = offset.checked_sub(4).filter(|at| at % 32 == 0)? / 32;
        input::leaf_words(&self.args)
            .iter()
            .position(|&at| at == word as usize)
    }

    /// The call with leaf `leaf` of its arguments set to `word`, its calldata made again.
    fn with_leaf(&self, leaf: usize, word: U256) -> Self {
        let args = input::set_leaf(&self.args, leaf, word);
        let selector = self.call.calldata.first_chunk().copied();
        let mut changed = self.clone();
        changed.call.calldata = input::calldata(selector.unwrap_or_default(), &args);
        changed.args = args;
        changed
    }

    /// [`Step::with_leaf`], with a value the call sends as that argument says kept so where it
    /// may send `most`.
    fn with_amount(&self, leaf: usize, word: U256, most: U256) -> Self {
        let old = self.leaves().get(leaf).copied().unwrap_or_default();
        let mut changed = self.with_leaf(leaf, word);
        if !old.is_zero() && self.call.value == old && word <= most {
            changed.call.value = word;
        }
        changed
    }
}

/// How a failing sequence ends: with a call of the invariant named `name` (`check`), or with
/// its last step failing as a target call.
enum End {
    Invariant { check: Call, name: String },
    Target,
}

/// What confirming and shrinking a failure needs from the campaign.
struct Context<'c, 'a> {
    inputs: &'c replay::Inputs<'a>,
    callees: &'c [Callee<'a>],
    /// What draws take, which grows as calls show new words.
    domain: Domain,
    shrink_limit: u64,
    /// When shrinking ends, with [`Settings::timeout`]: a tenth of it after the last call, for
    /// a failure found just before then.
    shrink_by: Option<Instant>,
}

/// Whether `artifact` has code to deploy, linked or not, and an invariant or an objective that
/// `options` selects, which [`run`] fuzzes. A repro's are its test contract's.
pub fn fuzzes(artifact: &Artifact, options: &Options) -> bool {
    !is_repro(artifact)
        && artifact
            .bytecode
            .as_ref()
            .is_none_or(|code| !code.is_empty())
        && artifact.abi.functions().any(|function| {
            (harness::is_invariant(function) || harness::is_objective(function))
                && options.selects(function)
        })
}

/// Fuzzes `artifact`'s invariants for `settings.calls` calls, then each of its objectives for
/// as many: each invariant's result, in
/// the order the ABI lists them, a FAIL's counterexample as the engine shows one. When the
/// harness can't be built (a tag doesn't parse, the deployment, `setUp()` or the getters
/// fail, or a forge test has nothing to call), every invariant gets an ERROR that says why.
pub fn run(artifact: &Artifact, index: &Index, options: &Options, settings: Settings) -> Run {
    let chimera = options.chimera.as_ref();
    // Only assertion mode makes a target's failed `assert` a failure.
    let targets = chimera
        .filter(|chimera| chimera.assertions)
        .map_or_default(|chimera| harness::chimera_targets(artifact, chimera));
    let (properties, malformed) = match chimera
        .map(|chimera| harness::chimera_properties(artifact, chimera).map(|found| (chimera, found)))
    {
        None => (Vec::new(), None),
        Some(Ok((chimera, found))) => (
            found
                .into_iter()
                .map(|(function, goal)| (function, (goal, chimera.property_sender)))
                .collect(),
            None,
        ),
        Some(Err(reason)) => (Vec::new(), Some(reason)),
    };
    // In Chimera mode a tester's invariants are target functions, as in Echidna's
    // assertion mode.
    let objectives: Vec<(&Function, Address)> = match chimera {
        Some(chimera) => harness::chimera_objectives(artifact, chimera)
            .into_iter()
            .map(|function| (function, chimera.property_sender))
            .collect(),
        None => artifact
            .abi
            .functions()
            .filter(|function| harness::is_objective(function))
            .map(|function| (function, SENDER))
            .collect(),
    };
    let mut invariants: Vec<Check<'_>> = artifact
        .abi
        .functions()
        .filter(|function| {
            chimera.is_none() && harness::is_invariant(function) && !harness::is_objective(function)
        })
        .map(|function| (function, None, None))
        .chain(
            properties
                .iter()
                .map(|&(function, property)| (function, None, Some(property))),
        )
        .chain(
            targets
                .into_iter()
                .map(|function| (function, Some(function.selector().0), None)),
        )
        .filter(|(function, ..)| options.selects(function))
        .map(|(function, target, property)| Check {
            function,
            target,
            property,
            ..Check::new(function)
        })
        .collect();
    // forge calls it once a run has made its `depth` calls. The campaign's sequences have no
    // set length, so it is checked in each state a call made, as if a run ended there.
    if chimera.is_none() && !invariants.is_empty() {
        let after = artifact.abi.function(AFTER).into_iter().flatten();
        let after = after.filter(|function| function.inputs.is_empty());
        invariants.extend(after.map(Check::new));
    }
    let mut objectives: Vec<Check<'_>> = objectives
        .into_iter()
        .filter(|(function, _)| options.selects(function))
        .map(|(function, sender)| Check {
            objective: Some(sender),
            ..Check::new(function)
        })
        .collect();
    let ran = match malformed {
        // With nothing to check, the tester's own line says why.
        Some(reason) if invariants.is_empty() && objectives.is_empty() => {
            return Run {
                results: vec![result(
                    artifact.name.clone(),
                    Verdict::Error(reason),
                    None,
                    &Ran::default(),
                )],
                warnings: Vec::new(),
                symbolic: None,
                domains: None,
                found: found::Found::default(),
                reverts: reverts::Reverts::default(),
                paths: paths::Paths::default(),
            };
        }
        Some(reason) => Err(reason),
        None if invariants.is_empty() => Ok(Ran::default()),
        None => parallel::campaigns(artifact, index, options, settings, &mut invariants),
    };
    let mut ran = or_errors(ran, &mut invariants);
    for objective in &mut objectives {
        let checks = std::slice::from_mut(objective);
        let its = parallel::campaigns(artifact, index, options, settings, checks);
        ran.absorb(or_errors(its, checks));
    }
    // A run with nothing to check gives nothing, as one of an objective alone counts no
    // calls for the invariants it doesn't have.
    let results = invariants
        .into_iter()
        .chain(objectives)
        .map(|inv| {
            let verdict = inv.verdict.unwrap_or(Verdict::NoFailure {
                calls: ran.calls,
                states: ran.states,
                seed: settings.seed,
            });
            result(inv.function.signature(), verdict, inv.repro, &ran)
        })
        .collect();
    let mut warnings = ran.warnings;
    warnings.extend(ran.reverts.unsupported());
    Run {
        results,
        warnings,
        symbolic: ran.symbolic,
        domains: ran.domains,
        found: ran.found,
        reverts: ran.reverts,
        paths: ran.paths,
    }
}

/// What a campaign did, or its `checks` still open each decided by why it couldn't run.
fn or_errors(ran: Result<Ran, String>, checks: &mut [Check<'_>]) -> Ran {
    ran.unwrap_or_else(|reason| {
        for check in checks {
            check
                .verdict
                .get_or_insert_with(|| Verdict::Error(reason.clone()));
        }
        Ran::default()
    })
}

/// A check's result, `signature` the line names it by.
fn result(signature: String, verdict: Verdict, repro: Option<Repro>, ran: &Ran) -> TestResult {
    TestResult {
        signature,
        verdict,
        states: Vec::new(),
        reverted_on: 0,
        assumed_away_on: 0,
        partial_depth: None,
        first_to_finish: false,
        model_from: None,
        default_senders: ran.default_senders,
        uncapped: None,
        repro,
    }
}

/// What a campaign did.
#[derive(Default)]
struct Ran {
    calls: u64,
    /// Kept to start calls from, the setUp state among them.
    states: usize,
    /// Whether the calls came from the default senders.
    default_senders: bool,
    /// What the run should tell its user besides the verdicts.
    warnings: Vec<String>,
    /// What the symbolic worker did, if it ran.
    symbolic: Option<SymbolicStats>,
    /// What the input domains did, if asked for.
    domains: Option<domains::Stats>,
    /// The coverage kept calls found, by source.
    found: found::Found,
    /// How each callee's calls reverted.
    reverts: reverts::Reverts,
    /// Each function's path funnel.
    paths: paths::Paths,
}

impl Ran {
    /// Adds what another campaign of the run did, but for its calls and states, which are
    /// those the run's invariants held for. The symbolic worker's report stays the first
    /// campaign's that had one.
    fn absorb(&mut self, other: Self) {
        self.default_senders |= other.default_senders;
        if self.warnings.is_empty() {
            self.warnings = other.warnings;
        }
        self.symbolic = self.symbolic.take().or(other.symbolic);
        self.reverts.merge(&other.reverts);
        self.paths.union(&other.paths);
        self.found.merge(&other.found);
        match (&mut self.domains, other.domains) {
            (Some(own), Some(other)) => own.add(&other),
            (own @ None, other) => *own = other,
            (Some(_), None) => {}
        }
    }
}

/// The campaign behind [`run`], deciding what verdicts it can in `invariants`: alone, or as
/// worker `worker` of a parallel run with `hub`.
fn campaign(
    artifact: &Artifact,
    index: &Index,
    options: &Options,
    settings: Settings,
    invariants: &mut [Check<'_>],
    hub: Option<(&parallel::Hub, usize)>,
) -> Result<Ran, String> {
    let lead = hub.is_none_or(|(_, worker)| worker == 0);
    let options = runner::test_options(artifact, options, "setUp()")?;
    for invariant in invariants.iter_mut() {
        match runner::test_options(artifact, &options, &invariant.function.signature()) {
            Ok(own) => invariant.codes = own.panic_codes,
            Err(reason) => invariant.verdict = Some(Verdict::Error(reason)),
        }
    }
    let mut inputs = runner::bare_inputs(artifact, index, &options.env);
    runner::configure_replay(&mut inputs, artifact, index, &options)?;
    let mut interp = replay::start(&inputs, Trace::default());
    replay::deploy(&mut interp, &inputs).map_err(|error| error.to_string())?;
    // The lines setUp's calls ran count, as Echidna and forge count them; the paths only the
    // campaign's calls run do. Constructors' lines don't: the walk skips initcode.
    let mut coverage = Coverage::new(index.templates());
    if runner::coverage::enabled() {
        coverage.record_lines();
        coverage.ran(&interp.world, &interp.rec);
    }
    // setUp's events, before the harness's calls replace them: the structs they show.
    let set_up_logs = interp.logs.clone();
    // And the mapping entries its writes set.
    let mut keys = Keys::of_set_up(&interp.rec);
    // And what it hashed, which the symbolic worker's jobs start knowing.
    let mut preimages = Preimages::default();
    preimages.learn(&interp.rec);
    let mut tree = Tree::new(&interp);
    record_root(&interp);
    let mut recovered = None;
    let (filters, targets) = harness_at(
        &mut interp,
        &tree,
        artifact,
        index,
        &mut recovered,
        &options,
        &inputs,
    )?;
    // The deployment is every worker's; one records it.
    if lead {
        runner::coverage::deployed(
            interp
                .world
                .accounts
                .values()
                .map(|account| account.code.bytes()),
        );
    }
    let nothing_to_call = targets.is_empty();
    let callees: Vec<Callee<'_>> = targets
        .into_iter()
        .filter_map(|target| {
            let types = target
                .function
                .inputs
                .iter()
                .map(Type::of)
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            let names = target
                .function
                .inputs
                .iter()
                .map(|input| input.name.clone())
                .collect();
            Some(Callee {
                target,
                types,
                names,
            })
        })
        .collect();
    if callees.is_empty() && !nothing_to_call {
        return Err(String::from("No contracts to fuzz."));
    }
    let senders = harness::sender_pool(&filters);
    // What each sender holds in setUp's state, its capital: an amount is cut from it as well
    // as from what it holds now, which a deposit of all of it leaves at 0.
    let capital: Vec<Vec<U256>> = senders
        .iter()
        .map(|sender| {
            input::holdings(
                interp
                    .world
                    .accounts
                    .get(sender)
                    .map_or(U256::ZERO, |account| account.balance),
            )
        })
        .collect();
    // In Chimera assertion mode, the zero-argument targets that decide a check, with their
    // checks: the properties a write to a slot they read triggers ([`reads`]), or a chain's
    // last call may be ([`TAIL_PERCENT`]).
    let properties: Vec<(usize, usize)> = callees
        .iter()
        .enumerate()
        .filter(|(_, callee)| callee.types.is_empty())
        .filter_map(|(at, callee)| {
            let selector = real_selector(callee.target.function);
            let check = invariants
                .iter()
                .position(|check| check.target == Some(selector))?;
            Some((at, check))
        })
        .collect();
    let mut reads = Reads::new(properties.len());
    let known = addresses(&interp, &senders, &filters);
    let mut entries = Entries::new(index);
    // Each kept state's abstraction, by index, and the signatures kept states reached.
    let mut abstracts: Vec<signature::Abstract> = vec![signature::Abstract::default()];
    let mut signatures = signature::Seen::default();
    // By state index, the features its call first reached, and its new signature residue.
    let mut firsts: Vec<(Vec<u64>, Option<usize>)> = Vec::new();
    let mut chains = 0_usize;
    let mut changes = Vec::new();
    let mut folded = Vec::new();
    // The test's lengths, which the symbolic engine enumerates, are the ones to favour.
    let delays = options
        .chimera
        .as_ref()
        .map(Chimera::delays)
        .or(options.delays);
    let constants = dictionary::constants(&interp.world, index)?;
    let warnings = constants
        .literals_only
        .iter()
        .map(|diagnostics| {
            format!(
                "Solar can't analyse the deployed contracts' sources, so the dictionary has \
                 their literals instead of the constants their code reaches:\n{diagnostics}"
            )
        })
        .collect();
    let mut domain = Domain {
        array_lengths: options.lengths.arrays.clone(),
        bytes_lengths: options.lengths.bytes.clone(),
        named: options.lengths.named.clone(),
        positional: options.lengths.positional.clone(),
        words: constants.words,
        strings: constants.strings,
        ..Domain::new(known)
    };
    let seen = dictionary::Seen::new(callees.iter().map(|callee| callee.target.function), index);
    for callee in &callees {
        domain.favour_tuples(&callee.types);
    }
    seen.add_structs(&mut domain, &set_up_logs);
    let most_words = domain.words.len() + dictionary::MAX_SEEN;
    let mut rng = Rng::new(settings.seed);
    let symbolic_ran = settings.symbolic_worker && lead;
    let mut closest = Closest::default();
    // Every call's frames are walked for them, the reverted ones' too, so only for a reader.
    let track_closest = symbolic_ran || runner::coverage::enabled() || diagnose::enabled();
    if track_closest {
        coverage.record_reach();
    }
    let mut book = domains::Book::new(callees.len());
    let mut stalls = domains::Stalls::new(callees.len());
    let domain_callees: Vec<bool> = callees
        .iter()
        .map(|callee| domains::eligible(callee.target.function))
        .collect();
    let mut tallies = vec![reverts::Tally::default(); callees.len()];
    // Under `--jobs` only the lead asks; the others draw from what it shares.
    let mut helper = settings
        .domains
        .filter(|_| lead)
        .map(|_| domains::Helper::spawn(index, artifact, &options, &senders));
    // The request the helper is answering: its callee, the state it was asked in, which
    // the tree holds until the answer is taken, and that state's serial.
    let mut asking: Option<(usize, State, u64)> = None;
    // With `--symbolic-worker`, the lead's helper for the symbolic worker's requests; the one
    // it is answering (its callee, the state asked in, that state's serial and what asked:
    // "gap" or "symbolic"); and the call its answer made, to start a chain from that state.
    let mut symbolic_helper =
        symbolic_ran.then(|| domains::Helper::spawn(index, artifact, &options, &senders));
    let mut gapping: Option<(usize, State, u64, &'static str)> = None;
    let mut gapped: Option<(State, u64, Step, &'static str)> = None;
    let mut symbolic_stats = SymbolicStats::new(if symbolic_ran { callees.len() } else { 0 });
    // The kept states descents start from, and the storages they have been in; setUp's
    // among them, for a campaign whose calls keep no other.
    let mut jobs = Jobs::default();
    if symbolic_ran && let Some(serial) = tree.serial(State::ROOT) {
        jobs.offer(State::ROOT, serial, &interp.world);
    }
    // The descent running, if any.
    let mut descent: Option<descent::Descent> = None;
    // Open branches and descents take turns, so neither keeps the engine from the other.
    let mut branch_next = true;
    // States a request held until it was answered, with their serials: pruned at the next
    // bound unless something holds them again, as nothing did when they would have been.
    let mut released: Vec<(State, u64)> = Vec::new();
    // The calls that reverted, to get further, and the calls that wrote each slot, to make
    // before them.
    let mut unblock = Unblock::new(settings.unblock, callees.len());
    // Whether a call fails only its own function's check, under Chimera's assertion mode. A
    // tester whose `setUp()` failed fails them all.
    let spares_others = (options.chimera.as_ref()).is_some_and(|chimera| chimera.assertions)
        && !replay::ds_test_failed(&interp);
    let mut writers = Writers::default();
    let mut finds = found::Found::default();
    let mut next_refresh = REFRESH_CALLS / 4;
    // By state, the call that made it; none at the root or a wait.
    let mut made: Vec<Option<Step>> = vec![None];
    // And, for `--corpus`, its source and what it added; for the path report, whether each
    // call `closest` keeps reverted.
    let mut kept = kept::Kept::new(runner::corpus::enabled(), runner::coverage::enabled());
    let worker = hub.map(|(_, worker)| worker);
    let started = Instant::now();
    let mut context = Context {
        inputs: &inputs,
        callees: &callees,
        domain,
        shrink_limit: settings.shrink_limit,
        shrink_by: settings
            .timeout
            .map(|limit| started + limit + limit / SHRINK_TIME),
    };
    check(&mut interp, &tree, invariants, &made, (&context, 0));
    // An objective has its campaign to itself.
    let mut search = invariants.iter().find_map(|check| {
        let mut call = Call::test(check.function.selector().to_vec());
        call.sender = check.objective?;
        let name = format!("{}()", check.function.name);
        Some(Search::new(name, call, (&mut interp, &tree)))
    });
    let mut solving = (symbolic_ran && search.is_some())
        .then(|| climb::Solving::new((index, artifact, &options)));
    if nothing_to_call {
        if let Some(search) = search {
            search.decide(invariants, &context, None, 0);
        }
        kept.record(
            (&artifact.name, worker),
            (&tree, &made, &FixedBitSet::new()),
            &callees,
        );
        return Ok(Ran {
            calls: 0,
            states: 1,
            default_senders: false,
            warnings,
            symbolic: None,
            domains: None,
            found: found::Found::default(),
            reverts: reverts::Reverts::default(),
            paths: paths::Paths::default(),
        });
    }
    let mut picks = Picks::new(State::ROOT);
    // By callee, the hints its calls' comparisons gave, the newest last.
    let mut compared: Vec<Vec<(usize, U256)>> = vec![Vec::new(); callees.len()];
    // By callee, the mappings its calls looked each argument up in, by leaf, the newest last.
    let mut looked_up: Vec<Vec<(usize, keys::Mapping)>> = vec![Vec::new(); callees.len()];
    let mut arms = vec![keys::Arms::default(); callees.len()];
    // By state index, whether chains start from it: what `picks` holds.
    let mut pickable = FixedBitSet::with_capacity(1);
    pickable.insert(State::ROOT.index());
    let mut calls = 0;
    // The lead's share count this worker last took its domains at.
    let mut shelf_seen = 0;
    let open = |invariants: &[Check<'_>]| invariants.iter().any(Check::open);
    // Every worker's calls count against the budget.
    let spent = |calls: u64| hub.map_or(calls, |(hub, _)| hub.calls());
    let deadline = settings.timeout.map(|limit| started + limit);
    let in_time = || deadline.is_none_or(|deadline| Instant::now() < deadline);
    progress::fuzz_started(invariants.len(), settings.calls);
    // This worker's calls that reverted, for the status line's rate.
    let mut reverted = 0;
    while spent(calls) < settings.calls && open(invariants) && in_time() {
        if let Some((hub, _)) = hub {
            hub.sync(invariants);
            if !open(invariants) {
                break;
            }
            if !lead && settings.domains.is_some() {
                hub.stock(&mut shelf_seen, &mut book);
            }
            if let Some(search) = &mut search {
                search.exchange(&hub.best);
            }
        }
        if let Some(search) = &mut search
            && search.climbs(calls)
        {
            if let Some(solving) = &mut solving {
                solving.preimages = preimages.all();
            }
            search.climb(
                (&mut interp, &mut tree),
                Setting {
                    context: &context,
                    keys: &keys,
                    senders: &senders,
                    delays,
                    chimera: options.chimera.as_ref(),
                    solving: solving.as_mut(),
                },
                &mut rng,
                &mut || {
                    let within = in_time()
                        && match hub {
                            Some((hub, _)) => hub.reserve(settings.calls),
                            None => calls < settings.calls,
                        };
                    calls += u64::from(within);
                    within
                },
            );
            progress::fuzz_calls(spent(calls));
            continue;
        }
        if let Some(search) = &mut search
            && search.compounds(calls)
        {
            // The root, or a state chains start from.
            let from = pickable
                .ones()
                .nth(rng.below(pickable.count_ones(..)))
                .and_then(|index| tree.state(index))
                .unwrap_or(State::ROOT);
            search.compound(
                (&mut interp, &mut tree),
                (&context, &senders),
                (from, &made),
                &mut rng,
                &mut || {
                    let within = in_time()
                        && match hub {
                            Some((hub, _)) => hub.reserve(settings.calls),
                            None => calls < settings.calls,
                        };
                    calls += u64::from(within);
                    within
                },
            );
            progress::fuzz_calls(spent(calls));
            continue;
        }
        if track_closest && closest.lined() == 0 && calls >= next_refresh {
            closest.forget_gone(&tree, &mut coverage);
            if symbolic_helper.is_some() {
                closest.line_up(&coverage);
            }
            next_refresh = calls + refresh_after(closest.lined());
        }
        // The helper's answer, if it is in or the campaign waits, from the state it was asked in.
        let taken = match (&helper, settings.domains, asking) {
            (Some(helper), Some(domains), Some(_)) => helper.take(domains.wait),
            _ => Ok(None),
        };
        // A helper that is gone answers nothing more: its state is released and the
        // campaign draws from the domains it has.
        if taken.is_err()
            && let Some((_, state, serial)) = asking.take()
        {
            diagnose::event("domains-error", &[&"the helper thread ended"]);
            helper = None;
            released.push((state, serial));
        }
        if let Ok(Some(done)) = taken
            && let Some((at, state, serial)) = asking.take()
        {
            if tree.serial(state) == Some(serial)
                && let Some(callee) = callees.get(at)
            {
                tree.load(&mut interp, state);
                let added;
                (interp, added) = domains::absorb(
                    interp,
                    (&tree, &mut coverage),
                    done,
                    (at, &callee.target),
                    &mut book,
                );
                if added > 0
                    && let Some((hub, _)) = hub
                {
                    hub.share(&book);
                }
            } else {
                book.stats.dropped += 1;
            }
            released.push((state, serial));
        }
        // The symbolic worker's answer once it is in; then, with the helper free, the next
        // gap, or else the next call of the descent, a new descent once one is over.
        let gap_taken = match (&symbolic_helper, gapping) {
            (Some(helper), Some(_)) => helper.take(false),
            _ => Ok(None),
        };
        if gap_taken.is_err()
            && let Some((at, state, serial, source)) = gapping.take()
        {
            diagnose::event("symbolic-error", &[&"the helper thread ended"]);
            symbolic_stats.ended(at, source == "gap", None);
            symbolic_helper = None;
            released.push((state, serial));
        }
        if let Ok(Some(done)) = gap_taken
            && let Some((at, state, serial, source)) = gapping.take()
        {
            let step = callees.get(at).and_then(|callee| {
                let witness = domains::witness(
                    done,
                    (at, &callee.target),
                    source == "gap",
                    &mut symbolic_stats,
                )?;
                Some(Step {
                    call: Call {
                        sender: witness.sender,
                        value: witness.value,
                        delay: (U256::ZERO, U256::ZERO),
                        to: Some(callee.target.address),
                        calldata: calldata(&callee.target, &witness.args),
                        reverts: false,
                    },
                    callee: at,
                    args: witness.args,
                })
            });
            match step {
                Some(step) if tree.serial(state) == Some(serial) => {
                    gapped = Some((state, serial, step, source));
                }
                Some(_) | None => released.push((state, serial)),
            }
        }
        if gapping.is_none()
            && gapped.is_none()
            && descent.is_none()
            && (branch_next || jobs.waiting() == 0)
            && let Some(helper) = &symbolic_helper
            && let Some(open) = closest.take_open(&tree)
            && let Some(callee) = callees.get(open.step.callee)
        {
            branch_next = false;
            tree.load(&mut interp, open.state);
            let accounts = interp
                .world
                .accounts
                .iter()
                .filter(|(_, account)| coverage.code_index(account.code.hash()) == Some(open.code))
                .map(|(&address, _)| address)
                .collect();
            let goal = domains::Goal::Branch {
                accounts,
                pc: open.pc as usize,
                jumped: open.jumped,
            };
            let balance = interp
                .world
                .accounts
                .get(&open.step.call.sender)
                .map_or(U256::ZERO, |account| account.balance);
            let most = sent_at_most(callee.target.function, balance, options.chimera.as_ref());
            let sent = domains::Job::new(
                (&interp.world, &interp.block),
                (callee.target.address, callee.target.function, most),
                preimages.all(),
                SYMBOLIC_BUDGET,
            )
            .map_err(|error| diagnose::event("symbolic-error", &[&callee.target.name(), &error]))
            .is_ok_and(|job| helper.send(job.at(&open.step.args).aimed(goal)));
            if sent {
                symbolic_stats.gaps += 1;
                symbolic_stats.asked(open.step.callee);
                diagnose::event(
                    "symbolic-gap",
                    &[&callee.target.name(), &open.code, &open.pc, &open.jumped],
                );
                gapping = Some((open.step.callee, open.state, open.serial, "gap"));
            }
        }
        if gapping.is_none()
            && gapped.is_none()
            && let Some(helper) = &symbolic_helper
        {
            if let Some(over) = descent.take_if(|descent| descent.over()) {
                progress::event(&descent_ended(&over));
            }
            if descent.is_none()
                && let Some(start) = jobs.next(&tree, |state| {
                    rarity(state, &firsts, &coverage, &signatures)
                })
            {
                symbolic_stats.jobs += 1;
                let started =
                    descent::Descent::new(symbolic_stats.jobs, start, callees.len(), &mut rng);
                progress::event(&format!(
                    "symbolic: job {} from state {} at depth {} (rarity {:.2}, {} more waiting)",
                    started.id,
                    state_number(start.0),
                    tree.depth(start.0),
                    f64::from(rarity(start.0, &firsts, &coverage, &signatures)) / 1024.0,
                    jobs.waiting()
                ));
                descent = Some(started);
                branch_next = true;
            }
            if let Some(running) = descent.as_mut()
                && let Some((state, serial, at)) = running.next(&tree)
                && let Some(callee) = callees.get(at)
            {
                tree.load(&mut interp, state);
                let goal = domains::Goal::Novel(coverage.novelty(&interp.world));
                let args =
                    input::draw_call(&callee.types, &callee.names, &context.domain, &mut rng);
                let most = senders
                    .iter()
                    .map(|sender| {
                        let balance = interp
                            .world
                            .accounts
                            .get(sender)
                            .map_or(U256::ZERO, |account| account.balance);
                        sent_at_most(callee.target.function, balance, options.chimera.as_ref())
                    })
                    .max()
                    .unwrap_or(U256::ZERO);
                let sent = domains::Job::new(
                    (&interp.world, &interp.block),
                    (callee.target.address, callee.target.function, most),
                    preimages.all(),
                    SYMBOLIC_BUDGET,
                )
                .map_err(|error| {
                    diagnose::event("symbolic-error", &[&callee.target.name(), &error]);
                })
                .is_ok_and(|job| helper.send(job.at(&args).aimed(goal)));
                if sent {
                    symbolic_stats.requests += 1;
                    symbolic_stats.asked(at);
                    diagnose::event(
                        "symbolic-ask",
                        &[&running.id, &running.depth(), &callee.target.name()],
                    );
                    gapping = Some((at, state, serial, "symbolic"));
                }
            }
        }
        // A call that reverted, got past what stopped it, with the calls it needed first.
        let freed = if gapped.is_none() && unblock.due(calls) {
            let within = |made: u64, more: u64| {
                in_time()
                    && match hub {
                        Some((hub, _)) => hub.reserve_all(more, settings.calls),
                        None => calls + made + more <= settings.calls,
                    }
            };
            let most = |step: &Step, world: &World| {
                let balance = (world.accounts.get(&step.call.sender))
                    .map_or(U256::ZERO, |account| account.balance);
                callees.get(step.callee).map_or(U256::ZERO, |callee| {
                    sent_at_most(callee.target.function, balance, options.chimera.as_ref())
                })
            };
            let known = unblock::Known {
                most: &most,
                writers: &writers,
                keys: &keys,
                senders: &senders,
                delays,
                within: &within,
            };
            let pursuit;
            (interp, pursuit) = unblock.pursue(interp, &mut tree, &known, &mut rng);
            let Pursuit { calls: made, found } = pursuit;
            calls += made;
            found
        } else {
            None
        };
        // The symbolic worker's answer runs first, as Echidna runs its symbolic worker's
        // transactions as soon as they are in.
        let gap_run = gapped.take();
        let gap_started = gap_run.is_some();
        // Whether the chain starts with a descent's call: its state, if the campaign keeps
        // it, is where the descent goes on.
        let descending = gap_run
            .as_ref()
            .is_some_and(|&(.., source)| source == "symbolic");
        let (pick, from, mut forced, forced_by): (_, _, VecDeque<Step>, _) =
            if let Some((state, serial, step, source)) = gap_run {
                symbolic_stats.run += 1;
                released.push((state, serial));
                (None, state, VecDeque::from([step]), source)
            } else if let Some((state, steps)) = freed {
                (None, state, steps.into(), "unblock")
            } else if let Some(steps) = search.as_mut().and_then(Search::take_waiting) {
                (None, State::ROOT, steps.into(), "climb")
            } else if let Some(state) = search
                .as_ref()
                .and_then(|search| search.draw_start(&tree, &made, &mut rng))
            {
                (None, state, VecDeque::new(), "call")
            } else {
                let (pick, from) = picks.pick(&mut rng);
                (Some(pick), from, VecDeque::new(), "call")
            };
        let failed_before = invariants
            .iter()
            .filter(|check| matches!(check.verdict, Some(Verdict::Fail { .. })))
            .count();
        record_load(&tree, from);
        tree.load(&mut interp, from);
        // The states this chain kept, in order.
        let mut chain = Vec::new();
        // The state a descent's call made, if the campaign kept it, and whether no descent
        // had been in its storage.
        let mut witnessed: Option<(State, bool)> = None;
        let mut adders = Vec::new();
        // A climb lengthens a sequence by the calls that raise its objective, and has fewer trials
        // the longer the one it starts from: long chains only bring calls that don't.
        let long = if search.is_some() { 0 } else { LONG_PERCENT };
        let drawn = chain_length(&mut rng, picks.len(), settings, long);
        // A call got past what stopped it is where a chain of its own starts.
        let chain_len = if forced_by == "unblock" {
            forced.len() + drawn
        } else {
            drawn.max(forced.len())
        };
        for call_i in 0..chain_len {
            if !open(invariants) || !in_time() {
                break;
            }
            let within = match hub {
                Some((hub, _)) => hub.reserve(settings.calls),
                None => calls < settings.calls,
            };
            if !within {
                break;
            }
            calls += 1;
            if lead || calls.is_multiple_of(SHARED_PROGRESS) {
                progress::fuzz_calls(spent(calls));
            }
            // A call that made another kept state, run from this one: as it was, or with one
            // argument changed; or the call that made this one, again and changed. The root and
            // waits made none, so they leave a fresh draw.
            let roll = rng.below(100);
            let (donor, made_by, mutate) = donor(roll, &picks, tree.loaded(), &mut rng);
            let first = forced.pop_front();
            let (made_by, mutate) = if first.is_some() {
                (forced_by, false)
            } else {
                (made_by, mutate)
            };
            let tail = (first.is_none() && call_i + 1 == chain_len)
                .then(|| tail_property(&properties, invariants, &reads, &mut rng))
                .flatten();
            let donor = if tail.is_some() { None } else { donor };
            let donor = first
                .or_else(|| donor.and_then(|state| made.get(state.index()).cloned().flatten()));
            let made_by = match (&donor, tail) {
                (Some(_), _) => made_by,
                (None, Some(_)) => "tail",
                (None, None) => "call",
            };
            let at = match tail {
                Some(at) => at,
                None => donor
                    .as_ref()
                    .map_or_else(|| rng.below(callees.len()), |step| step.callee),
            };
            let Some(callee) = callees.get(at) else {
                break;
            };
            let sender = donor.as_ref().map_or_else(
                || {
                    senders
                        .get(rng.below(senders.len()))
                        .copied()
                        .unwrap_or(SENDER)
                },
                |step| step.call.sender,
            );
            let balance = interp
                .world
                .accounts
                .get(&sender)
                .map_or(U256::ZERO, |account| account.balance);
            let most = sent_at_most(callee.target.function, balance, options.chimera.as_ref());
            let mut holdings = input::holdings(balance);
            if let Some(start) = senders
                .iter()
                .position(|&known| known == sender)
                .and_then(|at| capital.get(at))
            {
                holdings.extend(start);
                holdings.sort_unstable();
                holdings.dedup();
            }
            context.domain.holdings = holdings;
            let (args, value, delay, waited_from) = if let Some(step) = &donor {
                let mutate = mutate.then_some((callee.types.as_slice(), &context.domain, &mut rng));
                let (args, value, delay) = again(step, most, mutate);
                (args, value, delay, None)
            } else {
                let args =
                    input::draw_call(&callee.types, &callee.names, &context.domain, &mut rng);
                let (delay, worded) = delay(&mut rng, delays, &context.domain.words);
                (
                    args,
                    U256::ZERO,
                    delay,
                    worded.then_some("delay-dictionary"),
                )
            };
            // A fresh or changed call sometimes takes a word of its target's storage in the
            // state it runs from, as ItyFuzz's VM-state hint does.
            let args = if (donor.is_none() || mutate) && rng.below(100) < STATE_PERCENT {
                state_word(&interp.world, callee.target.address, &args, &mut rng).unwrap_or(args)
            } else {
                args
            };
            // Or a word an earlier call of its function compared an argument with, in that
            // argument: input-to-state.
            let args = match compared.get(at) {
                Some(hints)
                    if (donor.is_none() || mutate)
                        && !hints.is_empty()
                        && rng.below(100) < CMP_PERCENT =>
                {
                    match hints.get(rng.below(hints.len())) {
                        Some(&(leaf, word)) => input::set_leaf(&args, leaf, word),
                        None => args,
                    }
                }
                Some(_) | None => args,
            };
            // Or, for each argument an earlier call looked up in a mapping, half the time a key
            // that mapping holds in this state, half of those from keys that passed a gate if
            // any did: gates checked in turn open together, and of several enabled rate models
            // only the one that answers opens a market. How often depends on how much more often
            // the callee's keyed calls succeed than its others ([`keys::Arms`]).
            let eligible = (donor.is_none() || mutate)
                && looked_up.get(at).is_some_and(|lookups| {
                    lookups
                        .iter()
                        .any(|&(_, mapping)| keys.live(mapping, &interp.world).next().is_some())
                });
            let keyed = eligible
                && arms
                    .get(at)
                    .is_some_and(|arms| rng.below(1000) < arms.per_mille());
            let args = match looked_up.get(at) {
                Some(lookups) if keyed => {
                    let mut leaves: Vec<usize> = lookups.iter().map(|&(leaf, _)| leaf).collect();
                    leaves.sort_unstable();
                    leaves.dedup();
                    let mut args = args;
                    for leaf in leaves {
                        let words: Vec<U256> = lookups
                            .iter()
                            .filter(|&&(at, _)| at == leaf)
                            .flat_map(|&(_, mapping)| keys.live(mapping, &interp.world))
                            .collect();
                        if !words.is_empty()
                            && rng.one_in(2)
                            && let Some(&word) = words.get(rng.below(words.len()))
                        {
                            args = input::set_leaf(&args, leaf, word);
                        }
                    }
                    args
                }
                Some(_) | None => args,
            };
            // A fresh call's value is drawn once its arguments are, so it can be one of them;
            // a changed call keeps its value or, sometimes, takes one of its arguments.
            let (value, made_by) = match (&donor, mutate) {
                (None, _) => {
                    let (value, from) = sent(&mut rng, most, &args, &context.domain.words);
                    (value, from.or(waited_from).unwrap_or(made_by))
                }
                (Some(_), true) => coupled(&mut rng, most, &args)
                    .map_or((value, made_by), |value| (value, "value-argument")),
                (Some(_), false) => (value, made_by),
            };
            // Or, half the time with `--domains` for a function that changes state, takes
            // arguments and has stalled (at least half its own calls revert), each argument inside
            // the range one of its handler's paths allows in this state, the engine asked first
            // if the handler's domains so far don't hold here (`domains`).
            let fresh = donor.is_none() || mutate;
            // For a call drawn from a domain: whether the domain is exact, and its path.
            let mut drawn: Option<(bool, Vec<u64>)> = None;
            let (args, sender, value, delay) = if let Some(domains) = settings.domains
                && fresh
                && domain_callees.get(at).copied().unwrap_or(false)
                && stalls.stalled(at)
                && rng.below(100) < DOMAIN_PERCENT
            {
                let (_, matched) = book.valid(at, &interp.world, &interp.block);
                let pending = asking.is_some();
                let ask = !matched && book.may_ask(at, pending, &interp.world);
                if diagnose::enabled() {
                    book.note(at, (matched, ask, pending), &interp.world, &interp.block);
                }
                let state = tree.loaded();
                if ask
                    && let Some(helper) = &helper
                    && let Some(serial) = tree.serial(state)
                    && domains::send(
                        helper,
                        (&interp.world, &interp.block),
                        (at, &callee.target, most, &args),
                        (sender, value),
                        preimages.all(),
                        domains.budget,
                        &mut book,
                    )
                {
                    asking = Some((at, state, serial));
                }
                let (valid, _) = book.valid(at, &interp.world, &interp.block);
                match domains::pick(&valid, &coverage) {
                    Some(entry) => {
                        drawn = Some((entry.found.label == Label::Exact, entry.features.clone()));
                        let args =
                            domains::sample(&entry.found, &args, &context.domain.words, &mut rng);
                        let most = |sender: Address| {
                            let balance = interp
                                .world
                                .accounts
                                .get(&sender)
                                .map_or(U256::ZERO, |account| account.balance);
                            sent_at_most(callee.target.function, balance, options.chimera.as_ref())
                        };
                        let (sender, value) = domains::caller(
                            &entry.found,
                            (sender, value, &args),
                            &senders,
                            most,
                            &mut rng,
                        );
                        (args, sender, value, entry.delay(delay))
                    }
                    None => (args, sender, value, delay),
                }
            } else {
                (args, sender, value, delay)
            };
            let call = Call {
                sender,
                value,
                delay,
                to: Some(callee.target.address),
                calldata: calldata(&callee.target, &args),
                reverts: false,
            };
            // The wait is a state of its own, which lasts only as long as its call: the
            // counterexample and the replay give the delay with the call. So no chain may start
            // from it, and a rerun of the call starts from the state before it, delay and all.
            let ran_from = tree.loaded();
            let waited = (call.delay != (U256::ZERO, U256::ZERO)).then(|| {
                let parent = abstracts
                    .get(tree.loaded().index())
                    .cloned()
                    .unwrap_or_default();
                let state = tree.wait(&mut interp, call.delay.0, call.delay.1);
                if abstracts.len() <= state.index() {
                    abstracts.resize_with(state.index() + 1, Default::default);
                }
                if let Some(slot) = abstracts.get_mut(state.index()) {
                    *slot = parent;
                }
                place(&mut made, state, None);
                kept.made(state, None);
                chain.push(state);
                record_kept(&tree, state, "wait");
                state
            });
            interp.rec.clear();
            let property = properties.iter().position(|&(callee, _)| callee == at);
            interp.rec.reading = property.is_some_and(|property| reads.sampled(property));
            let outcome = replay::run_call(
                &mut interp,
                &Call {
                    delay: (U256::ZERO, U256::ZERO),
                    ..call.clone()
                },
            );
            let succeeded = outcome.as_ref().is_ok_and(replay::succeeded);
            if let Some(property) = property {
                learn_reads(&mut reads, property, &mut interp.rec, succeeded);
            }
            let source = if drawn.is_some() { "domain" } else { made_by };
            if lead {
                reverted += u64::from(!succeeded);
                progress::fuzz_reverts(calls, reverted);
            }
            if settings.domains.is_some() && fresh && drawn.is_none() {
                stalls.record(at, !succeeded);
            }
            if let Some(tally) = tallies.get_mut(at) {
                let kind = match (&drawn, fresh) {
                    (Some(_), _) => reverts::Kind::Drawn,
                    (None, true) => reverts::Kind::Undirected,
                    (None, false) => reverts::Kind::Rerun,
                };
                tally.record(kind, &outcome);
            }
            if let Some((exact, features)) = &drawn {
                let on_path =
                    succeeded && coverage.path_features(&interp.world, &interp.rec) == *features;
                book.stats.drawn_call(*exact, succeeded, on_path);
            } else if fresh {
                book.stats.fresh += 1;
                book.stats.fresh_succeeded += u64::from(succeeded);
            }
            if eligible && let Some(arms) = arms.get_mut(at) {
                arms.record(keyed, outcome.as_ref().is_ok_and(replay::succeeded));
            }
            if let Some(pool) = looked_up.get_mut(at) {
                for lookup in keys::lookups(&args, &interp.rec.pairs) {
                    if !pool.contains(&lookup) {
                        if pool.len() == MAX_HINTS {
                            pool.remove(0);
                        }
                        pool.push(lookup);
                    }
                }
            }
            if let Some(pool) = compared.get_mut(at) {
                for hint in hints(&args, &interp.rec.compares) {
                    if !pool.contains(&hint) {
                        if pool.len() == MAX_HINTS {
                            pool.remove(0);
                        }
                        pool.push(hint);
                    }
                }
            }
            // In Chimera mode a call decides only its function's own check, under that
            // check's panic codes, and none once that check has failed.
            let selector = real_selector(callee.target.function);
            let own = options.chimera.as_ref().map(|_| {
                invariants
                    .iter()
                    .position(|check| check.target == Some(selector) && check.open())
            });
            let codes = match own {
                Some(Some(at)) => invariants.get(at).map(|check| &check.codes),
                Some(None) => None,
                // A call that fails gains an objective nothing, as one that reverts.
                None if search.is_some() => None,
                None => Some(&options.panic_codes),
            };
            if let Some(codes) = codes
                && let Ok(outcome) = &outcome
                && let Some(failure) = replay::target_failure(&interp, outcome, codes)
            {
                let step = Step {
                    call: call.clone(),
                    callee: at,
                    args: args.clone(),
                };
                let (verdict, repro) = confirm(
                    &tree,
                    &made,
                    (Some(step), End::Target),
                    failure,
                    (&context, spent(calls)),
                );
                // In Chimera mode the call fails its own check alone and the campaign goes
                // on, the call undone as any that reverts.
                if let Some(Some(at)) = own {
                    if let Some(check) = invariants.get_mut(at) {
                        check.verdict = Some(verdict);
                        check.repro = repro;
                    }
                } else {
                    // As in forge, a target call that fails fails every invariant.
                    for invariant in invariants.iter_mut().filter(|inv| inv.open()) {
                        invariant.verdict = Some(verdict.clone());
                        invariant.repro.clone_from(&repro);
                    }
                    record_tree("tree-discard", &[&"target-failed"]);
                    tree.discard(&mut interp);
                    break;
                }
            }
            // A tester's call that sets ds-test's flag is undone too: the flag would fail every
            // later call, whichever function's it is.
            let flagged = spares_others && replay::ds_test_failed(&interp);
            // A call that reverts or can't run changes nothing the invariants read.
            if flagged || !outcome.as_ref().is_ok_and(replay::succeeded) {
                coverage.ran(&interp.world, &interp.rec);
                coverage.comparisons(&interp.world, &interp.rec, false);
                kept.ran(&coverage, source);
                let step = Step {
                    call,
                    callee: at,
                    args: args.clone(),
                };
                let name = closest.reached(&mut coverage, &tree, ran_from, &step);
                kept.named(name, true);
                if unblock.on() && property.is_none() && !flagged {
                    unblock.stopped(&tree, ran_from, &step, source == "unblock");
                }
                record_tree("tree-discard", &[&"reverted"]);
                tree.discard(&mut interp);
                if waited.is_some() {
                    record_tree("tree-forget", &[&"wait"]);
                    tree.forget(&mut interp);
                    chain.pop();
                }
                continue;
            }
            // The properties whose slots the call changed, read before the invariants' calls
            // replace its trace.
            let triggered = match property {
                Some(_) => FixedBitSet::new(),
                None => reads.triggered(&interp.rec.writes, &interp.rec.pairs),
            };
            context.domain.add_tuples(&callee.types, &args);
            keys.learn(&interp.rec);
            if symbolic_helper.is_some() || helper.is_some() {
                preimages.learn(&interp.rec);
            }
            entries.read(&interp.world, &interp.rec, &mut changes, &mut folded);
            let adds = coverage.adds(&interp.world, &interp.rec, &folded);
            // Closer to a comparison outcome no call had, though nothing new is covered: kept,
            // its arguments' small changes climb the rest of the way.
            let closer = coverage.comparisons(&interp.world, &interp.rec, true);
            let step = Step {
                call,
                callee: at,
                args,
            };
            kept.ran(&coverage, source);
            let name = closest.reached(&mut coverage, &tree, ran_from, &step);
            kept.named(name, false);
            if unblock.on() {
                unblock.passed(at);
                writers.learn(&step, &interp.rec);
            }
            let parent = abstracts
                .get(tree.loaded().index())
                .cloned()
                .unwrap_or_default();
            let child = parent.after(&changes);
            let residue = signatures.adds(&child);
            let adds = residue.is_some() | closer | adds;
            let found: Vec<u64> = coverage.last_found().collect();
            let state = tree.keep(&interp);
            if abstracts.len() <= state.index() {
                abstracts.resize_with(state.index() + 1, Default::default);
            }
            if let Some(slot) = abstracts.get_mut(state.index()) {
                *slot = child;
            }
            if firsts.len() <= state.index() {
                firsts.resize_with(state.index() + 1, Default::default);
            }
            if let Some(slot) = firsts.get_mut(state.index()) {
                *slot = (found, residue);
            }
            record_kept(&tree, state, made_by);
            place(&mut made, state, Some(step));
            kept.made(state, Some(source));
            chain.push(state);
            // What the call shows, read before the invariants' calls replace its logs.
            let returned = match &outcome {
                Ok(Outcome::Halted(Halt::Return(data))) => data.as_slice(),
                Ok(_) | Err(_) => &[],
            };
            seen.add(
                &mut context.domain,
                most_words,
                (at, returned),
                &interp.logs,
                &mut rng,
            );
            // A contract a handler deployed (a vault, a pair, a clone) is an address
            // argument from now on, as in Echidna, Medusa and Foundry.
            for address in interp.world.deployed() {
                context.domain.learn_address(address, &mut rng);
            }
            check(
                &mut interp,
                &tree,
                invariants,
                &made,
                (&context, spent(calls)),
            );
            let adds = search.as_mut().is_some_and(|search| {
                search.reached(
                    (&mut interp, &tree),
                    &made,
                    ran_from,
                    &mut released,
                    spent(calls),
                )
            }) | adds;
            // Each open property one of whose slots the call changed runs on the state it
            // made, at most [`MAX_TRIGGERED`], each a call of the run.
            let mut triggered: Vec<usize> = triggered
                .ones()
                .filter(|&property| {
                    properties
                        .get(property)
                        .is_some_and(|&(_, check)| invariants.get(check).is_some_and(Check::open))
                })
                .collect();
            while triggered.len() > MAX_TRIGGERED {
                triggered.swap_remove(rng.below(triggered.len()));
            }
            for property in triggered {
                let Some(&(at, check)) = properties.get(property) else {
                    continue;
                };
                let Some(callee) = callees.get(at) else {
                    continue;
                };
                let within = match hub {
                    Some((hub, _)) => hub.reserve(settings.calls),
                    None => calls < settings.calls,
                };
                if !within {
                    break;
                }
                calls += 1;
                if lead || calls.is_multiple_of(SHARED_PROGRESS) {
                    progress::fuzz_calls(spent(calls));
                }
                let call = Call {
                    sender: senders
                        .get(rng.below(senders.len()))
                        .copied()
                        .unwrap_or(SENDER),
                    value: U256::ZERO,
                    delay: (U256::ZERO, U256::ZERO),
                    to: Some(callee.target.address),
                    calldata: calldata(&callee.target, &[]),
                    reverts: false,
                };
                interp.rec.clear();
                interp.rec.reading = reads.sampled(property);
                let outcome = replay::run_call(&mut interp, &call);
                let succeeded = outcome.as_ref().is_ok_and(replay::succeeded);
                learn_reads(&mut reads, property, &mut interp.rec, succeeded);
                let failure = outcome.as_ref().ok().and_then(|outcome| {
                    let codes = &invariants.get(check)?.codes;
                    replay::target_failure(&interp, outcome, codes)
                });
                record_tree("tree-discard", &[&"triggered"]);
                tree.discard(&mut interp);
                if let Some(failure) = failure {
                    let step = Step {
                        call,
                        callee: at,
                        args: Vec::new(),
                    };
                    let (verdict, repro) = confirm(
                        &tree,
                        &made,
                        (Some(step), End::Target),
                        failure,
                        (&context, spent(calls)),
                    );
                    if let Some(check) = invariants.get_mut(check) {
                        check.verdict = Some(verdict);
                        check.repro = repro;
                    }
                }
            }
            if !tree.changed(state) && waited.is_none() {
                // Its state is its parent's; what it ran counts once a call that changes
                // something runs it.
                coverage.retract();
                record_tree("tree-forget", &[&"unchanged"]);
                tree.forget(&mut interp);
                chain.pop();
            } else if adds || descending && chain.len() == 1 {
                // A descent's call is kept whenever it changes something: its new-state
                // answers cover nothing new by design, past a gate both of whose sides have
                // run, and the descent goes on only from a kept state.
                adders.push(state);
                if descending && chain.len() == 1 {
                    witnessed = Some((state, jobs.ask(&interp.world)));
                }
                let counts = coverage.last_counts();
                finds.add(source, counts);
                kept.added(state, counts);
                let line = || {
                    format!(
                        "new coverage: {} paths, from {} ({source})",
                        coverage.paths(),
                        callee.target.name()
                    )
                };
                // The symbolic worker's finds each get a line, so its share shows however
                // often the fuzzer's own calls find something.
                if matches!(source, "symbolic" | "gap") && counts != [0; 2] {
                    let [paths, slots] = counts;
                    progress::fuzz_event(&format!(
                        "[symbolic] {} (+{paths} paths, +{slots} slots)",
                        line()
                    ));
                } else {
                    progress::fuzz_note(Note::Coverage, line);
                }
                if symbolic_ran && let Some(serial) = tree.serial(state) {
                    jobs.offer(state, serial, &interp.world);
                }
            }
        }
        let last = tree.loaded();
        let kept = !adders.is_empty();
        if gap_started {
            let failed = invariants
                .iter()
                .filter(|check| matches!(check.verdict, Some(Verdict::Fail { .. })))
                .count()
                - failed_before;
            symbolic_stats.failed += failed as u64;
        }
        record_tree(
            "tree-chain",
            &[
                &kept,
                &adders.len(),
                &chain.len(),
                &tree.len(),
                &picks.len(),
                &tree.bytes(),
            ],
        );
        if kept {
            coverage.keep();
            signatures.keep();
            if adders.last() != Some(&last) {
                adders.push(last);
            }
            if let Some(pick) = pick {
                picks.vote(pick);
            }
            for &state in &adders {
                pickable.grow(state.index() + 1);
                pickable.insert(state.index());
            }
            picks.add(adders);
            let held: Vec<State> = (descent.iter().flat_map(descent::Descent::held))
                .chain(asking.iter().map(|&(_, state, ..)| state))
                .chain(gapping.iter().map(|&(_, state, ..)| state))
                .chain(gapped.iter().map(|&(state, ..)| state))
                .chain(search.as_ref().and_then(Search::held))
                .collect();
            bound(
                &mut tree,
                (&mut picks, &mut pickable),
                settings,
                (&held, &mut released),
            );
            // The descent goes on from the state its call made, unless a descent has been in
            // its storage.
            if let Some((state, new)) = witnessed
                && let Some(running) = descent.as_mut()
                && let Some(serial) = tree.serial(state)
            {
                symbolic_stats.kept += 1;
                if !new {
                    symbolic_stats.seen += 1;
                } else if running.descend((state, serial), &mut rng) {
                    symbolic_stats.deepest = symbolic_stats.deepest.max(running.depth());
                    diagnose::event("symbolic-descend", &[&running.id, &running.depth()]);
                }
            }
            chains += 1;
            if chains.is_multiple_of(RESCORE_CHAINS) {
                picks.rescore(|state| rarity(state, &firsts, &coverage, &signatures));
                record_tree("tree-rescore", &[&chains, &picks.len()]);
            }
        } else {
            coverage.forget();
            signatures.forget();
            // A state the helper's request was asked in stays, with those before it.
            while let Some(&state) = chain.last()
                && asking.is_none_or(|(_, asked, ..)| asked != state)
            {
                chain.pop();
                record_tree("tree-forget", &[&"chain"]);
                tree.forget(&mut interp);
            }
        }
        let failed = invariants.iter().filter(|check| check.failed()).count();
        progress::fuzz_kept(picks.len(), coverage.paths(), failed);
    }
    // A failure that closed the last open check ended the loop before the sync at its top
    // shared it, and the other workers would run on to the time limit.
    if let Some((hub, _)) = hub {
        hub.sync(invariants);
    }
    if let Some(search) = search {
        search.decide(
            invariants,
            &context,
            hub.map(|(hub, _)| &hub.best),
            spent(calls).min(settings.calls),
        );
    }
    progress::fuzz_event(if !open(invariants) {
        "every check failed: stopping"
    } else if !in_time() {
        "time limit reached: stopping"
    } else {
        "call limit reached: stopping"
    });
    if let Some(lines) = coverage.lines() {
        runner::coverage::record_fuzz(&lines);
    }
    // Before `record_frontier` drops the reach of the calls whose states are gone.
    let funnels = if runner::coverage::enabled() {
        let ran_by = kept.reached((&coverage, &closest), (&tree, &made), &callees);
        paths::Paths::of(
            &coverage.frontier(None),
            (&coverage, &ran_by),
            index,
            &artifact.name,
            settings.domains.map(|_| &book.stages),
        )
    } else {
        paths::Paths::default()
    };
    if let Some(running) = &descent {
        progress::event(&descent_ended(running));
    }
    if lead && !properties.is_empty() {
        progress::event(&reads.summary(|property| {
            properties
                .get(property)
                .and_then(|&(at, _)| callees.get(at))
                .map_or_else(String::new, |callee| callee.target.name())
        }));
    }
    if let Some((at, ..)) = gapping {
        symbolic_stats.pending(at);
    }
    for ((name, _), callee) in symbolic_stats.handlers.iter_mut().zip(&callees) {
        *name = callee.target.name();
    }
    kept.record(
        (&artifact.name, worker),
        (&tree, &made, &pickable),
        &callees,
    );
    record_frontier(&mut coverage, &mut tree, interp, &mut closest);
    if diagnose::enabled() {
        book.report(callees.iter().map(|callee| callee.target.name()));
    }
    Ok(Ran {
        calls,
        states: picks.len(),
        default_senders: options.chimera.is_none() && harness::default_senders(&filters),
        warnings,
        symbolic: symbolic_ran.then_some(symbolic_stats),
        domains: settings.domains.map(|_| book.stats),
        found: finds,
        reverts: {
            let names: Vec<String> = callees.iter().map(|callee| callee.target.name()).collect();
            let mut seen = reverts::Reverts::default();
            seen.add(&names, &tallies);
            seen
        },
        paths: funnels,
    })
}

/// The states chains start from: the root, and from each chain kept, the states of its calls
/// that added coverage and its last state. A state never picked is picked first, oldest
/// first (Crucible); then each is drawn in proportion to (1 + votes) / (1 + picks), a vote
/// being a chain from it that was kept, times its rarity. Kept as columns, since a draw reads only the counts.
struct Picks<T> {
    states: Vec<T>,
    picked: Vec<u32>,
    votes: Vec<u32>,
    /// How rare what each state first reached still is, in [`Picks::RARITY_ONE`]s: a factor
    /// of its weight, as Crucible weights its pool by inverse edge frequency (AFLFast).
    rarity: Vec<u32>,
    /// Every state before this one has been picked.
    fresh: usize,
    /// Each state's weight, so a draw costs O(log n) and not a pass over every state.
    sums: Sums,
}

impl<T: Copy> Picks<T> {
    /// The scale of a weight, so that (1 + votes) / (1 + picks) stays an integer that tells
    /// apart states picked up to about a million times.
    const SCALE: u64 = 1 << 20;

    /// Picks starting from `root` alone.
    fn new(root: T) -> Self {
        Self {
            states: vec![root],
            picked: vec![0],
            votes: vec![0],
            rarity: vec![Self::RARITY_ONE],
            fresh: 0,
            sums: Sums::new([Self::weight(0, 0, Self::RARITY_ONE)]),
        }
    }

    fn len(&self) -> usize {
        self.states.len()
    }

    /// The next state to start from, and its index here for [`Picks::vote`].
    fn pick(&mut self, rng: &mut Rng) -> (usize, T) {
        let at = if self.fresh < self.states.len() {
            self.fresh += 1;
            self.fresh - 1
        } else {
            let draw = rng.next_u64() % self.sums.total().max(1);
            self.sums.find(draw).unwrap_or(0)
        };
        let before = self.weight_at(at);
        if let Some(picks) = self.picked.get_mut(at) {
            *picks = picks.saturating_add(1);
        }
        self.sums.change(at, before, self.weight_at(at));
        let state = self.states.get(at).or_else(|| self.states.first()).copied();
        (
            at,
            state.unwrap_or_else(|| unreachable!("new gives a root")),
        )
    }

    fn vote(&mut self, at: usize) {
        let before = self.weight_at(at);
        if let Some(votes) = self.votes.get_mut(at) {
            *votes = votes.saturating_add(1);
        }
        self.sums.change(at, before, self.weight_at(at));
    }

    fn add(&mut self, states: impl IntoIterator<Item = T>) {
        for state in states {
            self.states.push(state);
            self.picked.push(0);
            self.votes.push(0);
            self.rarity.push(Self::RARITY_ONE);
            self.sums.push(Self::weight(0, 0, Self::RARITY_ONE));
        }
    }

    /// The index of the state with the least weight that `eligible` allows, the root never
    /// among them; the oldest of equals. One never picked weighs twice what it does once
    /// picked in vain, so those picked go first; but it can go too, since chains can keep
    /// states faster than they are picked, and those waiting would then grow without bound.
    fn weakest(&self, eligible: impl Fn(T) -> bool) -> Option<usize> {
        (1..self.states.len())
            .filter(|&at| self.states.get(at).is_some_and(|&state| eligible(state)))
            .min_by_key(|&at| self.weight_at(at))
    }

    /// Takes the state at `at` out, the others keeping their order.
    fn remove(&mut self, at: usize) -> Option<T> {
        if at >= self.states.len() {
            return None;
        }
        self.picked.remove(at);
        self.votes.remove(at);
        self.rarity.remove(at);
        if at < self.fresh {
            self.fresh -= 1;
        }
        self.resum();
        Some(self.states.remove(at))
    }

    /// A rarity of one: a state that first reached one feature no other call reached.
    const RARITY_ONE: u32 = 1024;

    /// How likely a state picked `picks` times, with `votes` and `rarity`, is to be drawn:
    /// rarity × (1 + votes) / (1 + picks), scaled.
    fn weight(picks: u32, votes: u32, rarity: u32) -> u64 {
        (1 + u64::from(votes)) * Self::SCALE / (1 + u64::from(picks)) * u64::from(rarity)
            / u64::from(Self::RARITY_ONE)
    }

    fn weight_at(&self, at: usize) -> u64 {
        let picks = self.picked.get(at).copied().unwrap_or(0);
        let votes = self.votes.get(at).copied().unwrap_or(0);
        let rarity = self.rarity.get(at).copied().unwrap_or(Self::RARITY_ONE);
        Self::weight(picks, votes, rarity)
    }

    /// Sets each state's rarity, the root's staying one, and rebuilds the sums.
    fn rescore(&mut self, rarity: impl Fn(T) -> u32) {
        for (at, (&state, slot)) in self.states.iter().zip(&mut self.rarity).enumerate() {
            if at > 0 {
                *slot = rarity(state);
            }
        }
        self.resum();
    }

    /// Rebuilds the sums from every state's weight.
    fn resum(&mut self) {
        self.sums = Sums::new((0..self.picked.len()).map(|at| self.weight_at(at)));
    }

    /// A state drawn by weight, as [`Picks::pick`] draws once every state has been picked,
    /// without counting it as a pick: a donor of the call that made it.
    fn draw(&self, rng: &mut Rng) -> T {
        let draw = rng.next_u64() % self.sums.total().max(1);
        let at = self.sums.find(draw).unwrap_or(0);
        let state = self.states.get(at).or_else(|| self.states.first()).copied();
        state.unwrap_or_else(|| unreachable!("new gives a root"))
    }
}

/// How many calls a chain makes. `long_percent` of chains are long: 1 to `max_chain`
/// calls, each length as likely. The rest are as in Crucible's stateful mode
/// (asymmetric-research/crucible 26c2391, `stateful.rs:364-379`): 1 to [`SHORT_CHAIN`],
/// longer while the `picks` are few next to `max_states`, to reach depth early, and mostly 1
/// once they are many; a draw above `max_chain` makes `max_chain` calls.
fn chain_length(rng: &mut Rng, picks: usize, settings: Settings, long_percent: usize) -> usize {
    if rng.below(100) < long_percent {
        return 1 + rng.below(settings.max_chain);
    }
    let max_states = settings.max_states;
    // Cumulative percentages for lengths 1 to 4; 5 takes the rest.
    let table: [usize; SHORT_CHAIN - 1] = match picks.saturating_mul(100) / max_states.max(1) {
        0..5 => [20, 45, 70, 85],
        5..25 => [35, 65, 85, 95],
        25..60 => [55, 80, 92, 97],
        _ => [85, 95, 98, 99],
    };
    let roll = rng.below(100);
    (1 + table.iter().take_while(|&&bound| roll >= bound).count()).min(settings.max_chain)
}

/// The most a call to `function` may be sent, as the symbolic engine sends it: none unless
/// it is payable, then what its sender holds, and in Chimera mode no more than the fuzzers'
/// `maxValue`.
fn sent_at_most(function: &Function, balance: U256, chimera: Option<&Chimera>) -> U256 {
    if function.state_mutability != StateMutability::Payable {
        return U256::ZERO;
    }
    chimera.map_or(balance, |chimera| balance.min(chimera.max_value))
}

/// How long a call waits first under `delays`, in seconds and blocks: not at all half the
/// time, else as long as their link allows, each part its least, its maximum, one of `words`
/// (the dictionary, sorted) between the two, or any length between, a quarter of the time
/// each; and whether a part came from `words`.
fn delay(rng: &mut Rng, delays: Option<Delays>, words: &[U256]) -> ((U256, U256), bool) {
    let none = ((U256::ZERO, U256::ZERO), false);
    let Some(delays) = delays else {
        return none;
    };
    if rng.one_in(2) {
        return none;
    }
    let mut worded = false;
    let mut up_to = |least: u64, max: u64| {
        if max < least {
            return 0;
        }
        let roll = rng.below(4);
        if roll == 3
            && let Some(word) = input::word_within(words, U256::from(least), U256::from(max), rng)
            && let Ok(word) = u64::try_from(word)
        {
            worded = true;
            return word;
        }
        match roll {
            0 => least,
            1 => max,
            _ => {
                let word = rng.next_u64();
                (max - least)
                    .checked_add(1)
                    .map_or(word, |range| least + word % range)
            }
        }
    };
    let (time, blocks) = match delays.link {
        DelayLink::Independent => (up_to(0, delays.time), up_to(0, delays.blocks)),
        DelayLink::BothOrNeither => (up_to(1, delays.time), up_to(1, delays.blocks)),
        DelayLink::BlockWithinTime => {
            let time = up_to(0, delays.time);
            (time, up_to(0, delays.blocks.min(time)))
        }
        DelayLink::BothFuzzers => {
            let time = up_to(1, delays.time);
            (time, up_to(1, delays.blocks.min(time)))
        }
    };
    ((U256::from(time), U256::from(blocks)), worded)
}

/// What a fresh call to a function that may be sent up to `most` is sent, and the source to
/// credit when the value is not a plain draw: one of its `uintN` arguments
/// ([`COUPLED_PERCENT`] of the time, `value-argument`), one of `words` within `most`
/// ([`VALUE_WORD_PERCENT`] of the rest, `value-dictionary`), else [`input::value`].
fn sent(
    rng: &mut Rng,
    most: U256,
    args: &[ArgValue<U256>],
    words: &[U256],
) -> (U256, Option<&'static str>) {
    if most.is_zero() {
        return (U256::ZERO, None);
    }
    if let Some(value) = coupled(rng, most, args) {
        return (value, Some("value-argument"));
    }
    if rng.below(100) < VALUE_WORD_PERCENT
        && let Some(value) = input::word_within(words, U256::ZERO, most, rng)
    {
        return (value, Some("value-dictionary"));
    }
    (input::value(rng, most), None)
}

/// [`COUPLED_PERCENT`] of the time, for a function that may be sent up to `most` and takes a
/// `uintN`: one of those arguments, no more than `most`, as a deposit's amount is often
/// checked against `msg.value`.
fn coupled(rng: &mut Rng, most: U256, args: &[ArgValue<U256>]) -> Option<U256> {
    if most.is_zero() || rng.below(100) >= COUPLED_PERCENT {
        return None;
    }
    let leaves = input::uint_leaves(args);
    leaves
        .get(rng.below(leaves.len()))
        .map(|&leaf| leaf.min(most))
}

/// What an `address` argument may be: the engine's address pool where the setUp state is,
/// and one fresh address.
fn addresses<R: Recorder>(
    interp: &Interp<'_, R>,
    senders: &[Address],
    filters: &Filters,
) -> Vec<Address> {
    let pool = harness::AddressPool::new(
        senders,
        interp
            .world
            .accounts
            .iter()
            .map(|(&address, account)| (address, !account.code.bytes().is_empty())),
        filters.named().iter().copied(),
    );
    let fresh = (0x01..=0xff)
        .map(Address::repeat_byte)
        .find(|address| !pool.known.contains(address));
    pool.members.into_iter().chain(fresh).collect()
}

/// `call` to `callee` with `args` as a counterexample shows it.
fn line(call: &Call, callee: &Callee<'_>, args: &[ArgValue<U256>]) -> String {
    let (name, args) = if harness::is_raw(callee.target.function) {
        harness::raw_shown(&call.calldata, callee.target.tail_of)
    } else {
        (
            callee.target.function.name.as_str(),
            args.iter().map(abi::show).collect(),
        )
    };
    harness::call_line(call, callee.target.contract, name, &args)
}

/// The calldata a call to `target` with `args` sends: a [`harness::RAW`] call's one `bytes`
/// argument as it is, after the selector it keeps if any, any other's selector and encoding.
fn calldata(target: &Target<'_>, args: &[ArgValue<U256>]) -> Vec<u8> {
    if harness::is_raw(target.function) {
        harness::raw_calldata(args, target.tail_of)
    } else {
        input::calldata(real_selector(target.function), args)
    }
}

/// Checks each invariant not yet decided in the loaded state of `tree`, after the calls
/// `made` records, undoing each check; one that fails gets its verdict from the replay, its
/// failure event stamped with `run_calls`, the calls every worker has made. A check's
/// comparisons are not scored: an invariant's assertion over a real protocol's totals is
/// rarely approached by small steps, and keeping states that come closer to it crowds out
/// those that cover something new.
fn check(
    interp: &mut Interp<'_, Trace>,
    tree: &Tree,
    invariants: &mut [Check<'_>],
    made: &[Option<Step>],
    (context, run_calls): (&Context<'_, '_>, u64),
) {
    let open = invariants
        .iter_mut()
        .filter(|inv| inv.open() && inv.target.is_none() && inv.objective.is_none());
    for invariant in open {
        // No run of forge's ends before its first call.
        if invariant.function.name == AFTER && tree.loaded() == State::ROOT {
            continue;
        }
        let mut check = Call::test(invariant.function.selector().to_vec());
        if let Some((_, sender)) = invariant.property {
            check.sender = sender;
        }
        interp.rec.conditions.clear();
        let outcome = replay::run_call(interp, &check);
        let failure = match (&outcome, invariant.property) {
            (Ok(outcome), Some((goal, _))) => replay::property_failure(outcome, goal),
            (Ok(outcome), None) => replay::invariant_failure(interp, outcome, &invariant.codes),
            // A state the invariant's `vm.assume` excludes is never checked.
            (Err(Disagreement::Assumption), _) => None,
            (Err(error), _) => {
                invariant.verdict = Some(Verdict::Error(error.to_string()));
                None
            }
        };
        record_tree("tree-discard", &[&"check"]);
        tree.discard(interp);
        if let Some(failure) = failure {
            let name = format!("{}()", invariant.function.name);
            let end = End::Invariant { check, name };
            let (verdict, repro) = confirm(tree, made, (None, end), failure, (context, run_calls));
            invariant.verdict = Some(verdict);
            invariant.repro = repro;
        }
    }
}

/// The verdict on a failure after the calls that made the loaded state of `tree`, then
/// `last` if the failing call is a target's, ended as `end` says: a FAIL, shrunk, if the
/// replay fails the same way, with its repro. The failure event says the run had made
/// `run_calls` calls, counted over every worker, so a benchmark reads calls-to-break exactly.
fn confirm(
    tree: &Tree,
    made: &[Option<Step>],
    (last, end): (Option<Step>, End),
    failure: Failure,
    (context, run_calls): (&Context<'_, '_>, u64),
) -> (Verdict, Option<Repro>) {
    let mut steps = steps_to(tree, made, tree.loaded());
    steps.extend(last);
    if let Err(reason) = fails(&steps, &end, failure, context) {
        let verdict = Verdict::ReplayMismatch {
            counterexample: shown(&steps, &end, context),
            reason: reason.to_string(),
        };
        return (verdict, None);
    }
    let name = match &end {
        End::Invariant { name, .. } => name.clone(),
        End::Target => steps
            .last()
            .and_then(|step| context.callees.get(step.callee))
            .map_or_else(String::new, |callee| callee.target.name()),
    };
    progress::fuzz_failure(&format!(
        "{name} failed after {}, at call {run_calls} of the run: shrinking",
        progress::calls(steps.len())
    ));
    shrink(&mut steps, &end, failure, context);
    progress::fuzz_failure(&format!(
        "{name} shrunk to {}",
        progress::calls(steps.len())
    ));
    let ending = match &end {
        End::Invariant { check, name } => match failure {
            Failure::Untrue | Failure::Unreverted => Ending::Property {
                name: name.trim_end_matches("()").to_owned(),
                check: check.clone(),
            },
            Failure::Assertion
            | Failure::Panic(_)
            | Failure::NestedPanic(_)
            | Failure::DsTest
            | Failure::Unmet => Ending::Invariant {
                check: check.clone(),
            },
        },
        End::Target => Ending::Target,
    };
    let calls = calls_of(&steps, &end);
    let repro = Repro {
        form: repro_form(context, |replayer| replayer.replay(&calls, failure).is_ok()),
        start: context.inputs.start,
        set_up: context.inputs.set_up.is_some(),
        balances: context.inputs.balances.clone(),
        calls: steps.iter().map(|step| step.call.clone()).collect(),
        single_pranks: single_pranks(&steps, &end, context),
        ending,
        failure,
    };
    let verdict = Verdict::Fail {
        counterexample: shown(&steps, &end, context),
    };
    (verdict, Some(repro))
}

/// The [`Form`] of repro that `fails` holds of, replayed as forge runs it: the test contract
/// deployed by the test where both do. A repro that inherits it is for forge's own `setUp()`
/// under `isolate`, which starts in forge's block.
fn repro_form(
    context: &Context<'_, '_>,
    fails: impl Fn(&mut replay::Replayer<'_>) -> bool,
) -> Option<Form> {
    let inputs = context.inputs;
    let inherits = inputs.isolate && inputs.start == StartBlock::FORGE;
    [Some(Form::Deploys), inherits.then_some(Form::Inherits)]
        .into_iter()
        .flatten()
        .find(|&form| {
            replay::Replayer::as_repro(inputs, form).is_ok_and(|mut replayer| fails(&mut replayer))
        })
}

/// [`Repro::single_pranks`] of `steps`, ended as `end`. They replayed before, so they run again;
/// if not, the repro takes no call to prank for one call.
fn single_pranks(steps: &[Step], end: &End, context: &Context<'_, '_>) -> Vec<bool> {
    replay::single_pranks(&replay::Inputs {
        calls: calls_of(steps, end),
        ..context.inputs.clone()
    })
    .unwrap_or_default()
}

/// The calls that lead from the root of `tree` to `state`, by what `made` each state.
fn steps_to(tree: &Tree, made: &[Option<Step>], state: State) -> Vec<Step> {
    let mut steps = Vec::new();
    let mut at = Some(state);
    while let Some(state) = at {
        if let Some(Some(step)) = made.get(state.index()) {
            steps.push(step.clone());
        }
        at = tree.parent(state);
    }
    steps.reverse();
    steps
}

/// Whether `steps`, ended as `end`, replay to `failure`.
fn fails(
    steps: &[Step],
    end: &End,
    failure: Failure,
    context: &Context<'_, '_>,
) -> Result<(), Disagreement> {
    replay::replay(
        replay::Inputs {
            calls: calls_of(steps, end),
            ..context.inputs.clone()
        },
        failure,
    )
}

/// The calls `steps` ended as `end` replay: the steps', then the invariant's check.
fn calls_of(steps: &[Step], end: &End) -> Vec<Call> {
    let mut calls: Vec<Call> = steps.iter().map(|step| step.call.clone()).collect();
    match end {
        End::Invariant { check, .. } => calls.push(check.clone()),
        End::Target => {}
    }
    calls
}

/// Shrinks `steps` while they still fail as `failure`, within the context's replays, each
/// after one deployment ([`replay::Replayer`]). A result that a replay after a deployment of
/// its own doesn't confirm, as the counterexample's own was, is shrunk again that way, within
/// the replays left.
fn shrink(steps: &mut Vec<Step>, end: &End, failure: Failure, context: &Context<'_, '_>) {
    let original = steps.clone();
    let mut limit = context.shrink_limit;
    // A failing target call sets ds-test's flag itself: a trial whose earlier call sets it is
    // that call's failure. One that `setUp()` set was there in the original too.
    let set_before = |trial: &[Step], replays: &mut dyn FnMut(&[Step]) -> bool| {
        matches!((end, failure), (End::Target, Failure::DsTest))
            && (trial.split_last()).is_some_and(|(_, before)| !before.is_empty() && replays(before))
    };
    let after =
        matches!(end, End::Invariant { name, .. } if name.strip_suffix("()") == Some(AFTER));
    let same = |trial: &[Step], replays: &mut dyn FnMut(&[Step]) -> bool, shared: bool| {
        !(after && trial.is_empty()) && replays(trial) && (shared || !set_before(trial, replays))
    };
    if let Ok(mut replayer) = replay::Replayer::new(context.inputs) {
        let mut replays = |trial: &[Step]| replayer.replay(&calls_of(trial, end), failure).is_ok();
        let shared = set_before(steps, &mut replays);
        limit = shrink_with(steps, end, (context, limit), |trial| {
            same(trial, &mut replays, shared)
        });
        if fails(steps, end, failure, context).is_ok() {
            return;
        }
        *steps = original;
    }
    let mut replays = |trial: &[Step]| fails(trial, end, failure, context).is_ok();
    let shared = set_before(steps, &mut replays);
    shrink_with(steps, end, (context, limit), |trial| {
        same(trial, &mut replays, shared)
    });
}

/// Shrinks `steps` while `fails` holds of them, within `limit` replays: drops the
/// calls it can ([`drop_steps`]; a failing target call stays last), simplifies each call's
/// arguments, value and wait, lowers its numbers ([`minimize_numbers`]) and gives calls one
/// sender where it can ([`unify_senders`]), until a round changes nothing, or no replay or no
/// time ([`Context::shrink_by`]) is left. A sequence of calls tried once is never replayed
/// again. Gives the replays left.
fn shrink_with(
    steps: &mut Vec<Step>,
    end: &End,
    (context, limit): (&Context<'_, '_>, u64),
    mut fails: impl FnMut(&[Step]) -> bool,
) -> u64 {
    let mut trials = Trials::new(limit, context.shrink_by);
    let mut still_fails = |trial: &[Step]| trials.fails(trial, &mut fails);
    let droppable = |steps: &[Step]| match end {
        End::Invariant { .. } => steps.len(),
        End::Target => steps.len().saturating_sub(1),
    };
    while shrink_round(steps, droppable, context, &mut still_fails) == Some(true) {}
    trials.left
}

/// One round of [`shrink_with`]'s passes. Whether it changed any step; `None` once
/// `still_fails` has no replay left.
fn shrink_round(
    steps: &mut Vec<Step>,
    droppable: impl Fn(&[Step]) -> usize,
    context: &Context<'_, '_>,
    still_fails: &mut impl FnMut(&[Step]) -> Option<bool>,
) -> Option<bool> {
    let mut changed = drop_steps(steps, droppable, wait_with, still_fails)?;
    for at in 0..steps.len() {
        'simpler: while let Some(step) = steps.get(at) {
            for candidate in simpler(step, context) {
                let mut trial = steps.clone();
                if let Some(slot) = trial.get_mut(at) {
                    *slot = candidate;
                }
                if still_fails(&trial)? {
                    *steps = trial;
                    changed = true;
                    continue 'simpler;
                }
            }
            break;
        }
    }
    changed |= minimize_numbers(steps, context, still_fails)?;
    changed |= unify_senders(steps, still_fails)?;
    Some(changed)
}

/// Sends each call of `steps` from the lowest of their senders, one at a time, where
/// `still_fails` still holds, as Echidna's shrinker pulls senders down: a counterexample
/// that one account can run reads as one. Whether it moved any; `None` once `still_fails` has
/// no replay left.
fn unify_senders(
    steps: &mut Vec<Step>,
    still_fails: &mut impl FnMut(&[Step]) -> Option<bool>,
) -> Option<bool> {
    let Some(lowest) = steps.iter().map(|step| step.call.sender).min() else {
        return Some(false);
    };
    let mut changed = false;
    for at in 0..steps.len() {
        let mut trial = steps.clone();
        let Some(step) = trial.get_mut(at) else {
            continue;
        };
        if step.call.sender == lowest {
            continue;
        }
        step.call.sender = lowest;
        if still_fails(&trial)? {
            *steps = trial;
            changed = true;
        }
    }
    Some(changed)
}

/// The shrink's replays: at most `left` more, none past `by`, and what each sequence of calls replayed to,
/// so no sequence is replayed twice, as Foundry's and Hypothesis's shrinkers skip a
/// candidate they tried. A sequence is known by a hash of its calls: a failure hundreds of
/// calls long has thousands of trials as long, gigabytes if each were kept. Two sequences with
/// one hash could at worst keep a call that isn't needed, or end in one that doesn't fail,
/// which [`shrink`]'s last replay catches.
struct Trials {
    left: u64,
    by: Option<Instant>,
    seen: FxHashMap<u64, bool>,
}

impl Trials {
    fn new(left: u64, by: Option<Instant>) -> Self {
        Self {
            left,
            by,
            seen: FxHashMap::default(),
        }
    }

    /// Whether `trial` fails: what it replayed to before, else `fails`, one of the replays
    /// left. `None` once none is, so the shrink ends there: a long failure has millions of
    /// candidates, and building and hashing them for nothing took most of a campaign.
    fn fails(&mut self, trial: &[Step], fails: &mut impl FnMut(&[Step]) -> bool) -> Option<bool> {
        let fewer = self.left.checked_sub(1)?;
        let mut hasher = DefaultHasher::new();
        for step in trial {
            step.call.hash(&mut hasher);
        }
        let key = hasher.finish();
        if let Some(&failed) = self.seen.get(&key) {
            return Some(failed);
        }
        if self.by.is_some_and(|by| Instant::now() >= by) {
            return None;
        }
        self.left = fewer;
        let failed = fails(trial);
        self.seen.insert(key, failed);
        Some(failed)
    }
}

/// Lowers each integer argument of `steps`, keeping its sign, then the value each call
/// sends and the seconds and blocks it waits, in turn, to the least magnitude at which
/// `still_fails` holds that [`lowest_failing`] finds. Whether it lowered any; `None` once
/// `still_fails` has no replay left.
fn minimize_numbers(
    steps: &mut Vec<Step>,
    context: &Context<'_, '_>,
    still_fails: &mut impl FnMut(&[Step]) -> Option<bool>,
) -> Option<bool> {
    let mut changed = false;
    for at in 0..steps.len() {
        let Some(step) = steps.get(at) else {
            continue;
        };
        for (leaf, (scalar, value)) in input::leaves(&step.args).into_iter().enumerate() {
            let (mask, negative) = match scalar {
                Some(Scalar::Uint(width)) => (width.mask(), false),
                Some(Scalar::Int(width)) => {
                    (width.mask(), value.bit(usize::from(width.bits()) - 1))
                }
                Some(Scalar::Address | Scalar::Bool | Scalar::FixedBytes(_)) | None => continue,
            };
            let signed = |magnitude: U256| {
                if negative {
                    U256::ZERO.wrapping_sub(magnitude) & mask
                } else {
                    magnitude
                }
            };
            // Negating twice gives the value back, so `signed` also gives its magnitude.
            let magnitude = signed(value);
            changed |= lower(steps, at, magnitude, still_fails, |step, magnitude| {
                let callee = context.callees.get(step.callee)?;
                let args = input::set_leaf(&step.args, leaf, signed(magnitude));
                Some(Step {
                    call: Call {
                        calldata: calldata(&callee.target, &args),
                        ..step.call.clone()
                    },
                    callee: step.callee,
                    args,
                })
            })?;
        }
        let Some(call) = steps.get(at).map(|step| step.call.clone()) else {
            continue;
        };
        changed |= lower(steps, at, call.value, still_fails, |step, value| {
            Some(Step {
                call: Call {
                    value,
                    ..step.call.clone()
                },
                ..step.clone()
            })
        })?;
        changed |= lower(steps, at, call.delay.0, still_fails, |step, seconds| {
            Some(Step {
                call: Call {
                    delay: (seconds, step.call.delay.1),
                    ..step.call.clone()
                },
                ..step.clone()
            })
        })?;
        changed |= lower(steps, at, call.delay.1, still_fails, |step, blocks| {
            Some(Step {
                call: Call {
                    delay: (step.call.delay.0, blocks),
                    ..step.call.clone()
                },
                ..step.clone()
            })
        })?;
    }
    Some(changed)
}

/// Lowers one number of step `at`, now `magnitude`, with [`lowest_failing`]: `with` gives the
/// step with it set to a candidate. Whether it lowered it; `None` once `still_fails` has no
/// replay left.
fn lower(
    steps: &mut Vec<Step>,
    at: usize,
    magnitude: U256,
    still_fails: &mut impl FnMut(&[Step]) -> Option<bool>,
    with: impl Fn(&Step, U256) -> Option<Step>,
) -> Option<bool> {
    let lowest = lowest_failing(magnitude, |candidate| {
        let Some(lowered) = steps.get(at).and_then(|step| with(step, candidate)) else {
            return Some(false);
        };
        let mut trial = steps.clone();
        if let Some(slot) = trial.get_mut(at) {
            *slot = lowered;
        }
        let fails = still_fails(&trial)?;
        if fails {
            *steps = trial;
        }
        Some(fails)
    })?;
    Some(lowest != magnitude)
}

/// The least value below `value`, at which `fails_at` holds, that the search reaches. First
/// jumps: 0, 1, the low 8 and 16 bits of `value`, then `value` shifted right, least first,
/// each below the least that held so far (Hypothesis's `shift_right`), which land in a band far below
/// `value` where it holds. Then a bisection between the greatest value seen where it doesn't
/// hold and the least where it does, as Foundry's shrinker lowers an integer. Halving alone
/// stops at the first half that no longer fails: yETH's unbacked first deposits come in
/// bands. `value` itself where nothing below holds; `None` once `fails_at` gives no answer.
fn lowest_failing(value: U256, mut fails_at: impl FnMut(U256) -> Option<bool>) -> Option<U256> {
    let mut high = value;
    let mut low = None;
    let jumps = [
        U256::ZERO,
        U256::from(1u8),
        value & U256::from(0xffu16),
        value & U256::from(0xffffu32),
    ];
    let shifts = (1..value.bit_len()).rev().map(|by| value >> by);
    for candidate in jumps.into_iter().chain(shifts) {
        if candidate >= high {
            continue;
        }
        if fails_at(candidate)? {
            high = candidate;
        } else if low.is_none_or(|low| candidate > low) {
            low = Some(candidate);
        }
    }
    let Some(mut low) = low else {
        return Some(high);
    };
    while high - low > U256::from(1u8) {
        let middle = low + ((high - low) >> 1usize);
        if fails_at(middle)? {
            high = middle;
        } else {
            low = middle;
        }
    }
    Some(high)
}

/// Drops the runs of `steps` that `still_fails` holds without, among the first
/// `droppable(steps)`: runs of half of those first, then halves of that, down to single
/// steps, as delta debugging does. `fold` gives each dropped step to the step after the run,
/// if there is one: a call's wait would go with it, and the calls after it would run earlier
/// than the failure needs, as Foundry and Medusa carry a removed call's delay. Whether it
/// dropped any; `None` once `still_fails` has no replay left.
///
/// A failure is found at the end of a long chain, and most often needs few of its calls: one
/// at a time, each replay of all the rest, dropping 830 calls before a yETH first deposit
/// replayed about 345,000 calls and took a minute, where halving takes a few replays.
fn drop_steps<T: Clone>(
    steps: &mut Vec<T>,
    droppable: impl Fn(&[T]) -> usize,
    fold: impl Fn(&mut T, &T),
    still_fails: &mut impl FnMut(&[T]) -> Option<bool>,
) -> Option<bool> {
    let mut changed = false;
    let mut run = (droppable(steps) / 2).max(1);
    loop {
        let mut at = 0;
        while at < droppable(steps) {
            let end = (at + run).min(droppable(steps));
            let mut trial = steps.clone();
            let dropped: Vec<T> = trial.drain(at..end).collect();
            if let Some(next) = trial.get_mut(at) {
                for step in &dropped {
                    fold(next, step);
                }
            }
            if still_fails(&trial)? {
                *steps = trial;
                changed = true;
            } else {
                at = end;
            }
        }
        if run == 1 {
            return Some(changed);
        }
        run /= 2;
    }
}

/// `step` waiting as well what `dropped` waited before it.
fn wait_with(step: &mut Step, dropped: &Step) {
    let (seconds, blocks) = &mut step.call.delay;
    *seconds = seconds.saturating_add(dropped.call.delay.0);
    *blocks = blocks.saturating_add(dropped.call.delay.1);
}

/// The steps one simplification from `step`: each of its arguments shrunk
/// ([`input::shrink_call`]), then no value sent or half of it, then no wait.
fn simpler(step: &Step, context: &Context<'_, '_>) -> Vec<Step> {
    let Some(callee) = context.callees.get(step.callee) else {
        return Vec::new();
    };
    let mut out: Vec<Step> = input::shrink_call(&step.args, &context.domain)
        .into_iter()
        .map(|args| Step {
            call: Call {
                calldata: calldata(&callee.target, &args),
                ..step.call.clone()
            },
            callee: step.callee,
            args,
        })
        .collect();
    if !step.call.value.is_zero() {
        for value in [U256::ZERO, step.call.value >> 1usize] {
            out.push(Step {
                call: Call {
                    value,
                    ..step.call.clone()
                },
                ..step.clone()
            });
        }
    }
    if step.call.delay != (U256::ZERO, U256::ZERO) {
        out.push(Step {
            call: Call {
                delay: (U256::ZERO, U256::ZERO),
                ..step.call.clone()
            },
            ..step.clone()
        });
    }
    out
}

/// The counterexample `steps` ended as `end` show: a line per call, then the invariant
/// called, or the failing target call and where it failed.
fn shown(steps: &[Step], end: &End, context: &Context<'_, '_>) -> Vec<(String, String)> {
    let line = |step: &Step| {
        context
            .callees
            .get(step.callee)
            .map_or_default(|callee| line(&step.call, callee, &step.args))
    };
    let mut out: Vec<(String, String)> = steps
        .iter()
        .enumerate()
        .map(|(index, step)| (format!("call {index}"), line(step)))
        .collect();
    match end {
        End::Invariant { name, .. } => out.push((String::from("then"), name.clone())),
        End::Target => {
            let target = steps
                .last()
                .and_then(|step| context.callees.get(step.callee))
                .map(|callee| &callee.target);
            if let Some(target) = target {
                let failed = format!(
                    "in target call {}.{} at depth {}, not in an invariant",
                    target.contract,
                    target.function.signature(),
                    steps.len()
                );
                out.push((String::from("failed"), failed));
            }
        }
    }
    out
}

/// What forge calls once an invariant run's calls are made.
const AFTER: &str = "afterInvariant";

/// The most calls a chain makes, a long chain's longest.
pub const MAX_CHAIN: usize = 100;

/// The most calls a chain that isn't long makes.
const SHORT_CHAIN: usize = 5;

/// The percentage of chains that are long, Echidna-like sequences: a call that only moves a
/// state on (a second deposit, a request before its fulfilment) adds no coverage, so the
/// campaign doesn't keep the state it makes, and only a longer chain goes on from it. With
/// calls got past what stops them (`unblock`), 60% of up to 100 calls against 3% of up to 50
/// found more on scfuzzbench's Aave (262 failures to 245 over 24 seeds) and Drips (240 to
/// 228), sooner on Origin Dollar (16% fewer calls), and as many on Superform. On Nerite two
/// batches of seeds disagreed.
const LONG_PERCENT: usize = 60;

/// The percentage of calls that run, as it was, the call that made a kept state drawn by
/// weight: the snapshot form of splicing. Crucible's snapshot mode runs another state's
/// action as it was 35% of the time (asymmetric-research/crucible 26c2391,
/// `stateful.rs:384-430`); ItyFuzz re-bases 20% of its inputs on another state.
const TRANSPLANT_PERCENT: usize = 20;

/// The percentage that run it with one argument changed.
const MUTATED_PERCENT: usize = 10;

/// The percentage of fresh or changed calls whose argument takes a word of its target's
/// storage where the call runs: ItyFuzz's VM-state hint (fuzzland/ityfuzz 80e3b44,
/// `src/mutation_utils.rs:366-400`), a slot's value 90% of the time and its key 10%.
const STATE_PERCENT: usize = 10;

/// The percentage of fresh or changed calls of a function whose earlier calls compared an
/// argument with another word that set one argument to such a word, input-to-state as LibAFL's
/// and Foundry's comparison-log mutators do (foundry-rs/foundry#14801).
const CMP_PERCENT: usize = 10;

/// The percentage of fresh or changed calls to a payable function taking a `uintN` that send
/// one of those arguments as `msg.value`, as revm-fuzzer does (`DEFAULT_VALUE_COUPLE_FREQ`):
/// a deposit's amount is most often checked against `msg.value`, and Echidna and Medusa,
/// which draw the two apart, rarely match them.
const COUPLED_PERCENT: usize = 50;

/// The percentage of other fresh payable calls whose `msg.value` is a dictionary word within
/// what the sender may send.
const VALUE_WORD_PERCENT: usize = 25;

/// The percentage of fresh or changed calls that draw their arguments from an input domain
/// of their handler with `--domains`: the rest stay undirected, so a wrong domain can't
/// starve a path.
const DOMAIN_PERCENT: usize = 50;

/// How many kept chains pass between rescoring the states' rarity.
const RESCORE_CHAINS: usize = 32;
/// The least rarity a state is drawn with, in `RARITY_ONE`s of 1024: one that first reached
/// nothing stays in the schedule.
const RARITY_FLOOR: u32 = 16;

/// The most hints a function keeps from its calls' comparisons, and a call gives.
const MAX_HINTS: usize = 16;

/// The percentage that run the call that made the state the chain is on again, with one
/// argument changed: depth for a counter one call moves a step at a time. Crucible's snapshot
/// mode does this 10% of the time (`stateful.rs:384-430`); over 100 seeds of the fixtures,
/// 20% found the most failures without finding any less often, and 30% or more did.
const REPEAT_PERCENT: usize = 20;
/// In Chimera assertion mode, the percentage of chains whose last call is a zero-argument
/// property whose check is still open, that no write triggers and that is no action
/// ([`reads`]). There a property is only a target call, so a state that breaks it fails only
/// if a later call of the same chain checks it: on origin's `globalInvariants`, 85% of the
/// chains that made such a state ended without that call and lost it, and the first breaking
/// state came 5 to 16 times earlier than the break. An action as the tail would end a quarter
/// of the chains with it, and their last states, which picks keeps, with what it did:
/// Superform's `add_new_vault()` replaced the vault a chain had just made.
const TAIL_PERCENT: usize = 25;
/// The most properties a call's writes trigger ([`reads`]): a slot many properties read
/// would otherwise run them all after each call that writes it.
const MAX_TRIGGERED: usize = 2;
/// With `--jobs`, how often a worker other than the lead counts the run's calls for the status
/// line: seldom enough that its writes don't contend with the lead's.
const SHARED_PROGRESS: u64 = 256;
/// How rare what `state` first reached still is, in [`Picks::RARITY_ONE`]s: the sum over
/// what it reached first, `firsts`' entry, of one over how often the campaign has hit it
/// since, at least [`RARITY_FLOOR`].
fn rarity(
    state: State,
    firsts: &[(Vec<u64>, Option<usize>)],
    coverage: &Coverage,
    signatures: &signature::Seen,
) -> u32 {
    let Some((found, residue)) = firsts.get(state.index()) else {
        return RARITY_FLOOR;
    };
    let one = u64::from(Picks::<State>::RARITY_ONE);
    let rare: u64 = found
        .iter()
        .map(|&hash| one / u64::from(coverage.hits(hash).max(1)))
        .chain(residue.map(|residue| one / u64::from(signatures.hits(residue).max(1))))
        .sum();
    u32::try_from(rare).unwrap_or(u32::MAX).max(RARITY_FLOOR)
}

/// The line that ends `descent`: how long it ran, the calls it went on from and how deep.
fn descent_ended(descent: &descent::Descent) -> String {
    format!(
        "symbolic: job {} ended after {:.1} s: went on from {} calls, {} deep",
        descent.id,
        descent.took().as_secs_f64(),
        descent.kept,
        descent.deepest
    )
}

/// What a symbolic worker's request may spend: more paths and machines than a domain
/// request's, as it stops at the first path that reaches its goal.
pub(crate) const SYMBOLIC_BUDGET: Budget = Budget {
    paths: 1024,
    machines: 8192,
    queries: 16,
    solver: true,
    time: Duration::from_secs(2),
    query_time: Duration::from_secs(1),
};

/// How many times as long as shrinking may go on past it [`Settings::timeout`] is.
const SHRINK_TIME: u32 = 10;

/// How many calls at least between two lineups of the closest calls ([`closest`]).
const REFRESH_CALLS: u64 = 512;

/// How many calls to wait after a refresh that lined up `lined` branches: [`REFRESH_CALLS`]
/// after a full lineup, and longer in proportion as it lined up fewer. A refresh costs the
/// same whatever it yields (it walks the whole frontier, ~130 ms on Aave v4), so one that
/// lines up a few every 512 calls took two thirds of the campaign's time.
fn refresh_after(lined: usize) -> u64 {
    let full = closest::MAX_OPEN as u64;
    REFRESH_CALLS * full / (lined as u64).clamp(1, full)
}

/// What [`run`] found: each check's result, and what to tell the user besides.
#[derive(Debug, Default)]
pub struct Run {
    pub results: Vec<TestResult>,
    pub warnings: Vec<String>,
    /// What the symbolic worker did, if [`Settings::symbolic_worker`] asked for it.
    pub symbolic: Option<SymbolicStats>,
    /// What the input domains did, if [`Settings::domains`] asked for them.
    pub domains: Option<domains::Stats>,
    /// The coverage kept calls found, by where each call came from.
    pub found: found::Found,
    /// How each target function's calls reverted, for `reverts.json` ([`reverts`]).
    pub reverts: reverts::Reverts,
    /// Each function's path funnel, for `paths.json` ([`paths`]), if coverage is recorded.
    pub paths: paths::Paths,
}

/// `--diagnose`: one line about the campaign's tree of states (`diagnose.rs`).
fn record_tree(kind: &str, fields: &[&dyn std::fmt::Display]) {
    if diagnose::enabled() {
        diagnose::event(kind, fields);
    }
}

/// `--diagnose`: the world the tree starts from, as `tree-root`: its accounts, their nonzero
/// slots and their code bytes.
fn record_root<R: Recorder>(interp: &Interp<'_, R>) {
    if !diagnose::enabled() {
        return;
    }
    let accounts = interp.world.accounts.values();
    let slots: usize = accounts.clone().map(|account| account.storage.len()).sum();
    let code: usize = accounts
        .clone()
        .map(|account| account.code.bytes().len())
        .sum();
    record_tree("tree-root", &[&interp.world.accounts.len(), &slots, &code]);
}

/// `--diagnose`: a state the loop kept, as `tree-keep`: what made it (a fresh `call`, a
/// `transplant` of another state's call as it was or `mutated`, a `repeat` of its parent's
/// call, a `tail` property, a `wait`, a call of `unblock`, `climb` or the symbolic worker
/// (`symbolic`, `gap`), or one whose value or delay came from its arguments or the dictionary:
/// `value-argument`, `value-dictionary`, `delay-dictionary`), its index, parent and depth, then its
/// delta's entries by kind ([`ouroboros_concrete::Shape`]).
fn record_kept(tree: &Tree, state: State, made_by: &str) {
    if !diagnose::enabled() {
        return;
    }
    let shape = tree.shape(state);
    let parent = tree.parent(state).map_or(0, State::index);
    record_tree(
        "tree-keep",
        &[
            &made_by,
            &state.index(),
            &parent,
            &tree.depth(state),
            &shape.slots,
            &shape.slot_accounts,
            &shape.balances,
            &shape.nonces,
            &shape.codes,
            &shape.created,
            &shape.created_slots,
        ],
    );
}

/// `--diagnose`: a load the loop is about to do, as `tree-load`: from and to, then how many
/// deltas it undoes and applies ([`Tree::path`]).
fn record_load(tree: &Tree, to: State) {
    if !diagnose::enabled() {
        return;
    }
    let from = tree.loaded();
    let (undone, applied) = tree.path(from, to);
    record_tree(
        "tree-load",
        &[&from.index(), &to.index(), &undone, &applied],
    );
}

/// A state's index as the coverage's frontier keeps it.
fn state_number(state: State) -> u32 {
    u32::try_from(state.index()).unwrap_or(u32::MAX)
}

/// `--diagnose`: the frontier of what the campaign's calls ran over all states (scope `all`), then over the calls from the root alone (scope `0`).
/// Per function a call entered, `frontier-function` with the scope, the code's index, the
/// entry, its pruned ids and how many calls ran; then per id none ran, `frontier-gap` with
/// the id, how it ends, and the closest call: the state it ran from, the id it ran, the pc of
/// the `JUMPI` where they part, the side the gap needs (`jump` or `fall`) and the relevant
/// branches they share before it, and what that `JUMPI`'s condition was made of when the
/// call is run again from its state ([`Origins::describe`]).
/// A gap no call came near has `-` for those, and a condition is `-` when its state was
/// pruned or the rerun didn't run that `JUMPI` the way the call did.
fn record_frontier(
    coverage: &mut Coverage,
    tree: &mut Tree,
    interp: Interp<'_, Trace>,
    closest: &mut Closest,
) {
    if !diagnose::enabled() {
        return;
    }
    closest.forget_gone(tree, coverage);
    let coverage = &*coverage;
    let (mut probe, _) = interp.with_recorder(Origins::new());
    let mut last = None;
    let mut origin = |run: ouroboros_concrete::Run, code: u32, flip: Flip| {
        closest
            .condition(&mut probe, tree, coverage, &mut last, (run, code, flip))
            .map_or_else(
                || String::from("-"),
                |(origins, tag)| origins.describe(*tag),
            )
    };
    for (scope, from) in [("all", None), ("0", Some(state_number(State::ROOT)))] {
        record_scope(coverage, scope, from, &mut origin);
    }
}

/// [`record_frontier`]'s lines for one scope.
fn record_scope(
    coverage: &Coverage,
    scope: &str,
    from: Option<u32>,
    origin: &mut impl FnMut(ouroboros_concrete::Run, u32, Flip) -> String,
) {
    for function in coverage.frontier(from) {
        let entry = paths::entry_name(function.entry);
        record_tree(
            "frontier-function",
            &[
                &scope,
                &function.code,
                &entry,
                &function.total,
                &function.reached.len(),
            ],
        );
        for gap in &function.gaps {
            let end = gap
                .end
                .map_or_else(|| String::from("-"), |end| format!("{end:?}"));
            let (state, id, pc, side, prefix, cond) = gap.closest.map_or_else(
                || {
                    let none = || String::from("-");
                    (none(), none(), none(), none(), none(), none())
                },
                |(run, flip)| {
                    (
                        run.state.to_string(),
                        run.id.to_string(),
                        format!("{:#x}", flip.pc),
                        String::from(if flip.side == 0 { "jump" } else { "fall" }),
                        flip.prefix.to_string(),
                        origin(run, function.code, flip),
                    )
                },
            );
            record_tree(
                "frontier-gap",
                &[
                    &scope,
                    &function.code,
                    &entry,
                    &gap.target,
                    &end,
                    &state,
                    &id,
                    &pc,
                    &side,
                    &prefix,
                    &cond,
                ],
            );
        }
    }
}

/// Running totals of weights as a Fenwick tree: entry `i` holds the sum of the weights in
/// `(i + 1 - lowbit(i + 1), i + 1]`, counting from 1, so a draw finds the first weight whose
/// running total passes it, and a weight changes, in O(log n). Sums wrap, as only differences
/// of them are read.
struct Sums {
    tree: Vec<u64>,
}

impl Sums {
    fn new(weights: impl IntoIterator<Item = u64>) -> Self {
        let mut sums = Self { tree: Vec::new() };
        for weight in weights {
            sums.push(weight);
        }
        sums
    }

    /// The sum of the first `n` weights.
    fn prefix(&self, n: usize) -> u64 {
        let mut sum = 0u64;
        let mut i = n;
        while i > 0 {
            sum = sum.wrapping_add(self.tree.get(i - 1).copied().unwrap_or(0));
            i &= i - 1;
        }
        sum
    }

    fn total(&self) -> u64 {
        self.prefix(self.tree.len())
    }

    fn push(&mut self, weight: u64) {
        let i = self.tree.len() + 1;
        let low = i.isolate_lowest_one();
        let covered = self.prefix(i - 1).wrapping_sub(self.prefix(i - low));
        self.tree.push(weight.wrapping_add(covered));
    }

    /// Weight `at` goes from `before` to `after`.
    fn change(&mut self, at: usize, before: u64, after: u64) {
        let delta = after.wrapping_sub(before);
        let mut i = at + 1;
        while let Some(entry) = self.tree.get_mut(i - 1) {
            *entry = entry.wrapping_add(delta);
            i += i.isolate_lowest_one();
        }
    }

    /// The first index whose running total is above `draw`, if one is.
    fn find(&self, draw: u64) -> Option<usize> {
        let len = self.tree.len();
        let (mut at, mut rest) = (0, draw);
        let mut step = if len == 0 { 0 } else { 1 << len.ilog2() };
        while step > 0 {
            if let Some(&sum) = self.tree.get(at + step - 1)
                && sum <= rest
            {
                at += step;
                rest -= sum;
            }
            step >>= 1;
        }
        (at < len).then_some(at)
    }
}

/// Records `step` as what made `state`, in `made` by state index, over what an evicted
/// state there had.
fn place(made: &mut Vec<Option<Step>>, state: State, step: Option<Step>) {
    let at = state.index();
    if at >= made.len() {
        made.resize(at + 1, None);
    }
    if let Some(slot) = made.get_mut(at) {
        *slot = step;
    }
}

/// Holds `picks` to `settings.max_states` and `tree` to `settings.max_tree_bytes`, taking the
/// weakest states out of `picks` (for bytes, only leaves) and out of `tree` with the ancestors
/// that leaves bare ([`prune`]). `pickable` marks what `picks` holds. The `held` states, those
/// the symbolic worker, a domain request or an objective's search still needs, stay; the
/// `released` ones no longer held are pruned, each while its serial still matches.
fn bound(
    tree: &mut Tree,
    (picks, pickable): (&mut Picks<State>, &mut FixedBitSet),
    settings: Settings,
    (held, released): (&[State], &mut Vec<(State, u64)>),
) {
    // The state the last chain ended in is loaded, so it can't leave the tree yet: taken out of
    // `picks` now, nothing would prune it later.
    let stays = |tree: &Tree, state: State| held.contains(&state) || state == tree.loaded();
    while picks.len() > settings.max_states
        && let Some(at) = picks.weakest(|state| !stays(tree, state))
        && let Some(state) = picks.remove(at)
    {
        pickable.set(state.index(), false);
        prune(tree, pickable, held, state, "picks");
    }
    while tree.bytes() > settings.max_tree_bytes
        && let Some(at) = picks.weakest(|state| tree.is_leaf(state) && !stays(tree, state))
        && let Some(state) = picks.remove(at)
    {
        pickable.set(state.index(), false);
        prune(tree, pickable, held, state, "bytes");
    }
    released.retain(|&(state, serial)| {
        if held.contains(&state) || state == tree.loaded() {
            return true;
        }
        if tree.serial(state) == Some(serial) {
            prune(tree, pickable, held, state, "released");
        }
        false
    });
}

/// Evicts `state`, which no chain starts from any longer, if it is a leaf, then each ancestor
/// that leaves a leaf no chain starts from: a state with kept descendants stays, as a step on
/// their way, and so does one of `held` ([`bound`]). Records `tree-evict`: why, and how
/// many states left the tree.
fn prune(tree: &mut Tree, pickable: &FixedBitSet, held: &[State], state: State, why: &str) {
    let mut evicted = 0usize;
    let mut at = Some(state);
    while let Some(state) = at
        && state != State::ROOT
        && state != tree.loaded()
        && tree.is_leaf(state)
        && !pickable.contains(state.index())
        && !held.contains(&state)
    {
        at = tree.evict(state);
        evicted += 1;
    }
    record_tree("tree-evict", &[&why, &evicted]);
}

/// The arguments, value and delay of the call `step` made, made again from another state:
/// the value no more than `most`, what the sender holds there, and one argument changed when
/// given what `mutate` needs. A changed `uintN` argument the value equalled takes the value
/// with it, so a deposit's amount checked against `msg.value` stays matched as it moves.
fn again(
    step: &Step,
    most: U256,
    mutate: Option<(&[Type], &Domain, &mut Rng)>,
) -> (Vec<ArgValue<U256>>, U256, (U256, U256)) {
    let mut args = step.args.clone();
    let mut value = step.call.value;
    if let Some((types, domain, rng)) = mutate {
        let before = input::uint_leaves(&args);
        input::mutate_call(&mut args, types, domain, rng);
        let after = input::uint_leaves(&args);
        if !value.is_zero()
            && before.len() == after.len()
            && let Some((_, &moved)) = before
                .iter()
                .zip(&after)
                .find(|&(&old, &new)| old == value && new != old)
        {
            value = moved;
        }
    }
    (args, value.min(most), step.call.delay)
}

/// For a chain's last call, [`TAIL_PERCENT`] of the time: one of `properties` (callee and
/// check) whose check is still open and that `reads` leaves to the tail, drawn uniformly. Draws nothing when there is none, so campaigns without such properties keep
/// their sequence.
fn tail_property(
    properties: &[(usize, usize)],
    invariants: &[Check<'_>],
    reads: &Reads,
    rng: &mut Rng,
) -> Option<usize> {
    let open: Vec<usize> = properties
        .iter()
        .enumerate()
        .filter(|&(property, &(_, check))| {
            reads.tail(property) && invariants.get(check).is_some_and(Check::open)
        })
        .map(|(_, &(at, _))| at)
        .collect();
    if open.is_empty() || rng.below(100) >= TAIL_PERCENT {
        return None;
    }
    open.get(rng.below(open.len())).copied()
}

/// What property `property`'s run, traced in `trace`, tells `reads`: an action if it changed
/// state, else, if it was sampled, the slots it read. Stops the trace's reading.
fn learn_reads(reads: &mut Reads, property: usize, trace: &mut Trace, succeeded: bool) {
    if succeeded && trace.writes.iter().any(|write| write.old != write.new) {
        reads.acted(property);
    } else if trace.reading {
        reads.read(property, &trace.reads, &trace.pairs);
    }
    trace.reading = false;
}

/// For a `roll` below 100: the kept state whose making call the chain's next call makes
/// again, if any, what that call is labelled, and whether one argument is changed. A
/// transplant or mutated copy is of a state drawn from `picks`; a repeat is of `loaded`, the
/// state the chain is on.
fn donor<T: Copy>(
    roll: usize,
    picks: &Picks<T>,
    loaded: T,
    rng: &mut Rng,
) -> (Option<T>, &'static str, bool) {
    if roll < TRANSPLANT_PERCENT {
        (Some(picks.draw(rng)), "transplant", false)
    } else if roll < TRANSPLANT_PERCENT + MUTATED_PERCENT {
        (Some(picks.draw(rng)), "mutated", true)
    } else if roll < TRANSPLANT_PERCENT + MUTATED_PERCENT + REPEAT_PERCENT {
        (Some(loaded), "repeat", true)
    } else {
        (None, "call", false)
    }
}

/// `args` with one leaf set to a word of the storage `world` gives an account: a slot's value,
/// or 1 time in 10 its key. Half the time the account is `target`, else any account with
/// storage: a Chimera harness, the target there, holds little of the system's state, and a
/// handler's argument often has to match a word the system stored, as a redeem fulfilled must
/// match the shares its controller requested. `None` if that storage is empty or `args` has
/// no leaf.
fn state_word(
    world: &World,
    target: Address,
    args: &[ArgValue<U256>],
    rng: &mut Rng,
) -> Option<Vec<ArgValue<U256>>> {
    let account = if rng.one_in(2) {
        let stored: Vec<Address> = world
            .accounts
            .iter()
            .filter(|(_, account)| !account.storage.is_empty())
            .map(|(&address, _)| address)
            .collect();
        stored
            .get(rng.below(stored.len()))
            .copied()
            .unwrap_or(target)
    } else {
        target
    };
    let storage = &world.accounts.get(&account)?.storage;
    let leaves = input::leaf_words(args).len();
    if storage.is_empty() || leaves == 0 {
        return None;
    }
    let (&key, &value) = storage.get_index(rng.below(storage.len()))?;
    let word = if rng.one_in(10) { key } else { value };
    Some(input::set_leaf(args, rng.below(leaves), word))
}

/// The hints `compares` gives `args`: for each comparison one of whose operands is a leaf's
/// value, that leaf and the other operand, each once and at most [`MAX_HINTS`].
fn hints(args: &[ArgValue<U256>], compares: &[(U256, U256)]) -> Vec<(usize, U256)> {
    let mut leaves = Vec::new();
    for arg in args {
        arg.map(&mut |leaf| leaves.push(leaf));
    }
    let mut out = Vec::new();
    for &(a, b) in compares.iter().filter(|(a, b)| a != b) {
        for (at, &leaf) in leaves.iter().enumerate() {
            let hint = if leaf == a {
                (at, b)
            } else if leaf == b {
                (at, a)
            } else {
                continue;
            };
            if !out.contains(&hint) {
                out.push(hint);
            }
            if out.len() == MAX_HINTS {
                return out;
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    use ouroboros_concrete::{Account, Code};
    use ouroboros_evm::Hardfork;
    use ouroboros_expr::Width;
    use std::rc::Rc;

    /// [`drop_steps`] over the numbers below `len`, failing while it keeps every one of
    /// `needed`: what it keeps, how many trials it took, and whether it dropped any.
    fn dropped(
        len: usize,
        needed: &[usize],
        droppable: impl Fn(&[usize]) -> usize,
    ) -> (Vec<usize>, usize, bool) {
        let mut steps: Vec<usize> = (0..len).collect();
        let mut trials = 0;
        let changed = drop_steps(
            &mut steps,
            droppable,
            |_, _| {},
            &mut |trial: &[usize]| {
                trials += 1;
                Some(needed.iter().all(|step| trial.contains(step)))
            },
        )
        .unwrap();
        (steps, trials, changed)
    }

    /// [`lowest_failing`] from `value` where `fails` says: what it returns, and the values it
    /// tried.
    fn lowered(value: u128, fails: impl Fn(u128) -> bool) -> (u128, Vec<u128>) {
        let mut tried = Vec::new();
        let lowest = lowest_failing(U256::from(value), |candidate| {
            let candidate = candidate.to::<u128>();
            tried.push(candidate);
            Some(fails(candidate))
        })
        .unwrap();
        (lowest.to::<u128>(), tried)
    }

    #[test]
    fn a_number_is_lowered_to_where_its_failure_starts() {
        // 2^94 - 1, failing from 10^6 up: halving it once more would never get there.
        let (lowest, tried) = lowered((1 << 94) - 1, |value| value >= 1_000_000);
        assert_eq!(lowest, 1_000_000);
        assert!(tried.len() < 100, "{} tries", tried.len());
    }

    #[test]
    fn a_failure_in_a_band_is_lowered_to_the_bands_low_end() {
        // Fails only in 2^40..2^41 and at the value itself.
        let value = (1u128 << 94) - 1;
        let (lowest, _) = lowered(value, |v| v == value || (1 << 40..1 << 41).contains(&v));
        assert_eq!(lowest, 1 << 40);
    }

    #[test]
    fn a_jump_to_the_low_bits_skips_past_a_gap() {
        // Below the value, fails only at its low byte, 9, or its low 16 bits, 0x509.
        let value = (1u128 << 80) + 0x509;
        assert_eq!(lowered(value, |v| v == value || v == 9).0, 9);
        assert_eq!(lowered(value, |v| v == value || v == 0x509).0, 0x509);
    }

    #[test]
    fn a_value_nothing_below_fails_at_is_kept() {
        assert_eq!(lowered(1000, |value| value == 1000).0, 1000);
        assert_eq!(lowered(0, |_| true), (0, Vec::new()));
    }

    #[test]
    fn a_long_chain_is_cut_to_the_calls_its_failure_needs_in_few_trials() {
        let (kept, trials, changed) = dropped(1000, &[700, 999], <[usize]>::len);
        assert_eq!(kept, [700, 999]);
        assert!(changed);
        // One at a time takes a trial per call.
        assert!(trials < 100, "{trials} trials");
    }

    #[test]
    fn a_chain_that_needs_every_call_keeps_them() {
        let (kept, _, changed) = dropped(7, &[0, 1, 2, 3, 4, 5, 6], <[usize]>::len);
        assert_eq!(kept, [0, 1, 2, 3, 4, 5, 6]);
        assert!(!changed);
    }

    #[test]
    fn a_call_past_the_droppable_ones_stays() {
        let (kept, _, changed) = dropped(10, &[], |steps: &[usize]| steps.len().saturating_sub(1));
        assert_eq!(kept, [9]);
        assert!(changed);
    }

    #[test]
    fn a_dropped_steps_wait_goes_to_the_step_after_it() {
        // (wait, id): only id 3 is needed, and only if it runs at least 60 after the start.
        let mut steps: Vec<(u32, u32)> = vec![(10, 0), (20, 1), (30, 2), (0, 3)];
        let changed = drop_steps(
            &mut steps,
            <[(u32, u32)]>::len,
            |next, dropped| next.0 += dropped.0,
            &mut |trial: &[(u32, u32)]| {
                Some(
                    trial.iter().any(|&(_, id)| id == 3)
                        && trial.iter().map(|&(wait, _)| wait).sum::<u32>() >= 60,
                )
            },
        );
        assert_eq!(changed, Some(true));
        assert_eq!(steps, [(60, 3)]);
    }

    /// A step of callee 0, no arguments, waiting `delay`.
    fn waiting(delay: (u64, u64)) -> Step {
        Step {
            call: Call {
                delay: (U256::from(delay.0), U256::from(delay.1)),
                ..Call::test(Vec::new())
            },
            callee: 0,
            args: Vec::new(),
        }
    }

    #[test]
    fn calls_take_the_lowest_sender_where_the_failure_allows() {
        let from = |sender: u8| Step {
            call: Call {
                sender: Address::with_last_byte(sender),
                ..waiting((0, 0)).call
            },
            ..waiting((0, 0))
        };
        // The failure needs the last call from 3.
        let mut steps = vec![from(2), from(1), from(3), from(3)];
        let changed = unify_senders(&mut steps, &mut |trial: &[Step]| {
            Some(
                trial
                    .last()
                    .is_some_and(|step| step.call.sender == Address::with_last_byte(3)),
            )
        });
        assert_eq!(changed, Some(true));
        let senders: Vec<u8> = steps.iter().map(|step| step.call.sender[19]).collect();
        assert_eq!(senders, [1, 1, 1, 3]);
        assert_eq!(
            unify_senders(&mut Vec::new(), &mut |_: &[Step]| Some(true)),
            Some(false)
        );
    }

    #[test]
    fn a_step_takes_a_dropped_steps_seconds_and_blocks() {
        let mut step = waiting((5, 1));
        wait_with(&mut step, &waiting((60, 7)));
        assert_eq!(step.call.delay, (U256::from(65u8), U256::from(8u8)));
    }

    #[test]
    fn a_sequence_tried_once_is_never_replayed_again() {
        let mut trials = Trials::new(3, None);
        let mut replays = 0;
        let mut fails = |trial: &[Step]| {
            replays += 1;
            trial.len() == 1
        };
        let (one, two) = ([waiting((1, 0))], [waiting((1, 0)), waiting((2, 0))]);
        assert_eq!(trials.fails(&one, &mut fails), Some(true));
        assert_eq!(trials.fails(&one, &mut fails), Some(true));
        assert_eq!(trials.fails(&two, &mut fails), Some(false));
        assert_eq!(trials.fails(&two, &mut fails), Some(false));
        assert_eq!(replays, 2);
    }

    #[test]
    fn no_replay_left_gives_no_answer() {
        let mut trials = Trials::new(1, None);
        let one = [waiting((1, 0))];
        assert_eq!(trials.fails(&one, &mut |_| true), Some(true));
        assert_eq!(trials.fails(&one, &mut |_| unreachable!()), None);
        assert_eq!(
            Trials::new(0, None).fails(&one, &mut |_| unreachable!()),
            None
        );
        // Nor once its time is up.
        let mut late = Trials::new(1, Some(Instant::now()));
        assert_eq!(late.fails(&one, &mut |_| unreachable!()), None);
    }

    /// Each pass ends at the first trial without an answer, and keeps what it did before it.
    #[test]
    fn a_pass_ends_once_no_replay_is_left() {
        let mut left = 1;
        let mut spent = |_: &[usize]| {
            let fewer = usize::checked_sub(left, 1)?;
            left = fewer;
            Some(true)
        };
        // Drops the first half of 16, and has no answer for the second.
        let mut steps: Vec<usize> = (0..16).collect();
        assert_eq!(
            drop_steps(&mut steps, <[usize]>::len, |_, _| {}, &mut spent),
            None
        );
        assert_eq!(steps, (8..16).collect::<Vec<_>>());

        let mut asked = 0;
        let mut never = |_: &[Step]| {
            asked += 1;
            None
        };
        let from = |sender: u8| Step {
            call: Call {
                sender: Address::with_last_byte(sender),
                ..waiting((0, 0)).call
            },
            ..waiting((0, 0))
        };
        let mut steps = vec![from(1), from(2), from(3)];
        assert_eq!(unify_senders(&mut steps, &mut never), None);
        let lowered = lower(&mut steps, 1, U256::from(9u8), &mut never, |step, _| {
            Some(step.clone())
        });
        assert_eq!(lowered, None);
        assert_eq!(asked, 2);
        assert_eq!(steps[1].call.sender, Address::with_last_byte(2));
    }

    #[test]
    fn an_empty_chain_is_left_empty() {
        assert_eq!(dropped(0, &[], <[usize]>::len), (Vec::new(), 0, false));
    }

    /// A full lineup refreshes after the minimum; a thin one waits in proportion, and an
    /// empty one as long as a lineup of one.
    #[test]
    fn a_thin_lineup_waits_longer_for_the_next() {
        let full = closest::MAX_OPEN;
        assert_eq!(refresh_after(full), REFRESH_CALLS);
        assert_eq!(refresh_after(full * 2), REFRESH_CALLS);
        assert_eq!(refresh_after(full / 4), REFRESH_CALLS * 4);
        assert_eq!(refresh_after(1), REFRESH_CALLS * full as u64);
        assert_eq!(refresh_after(0), refresh_after(1));
    }

    /// How often each of `picks`' states is drawn in `draws` draws from seed 1, once every
    /// state has been picked.
    fn drawn(picks: &mut Picks<u32>, draws: usize) -> Vec<usize> {
        let mut rng = Rng::new(1);
        let mut counts = vec![0; picks.len()];
        for _ in 0..draws {
            let (at, _) = picks.pick(&mut rng);
            counts[at] += 1;
        }
        counts
    }

    #[test]
    fn states_never_picked_come_first_oldest_first_and_each_pick_is_counted() {
        let mut picks = Picks::new(0);
        let mut rng = Rng::new(1);
        assert_eq!(picks.pick(&mut rng), (0, 0));
        let (a, b) = (1, 2);
        picks.add([a, b]);
        assert_eq!(picks.pick(&mut rng), (1, a));
        assert_eq!(picks.pick(&mut rng), (2, b));
        assert_eq!(picks.picked, [1, 1, 1]);
    }

    #[test]
    fn a_state_is_drawn_by_its_votes_over_its_picks() {
        // Equal counts: about equally often.
        let mut picks = Picks::new(0);
        picks.add([1]);
        picks.picked = vec![1, 1];
        picks.resum();
        let even = drawn(&mut picks, 1000);
        assert!(even[0].abs_diff(even[1]) < 100, "{even:?}");
        // Nine votes: (1 + 9) / (1 + picks) against 1 / (1 + picks). Picks grow with the draws,
        // so the counts settle near a ratio of sqrt(10), not 10.
        let mut picks = Picks::new(0);
        picks.add([1]);
        picks.picked = vec![1, 1];
        picks.vote(1);
        picks.votes[1] = 9;
        picks.resum();
        let voted = drawn(&mut picks, 1000);
        assert!(voted[1] > 2 * voted[0], "{voted:?}");
        // Picked 100 times already: drawn far less often than one picked once.
        let mut picks = Picks::new(0);
        picks.add([1]);
        picks.picked = vec![100, 1];
        picks.resum();
        let worn = drawn(&mut picks, 100);
        assert!(worn[1] > 3 * worn[0], "{worn:?}");
    }

    /// A rescore sets each state's rarity but the root's, and a rarer state is drawn more
    /// often, as its weight's factor; a removal takes its rarity out with it.
    #[test]
    fn a_rarer_state_is_drawn_more_often() {
        let one = Picks::<u32>::RARITY_ONE;
        let mut picks = Picks::new(0);
        picks.add([1, 2]);
        picks.picked = vec![1, 1, 1];
        picks.rescore(|state| if state == 2 { 8 * one } else { one / 8 });
        assert_eq!(picks.rarity, [one, one / 8, 8 * one]);
        // Picks grow with the draws, so the counts settle near the square roots of the rarities'
        // ratios, 8 to 1 to 1/8, not the ratios themselves.
        let counts = drawn(&mut picks, 1000);
        assert!(
            counts[2] > 2 * counts[0] && counts[0] > 2 * counts[1],
            "{counts:?}"
        );
        assert_eq!(picks.remove(1), Some(1));
        assert_eq!(picks.rarity, [one, 8 * one]);
    }

    #[test]
    fn a_vote_counts_for_the_state_given() {
        let mut picks = Picks::new(0);
        picks.add([1]);
        picks.vote(1);
        picks.vote(1);
        assert_eq!(picks.votes, [0, 2]);
    }

    #[test]
    fn a_payable_call_is_sent_its_senders_balance_at_most_and_in_chimera_mode_max_value() {
        let chimera = Chimera::default();
        let payable = Function::parse("function fill() external payable").unwrap();
        let plain = Function::parse("function plain() external").unwrap();
        let ether = U256::from(10u8).pow(U256::from(18u8));
        let lots = U256::from(1000u16) * ether;
        assert_eq!(sent_at_most(&payable, lots, None), lots);
        assert_eq!(
            sent_at_most(&payable, lots, Some(&chimera)),
            U256::from(100u8) * ether
        );
        assert_eq!(sent_at_most(&payable, ether, Some(&chimera)), ether);
        assert_eq!(sent_at_most(&plain, lots, None), U256::ZERO);
        assert_eq!(sent_at_most(&plain, lots, Some(&chimera)), U256::ZERO);
    }

    #[test]
    fn a_delay_is_none_half_the_time_and_else_as_its_link_allows() {
        let draws = |link| {
            let delays = Delays {
                time: 1000,
                blocks: 50,
                link,
            };
            let mut rng = Rng::new(5);
            (0..2000)
                .map(|_| {
                    let ((time, blocks), _) = delay(&mut rng, Some(delays), &[]);
                    (time.to::<u64>(), blocks.to::<u64>())
                })
                .collect::<Vec<_>>()
        };
        for link in [
            DelayLink::Independent,
            DelayLink::BothOrNeither,
            DelayLink::BlockWithinTime,
            DelayLink::BothFuzzers,
        ] {
            let drawn = draws(link);
            let both = matches!(link, DelayLink::BothOrNeither | DelayLink::BothFuzzers);
            let within = matches!(link, DelayLink::BlockWithinTime | DelayLink::BothFuzzers);
            // Half wait nothing; where a part may be 0, some of the rest do too.
            let none = drawn.iter().filter(|&&delay| delay == (0, 0)).count();
            assert!(none >= 900, "{link:?}: {none}");
            if both {
                assert!(none < 1100, "{link:?}: {none}");
            }
            assert!(
                drawn
                    .iter()
                    .all(|&(time, blocks)| time <= 1000 && blocks <= 50),
                "{link:?}"
            );
            assert!(drawn.contains(&(1000, 50)), "{link:?}");
            if both {
                assert!(drawn.contains(&(1, 1)), "{link:?}");
            }
            let one_alone = drawn
                .iter()
                .any(|&(time, blocks)| (time == 0) != (blocks == 0));
            assert_eq!(one_alone, !both, "{link:?}");
            let blocks_past_time = drawn.iter().any(|&(time, blocks)| blocks > time);
            assert_eq!(blocks_past_time, !within, "{link:?}");
        }
        let mut rng = Rng::new(5);
        assert_eq!(
            delay(&mut rng, None, &[U256::from(7u8)]),
            ((U256::ZERO, U256::ZERO), false)
        );
    }

    #[test]
    fn a_delay_takes_dictionary_words_within_its_range_and_says_so() {
        let delays = Delays {
            time: 1000,
            blocks: 50,
            link: DelayLink::Independent,
        };
        let words = [U256::from(7u8), U256::from(40u8), U256::from(5000u16)];
        let mut rng = Rng::new(9);
        let drawn: Vec<((u64, u64), bool)> = (0..2000)
            .map(|_| {
                let ((time, blocks), worded) = delay(&mut rng, Some(delays), &words);
                ((time.to::<u64>(), blocks.to::<u64>()), worded)
            })
            .collect();
        assert!(
            drawn
                .iter()
                .all(|&((time, blocks), _)| time <= 1000 && blocks <= 50)
        );
        let worded = drawn.iter().filter(|&&(_, worded)| worded).count();
        // Each part a quarter of the time a word when it waits at all, so about 2000 / 2 *
        // (1 - 3/4 * 3/4) = 437 calls.
        assert!((300..600).contains(&worded), "{worded}");
        for wanted in [(40, 7), (7, 40)] {
            assert!(
                drawn.iter().any(|&(delay, _)| delay == wanted),
                "{wanted:?}"
            );
        }
    }

    #[test]
    fn a_payable_call_sends_an_argument_half_the_time_or_a_word_within_its_most() {
        let uint = |x: u64| ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(x));
        let args = [
            ArgValue::Scalar(Scalar::Address, U256::from(77u8)),
            ArgValue::Tuple(vec![uint(1234), uint(5_000_000)]),
        ];
        let words = [
            U256::from(3u8),
            U256::from(999u16),
            U256::from(10_000_000u32),
        ];
        let most = U256::from(1_000_000u32);
        let mut rng = Rng::new(3);
        let drawn: Vec<(U256, Option<&str>)> = (0..4000)
            .map(|_| sent(&mut rng, most, &args, &words))
            .collect();
        assert!(drawn.iter().all(|&(value, _)| value <= most));
        let from = |source: &str| {
            drawn
                .iter()
                .filter(|&&(_, from)| from == Some(source))
                .map(|&(value, _)| value)
                .collect::<Vec<_>>()
        };
        // Only uint leaves, the one past `most` sent as `most`; never the address.
        let coupled = from("value-argument");
        assert!(
            coupled
                .iter()
                .all(|&value| value == U256::from(1234u16) || value == most),
            "{coupled:?}"
        );
        assert!(coupled.contains(&U256::from(1234u16)) && coupled.contains(&most));
        // COUPLED_PERCENT, 50% of 4000.
        assert!((1800..2200).contains(&coupled.len()), "{}", coupled.len());
        let worded = from("value-dictionary");
        assert!(
            worded
                .iter()
                .all(|&value| value == U256::from(3u8) || value == U256::from(999u16)),
            "{worded:?}"
        );
        // 25% of the other 50%: 500.
        assert!((400..600).contains(&worded.len()), "{}", worded.len());
        // A call that may be sent nothing is sent nothing.
        assert!((0..50).all(|_| sent(&mut rng, U256::ZERO, &args, &words) == (U256::ZERO, None)));
        // One with no uint argument and no word that fits takes the plain draw.
        let plain = (0..200)
            .map(|_| sent(&mut rng, most, &[], &[U256::MAX]))
            .all(|(value, from)| from.is_none() && value <= most);
        assert!(plain);
    }

    /// A campaign's settings with room for `max_states` picks.
    fn holding(max_states: usize) -> Settings {
        Settings {
            calls: 0,
            seed: 1,
            max_states,
            shrink_limit: 0,
            max_chain: MAX_CHAIN,
            timeout: None,
            max_tree_bytes: usize::MAX,
            unblock: 0,
            symbolic_worker: true,
            domains: None,
            jobs: 1,
        }
    }

    /// An empty world with a tree at its root.
    fn rooted() -> (Interp<'static, ()>, Tree) {
        let interp = Interp::new(
            World::default(),
            ouroboros_concrete::Block::default(),
            ouroboros_concrete::Config::default(),
            (),
        );
        let tree = Tree::new(&interp);
        (interp, tree)
    }

    #[test]
    fn a_state_the_worker_holds_outlasts_weaker_ones() {
        let (mut interp, mut tree) = rooted();
        let mut kept = Vec::new();
        for _ in 0..3 {
            kept.push(tree.keep(&interp));
            tree.load(&mut interp, State::ROOT);
        }
        let mut picks = Picks::new(State::ROOT);
        picks.add(kept.clone());
        let mut pickable = FixedBitSet::with_capacity(8);
        for state in &kept {
            pickable.insert(state.index());
        }
        let held = kept[1];
        bound(
            &mut tree,
            (&mut picks, &mut pickable),
            holding(1),
            (&[held], &mut Vec::new()),
        );
        assert_eq!(tree.state(held.index()), Some(held));
        assert!(pickable.contains(held.index()));
        for state in [kept[0], kept[2]] {
            assert_eq!(tree.state(state.index()), None);
        }
    }

    #[test]
    fn a_held_state_no_chain_starts_from_is_pruned_once_released() {
        let (mut interp, mut tree) = rooted();
        let parent = tree.keep(&interp);
        let child = tree.keep(&interp);
        tree.load(&mut interp, State::ROOT);
        let mut picks = Picks::new(State::ROOT);
        picks.add(vec![child]);
        let mut pickable = FixedBitSet::with_capacity(8);
        pickable.insert(child.index());
        let serial = tree.serial(parent).unwrap();
        let mut released = vec![(parent, serial)];
        bound(
            &mut tree,
            (&mut picks, &mut pickable),
            holding(1),
            (&[parent], &mut released),
        );
        assert_eq!(tree.state(child.index()), None);
        assert_eq!(tree.state(parent.index()), Some(parent));
        assert_eq!(released, [(parent, serial)]);
        bound(
            &mut tree,
            (&mut picks, &mut pickable),
            holding(1),
            (&[], &mut released),
        );
        assert_eq!(tree.state(parent.index()), None);
        assert_eq!(released, Vec::new());
    }

    /// Chains can keep states faster than they are picked, so the ones no chain has started from
    /// yet count against the limits and leave like any other; the loaded state can't leave.
    #[test]
    fn states_never_picked_leave_a_tree_over_its_budget() {
        let (mut interp, mut tree) = rooted();
        let mut picks = Picks::new(State::ROOT);
        let mut pickable = FixedBitSet::with_capacity(128);
        let root_bytes = tree.bytes();
        let mut settings = holding(1_000);
        for at in 0..100 {
            tree.load(&mut interp, State::ROOT);
            let state = tree.keep(&interp);
            if at == 0 {
                settings.max_tree_bytes = root_bytes + 4 * (tree.bytes() - root_bytes);
            }
            pickable.insert(state.index());
            picks.add([state]);
            bound(
                &mut tree,
                (&mut picks, &mut pickable),
                settings,
                (&[], &mut Vec::new()),
            );
            assert!(tree.bytes() <= settings.max_tree_bytes);
            assert_eq!(tree.state(state.index()), Some(state));
        }
        assert_eq!((picks.len(), tree.len()), (5, 5));
    }

    #[test]
    fn a_chimera_files_limits_and_seed_apply_where_no_flag_was_given() {
        let settings = Settings {
            calls: 50_000,
            seed: 9,
            max_states: 10,
            shrink_limit: 5_000,
            max_chain: MAX_CHAIN,
            timeout: None,
            max_tree_bytes: usize::MAX,
            unblock: 0,
            symbolic_worker: false,
            domains: None,
            jobs: 1,
        };
        let chimera = Chimera {
            test_limit: Some(100),
            shrink_limit: Some(7),
            seed: Some(3),
            ..Chimera::default()
        };
        let none = BTreeSet::new();
        let from_file = settings.with_chimera(&chimera, &none);
        assert_eq!(
            (
                from_file.calls,
                from_file.seed,
                from_file.shrink_limit,
                from_file.max_states
            ),
            (100, 3, 7, 10)
        );
        let given: BTreeSet<String> = ["--calls", "--seed", "--shrink-limit"]
            .map(String::from)
            .into();
        let flags = settings.with_chimera(&chimera, &given);
        assert_eq!(
            (flags.calls, flags.seed, flags.shrink_limit),
            (50_000, 9, 5_000)
        );
        // A file that sets none leaves the defaults.
        let unset = settings.with_chimera(&Chimera::default(), &none);
        assert_eq!(
            (unset.calls, unset.seed, unset.shrink_limit),
            (50_000, 9, 5_000)
        );
    }

    #[test]
    fn a_run_given_no_seed_starts_a_campaign_per_cpu_but_one() {
        let settings = Settings {
            calls: 50_000,
            seed: 9,
            max_states: 10,
            shrink_limit: 5_000,
            max_chain: MAX_CHAIN,
            timeout: None,
            max_tree_bytes: usize::MAX,
            unblock: 0,
            symbolic_worker: false,
            domains: None,
            jobs: 1,
        };
        let flags = |flags: &[&str]| flags.iter().copied().map(String::from).collect();
        let jobs = |given: &BTreeSet<String>, chimera: Option<&Chimera>, cpus: usize| {
            settings
                .with_default_jobs(given, chimera, NonZeroUsize::new(cpus))
                .jobs
        };
        let none = BTreeSet::new();
        assert_eq!(jobs(&none, None, 8), 7);
        // One CPU, or none known, still runs one.
        assert_eq!(jobs(&none, None, 1), 1);
        assert_eq!(jobs(&none, None, 0), 1);
        // A seed from the command line or the file keeps the run repeatable.
        assert_eq!(jobs(&flags(&["--seed"]), None, 8), 1);
        let seeded = Chimera {
            seed: Some(3),
            ..Chimera::default()
        };
        assert_eq!(jobs(&none, Some(&seeded), 8), 1);
        assert_eq!(jobs(&none, Some(&Chimera::default()), 8), 7);
        // `--jobs` wins over both.
        let given = Settings {
            jobs: 3,
            ..settings
        };
        let three = |flags: &BTreeSet<String>| {
            given
                .with_default_jobs(flags, None, NonZeroUsize::new(8))
                .jobs
        };
        assert_eq!(three(&flags(&["--jobs"])), 3);
        assert_eq!(three(&flags(&["--jobs", "--seed"])), 3);
    }

    #[test]
    fn a_chain_is_long_or_one_to_five_calls_and_never_past_its_cap() {
        let settings = Settings {
            calls: 0,
            seed: 1,
            max_states: 1000,
            shrink_limit: 0,
            max_chain: MAX_CHAIN,
            timeout: None,
            max_tree_bytes: usize::MAX,
            unblock: 0,
            symbolic_worker: false,
            domains: None,
            jobs: 1,
        };
        let lengths = |settings: Settings| {
            let mut rng = Rng::new(1);
            let mut seen = BTreeSet::new();
            for _ in 0..1000 {
                seen.insert(chain_length(&mut rng, 1, settings, LONG_PERCENT));
            }
            seen.into_iter().collect::<Vec<_>>()
        };
        let mut rng = Rng::new(1);
        let drawn: Vec<usize> = (0..10_000)
            .map(|_| chain_length(&mut rng, 1, settings, LONG_PERCENT))
            .collect();
        let long = drawn.iter().filter(|&&length| length > SHORT_CHAIN).count();
        // 60% of chains are long, and 95 of every 100 of those pass `SHORT_CHAIN`: 5,700 expected.
        assert!((5_500..5_900).contains(&long), "{long} long chains");
        assert_eq!(drawn.iter().max(), Some(&MAX_CHAIN));
        assert!((1..=SHORT_CHAIN).all(|length| drawn.contains(&length)));
        assert_eq!(
            lengths(Settings {
                max_chain: 2,
                ..settings
            }),
            [1, 2]
        );
        assert_eq!(
            lengths(Settings {
                max_chain: 1,
                ..settings
            }),
            [1]
        );
    }

    #[test]
    fn a_chimera_sequence_length_caps_chains_and_a_longer_one_changes_nothing() {
        let settings = Settings {
            calls: 0,
            seed: 1,
            max_states: 1000,
            shrink_limit: 0,
            max_chain: MAX_CHAIN,
            timeout: None,
            max_tree_bytes: usize::MAX,
            unblock: 0,
            symbolic_worker: false,
            domains: None,
            jobs: 1,
        };
        let capped = |seq_len| {
            let chimera = Chimera {
                seq_len,
                ..Chimera::default()
            };
            settings.with_chimera(&chimera, &BTreeSet::new()).max_chain
        };
        assert_eq!(capped(None), MAX_CHAIN);
        assert_eq!(capped(Some(1)), 1);
        assert_eq!(capped(Some(2)), 2);
        assert_eq!(capped(Some(200)), MAX_CHAIN);
        assert_eq!(capped(Some(u64::MAX)), MAX_CHAIN);
    }

    #[test]
    fn the_weakest_state_is_the_one_of_least_weight_never_the_root() {
        let mut picks = Picks::new(0u32);
        picks.add([1, 2, 3]);
        let mut rng = Rng::new(1);
        for _ in 0..4 {
            picks.pick(&mut rng);
        }
        picks.vote(2);
        picks.add([4]);
        // 1 and 3 weigh (1 + 0) / (1 + 1); 2 weighs (1 + 1) / (1 + 1), and 4, never picked, 1.
        assert_eq!(picks.weakest(|_| true), Some(1));
        assert_eq!(picks.weakest(|state| state != 1), Some(3));
        assert_eq!(picks.weakest(|state| state == 4 || state == 2), Some(2));
        assert_eq!(picks.weakest(|state| state == 4 || state == 0), Some(4));
        assert_eq!(picks.weakest(|state| state == 0), None);
    }

    #[test]
    fn a_state_removed_leaves_the_rest_in_order_and_the_unpicked_next() {
        let mut picks = Picks::new(0u32);
        picks.add([1, 2, 3]);
        let mut rng = Rng::new(1);
        picks.pick(&mut rng);
        picks.pick(&mut rng);
        assert_eq!(picks.remove(1), Some(1));
        assert_eq!(picks.remove(5), None);
        assert_eq!(picks.states, [0, 2, 3]);
        assert_eq!(picks.pick(&mut rng).1, 2);
        assert_eq!(picks.pick(&mut rng).1, 3);
    }

    /// The index the linear draw this sum tree replaced gives: the first whose running total
    /// passes a draw below the total.
    fn linear_draw(picks: &Picks<u32>, rng: &mut Rng) -> usize {
        let weights: Vec<u64> = (0..picks.len()).map(|at| picks.weight_at(at)).collect();
        let total: u64 = weights.iter().sum();
        let mut draw = rng.next_u64() % total.max(1);
        weights
            .iter()
            .position(|&w| {
                let here = draw < w;
                draw = draw.saturating_sub(w);
                here
            })
            .unwrap_or(0)
    }

    #[test]
    fn a_draw_picks_what_the_linear_draw_picked_through_adds_votes_and_removals() {
        let mut picks = Picks::new(0u32);
        let mut ops = Rng::new(7);
        let mut rng = Rng::new(1);
        let mut next = 1u32;
        for _ in 0..5_000 {
            match ops.below(10) {
                0 | 1 => {
                    picks.add([next, next + 1]);
                    next += 2;
                }
                2 => picks.vote(ops.below(picks.len())),
                3 if picks.len() > 2 => {
                    picks.remove(1 + ops.below(picks.len() - 1));
                }
                _ => {
                    if picks.fresh >= picks.len() {
                        let want = linear_draw(&picks, &mut rng.clone());
                        assert_eq!(picks.pick(&mut rng).0, want);
                    } else {
                        picks.pick(&mut rng);
                    }
                }
            }
            assert_eq!(
                picks.sums.total(),
                (0..picks.len()).map(|at| picks.weight_at(at)).sum::<u64>()
            );
        }
    }

    #[test]
    fn sums_find_the_first_running_total_above_a_draw() {
        let sums = Sums::new([3, 0, 5, 1, 0, 0, 2]);
        let firsts: Vec<_> = (0..12).map(|draw| sums.find(draw)).collect();
        let want = [0, 0, 0, 2, 2, 2, 2, 2, 3, 6, 6, 7];
        let want: Vec<_> = want.iter().map(|&at| (at < 7).then_some(at)).collect();
        assert_eq!(firsts, want);
        assert_eq!(Sums::new([]).find(0), None);
    }

    #[test]
    fn a_donor_is_drawn_by_weight_and_counts_as_no_pick() {
        let mut picks = Picks::new(0);
        picks.add([1]);
        let mut rng = Rng::new(1);
        assert_eq!(picks.pick(&mut rng), (0, 0));
        assert_eq!(picks.pick(&mut rng), (1, 1));
        picks.votes[1] = 9;
        picks.resum();
        let mut counts = [0usize; 2];
        for _ in 0..2000 {
            counts[usize::try_from(picks.draw(&mut rng)).unwrap()] += 1;
        }
        // Weights (1 + 9) / 2 against 1 / 2, which stay put: no draw is counted.
        assert_eq!(picks.picked, [1, 1]);
        assert!(counts[1] > 7 * counts[0], "{counts:?}");
        // A state never picked stays next for a pick.
        picks.add([2]);
        picks.draw(&mut rng);
        assert_eq!(picks.pick(&mut rng), (2, 2));
    }

    #[test]
    fn a_call_made_again_keeps_its_sender_args_and_delay_and_sends_what_the_state_allows() {
        let uint = Scalar::Uint(Width::WORD);
        let args = vec![
            ArgValue::Scalar(uint, U256::from(7)),
            ArgValue::Scalar(uint, U256::from(9)),
        ];
        let step = Step {
            call: Call {
                sender: SENDER,
                value: U256::from(100),
                delay: (U256::from(3), U256::from(1)),
                to: Some(TEST_CONTRACT),
                calldata: Vec::new(),
                reverts: false,
            },
            callee: 0,
            args: args.clone(),
        };
        assert_eq!(
            again(&step, U256::MAX, None),
            (args.clone(), U256::from(100), step.call.delay)
        );
        assert_eq!(again(&step, U256::from(40), None).1, U256::from(40));
        // Mutated: one argument changed, the other as it was.
        let types = [Type::Scalar(uint), Type::Scalar(uint)];
        let domain = Domain::new(Vec::new());
        let mut rng = Rng::new(1);
        for _ in 0..50 {
            let (mutated, value, delay) =
                again(&step, U256::MAX, Some((&types, &domain, &mut rng)));
            let changed = mutated.iter().zip(&args).filter(|(a, b)| a != b).count();
            assert!(changed <= 1, "{mutated:?}");
            assert_eq!((value, delay), (U256::from(100), step.call.delay));
        }
        let changed = (0..50)
            .filter(|_| again(&step, U256::MAX, Some((&types, &domain, &mut rng))).0 != args)
            .count();
        assert!(changed > 25, "{changed}");
    }

    /// A changed argument the value equalled takes the value with it, capped by what the
    /// state allows; a value no argument equalled, or none, stays.
    #[test]
    fn a_mutated_argument_the_value_equalled_takes_the_value_with_it() {
        let uint = Scalar::Uint(Width::WORD);
        let types = [Type::Scalar(uint)];
        let domain = Domain::new(Vec::new());
        let step = |value: u64| Step {
            call: Call {
                sender: SENDER,
                value: U256::from(value),
                delay: (U256::ZERO, U256::ZERO),
                to: Some(TEST_CONTRACT),
                calldata: Vec::new(),
                reverts: false,
            },
            callee: 0,
            args: vec![ArgValue::Scalar(uint, U256::from(1000))],
        };
        let mut rng = Rng::new(3);
        let mut moved = 0;
        for _ in 0..50 {
            let (args, value, _) = again(&step(1000), U256::MAX, Some((&types, &domain, &mut rng)));
            let [ArgValue::Scalar(_, leaf)] = args[..] else {
                panic!("{args:?}");
            };
            assert_eq!(value, leaf);
            moved += usize::from(leaf != U256::from(1000));
            let (args, value, _) = again(
                &step(1000),
                U256::from(500),
                Some((&types, &domain, &mut rng)),
            );
            let [ArgValue::Scalar(_, leaf)] = args[..] else {
                panic!("{args:?}");
            };
            assert_eq!(value, leaf.min(U256::from(500)));
            for unmatched in [0, 7] {
                let (_, value, _) = again(
                    &step(unmatched),
                    U256::MAX,
                    Some((&types, &domain, &mut rng)),
                );
                assert_eq!(value, U256::from(unmatched));
            }
        }
        assert!(moved > 25, "{moved}");
    }

    #[test]
    fn a_roll_makes_a_drawn_states_call_again_or_this_states_mutated_or_a_fresh_one() {
        // State 1 is the draw from seed 1: weight 1001 / 2 against the root's 1 / 100.
        let mut picks = Picks::new(0);
        picks.add([1]);
        picks.picked = vec![99, 1];
        picks.votes[1] = 1000;
        picks.fresh = 2;
        picks.resum();
        let rng = Rng::new(1);
        let loaded = 7;
        let at = |roll| donor(roll, &picks, loaded, &mut rng.clone());
        let mutated = TRANSPLANT_PERCENT;
        let repeat = mutated + MUTATED_PERCENT;
        let fresh = repeat + REPEAT_PERCENT;
        for roll in [0, mutated - 1] {
            assert_eq!(at(roll), (Some(1), "transplant", false));
        }
        for roll in [mutated, repeat - 1] {
            assert_eq!(at(roll), (Some(1), "mutated", true));
        }
        for roll in [repeat, fresh - 1] {
            assert_eq!(at(roll), (Some(loaded), "repeat", true));
        }
        for roll in [fresh, 99] {
            assert_eq!(at(roll), (None, "call", false));
        }
    }

    #[test]
    fn a_state_word_is_a_slot_value_or_key_of_the_targets_storage_set_in_one_leaf() {
        let uint = Scalar::Uint(Width::WORD);
        let args = vec![
            ArgValue::Scalar(uint, U256::ZERO),
            ArgValue::Scalar(uint, U256::ZERO),
        ];
        let target = Address::repeat_byte(1);
        let mut world = World::default();
        let mut rng = Rng::new(1);
        // No account, then an empty storage, then no leaf: nothing to set.
        assert_eq!(state_word(&world, target, &args, &mut rng), None);
        let mut account = Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)));
        world.accounts.insert(target, account.clone());
        assert_eq!(state_word(&world, target, &args, &mut rng), None);
        account.storage.insert(U256::from(5), U256::from(500));
        account.storage.insert(U256::from(6), U256::from(600));
        world.accounts.insert(target, account);
        assert_eq!(state_word(&world, target, &[], &mut rng), None);
        let mut seen = BTreeSet::new();
        for _ in 0..400 {
            let set = state_word(&world, target, &args, &mut rng).unwrap();
            let changed: Vec<(usize, &ArgValue<U256>)> = set
                .iter()
                .zip(&args)
                .enumerate()
                .filter_map(|(at, (new, old))| (new != old).then_some((at, new)))
                .collect();
            let [(at, &ArgValue::Scalar(_, word))] = changed[..] else {
                panic!("{set:?}");
            };
            seen.insert((at, word));
        }
        // Each word in each leaf.
        let want: BTreeSet<(usize, U256)> = [0, 1]
            .into_iter()
            .flat_map(|at| [5, 6, 500, 600].map(|word| (at, U256::from(word))))
            .collect();
        assert_eq!(seen, want);
    }

    #[test]
    fn a_state_word_comes_from_the_target_or_any_other_account_with_storage() {
        let uint = Scalar::Uint(Width::WORD);
        let args = vec![ArgValue::Scalar(uint, U256::ZERO)];
        let target = Address::repeat_byte(1);
        let mut world = World::default();
        let empty = Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)));
        let mut other = empty.clone();
        other.storage.insert(U256::from(7), U256::from(700));
        world.accounts.insert(target, empty.clone());
        world.accounts.insert(Address::repeat_byte(2), other);
        world.accounts.insert(Address::repeat_byte(3), empty);
        let mut rng = Rng::new(1);
        let mut draw = |world: &World| {
            let mut seen = BTreeSet::new();
            let mut set = 0;
            for _ in 0..400 {
                match state_word(world, target, &args, &mut rng).as_deref() {
                    Some([ArgValue::Scalar(_, word)]) => {
                        set += 1;
                        seen.insert(Some(*word));
                    }
                    None => {
                        seen.insert(None);
                    }
                    Some(set) => panic!("{set:?}"),
                }
            }
            (seen, set)
        };
        // The target holds nothing: half the draws take the other account's storage, never
        // the empty third's, so about 200 of 400 set a word.
        let want: BTreeSet<_> = [None, Some(U256::from(7)), Some(U256::from(700))].into();
        let (seen, set) = draw(&world);
        assert_eq!(seen, want);
        assert!((160..240).contains(&set), "{set} set");
        if let Some(account) = world.accounts.get_mut(&target) {
            account.storage.insert(U256::from(5), U256::from(500));
        }
        let want: BTreeSet<_> = [7, 700, 5, 500].map(|word| Some(U256::from(word))).into();
        assert_eq!(draw(&world), (want, 400));
    }

    #[test]
    fn a_comparison_with_a_leafs_value_hints_the_other_operand_for_that_leaf() {
        let uint = Scalar::Uint(Width::WORD);
        let word = U256::from;
        let args = vec![
            ArgValue::Scalar(uint, word(7)),
            ArgValue::Array {
                dynamic: true,
                items: vec![ArgValue::Scalar(uint, word(9))],
            },
        ];
        // Either side, each hint once, an operand that matches no leaf or a comparison of a
        // word with itself giving none.
        let compares = [
            (word(7), word(42)),
            (word(100), word(9)),
            (word(7), word(42)),
            (word(1), word(2)),
            (word(7), word(7)),
        ];
        assert_eq!(hints(&args, &compares), [(0, word(42)), (1, word(100))]);
        assert_eq!(hints(&args, &[]), []);
        let many: Vec<_> = (0..20).map(|n| (word(7), word(1000 + n))).collect();
        assert_eq!(hints(&args, &many).len(), MAX_HINTS);
        let many: Vec<(U256, U256)> = (0..20).map(|n| (word(7), word(1000 + n))).collect();
        assert_eq!(hints(&args, &many).len(), MAX_HINTS);
    }
}
