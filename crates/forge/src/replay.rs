//! Replays a counterexample on ouroboros's concrete interpreter, with the engine's semantics
//! where they differ from forge's ([`Semantics::Engine`]): the deployment and `setUp()` as
//! [`setup::deploy`] runs them, then the calls of the sequence, with the values the path's
//! cheats returned handed back in the order the path asked for them. A counterexample is
//! reported only when the interpreter fails the same way.

use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;
use std::slice;
use std::sync::Arc;

use alloy_primitives::{Address, U256, U512};
use ouroboros_concrete::setup::{self, Deployment, SetUpError};
use ouroboros_concrete::{
    ArtifactCode, Cmp, Config, Divergence, Executing, Generated, Halt, HostCheat, Interp, Outcome,
    PathValue, Recorder, Semantics, State, TRANSLATE_AFTER, To, Tree, Tx, TxLists, Unsupported,
};
use ouroboros_evm::Hardfork;
use ouroboros_evm::forge_env::{CHEATCODES, GAS_LIMIT, SENDER, StartBlock, TEST_CONTRACT};
use ouroboros_expr::{BinOp, evm};

use crate::artifacts::Index;
use crate::env::Vars;
use crate::natspec::PanicCodes;
use crate::repro::Form;
use crate::runner::PANIC;

/// What an svm `create*` cheat returned on the path, in the order the path called them.
#[derive(Clone, Debug)]
pub enum Created {
    /// The variable's value, before any extension.
    Word(U256),
    /// `createBytes`'s byte array.
    Bytes(ouroboros_expr::ArrayValue),
    /// The calldata `createCalldata` picked.
    Calldata(Vec<u8>),
    /// The calldata `executeFromHere` called the contract that ran it with, or `None` if it
    /// returned at once.
    Reentry(Option<Vec<u8>>),
    /// The storage `enableSymbolicStorage` gave an account, but for the slots in `kept`,
    /// which the path had written and which keep their values.
    Storage {
        array: ouroboros_expr::ArrayValue,
        kept: BTreeSet<U256>,
    },
    /// The value `setArbitraryStorage` generated for `address`'s `slot` under the path's
    /// `epoch`th mark. The replay looks these up rather than taking them in order.
    ArbitraryStorage {
        address: Address,
        slot: U256,
        epoch: u32,
        value: U256,
    },
}

/// How the path failed, which the replay must reproduce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// A `vm.assert*` cheat failed.
    Assertion,
    /// The test reverted with `Panic(code)`.
    Panic(U256),
    /// A call below the test's own reverted with `Panic(code)`.
    NestedPanic(U256),
    /// DSTest's `failed` flag was set.
    DsTest,
    /// The test reverted because an `expectRevert` or `expectEmit` was unmet.
    Unmet,
    /// A property ended other than by returning `true`: it returned `false`, reverted or
    /// halted otherwise.
    Untrue,
    /// An Echidna `revert_` property didn't revert.
    Unreverted,
}

/// One transaction after `setUp()`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Call {
    pub sender: Address,
    /// The value sent, which the sender must hold.
    pub value: U256,
    /// How many seconds and blocks the chain moves on by before the call.
    pub delay: (U256, U256),
    /// `None` for the test contract.
    pub to: Option<Address>,
    pub calldata: Vec<u8>,
    /// Whether its path reverted: forge keeps what a reverted call's cheats set, so a
    /// sequence may pass through one.
    pub reverts: bool,
}

impl Call {
    /// A call of the test contract from forge's sender.
    pub fn test(calldata: Vec<u8>) -> Self {
        Self {
            sender: SENDER,
            value: U256::ZERO,
            delay: (U256::ZERO, U256::ZERO),
            to: None,
            calldata,
            reverts: false,
        }
    }
}

/// The transactions to replay.
#[derive(Clone)]
pub struct Inputs<'a> {
    pub initcode: Vec<u8>,
    pub set_up: Option<[u8; 4]>,
    /// The calls after `setUp()`, the last of them the one that fails. Each before it must
    /// succeed, as the path's did. None moves its sender's nonce, as in forge's invariant
    /// runs and the engine.
    pub calls: Vec<Call>,
    /// The balances accounts are given once the test contract is deployed, before
    /// `setUp()`, as the engine gives them.
    pub balances: Vec<(Address, U256)>,
    /// Whether the world is a Chimera tester's, with the fuzzers' system accounts rather
    /// than forge's: no CREATE2 deployer.
    pub chimera: bool,
    /// The block the deployment starts in.
    pub start: StartBlock,
    /// In Chimera mode, what Echidna's `deployContracts` runs before the tester, as the
    /// runner's `chimera_installs` gives it, from `deployer`.
    pub installs: Vec<(Address, Vec<u8>)>,
    pub deployer: Address,
    /// What the path's cheats gave it, in order; `None` for a fuzzer's calls, which follow no
    /// path.
    pub created: Option<Vec<Created>>,
    pub index: &'a Index,
    /// What `vm.env*` reads.
    pub env: &'a Vars,
    /// forge's `isolate`, as [`ouroboros_evm::Config::isolate`] runs it.
    pub isolate: bool,
    /// The fork the engine ran, [`ouroboros_evm::Config::hardfork`].
    pub hardfork: Hardfork,
    /// [`ouroboros_evm::Config::code_size_limit`], forge's `code_size_limit`.
    pub code_size_limit: usize,
    /// [`ouroboros_evm::Config::memory_limit`]: forge's `memory_limit` where that is below
    /// [`MEMORY_LIMIT`](ouroboros_evm::forge_env::MEMORY_LIMIT), which gas enforces without it.
    pub memory_limit: usize,
    /// The chain state the run forked from, which the replay reads too.
    pub fork: Option<Arc<ouroboros_fork::Fork>>,
}

/// Why the replay didn't confirm the failure.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Disagreement {
    #[error("{0} in the replay")]
    Setup(String),
    #[error("the replay doesn't fail the test: {0}")]
    NoFailure(String),
    #[error("the replay needs a cheat it doesn't run: {0}")]
    Unsupported(String),
    #[error("a vm.assume doesn't hold in the replay")]
    Assumption,
    /// The path's value for a `vm.random*` call is one forge's cheat can't return.
    #[error("vm.{0} returns a value forge can't: {1}")]
    Random(&'static str, U256),
    /// A call before the last one didn't end as its path did: it succeeded where the path
    /// reverted, or the other way round.
    #[error("call {index} of the sequence doesn't end in the replay as its path did: {reason}")]
    Sequence { index: usize, reason: String },
    /// The replay's `setArbitraryStorage` generates a value where the path didn't: the
    /// engine's warm slots and the replay's disagree.
    #[error(
        "the replay generates a setArbitraryStorage value the path didn't: {address} slot {slot} under mark {epoch}"
    )]
    ArbitraryNotGenerated {
        address: Address,
        slot: U256,
        epoch: u32,
    },
    /// The replay left the path before it failed, seen by a cheat call the path didn't make.
    #[error("the replay takes another path: {0}")]
    Diverged(String),
    /// The fork couldn't give a value the replay read.
    #[error("a fork fetch failed in the replay: {0}")]
    Fork(ouroboros_fork::FetchError),
    /// Code ran out of gas in the replay before it disagreed. The engine charges no gas, so
    /// no path of its runs out: the replay left the path there, whatever it did after.
    #[error(
        "{address}'s code runs out of gas in the replay, which the symbolic run doesn't charge; then {then}"
    )]
    OutOfGas {
        address: Address,
        then: Box<Disagreement>,
    },
}

/// ds-test's `failed` slot in the cheatcode account.
pub fn failed_slot() -> U256 {
    let mut slot = [0u8; 32];
    slot[..6].copy_from_slice(b"failed");
    U256::from_be_bytes(slot)
}

/// The deployment `inputs` describe, with the run's cheats: `vm.env*` and the artifacts'
/// creation code.
fn deployment<'d, 'a>(inputs: &'d Inputs<'a>) -> Deployment<'d, 'a> {
    let (index, env) = (inputs.index, inputs.env);
    let host: Rc<HostCheat<'a>> =
        Rc::new(move |selector, args| crate::env::host_cheat(env, index.root(), selector, args));
    let artifacts: Rc<ArtifactCode<'a>> = Rc::new(move |id| index.creation_code(id));
    Deployment {
        initcode: &inputs.initcode,
        libraries: index.libraries(),
        chimera: inputs.chimera,
        start: inputs.start,
        installs: &inputs.installs,
        deployer: inputs.deployer,
        balances: &inputs.balances,
        set_up: inputs.set_up.is_some(),
        host: Some(host),
        artifacts: Some(artifacts),
    }
}

/// The interpreter at genesis that [`deploy`] deploys `inputs`' test contract in, with the
/// engine's semantics and the run's settings, recording into `rec`.
pub fn start<'a, R: Recorder>(inputs: &Inputs<'a>, rec: R) -> Interp<'a, R> {
    let config = Config {
        memory_limit: inputs.memory_limit,
        hardfork: inputs.hardfork,
        code_size_limit: inputs.code_size_limit,
        cheatcodes: true,
        isolate: inputs.isolate,
        semantics: Semantics::Engine,
        // forge's EVM has no such limit, and gas bounds the jumps a transaction makes.
        jump_limit: u64::MAX,
        translate_after: TRANSLATE_AFTER,
        ..Config::default()
    };
    let mut interp = setup::start(&deployment(inputs), config, rec);
    if let Some(fork) = &inputs.fork {
        interp.set_fork(Arc::clone(fork));
    }
    interp
}

/// Deploys `inputs`' test contract in `interp`, from [`start`], and runs its `setUp()`, as
/// the engine's `set_up` does.
pub fn deploy<R: Recorder>(
    interp: &mut Interp<'_, R>,
    inputs: &Inputs<'_>,
) -> Result<(), Disagreement> {
    setup::deploy(interp, &deployment(inputs)).map_err(set_up_failed)
}

/// An `ADD`, `SUB` or `MUL` that wraps: the code and pc it is at, and whether as signed
/// words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapAt {
    pub code: Address,
    pub pc: u32,
    pub signed: bool,
}

/// Replays `inputs`, whose last call must return having wrapped as `at` says, in a frame
/// that returned and whose callers all did: a frame that failed undid what it computed.
pub fn replay_wrap(mut inputs: Inputs<'_>, at: WrapAt) -> Result<(), Disagreement> {
    let mut interp = start(&inputs, WrapWatch::new(at));
    follow(&mut interp, inputs.created.take());
    let replayed = deploy(&mut interp, &inputs).and_then(|()| {
        let Some((last, before)) = inputs.calls.split_last() else {
            return Err(Disagreement::Setup(String::from("no call to replay")));
        };
        for (index, call) in before.iter().enumerate() {
            let outcome = run_call(&mut interp, call)?;
            if succeeded(&outcome) == call.reverts || outcome == Outcome::AssertionFailed {
                return Err(Disagreement::Sequence {
                    index,
                    reason: describe(&outcome),
                });
            }
        }
        interp.rec = WrapWatch::new(at);
        let outcome = run_call(&mut interp, last)?;
        if !succeeded(&outcome) {
            return Err(Disagreement::NoFailure(describe(&outcome)));
        }
        if !interp.rec.kept {
            return Err(Disagreement::NoFailure(format!(
                "the call returns, but nothing at pc {:#x} of {} wraps",
                at.pc, at.code
            )));
        }
        Ok(())
    });
    replayed.map_err(|disagreement| gas_first(interp.out_of_gas, disagreement))
}

/// Whether the instruction [`WrapAt`] names wrapped in a frame that returned, as each frame
/// ends.
struct WrapWatch {
    at: WrapAt,
    /// Each running frame's code, and whether the instruction wrapped in it or a frame it
    /// called that returned.
    frames: Vec<(Address, bool)>,
    /// Whether it wrapped in a transaction's frame that returned.
    kept: bool,
}

impl WrapWatch {
    fn new(at: WrapAt) -> Self {
        Self {
            at,
            frames: Vec::new(),
            kept: false,
        }
    }
}

impl Recorder for WrapWatch {
    const ON: bool = true;
    const COMPARE: bool = false;
    const STEP: bool = true;

    fn branch(&mut self, _: Address, _: u32, _: bool) {}

    fn storage(&mut self, _: Address, _: U256, _: bool) {}

    fn hash(&mut self, _: Address, _: &[u8], _: U256) {}

    fn enter(&mut self, code_address: Address) {
        self.frames.push((code_address, false));
    }

    fn enter_init(&mut self, address: Address) {
        self.frames.push((address, false));
    }

    fn exit(&mut self, success: bool) {
        let Some((_, wrapped)) = self.frames.pop() else {
            return;
        };
        if !(success && wrapped) {
            return;
        }
        match self.frames.last_mut() {
            Some((_, caller)) => *caller = true,
            None => self.kept = true,
        }
    }

    fn jump(&mut self, _: Address, _: u32, _: u32) {}

    fn sstore(&mut self, _: Address, _: u32, _: U256, _: U256, _: U256) {}

    fn compare(&mut self, _: Option<(Address, u32)>, _: Cmp, _: U256, _: U256) {}

    fn step(&mut self, executing: &Executing<'_>) {
        let Some((code, wrapped)) = self.frames.last_mut() else {
            return;
        };
        if executing.fused || *code != self.at.code || executing.pc != self.at.pc {
            return;
        }
        let op = match usize::try_from(executing.pc)
            .ok()
            .and_then(|pc| executing.code.get(pc))
        {
            Some(0x01) => BinOp::Add,
            Some(0x02) => BinOp::Mul,
            Some(0x03) => BinOp::Sub,
            Some(_) | None => return,
        };
        let [.., b, a] = *executing.stack else {
            return;
        };
        let (op, a, b) = match (op, evm::negated_addend(b), evm::negated_addend(a)) {
            (BinOp::Add, Some(k), _) => (BinOp::Sub, a, k),
            (BinOp::Add, None, Some(k)) => (BinOp::Sub, b, k),
            (op, ..) => (op, a, b),
        };
        *wrapped |= evm::wraps(self.at.signed, op, a, b);
    }
}

/// Replays `inputs`, which must fail as `failure` says.
pub fn replay(mut inputs: Inputs<'_>, failure: Failure) -> Result<(), Disagreement> {
    let mut interp = start(&inputs, ());
    follow(&mut interp, inputs.created.take());
    deploy(&mut interp, &inputs)
        .and_then(|()| sequence(&mut interp, &inputs.calls, failure, |_| {}))
        .map_err(|disagreement| gas_first(interp.out_of_gas, disagreement))
}

/// `disagreement`, behind the code that ran out of gas before it, if any did. A cheat the
/// replay doesn't run or a fork fetch that failed stands alone: gas didn't cause it.
fn gas_first(out_of_gas: Option<Address>, disagreement: Disagreement) -> Disagreement {
    let Some(address) = out_of_gas else {
        return disagreement;
    };
    match disagreement {
        disagreement @ (Disagreement::Unsupported(_)
        | Disagreement::Fork(_)
        | Disagreement::OutOfGas { .. }) => disagreement,
        disagreement @ (Disagreement::Setup(_)
        | Disagreement::NoFailure(_)
        | Disagreement::Assumption
        | Disagreement::Random(..)
        | Disagreement::Sequence { .. }
        | Disagreement::ArbitraryNotGenerated { .. }
        | Disagreement::Diverged(_)) => Disagreement::OutOfGas {
            address,
            then: Box::new(disagreement),
        },
    }
}

/// Replays sequences after one deployment of `inputs`, each from the state `setUp()` left,
/// as [`replay`] would replay it after a deployment of its own: the shrinker's many tries of
/// one counterexample.
pub struct Replayer<'a, R: Recorder = ()> {
    interp: Interp<'a, R>,
    /// The state after `setUp()` at its root, and a state for each call of the sequence
    /// running, which the next sequence forgets.
    tree: Tree,
    values: Option<VecDeque<PathValue>>,
    /// The code that ran out of gas in the deployment or `setUp()`, which each sequence
    /// starts with.
    out_of_gas: Option<Address>,
}

impl<'a> Replayer<'a> {
    /// Deploys `inputs`' test contract and runs its `setUp()`, as [`replay`] does; their
    /// calls are left for [`Replayer::replay`].
    ///
    /// # Errors
    ///
    /// When the deployment or `setUp()` doesn't succeed, as [`replay`] reports it.
    pub fn new(inputs: &Inputs<'a>) -> Result<Self, Disagreement> {
        Self::with(inputs, ())
    }
}

impl<'a> Replayer<'a> {
    /// A replayer that runs `inputs` as forge runs their repro in `form`: its calls, made in a
    /// test, have what they call run without `isolate` and in one transaction, and so does
    /// `setUp()` where the test calls it.
    ///
    /// # Errors
    ///
    /// When the deployment or `setUp()` doesn't succeed that way.
    pub(crate) fn as_repro(inputs: &Inputs<'a>, form: Form) -> Result<Self, Disagreement> {
        let mut interp = start(inputs, ());
        let in_test = |interp: &mut Interp<'a, ()>| {
            interp.config.isolate = false;
            interp.config.one_test = true;
        };
        match form {
            Form::Deploys => in_test(&mut interp),
            Form::Inherits => {}
        }
        let mut replayer = Self::deployed(interp, inputs)?;
        in_test(&mut replayer.interp);
        Ok(replayer)
    }
}

impl<'a, R: Recorder> Replayer<'a, R> {
    /// [`Replayer::new`], with `rec` recording the runs.
    ///
    /// # Errors
    ///
    /// When the deployment or `setUp()` doesn't succeed, as [`replay`] reports it.
    pub fn with(inputs: &Inputs<'a>, rec: R) -> Result<Self, Disagreement> {
        Self::deployed(start(inputs, rec), inputs)
    }

    /// A replayer that deploys `inputs` in `interp`.
    fn deployed(mut interp: Interp<'a, R>, inputs: &Inputs<'a>) -> Result<Self, Disagreement> {
        follow(&mut interp, inputs.created.clone());
        deploy(&mut interp, inputs)
            .map_err(|disagreement| gas_first(interp.out_of_gas, disagreement))?;
        let tree = Tree::new(&interp);
        // What the deployment left of the path's values, which each sequence starts with.
        let values = interp.path_values.clone();
        let out_of_gas = interp.out_of_gas;
        Ok(Self {
            interp,
            tree,
            values,
            out_of_gas,
        })
    }

    /// Replays `calls` from the state `setUp()` left, which must fail as `failure` says.
    pub fn replay(&mut self, calls: &[Call], failure: Failure) -> Result<(), Disagreement> {
        let Self {
            interp,
            tree,
            values,
            out_of_gas,
        } = self;
        interp.forget_snapshot_failure();
        interp.out_of_gas = *out_of_gas;
        interp.path_values.clone_from(values);
        let replayed = sequence(interp, calls, failure, |interp| {
            tree.keep(interp);
        });
        while tree.loaded() != State::ROOT {
            tree.forget(interp);
        }
        replayed.map_err(|disagreement| gas_first(interp.out_of_gas, disagreement))
    }

    /// What the last of `calls`, run in turn from the state `setUp()` left, returns, or
    /// `None` if it doesn't return or a call before it doesn't succeed. `Err` for an outcome
    /// that ends a replay.
    pub(crate) fn returned(&mut self, calls: &[Call]) -> Result<Option<Vec<u8>>, Disagreement> {
        let Self {
            interp,
            tree,
            values,
            out_of_gas,
        } = self;
        interp.forget_snapshot_failure();
        interp.out_of_gas = *out_of_gas;
        interp.path_values.clone_from(values);
        let mut last = Ok(None);
        for call in calls {
            let outcome = run_call(interp, call);
            if outcome.is_ok() {
                tree.keep(interp);
            }
            let ended = outcome.as_ref().is_ok_and(succeeded);
            last = outcome.map(Some);
            if !ended {
                break;
            }
        }
        while tree.loaded() != State::ROOT {
            tree.forget(interp);
        }
        Ok(match last? {
            Some(Outcome::Halted(Halt::Return(data))) => Some(data),
            None
            | Some(
                Outcome::Halted(_)
                | Outcome::AssertionFailed
                | Outcome::Unsupported { .. }
                | Outcome::JumpLimit
                | Outcome::Rejected(_)
                | Outcome::AssumedAway
                | Outcome::Diverged(_)
                | Outcome::Fork(_),
            ) => None,
        })
    }

    /// What records the runs.
    pub(crate) fn recorder_mut(&mut self) -> &mut R {
        &mut self.interp.rec
    }

    /// The world `setUp()` left.
    pub(crate) fn world(&self) -> &ouroboros_concrete::World {
        &self.interp.world
    }

    /// Runs `call` from the state `setUp()` left and says how it fails a check test, if it
    /// does, as the engine's `test_ending` judges a path: an unmet `expectRevert` or
    /// `expectEmit`, then by its outermost frame alone. `Err` for an outcome that ends a
    /// replay, an assumption that doesn't hold among them.
    pub(crate) fn check(
        &mut self,
        call: &Call,
        codes: &PanicCodes,
    ) -> Result<Option<Failure>, Disagreement> {
        let Self {
            interp,
            tree,
            values,
            out_of_gas,
        } = self;
        interp.forget_snapshot_failure();
        interp.out_of_gas = *out_of_gas;
        interp.path_values.clone_from(values);
        let outcome = run_call(interp, call);
        // A call that ends the replay leaves the world as it was.
        if outcome.is_ok() {
            tree.keep(interp);
        }
        let failure = outcome.map(|outcome| {
            if let Outcome::Halted(Halt::Revert(data)) = &outcome
                && ouroboros_evm::expect::unmet(data)
            {
                Some(Failure::Unmet)
            } else {
                invariant_failure(interp, &outcome, codes)
            }
        });
        while tree.loaded() != State::ROOT {
            tree.forget(interp);
        }
        failure
    }
}

/// What the last of `inputs`' calls returns after a deployment of their own, with the
/// path's values, or `None` if it doesn't return.
///
/// # Errors
///
/// When the deployment or `setUp()` doesn't succeed, or the call ends the replay.
pub(crate) fn returned(inputs: &Inputs<'_>) -> Result<Option<Vec<u8>>, Disagreement> {
    let Some(call) = inputs.calls.last() else {
        return Err(Disagreement::Setup(String::from("no call to replay")));
    };
    Replayer::new(inputs)?.returned(slice::from_ref(call))
}

/// For each of `inputs`' calls, whether the first prank it makes is a `vm.prank`, for one call
/// alone: forge refuses one under another's `vm.startPrank`, and the reverse.
pub fn single_pranks(inputs: &Inputs<'_>) -> Result<Vec<bool>, Disagreement> {
    let mut interp = start(inputs, ());
    deploy(&mut interp, inputs)?;
    inputs
        .calls
        .iter()
        .map(|call| {
            interp.first_prank_persistent = None;
            run_call(&mut interp, call)?;
            Ok(interp.first_prank_persistent == Some(false))
        })
        .collect()
}

/// Runs `calls` in `interp`, calling `ran` after each transaction, and judges whether the
/// last fails as `failure` says, each before it having ended as its path did.
fn sequence<'a, R: Recorder>(
    interp: &mut Interp<'a, R>,
    calls: &[Call],
    failure: Failure,
    mut ran: impl FnMut(&mut Interp<'a, R>),
) -> Result<(), Disagreement> {
    let Some((last, before)) = calls.split_last() else {
        return Err(Disagreement::Setup(String::from("no call to replay")));
    };
    for (index, call) in before.iter().enumerate() {
        // A call that ends the replay leaves the world as it was.
        let outcome = run_call(interp, call)?;
        ran(interp);
        if succeeded(&outcome) == call.reverts || outcome == Outcome::AssertionFailed {
            return Err(Disagreement::Sequence {
                index,
                reason: describe(&outcome),
            });
        }
    }
    let outcome = run_call(interp, last)?;
    ran(interp);
    let failed = match failure {
        Failure::Assertion => outcome == Outcome::AssertionFailed,
        Failure::Panic(code) => {
            let mut panic = PANIC.to_vec();
            panic.extend(code.to_be_bytes::<32>());
            outcome == Outcome::Halted(Halt::Revert(panic))
        }
        Failure::NestedPanic(code) => interp.nested_panics.contains(&code),
        Failure::Unmet => matches!(
            &outcome,
            Outcome::Halted(Halt::Revert(data)) if ouroboros_evm::expect::unmet(data)
        ),
        Failure::DsTest => ds_test_failed(interp),
        Failure::Untrue => property_failure(&outcome, Goal::True) == Some(failure),
        Failure::Unreverted => property_failure(&outcome, Goal::Revert) == Some(failure),
    };
    if failed {
        Ok(())
    } else {
        Err(Disagreement::NoFailure(describe(&outcome)))
    }
}

/// Reruns `inputs`, which replayed as their path did, recording each call's trace: its
/// nested calls, events, storage writes and how each frame ended ([`crate::trace`]).
///
/// # Errors
///
/// When the rerun's setup or a call fails to run, as [`replay`] would report it.
pub(crate) fn trace(mut inputs: Inputs<'_>) -> Result<crate::trace::Traces, Disagreement> {
    let mut interp = start(&inputs, crate::trace::Tracer::default());
    follow(&mut interp, inputs.created.take());
    deploy(&mut interp, &inputs)?;
    let names = crate::trace::Names::new(inputs.index);
    crate::trace::calls(&mut interp, &inputs.calls, &names)
}

/// Replays a sequence the profit oracle found, every call of which must pass or revert as
/// its path did, and returns what `attackers` together gained over it. The sum is wide, so
/// no balance wraps it.
pub fn replay_profit(mut inputs: Inputs<'_>, attackers: &[Address]) -> Result<U512, Disagreement> {
    let mut interp = start(&inputs, ());
    follow(&mut interp, inputs.created.take());
    deploy(&mut interp, &inputs)?;
    let held = |interp: &Interp<'_, ()>| {
        attackers
            .iter()
            .map(|attacker| {
                let balance = interp
                    .world
                    .accounts
                    .get(attacker)
                    .map_or(U256::ZERO, |account| account.balance);
                U512::from(balance)
            })
            .fold(U512::ZERO, |sum, balance| sum + balance)
    };
    let before = held(&interp);
    for (index, call) in inputs.calls.iter().enumerate() {
        let outcome = run_call(&mut interp, call)?;
        if succeeded(&outcome) == call.reverts || outcome == Outcome::AssertionFailed {
            return Err(Disagreement::Sequence {
                index,
                reason: describe(&outcome),
            });
        }
    }
    Ok(held(&interp).saturating_sub(before))
}

/// Whether ds-test's `failed` flag is set, or a revert to a state snapshot cleared it after
/// it was: forge fails the test either way.
pub(crate) fn ds_test_failed<R: Recorder>(interp: &Interp<'_, R>) -> bool {
    interp.snapshot_failure()
        || interp
            .world
            .accounts
            .get(&CHEATCODES)
            .and_then(|account| account.storage.get(&failed_slot()))
            .is_some_and(|flag| !flag.is_zero())
}

/// How a call of an invariant function that ended in `outcome` fails, if it does, judged by
/// its outermost frame as the engine's `outermost_ending` judges it: a failed `vm.assert*`,
/// a revert with one of `codes`' panics, or a success that set ds-test's flag. Any other
/// revert holds.
pub(crate) fn invariant_failure<R: Recorder>(
    interp: &Interp<'_, R>,
    outcome: &Outcome,
    codes: &PanicCodes,
) -> Option<Failure> {
    match outcome {
        Outcome::AssertionFailed => Some(Failure::Assertion),
        Outcome::Halted(Halt::Revert(data)) => {
            let (selector, code) = data.split_first_chunk::<4>()?;
            let code = U256::try_from_be_slice(code).filter(|_| code.len() == 32)?;
            (*selector == PANIC && codes.fails(code)).then_some(Failure::Panic(code))
        }
        Outcome::Halted(Halt::Stop | Halt::Return(_)) => {
            ds_test_failed(interp).then_some(Failure::DsTest)
        }
        Outcome::Halted(_)
        | Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::Rejected(_)
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_) => None,
    }
}

/// How a target call in an invariant run that ended in `outcome` failed, if it did, as the
/// symbolic engine judges one: a failing panic in a frame below the call's own first, even
/// one a caller caught, then as [`invariant_failure`] judges a check.
pub(crate) fn target_failure<R: Recorder>(
    interp: &Interp<'_, R>,
    outcome: &Outcome,
    codes: &PanicCodes,
) -> Option<Failure> {
    interp
        .nested_panics
        .iter()
        .find(|&&code| codes.fails(code))
        .map(|&code| Failure::NestedPanic(code))
        .or_else(|| invariant_failure(interp, outcome, codes))
}

/// Has `interp` give its cheats the values `created`, if there is a path to follow.
fn follow<R: Recorder>(interp: &mut Interp<'_, R>, created: Option<Vec<Created>>) {
    if let Some(created) = created {
        let (values, generated) = path_values(created);
        interp.path_values = Some(values.into());
        interp.arbitrary_values = generated;
    }
}

/// The path's values in the order its cheats took them, and apart from them the values its
/// `setArbitraryStorage` marks generated, which the interpreter looks up instead.
fn path_values(created: Vec<Created>) -> (Vec<PathValue>, Generated) {
    let mut values = Vec::new();
    let mut generated = Generated::new();
    for created in created {
        values.push(match created {
            Created::Word(value) => PathValue::Word(value),
            Created::Bytes(array) => PathValue::Bytes(array),
            Created::Calldata(calldata) => PathValue::Calldata(calldata),
            Created::Reentry(calldata) => PathValue::Reentry(calldata),
            Created::Storage { array, kept } => PathValue::Storage { array, kept },
            Created::ArbitraryStorage {
                address,
                slot,
                epoch,
                value,
            } => {
                generated.insert((address, slot, epoch), value);
                continue;
            }
        });
    }
    (values, generated)
}

/// Runs `call`, whose `to` of `None` is the test contract, then puts its sender's nonce
/// back. `Err` for an outcome that ends the replay, whatever the call was to do.
pub(crate) fn run_call<R: Recorder>(
    interp: &mut Interp<'_, R>,
    call: &Call,
) -> Result<Outcome, Disagreement> {
    let nonce = interp
        .world
        .accounts
        .get(&call.sender)
        .map(|account| account.nonce);
    let (time, blocks) = call.delay;
    if !time.is_zero() || !blocks.is_zero() {
        interp.block.timestamp = interp.block.timestamp.wrapping_add(time);
        let number = interp.block.number.wrapping_add(blocks);
        if interp.config.one_test {
            // As a test waits, with `vm.roll`.
            interp.roll(number);
        } else {
            // As a fuzzer waits: the block moves, the EIP-2935 history stays as it was.
            interp.block.number = number;
        }
    }
    let tx = Tx {
        caller: call.sender,
        origin: call.sender,
        to: To::Call(call.to.unwrap_or(TEST_CONTRACT)),
        value: call.value,
        input: call.calldata.clone(),
        gas_price: U256::ZERO,
        gas_limit: GAS_LIMIT,
        lists: TxLists::default(),
    };
    let outcome = interp.transact_free(&tx);
    if let Some(nonce) = nonce {
        interp.set_nonce(call.sender, nonce);
    }
    ended(outcome)
}

/// `outcome`, unless it ends the replay.
fn ended(outcome: Outcome) -> Result<Outcome, Disagreement> {
    match outcome {
        Outcome::Unsupported { what, address, pc } => Err(Disagreement::Unsupported(format!(
            "{} at {address}, pc {pc}",
            unsupported(what)
        ))),
        Outcome::Diverged(divergence) => Err(diverged(&divergence)),
        Outcome::AssumedAway => Err(Disagreement::Assumption),
        Outcome::Halted(Halt::Revert(data)) if data == ouroboros_evm::expect::ASSUME => {
            Err(Disagreement::Assumption)
        }
        Outcome::JumpLimit => Err(Disagreement::Unsupported(String::from(
            "more jumps than the interpreter's limit",
        ))),
        Outcome::Rejected(reason) => Err(Disagreement::Setup(format!(
            "a transaction is invalid: {reason:?}"
        ))),
        Outcome::Fork(error) => Err(Disagreement::Fork(error)),
        outcome @ (Outcome::Halted(_) | Outcome::AssertionFailed) => Ok(outcome),
    }
}

/// Why the deployment or `setUp()` didn't succeed.
fn set_up_failed(error: SetUpError) -> Disagreement {
    let (what, outcome) = match error {
        SetUpError::Library(index, outcome) => (format!("library {index}'s deployment"), outcome),
        SetUpError::Install(index, outcome) => {
            (format!("the `deployContracts` deployment {index}"), outcome)
        }
        SetUpError::Deployment(outcome) => (String::from("the deployment"), outcome),
        SetUpError::SetUp(outcome) => (String::from("setUp()"), outcome),
    };
    match ended(outcome) {
        Err(disagreement) => disagreement,
        // The engine starts tests only from states no assertion failed on.
        Ok(Outcome::AssertionFailed) => {
            Disagreement::Setup(String::from("an assertion fails before the test"))
        }
        Ok(outcome) => Disagreement::Setup(format!("{what} fails: {}", describe(&outcome))),
    }
}

fn diverged(divergence: &Divergence) -> Disagreement {
    match *divergence {
        Divergence::Exhausted => Disagreement::Diverged(String::from(
            "its cheats ask for more of the path's values than the path did",
        )),
        Divergence::Kind => Disagreement::Diverged(String::from(
            "its cheats ask for other kinds of values than the path's",
        )),
        Divergence::Random { cheat, value } => Disagreement::Random(cheat, value),
        Divergence::ArbitraryNotGenerated {
            address,
            slot,
            epoch,
        } => Disagreement::ArbitraryNotGenerated {
            address,
            slot,
            epoch,
        },
        Divergence::EnableReverted => {
            Disagreement::Diverged(String::from("a call that enabled symbolic storage fails"))
        }
    }
}

pub(crate) fn unsupported(what: Unsupported) -> String {
    match what {
        Unsupported::Cheatcode(selector) => match ouroboros_evm::cheat_signature(selector) {
            Some(signature) => format!("vm.{signature}"),
            None => format!("cheat 0x{}", alloy_primitives::hex::encode(selector)),
        },
        Unsupported::Svm(selector) => {
            format!("svm cheat 0x{}", alloy_primitives::hex::encode(selector))
        }
    }
}

pub(crate) fn succeeded(outcome: &Outcome) -> bool {
    matches!(outcome, Outcome::Halted(Halt::Stop | Halt::Return(_)))
}

pub(crate) fn describe(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Halted(Halt::Stop | Halt::Return(_)) => String::from("it succeeds"),
        Outcome::Halted(Halt::Revert(data)) => {
            format!("it reverts with 0x{}", alloy_primitives::hex::encode(data))
        }
        Outcome::Halted(halt) => format!("it halts: {halt:?}"),
        Outcome::AssertionFailed => String::from("an assertion fails"),
        Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::Rejected(_)
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_) => format!("{outcome:?}"),
    }
}

/// What a call of a property must end in to hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Goal {
    /// Return `true`, as every Medusa property and every Echidna one but `revert_`'s must.
    True,
    /// Revert, as an Echidna property named with its prefix then `revert_` must.
    Revert,
}

/// How a call of a property that ended in `outcome` fails its `goal`, if it does, as
/// Echidna's `classifyRes` judges it: a return of anything but ABI-encoded `true`, a
/// revert or another halt fails [`Goal::True`], and anything but a revert fails
/// [`Goal::Revert`]. An outcome the interpreter can't judge holds, as for an invariant.
pub(crate) fn property_failure(outcome: &Outcome, goal: Goal) -> Option<Failure> {
    let reverted = match outcome {
        Outcome::Halted(Halt::Return(data)) => {
            if goal == Goal::True && data[..] == U256::from(1u8).to_be_bytes::<32>() {
                return None;
            }
            false
        }
        Outcome::Halted(Halt::Revert(_)) => true,
        Outcome::Halted(_) | Outcome::AssertionFailed => false,
        Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::Rejected(_)
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_) => return None,
    };
    match goal {
        Goal::True => Some(Failure::Untrue),
        Goal::Revert => (!reverted).then_some(Failure::Unreverted),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_property_holds_only_on_true_and_a_revert_property_only_on_a_revert() {
        let word = |value: u8| U256::from(value).to_be_bytes::<32>().to_vec();
        let mut longer = word(1);
        longer.push(0);
        let halted = |halt| Outcome::Halted(halt);
        for (outcome, on_true, on_revert) in [
            (
                halted(Halt::Return(word(1))),
                None,
                Some(Failure::Unreverted),
            ),
            (
                halted(Halt::Return(word(0))),
                Some(Failure::Untrue),
                Some(Failure::Unreverted),
            ),
            // `true` must be ABI-encoded: a 2 or extra bytes is not, nor is a STOP.
            (
                halted(Halt::Return(word(2))),
                Some(Failure::Untrue),
                Some(Failure::Unreverted),
            ),
            (
                halted(Halt::Return(longer)),
                Some(Failure::Untrue),
                Some(Failure::Unreverted),
            ),
            (
                halted(Halt::Stop),
                Some(Failure::Untrue),
                Some(Failure::Unreverted),
            ),
            (
                halted(Halt::Revert(Vec::new())),
                Some(Failure::Untrue),
                None,
            ),
            (
                halted(Halt::OutOfGas),
                Some(Failure::Untrue),
                Some(Failure::Unreverted),
            ),
            (
                Outcome::AssertionFailed,
                Some(Failure::Untrue),
                Some(Failure::Unreverted),
            ),
            // What the interpreter can't judge holds.
            (Outcome::JumpLimit, None, None),
            (Outcome::AssumedAway, None, None),
        ] {
            assert_eq!(
                property_failure(&outcome, Goal::True),
                on_true,
                "{outcome:?}"
            );
            assert_eq!(
                property_failure(&outcome, Goal::Revert),
                on_revert,
                "{outcome:?}"
            );
        }
    }

    #[test]
    fn gas_goes_first_unless_the_replay_couldnt_run() {
        let address = Address::repeat_byte(7);
        let wrapped = gas_first(Some(address), Disagreement::Assumption);
        assert_eq!(
            wrapped,
            Disagreement::OutOfGas {
                address,
                then: Box::new(Disagreement::Assumption),
            }
        );
        assert!(
            wrapped
                .to_string()
                .ends_with("then a vm.assume doesn't hold in the replay"),
            "{wrapped}"
        );
        // Wrapped once, however often it's asked.
        assert_eq!(gas_first(Some(address), wrapped.clone()), wrapped);
        let unsupported = Disagreement::Unsupported(String::from("cheat 0x12345678"));
        assert_eq!(gas_first(Some(address), unsupported.clone()), unsupported);
        assert_eq!(
            gas_first(None, Disagreement::Assumption),
            Disagreement::Assumption
        );
    }
}
