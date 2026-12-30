//! Explores the paths through a transaction, forking at every `JUMPI` whose condition is
//! symbolic. Calls run in frames on one machine. Halts and stuck paths are outcomes, not
//! errors.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use alloy_primitives::{Address, B256, U256};
use imbl::{OrdMap, OrdSet, Vector};
use ouroboros_branch::{Budget, Feasibility, PathIndex, Stage2};
use ouroboros_expr::{
    ACCOUNT_ID_PREFIX, BinOp, Evaluator, ExprId, ExprPool, Model, Node, PoolId, Sort, Value, VarId,
    Width, evaluated, evm,
};
use rustc_hash::{FxHashMap, FxHashSet};

mod account;
mod arbitrary;
mod block;
mod cheat;
pub use cheat::table as cheats;
pub use cheat::table::{cheat_args_overrun, cheat_signature};
mod crypto;
pub(crate) mod expect;
mod hook;
mod identity;
mod merge;
mod mock;
mod precompile;
mod random;
mod record;
mod snapshot;
mod split;

use crate::access::{Access, Branch, Comparison, Relation, Slot, Wrap, Wraps};
use crate::alias;
use crate::calldata::{CallInput, padded};
use crate::calldata::{as_array, byte_array};
use crate::difference;
use crate::env::{Calldata, Env, Input};
use crate::flow::Join;
use crate::hardfork::Hardfork;
use crate::memory::{self, Byte, Landing, MemSize, Memory, OverLimit, ReturnData, Source};
use crate::opcode::Opcode;
use crate::program::{Instr, NonceUses, Pc, Program};
use crate::quotient;
use crate::storage::{SlotLimit, Storage};
use crate::trail::Trail;
use crate::word::{self, Word, well_sorted};

use self::account::{CreateTarget, Lookup, Resolved, account_key};
use self::cheat::Ret;
use self::crypto::ECRECOVER;
use crate::forge_env::{CHEATCODES, CONSOLE, SVM};

pub use self::account::precompiles;
pub use self::block::{HISTORY, HISTORY_CODE};
pub use self::identity::Clock;

const STACK_LIMIT: usize = 1024;

/// Frames below the transaction's: a call from a frame this deep fails.
const CALL_DEPTH_LIMIT: usize = 1024;

/// A selector and one word: `Panic(uint256)`'s revert data.
const PANIC_DATA_SIZE: usize = 36;

/// EIP-170's limit on deployed code, which Osaka keeps.
const MAX_CODE_SIZE: usize = 0x6000;

/// The size of an `MLOAD` or `MSTORE`.
const WORD_SIZE: Word = Word::Concrete(U256::from_limbs([32, 0, 0, 0]));

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Growing a frame's memory past this halts the frame with [`Halt::MemoryLimit`].
    pub memory_limit: MemSize,
    /// Instructions one path may execute before it is stuck. Gas isn't modelled, so
    /// this is what ends a loop that never exits.
    pub step_limit: u64,
    /// Paths followed in total. Once this many have been started, a fork follows only
    /// the side that doesn't jump, and reports the other as stuck at the `JUMPI`. No limit
    /// (`usize::MAX`) by default, as in halmos: a cap is an opt-in, since a run cut short by
    /// one can only be STUCK.
    pub path_limit: usize,
    /// The branch checker's work limit for each side of a fork.
    pub branch_budget: Budget,
    /// The most code a create may deploy: EIP-170's limit by default. Foundry lifts it in
    /// tests, which `usize::MAX` matches. Initcode may be twice as long (EIP-3860).
    pub code_size_limit: usize,
    /// How many times one frame may follow each side of a fork at the same loop head, or
    /// `None` for no limit. A loop head is a `JUMPI` together with the jump destinations
    /// on the stack, which tell apart the calls of an internal function. A side followed
    /// once more than this ends its path stuck with [`StuckReason::LoopBound`]. Every
    /// `JUMPI` with a symbolic condition counts, also when only one side is feasible and
    /// also when it isn't a loop's own condition: a symbolic branch in the body of a loop
    /// with a fixed trip count is bounded too. A loop whose condition is concrete runs
    /// until [`Config::step_limit`]. Recursion through calls counts as a loop: a call into
    /// code a frame on the call stack is running continues that frame's counts.
    pub loop_bound: Option<u32>,
    /// How many values a symbolic size that must be concrete (hashed, logged, returned or
    /// reverted, a call's output, its input where the callee isn't plain code, init code) is
    /// split into. First, up to half of these, the value of the path's witness, or of a model
    /// the [`Host`] solves for when the path has none; then as many of the smallest values from
    /// the path's lower bound on it, multiples of the largest power of two up to 32 its known
    /// zero bits allow. The path's branch checks drop the values it can't take. A witness's
    /// value past 64 KiB waits until the smallest are used up. A path whose size is none of
    /// these ends stuck, for the opcode's reason.
    pub size_values: u32,
    /// How many models of a path one exploration may ask the [`Host`] for, to split a
    /// size on. Each is a full solver query, but only a guess at the value to try first:
    /// once the budget is spent, sizes split on the smallest values. A count, not a time
    /// limit, so the same exploration asks the same queries whatever the machine's load.
    pub model_queries: u32,
    /// How many `executeFromHere` calls may run inside one another in a transaction. One
    /// past this only returns, and its [`Created::Reentry`] says it was bounded.
    pub reentry_depth: u32,
    /// Whether [`Exploration::inconclusive`] records the sides the branch checker couldn't
    /// decide, for finding which branches it leaves to exploration.
    pub record_inconclusive: bool,
    /// Whether each [`Path::trail`] records the code the path ran.
    pub trail: bool,
    /// Whether each [`Path::access`] records the storage the path read and wrote and which
    /// way its `JUMPI`s went.
    pub access: bool,
    /// forge's `isolate`: each `CALL` the transaction's own frame makes runs as a
    /// transaction of its own, so its sender's nonce goes up by one even if it fails, and
    /// it starts with no transient storage and every slot cold. What it writes to transient
    /// storage is gone once it returns. A `CREATE` or `deployCode` from that frame starts the
    /// same way. `DELEGATECALL` and `CREATE2` run as they would without it. In forge 1.9.0
    /// (`InspectorStack::call`), a `STATICCALL` from that frame first makes every account and
    /// slot cold, except accounts with arbitrary storage: that changes only gas, which isn't
    /// modelled here, so it runs as it would without isolation too. Gas under isolation is
    /// modelled by the concrete interpreter (`ouroboros_concrete::Config::isolate`).
    pub isolate: bool,
    /// The fork to run: an instruction it doesn't have halts as `INVALID` does, and a call
    /// to a precompile it doesn't have calls an empty account.
    pub hardfork: Hardfork,
    /// Whether a fork at a `JUMPI` whose two sides only compute stack words before they meet
    /// again goes on as one path, each differing word an `ite` on the condition (see
    /// `Machine::merged_diamond`).
    pub merge_diamonds: bool,
    /// Which unchecked arithmetic each path's [`Path::wraps`] records, or none.
    pub wraps: Option<Wraps>,
    /// Whether a side the branch checker's cheap stages leave open waits, unchecked, behind
    /// the paths that have a witness, and runs its exact stage only once it is next. A search
    /// that stops at its first path of some kind finds the easy ones first, and the exact
    /// stage never runs on a side the search ends before.
    pub defer_unwitnessed: bool,
    /// Searches for a failure rather than for every path: at most this many times a path is
    /// taken up, after which those waiting are dropped ([`Exploration::dropped`]). Without
    /// [`Self::hunt_dives`], a path is followed until one ends, itself or a side it left, and
    /// the next starts in turn from the newest fork, the oldest, and the one at the code
    /// started from least.
    pub hunt: Option<u64>,
    /// Whether one start of a hunt in four takes the path that `defer_unwitnessed` has kept
    /// waiting longest. They cost the exact stage, but in a hunt the others rarely run out, and
    /// the path that breaks a rule is often one of these. Not read with [`Self::hunt_dives`],
    /// which gives them turns of its own.
    pub hunt_unwitnessed: bool,
    /// Whether a hunt searches by dives instead: several newest-first searches at once, the first
    /// as a proof would go and the others from forks they left, which take turns that end with a
    /// path, once they cost enough or once the search has no path left. While both kinds wait, one
    /// turn in four goes to the paths that `defer_unwitnessed` keeps waiting, the longest first. A
    /// call that forks for minutes before a path ends then doesn't keep the rest waiting, but it
    /// isn't better everywhere: used in an invariant hunt's long rounds, it lost the attack on
    /// Damn Vulnerable DeFi's Climber.
    pub hunt_dives: bool,
}

impl Config {
    /// How long init code may be: twice [`Config::code_size_limit`] from Shanghai
    /// (EIP-3860), and unlimited before it.
    pub(crate) fn initcode_size_limit(&self) -> usize {
        if self.hardfork >= Hardfork::Shanghai {
            self.code_size_limit.saturating_mul(2)
        } else {
            usize::MAX
        }
    }
}

impl Default for Config {
    fn default() -> Self {
        Self {
            memory_limit: MemSize::new(1 << 24),
            step_limit: 500_000_000,
            path_limit: usize::MAX,
            branch_budget: Budget::default(),
            code_size_limit: MAX_CODE_SIZE,
            loop_bound: None,
            size_values: 32,
            model_queries: 8,
            reentry_depth: 1,
            record_inconclusive: false,
            trail: false,
            access: false,
            isolate: false,
            hardfork: Hardfork::default(),
            merge_diamonds: true,
            defer_unwitnessed: true,
            wraps: None,
            hunt: None,
            hunt_unwitnessed: false,
            hunt_dives: false,
        }
    }
}

/// How a path ended on its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    /// `STOP`, or running past the end of the code.
    Stop,
    Return(ReturnData),
    Revert(ReturnData),
    /// `INVALID` (`0xfe`) or a byte that is no instruction.
    InvalidOpcode(u8),
    InvalidJump,
    StackUnderflow,
    StackOverflow,
    MemoryLimit,
    /// `SSTORE`, `TSTORE`, a `LOG`, a create, `SELFDESTRUCT` or a call with value inside a
    /// `STATICCALL`.
    StateChangeInStaticCall,
    /// A `RETURNDATACOPY` past the end of the return data.
    ReturnDataOutOfBounds,
    /// A `CREATE` or `CREATE2` with more initcode than EIP-3860 allows.
    InitCodeSizeLimit,
    /// A creating transaction's initcode returned code over EIP-170's limit, or starting
    /// with `0xef` (EIP-3541). A `CREATE` that does this pushes zero instead.
    InvalidDeployedCode,
    /// A creating transaction's address already has code or a nonce. A `CREATE` there
    /// pushes zero instead.
    CreateCollision,
}

/// Why the engine couldn't follow a path to its end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StuckReason {
    SymbolicJumpTarget,
    /// A `KECCAK256` whose size is symbolic: each input length is its own function.
    SymbolicKeccakSize,
    /// A `LOG` whose size is symbolic: log data has a fixed length.
    SymbolicLogSize,
    /// A call whose input or output size is symbolic: calldata and the copy of return
    /// data have fixed lengths.
    SymbolicCallSize,
    /// A call to `modexp` whose base, exponent or modulus length, words in its input, is
    /// symbolic and may be within EIP-7823's limit: its output's length is the modulus's.
    /// A call with a symbolic target reaches it too, as the target may be `address(5)`.
    SymbolicModexpLength,
    /// A create from an account at a symbolic address, whose nonce and the address it
    /// creates aren't known; or a cheat that needs a concrete account.
    SymbolicAddress,
    /// A runner's invariant search met more distinct states than its limit allows, so the
    /// sequences from the states past it weren't explored.
    StateLimit,
    /// A `CREATE` or `CREATE2` whose initcode offset or size is symbolic.
    SymbolicInitCode,
    /// Initcode whose next instruction, or jump destination, depends on its symbolic bytes.
    SymbolicCode,
    /// A concrete address in the range kept for the ids of accounts at symbolic
    /// addresses, which the engine can't tell from such an account.
    ReservedAddress,
    /// Initcode that returned symbolic bytes as the code to deploy.
    SymbolicDeployedCode,
    /// A call to a precompile whose outcome the engine can't compute: `modexp` before Osaka
    /// with a length past EIP-7823's limit.
    UnsupportedCallee(Address),
    /// A cheat at Foundry's cheatcode address or halmos's svm that the engine doesn't run.
    UnsupportedCheatcode {
        address: Address,
        selector: [u8; 4],
    },
    /// Whether a call reverted as `expectRevert` expects depends on revert data the path
    /// doesn't decide.
    SymbolicRevertReason,
    /// A cheat argument that must be concrete is symbolic.
    SymbolicCheatArgument,
    /// A call to a symbolic address that may be the test contract, on the side where it is
    /// and its selector is one of the test's own tests or setup hooks ([`Host::harness`]):
    /// the test re-entering itself, which no deployed protocol does. A call to such a function
    /// at the test's concrete address counts too when another contract makes it. The path is
    /// cut there, as at a loop bound, and the verdict is bounded by it.
    HarnessReentry,
    /// A cheat argument out of the range the cheat takes, or arguments that aren't valid
    /// ABI encoding.
    InvalidCheatArgument,
    /// `deployCode` or `getCode` of an artifact the host doesn't have.
    MissingArtifact(String),
    /// `createCalldata` of a contract the host can't make calldata for, with why.
    Calldata(String),
    /// An `enableSymbolicStorage` in a call that failed: undoing it would leave the array
    /// it made on the path but no account using it.
    EnableReverted,
    /// A revert to a state snapshot from a frame other than the transaction's own: forge
    /// swaps its whole journal then, which per-frame checkpoints don't model.
    SnapshotRevertInNestedFrame,
    /// `snapshotStorage` of an account written at a symbolic key, whose slots aren't known.
    SymbolicStorageSnapshot,
    /// A read of a copy of an account `setArbitraryStorage` marked, where whether the
    /// source has a value generated at the slot yet is undecided: forge stores one there
    /// if not, which warms the slot.
    CopyArbitraryStorage,
    /// A read at a symbolic key that may equal too many of the initial storage's slots to
    /// compare with one by one: [`SlotLimit`].
    StorageSlotLimit,
    /// A fork fetch failed, so a value the path needs is unknown.
    ForkFetch,
    StepLimit,
    /// A side of a fork left unexplored because [`Config::path_limit`] paths had already
    /// been followed.
    PathLimit,
    /// A side of a fork the frame had already followed [`Config::loop_bound`] times at
    /// this loop head.
    LoopBound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stuck {
    /// In the code of the frame that got stuck.
    pub pc: Pc,
    pub reason: StuckReason,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Halted(Halt),
    /// The run is incomplete: it must not be reported as finding nothing.
    Stuck(Stuck),
    /// A `vm.assert*` cheat at `pc` whose condition doesn't hold. It ends the path wherever
    /// the call was made, even inside a call the test catches.
    AssertionFailed {
        pc: Pc,
    },
    /// A `vm.assume` on the path fails for these inputs, or the transaction reverted with
    /// `FOUNDRY::ASSUME`, as a call `assumeNoRevert` assumed away does, which rejects them.
    AssumedAway,
}

/// An event a `LOG` instruction emitted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Log {
    /// The emitter's address, symbolic for an account `CREATE2` made at one.
    pub address: Word,
    pub topics: Vec<Word>,
    pub data: Vec<Byte>,
}

/// One path's end, and the state it leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub outcome: Outcome,
    /// The state after the transaction: its writes if it ended with `STOP` or `RETURN`, and
    /// the starting world after any other halt, which discards them. A stuck path didn't
    /// finish, so it leaves the starting world too. Either way it carries the path's
    /// constraints and witness. A failed transaction doesn't bump the sender's nonce, as it
    /// would on chain: tests treat each call as if it never happened.
    pub state: State,
    /// The events emitted, in order: none unless the transaction ended with `STOP` or
    /// `RETURN`, as for the world.
    pub logs: Vec<Log>,
    /// The code the path ran, when [`Config::trail`] asks for it.
    pub trail: Option<Trail>,
    /// The storage the path read and wrote and its `JUMPI`s, when [`Config::access`] asks
    /// for it.
    pub access: Option<Access>,
    /// Each `ADD`, `SUB` or `MUL` that may wrap, when [`Config::wraps`] asks for them, in
    /// order, each with the condition under which it does. A failed call's are dropped: a
    /// checked operation's wrap reverts, and a call that reverted, caught or not, wrapped
    /// nothing the path kept. One on a side of a merged diamond holds only on that side.
    pub wraps: Vector<Wrap>,
}

/// The chain between transactions: every account, the block, and what a path assumed to
/// get here. Its expressions live in the pool that made it.
///
/// Equality and `Debug` leave out which pool that is: two pools built by the same steps
/// hold the same expressions under the same IDs, which is how determinism tests compare
/// runs.
#[derive(Clone)]
pub struct State {
    pool: PoolId,
    world: World,
    block: Block,
    constraints: Vec<ExprId>,
    /// `constraints` as the branch checker last indexed them, for the next path to go on
    /// from; left out of equality.
    index: Rc<PathIndex>,
    witness: Option<Model>,
    /// How many leading `constraints` the witness is known to satisfy, so a branch checks
    /// only the rest under it ([`Machine::side`]).
    verified: usize,
    /// The last witness the path had, once a branch it couldn't decide or an `assume` it
    /// doesn't satisfy dropped it: inputs that took every fork but the last ones, where the
    /// branch checker starts its repair rather than from nothing. On INUMI's fork invariant
    /// search at depth 2 that took 6.8–7.0 s against 7.5–10.5 s. Not part of the state's
    /// equality, as it says nothing the constraints don't.
    hint: Option<Model>,
    created: Vec<Created>,
    nested_panics: Vec<Vec<Byte>>,
    snapshots: snapshot::Snapshots,
    history_unknown: bool,
    arbitrary: OrdMap<Address, arbitrary::Arbitrary>,
    /// How many `setArbitraryStorage` marks the path has made.
    marks: u32,
    labels: OrdSet<Address>,
    /// The last nonce each authority attached an EIP-7702 delegation with, as forge's
    /// `active_delegations` counts them.
    delegations: OrdMap<Address, u64>,
    /// What `blobhashes` set `BLOBHASH` to read, which forge keeps in its cheats' state: no
    /// revert undoes it, and `revertTo` puts back what it was at the snapshot.
    blob_hashes: Option<Rc<[Word]>>,
    /// The pranks the transaction left pending, as `setUp` can: as in forge, the next
    /// transaction's calls from the same frame depth get them.
    pranks: OrdMap<usize, Prank>,
    /// The `mockCall`s made so far, which forge keeps from one transaction to the next.
    mocks: mock::Mocks,
    /// The hashes `setBlockhash` gave block numbers, which forge keeps in its database.
    block_hashes: OrdMap<u64, Word>,
    /// The storage hooks registered, which forge keeps from one transaction to the next.
    hooks: hook::Hooks,
    /// What `recordLogs` and `record` recorded, which forge keeps from one transaction to the
    /// next.
    records: record::Records,
}

/// What an svm `create*` cheat gave the path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Created {
    /// The fresh variable it returned.
    Var(ExprId),
    /// The fresh array `createBytes` read the `size` bytes it returned from.
    Bytes { array: ExprId, size: usize },
    /// The calldata `createCalldata` picked for this path: one function's selector and
    /// encoded arguments. The paths that fork after the pick share them, as every path that
    /// ends keeps what it was given: with a copy each, 41,000 of Climber's held 8 GB.
    Calldata {
        signature: Rc<str>,
        bytes: Rc<[Byte]>,
    },
    /// The array `enableSymbolicStorage` made an account's storage start as, and the keys
    /// the path had written there, which keep their values.
    Storage { array: ExprId, kept: Vec<Word> },
    /// What `executeFromHere` did: called the function `signature` of the contract that ran
    /// it with `bytes` as its calldata, or with `None` returned at once, which it does only
    /// when `bounded` by [`Config::reentry_depth`], as the path's own choice, or at the call
    /// depth limit, where the call would fail.
    Reentry {
        call: Option<(Rc<str>, Rc<[Byte]>)>,
        bounded: bool,
    },
    /// What `snapshotStorage` returned, which the replay takes from the model.
    StorageSnapshot(ExprId),
    /// The ID `vm.snapshotState` returned, which the replay takes rather than finding it
    /// by comparing its own states, as the engine does.
    StateSnapshot(u64),
    /// The call at this pc named how much gas its callee got, and the callee ran as if that
    /// were enough, as gas isn't modelled. Not a cheat's value: the replay has nothing to
    /// take from it, and the verdict is bounded by it.
    GasAssumed(Pc),
    /// The comparison at this pc took a whole hash of an input that isn't concrete as
    /// unequal to a constant no input it knows hashes to (see
    /// [`ExprPool::allow_chosen_preimages`]). Not a cheat's value either, and the verdict
    /// is bounded by it.
    PreimageAssumed(Pc),
    /// What a `vm.random*` cheat named `cheat` returned: the word, or for `randomBytes` the
    /// array holding its `len` bytes.
    Random {
        cheat: &'static str,
        value: ExprId,
        len: Option<usize>,
    },
    /// A value forge's `setArbitraryStorage` generated for `address`'s `slot` under the
    /// path's `epoch`th mark: `values` read at `slot`. The replay looks it up by those
    /// three.
    ArbitraryStorage {
        address: Address,
        slot: Word,
        epoch: u32,
        values: ExprId,
    },
}

impl PartialEq for State {
    fn eq(&self, other: &Self) -> bool {
        self.world == other.world
            && self.block == other.block
            && self.constraints == other.constraints
            && self.witness == other.witness
            && self.created == other.created
            && self.nested_panics == other.nested_panics
            && self.snapshots == other.snapshots
            && self.history_unknown == other.history_unknown
            && self.arbitrary == other.arbitrary
            && self.marks == other.marks
            && self.labels == other.labels
            && self.delegations == other.delegations
            && self.blob_hashes == other.blob_hashes
            && self.pranks == other.pranks
            && self.mocks == other.mocks
            && self.block_hashes == other.block_hashes
            && self.hooks == other.hooks
            && self.records == other.records
    }
}

impl Eq for State {}

impl std::fmt::Debug for State {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("State")
            .field("world", &self.world)
            .field("block", &self.block)
            .field("constraints", &self.constraints)
            .field("witness", &self.witness)
            .field("created", &self.created)
            .field("nested_panics", &self.nested_panics)
            .field("snapshots", &self.snapshots)
            .field("history_unknown", &self.history_unknown)
            .field("arbitrary", &self.arbitrary)
            .field("marks", &self.marks)
            .field("labels", &self.labels)
            .field("delegations", &self.delegations)
            .field("blob_hashes", &self.blob_hashes)
            .field("pranks", &self.pranks)
            .field("mocks", &self.mocks)
            .field("block_hashes", &self.block_hashes)
            .field("records", &self.records)
            .finish_non_exhaustive()
    }
}

impl State {
    /// The accounts of `env`, with `program` at its address, and its block.
    pub fn new(pool: &mut ExprPool, program: &Program, env: &Env) -> Self {
        let mut address = |input: Input<Address>, name: &str| match input {
            Input::Concrete(address) => address_word(address),
            Input::Symbolic => word::fresh_address(pool, name),
            Input::Given(id) => Word::from_expr(pool, id),
        };
        let coinbase = address(env.coinbase, "coinbase");
        let timestamp = value(pool, env.timestamp, "timestamp");
        let mut code = OrdMap::new();
        let mut storage = OrdMap::new();
        let mut balances = Storage::zero();
        let mut nonces = OrdMap::new();
        storage.insert(
            env.address,
            Storage::of_account(pool, env.address, &env.storage),
        );
        balances.store(
            address_word(env.address),
            value(pool, env.balance, "balance"),
        );
        nonces.insert(env.address, env.nonce);
        for (&address, account) in &env.accounts {
            if address == env.address {
                continue;
            }
            code.insert(address, Rc::new(Program::decode(&account.code)));
            storage.insert(
                address,
                Storage::of_account(pool, address, &account.storage),
            );
            balances.store(
                address_word(address),
                value(pool, account.balance, "balance"),
            );
            nonces.insert(address, account.nonce);
        }
        code.insert(env.address, Rc::new(program.clone()));
        Self {
            pool: pool.id(),
            world: World {
                code,
                storage,
                transient: OrdMap::new(),
                warm: arbitrary::Warm::default(),
                symbolic: OrdMap::new(),
                balances,
                nonces,
                pending_nonces: Vector::new(),
                created: OrdSet::new(),
                destroyed: OrdSet::new(),
            },
            block: Block {
                coinbase,
                timestamp,
                number: Word::Concrete(env.number),
                prevrandao: Word::Concrete(env.prevrandao),
                gaslimit: Word::Concrete(env.gaslimit),
                chainid: Word::Concrete(env.chainid),
                basefee: Word::Concrete(env.basefee),
                blobbasefee: Word::Concrete(env.blobbasefee),
            },
            constraints: Vec::new(),
            index: Rc::default(),
            witness: Some(Model::new()),
            verified: 0,
            hint: None,
            created: Vec::new(),
            nested_panics: Vec::new(),
            snapshots: snapshot::Snapshots::default(),
            history_unknown: false,
            arbitrary: OrdMap::new(),
            marks: 0,
            labels: OrdSet::new(),
            delegations: OrdMap::new(),
            blob_hashes: None,
            pranks: OrdMap::new(),
            mocks: mock::Mocks::default(),
            block_hashes: OrdMap::new(),
            hooks: hook::Hooks::default(),
            records: record::Records::default(),
        }
    }

    /// Bool expressions every input reaching this state satisfies: the calldata size bound
    /// of each transaction, the side taken at each fork, and what cheats and the runner
    /// ([`State::assume`]) assumed.
    pub fn constraints(&self) -> &[ExprId] {
        &self.constraints
    }

    /// Inputs that satisfy [`State::constraints`], if the branch checker found them at every
    /// fork. Without one, the state may be unreachable: a solver must decide it.
    pub fn witness(&self) -> Option<&Model> {
        self.witness.as_ref()
    }

    /// What svm's `create*` cheats made, in the order the path called them, from the
    /// first transaction on: what a replay gives those calls.
    pub fn created(&self) -> &[Created] {
        &self.created
    }

    /// The revert data of each frame below the last transaction's own that reverted with
    /// the 36 bytes `Panic(uint256)` takes, in the order they reverted, for a host that
    /// fails a failed `assert` even when a caller catches it. Whether the data is a panic,
    /// one that fails, and whether this path's ending counts it, is the host's to decide.
    /// Each transaction starts with none; a state kept after one still holds its, which
    /// [`State::same_as`] ignores.
    pub fn nested_panics(&self) -> &[Vec<Byte>] {
        &self.nested_panics
    }

    /// When a revert to a state snapshot found a ds-test failure recorded, as a Bool: forge
    /// fails the test then, though the revert restores the `failed` slot. `None` if no
    /// revert could have.
    pub fn snapshot_failure(&self) -> Option<ExprId> {
        self.snapshots.failure()
    }

    /// Sets the balance of the account at `address` between transactions, as a test
    /// runner does.
    pub fn set_balance(&mut self, address: Address, balance: U256) {
        self.world
            .balances
            .store(address_word(address), Word::Concrete(balance));
        self.world.exist(address);
    }

    /// Loads the account at `address` from `fork` into the world, returning whether it now
    /// has code. The engine loads a forked account lazily, when a call first reaches it;
    /// the `--target` run path calls this so the target is in [`State::accounts`] before the
    /// search picks its targets.
    pub fn load_fork_account(&mut self, fork: &ouroboros_fork::Fork, address: Address) -> bool {
        if self.world.load_remote(fork, address).is_err() {
            return false;
        }
        self.world
            .code
            .get(&address)
            .is_some_and(|program| !program.code().is_empty())
    }

    /// The balance of the account at `address` between transactions, as a word expression,
    /// or `None` if symbolic keys written before it alias too many slots to read it.
    pub fn balance(&self, pool: &mut ExprPool, address: Address) -> Option<ExprId> {
        let facts = &mut alias::PathFacts::new(&self.constraints);
        let balance = self
            .world
            .balances
            .load(pool, address_word(address), facts)
            .ok()?;
        Some(balance.expr(pool))
    }

    /// The accounts this path gave a balance, each once, or `None` if one's address is
    /// symbolic. Every other account holds none.
    pub fn balance_accounts(&self) -> Option<Vec<Address>> {
        let mut accounts = Vec::new();
        for key in self.world.balances.written_keys() {
            let address = Address::from_word(B256::from(key.concrete()?));
            if !accounts.contains(&address) {
                accounts.push(address);
            }
        }
        Some(accounts)
    }

    /// Puts `code` at `address` between transactions, as Echidna's `deployContracts` puts
    /// there the code an initcode it ran at that address returned.
    pub fn set_code(&mut self, address: Address, code: &[u8]) {
        self.world
            .code
            .insert(address, Rc::new(Program::decode(code)));
    }

    /// Sets the nonce of the account at `address` between transactions, as hevm gives an
    /// account it runs initcode in nonce 1.
    pub fn set_nonce(&mut self, address: Address, nonce: u64) {
        self.world.nonces.insert(address, nonce);
    }

    /// Moves `value` from the account the word `from` names to `to` between transactions,
    /// as a runner does for a transaction's value, which [`TxInput`] doesn't move. The path
    /// assumes `from` holds it, which evm2 requires of a transaction, and that `to`'s balance
    /// doesn't overflow, which evm2 doesn't require (it saturates the balance) but no real
    /// balance comes near. It takes `guesses` for variables the path hasn't met yet, as
    /// [`State::assume`] takes them. `Err` past the slot limit.
    pub fn send_value(
        &mut self,
        pool: &mut ExprPool,
        (from, to): (ExprId, Address),
        value: ExprId,
        guesses: &[(VarId, Value)],
    ) -> Result<(), SlotLimit> {
        let from = Word::from_expr(pool, from);
        let from = account_key(pool, from);
        let (receiver, sym_value) = (address_word(to), value);
        let value = Word::from_expr(pool, sym_value);
        let balance =
            self.world
                .balances
                .load(pool, from, &mut alias::PathFacts::new(&self.constraints))?;
        let paid = word::bin(pool, BinOp::Sub, balance, value);
        self.world.balances.store(from, paid);
        let before = self.world.balances.load(
            pool,
            receiver,
            &mut alias::PathFacts::new(&self.constraints),
        )?;
        let received = word::bin(pool, BinOp::Add, before, value);
        self.world.balances.store(receiver, received);
        self.world.exist(to);
        let (balance, received) = (balance.expr(pool), received.expr(pool));
        let short = well_sorted(pool.ult(balance, sym_value));
        let funded = well_sorted(pool.not(short));
        // Paying oneself leaves the balance, which holds the value, so this holds then too.
        let wraps = well_sorted(pool.ult(received, sym_value));
        let fits = well_sorted(pool.not(wraps));
        let sent = well_sorted(pool.and(funded, fits));
        self.assume(pool, sent, guesses);
        Ok(())
    }

    /// Moves the block on between transactions by `time` seconds and `blocks` blocks, two
    /// words whose bounds the caller assumes, as a fuzzer delays its next call, with the
    /// condition, for the caller to assume too, that each either stays or moves by less than
    /// `2^64` to end below it: clients keep a block's time and number in 64 bits, as halmos
    /// and hevm do, and a larger delay would wrap the word back below where it started. A
    /// `vm.warp` or `vm.roll` past that is the test's own and stays. Only the block moves,
    /// as Echidna's, Medusa's and forge's fuzzers move it: unlike `vm.roll`, a delay writes
    /// nothing into the EIP-2935 history contract.
    pub fn delay(&mut self, pool: &mut ExprPool, (time, blocks): (ExprId, ExprId)) -> ExprId {
        let limit = pool.word(U256::from(1u8) << 64usize);
        let zero = pool.word(U256::ZERO);
        let within = |pool: &mut ExprPool, before: Word, by: ExprId| {
            let before = before.expr(pool);
            let after = well_sorted(pool.bin(BinOp::Add, before, by));
            let before_fits = well_sorted(pool.ult(before, limit));
            let by_fits = well_sorted(pool.ult(by, limit));
            let after_fits = well_sorted(pool.ult(after, limit));
            let ends_below = well_sorted(pool.and(by_fits, after_fits));
            let fits = well_sorted(pool.and(before_fits, ends_below));
            let stays = well_sorted(pool.eq(by, zero));
            well_sorted(pool.or(stays, fits))
        };
        let time_fits = within(pool, self.block.timestamp, time);
        let blocks_fit = within(pool, self.block.number, blocks);
        let fits = well_sorted(pool.and(time_fits, blocks_fit));
        let (time, blocks) = (Word::from_expr(pool, time), Word::from_expr(pool, blocks));
        self.block.timestamp = word::bin(pool, BinOp::Add, self.block.timestamp, time);
        self.block.number = word::bin(pool, BinOp::Add, self.block.number, blocks);
        fits
    }

    /// Whether a `vm.roll` the engine couldn't follow left the EIP-2935 history contract's
    /// storage unknown on this path, so values read from it may not be the ones forge gives.
    /// It stays set when the roll's call fails or a snapshot is reverted to.
    pub fn history_unconstrained(&self) -> bool {
        self.history_unknown
    }

    /// A hash of what [`State::same_as`] compares that is cheap to compute: equal for states
    /// that are the same, and fixed from run to run.
    pub fn fingerprint(&self) -> u64 {
        let mut hasher = rustc_hash::FxHasher::default();
        self.block.hash(&mut hasher);
        self.arbitrary.hash(&mut hasher);
        self.marks.hash(&mut hasher);
        self.labels.hash(&mut hasher);
        self.delegations.hash(&mut hasher);
        self.blob_hashes.hash(&mut hasher);
        self.sorted_constraints().hash(&mut hasher);
        self.world.code.len().hash(&mut hasher);
        self.world.storage.len().hash(&mut hasher);
        hasher.finish()
    }

    /// Whether `self` and `other` hold the same set of concrete states: the same world, block,
    /// constraints and all that cheats left (snapshots, marks, pranks, mocks, hooks, records,
    /// labels, delegations, block and blob hashes), compared by expression, so two states are the
    /// same only when nothing distinguishes them. What led to each, and its witness, may differ.
    /// Comparing [`State::identity`]s instead finds states that are the same up to a renaming of
    /// their variables.
    pub fn same_as(&self, other: &Self) -> bool {
        self.block == other.block
            && self.history_unknown == other.history_unknown
            && self.arbitrary == other.arbitrary
            && self.marks == other.marks
            && self.labels == other.labels
            && self.delegations == other.delegations
            && self.blob_hashes == other.blob_hashes
            && self.pranks == other.pranks
            && self.mocks == other.mocks
            && self.block_hashes == other.block_hashes
            && self.hooks == other.hooks
            && self.records == other.records
            && self.sorted_constraints() == other.sorted_constraints()
            && self.world == other.world
            && self.snapshots == other.snapshots
    }

    fn sorted_constraints(&self) -> Vec<ExprId> {
        let mut constraints = self.constraints.clone();
        constraints.sort_unstable();
        constraints.dedup();
        constraints
    }

    /// Replaces the witness with `model`, a runner's solver model of every constraint, for a
    /// path whose witness doesn't satisfy them.
    pub fn set_witness(&mut self, model: Model) {
        self.witness = Some(model);
        self.verified = 0;
        self.hint = None;
    }

    /// This state, which a reverted transaction left, with the accounts of `start`, the
    /// state before the runner moved the transaction's value, and its pranks: as forge keeps
    /// what a reverted call's other cheats set, a mock or the block, while its accounts go
    /// back.
    #[must_use]
    pub fn reverted_to(mut self, start: &Self) -> Self {
        self.world = start.world.clone();
        self.created.clone_from(&start.created);
        self.nested_panics.clone_from(&start.nested_panics);
        // Unlike forge, whose pranks live outside the state a revert rolls back, and as
        // Echidna: a handler that reverts between `vm.startPrank` and `vm.stopPrank`
        // otherwise leaves a prank on every later call, and a state apart from its
        // parent's for each such revert, which the search can't merge.
        self.pranks.clone_from(&start.pranks);
        self
    }

    /// Adds `cond` to the path, as a runner does between transactions, with `guesses` for
    /// variables the path hasn't met yet. The witness stays only if it satisfies `cond`
    /// with them; without one, a solver must decide whether the state is reachable.
    pub fn assume(&mut self, pool: &ExprPool, cond: ExprId, guesses: &[(VarId, Value)]) {
        let before = self.constraints.len();
        self.constraints.push(cond);
        let Some(witness) = &mut self.witness else {
            self.verified = 0;
            return;
        };
        // A guess that changes a value the witness had may break a constraint it held.
        let fresh = guesses.iter().all(|(var, _)| witness.var(*var).is_none());
        let guessed = guesses
            .iter()
            .all(|(var, value)| witness.assign(pool, *var, value.clone()).is_ok());
        if !guessed || ouroboros_expr::eval(pool, witness, cond) != Value::Bool(true) {
            self.hint = self.witness.take();
            self.verified = 0;
        } else if !fresh {
            self.verified = 0;
        } else if self.verified == before {
            self.verified = self.constraints.len();
        }
    }

    /// The storage of the account at `address`, if it exists.
    pub fn storage(&self, address: Address) -> Option<&Storage> {
        self.world.storage.get(&address)
    }

    /// Every account's storage, by address.
    pub fn storages(&self) -> impl Iterator<Item = (Address, &Storage)> {
        self.world
            .storage
            .iter()
            .map(|(&address, storage)| (address, storage))
    }

    /// Every account that exists, in address order, with its code, which may be empty.
    pub fn accounts(&self) -> impl Iterator<Item = (Address, &[u8])> {
        self.world
            .code
            .iter()
            .map(|(&address, program)| (address, program.code()))
    }

    /// The addresses `vm.label` named, in address order. Labels change nothing the engine
    /// runs; the invariant runner draws address arguments from them.
    pub fn labels(&self) -> impl Iterator<Item = Address> {
        self.labels.iter().copied()
    }

    /// Whether `account` is the id of an account `CREATE2` made at a symbolic address,
    /// rather than its address.
    pub fn at_symbolic_address(&self, account: Address) -> bool {
        self.world.symbolic.contains_key(&account)
    }

    /// The code of the account at `address`, if it exists.
    pub fn code(&self, address: Address) -> Option<&[u8]> {
        self.world.code.get(&address).map(|program| program.code())
    }

    /// Every account as a concrete interpreter holds it, by address: those that exist, and
    /// any other with a balance or storage. None if any of it is symbolic: code, a nonce
    /// bump not yet settled, an account at a symbolic address, a balance, a slot, or a key.
    /// Zero slots and balances are left out, as a concrete world drops them.
    pub fn concrete_accounts(&self) -> Option<BTreeMap<Address, ConcreteAccount>> {
        let world = &self.world;
        if !world.pending_nonces.is_empty() || !world.symbolic.is_empty() {
            return None;
        }
        let mut accounts = BTreeMap::new();
        for (&address, program) in &world.code {
            if program.symbolic_bytes().is_some() {
                return None;
            }
            let account = ConcreteAccount {
                code: program.code().to_vec(),
                nonce: world.nonce(address),
                ..ConcreteAccount::default()
            };
            accounts.insert(address, account);
        }
        // A create from a pranked sender bumps a nonce of an account the world may have no
        // code entry for.
        for (&address, &nonce) in &world.nonces {
            if nonce != 0 {
                accounts.entry(address).or_default().nonce = nonce;
            }
        }
        if world.balances.starts_symbolic() {
            return None;
        }
        for (key, balance) in world.balances.snapshot_slots()? {
            let balance = balance.concrete()?;
            if !balance.is_zero() {
                let address = Address::from_word(B256::from(key));
                accounts.entry(address).or_default().balance = balance;
            }
        }
        for (&address, storage) in &world.storage {
            if storage.starts_symbolic() {
                return None;
            }
            for (key, value) in storage.snapshot_slots()? {
                let value = value.concrete()?;
                if !value.is_zero() {
                    accounts
                        .entry(address)
                        .or_default()
                        .storage
                        .insert(key, value);
                }
            }
        }
        Some(accounts)
    }
}

/// An account with nothing symbolic in it: [`State::concrete_accounts`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConcreteAccount {
    pub code: Vec<u8>,
    pub nonce: u64,
    pub balance: U256,
    /// Nonzero slots only.
    pub storage: BTreeMap<U256, U256>,
}

/// A transaction: who sends it, with what, and what it runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxInput {
    pub caller: Input<Address>,
    pub origin: Input<Address>,
    /// Not moved from the caller: the target's balance in the starting state must already
    /// include it.
    pub callvalue: Input<U256>,
    pub gasprice: U256,
    pub to: To,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum To {
    /// Calls the account at `address`, which runs its code, if it has any.
    Call {
        address: Address,
        calldata: Calldata,
    },
    /// Runs `initcode` and deploys what it returns at the address the caller's `CREATE`
    /// would make, bumping the caller's nonce. The value is credited to the new account,
    /// not moved from the caller.
    Create { initcode: Vec<u8> },
}

impl TxInput {
    /// The transaction `env` describes: a call to its address.
    pub fn new(env: &Env) -> Self {
        Self {
            caller: env.caller,
            origin: env.origin,
            callvalue: env.callvalue,
            gasprice: env.gasprice,
            to: To::Call {
                address: env.address,
                calldata: env.calldata.clone(),
            },
        }
    }
}

/// How the branch checker answered for the sides of forks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Branches {
    pub feasible: u64,
    pub infeasible: u64,
    pub inconclusive: u64,
    /// What stage 2 did for those sides, included in the counts above.
    pub stage2: Stage2,
}

impl std::ops::AddAssign for Branches {
    fn add_assign(&mut self, other: Self) {
        self.feasible += other.feasible;
        self.infeasible += other.infeasible;
        self.inconclusive += other.inconclusive;
        self.stage2 += other.stage2;
    }
}

/// What happened at one `JUMPI` whose condition no path decided: how often exploration
/// followed both of its sides, and the branch checker's answers there.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fork {
    pub both: u64,
    pub branches: Branches,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exploration {
    /// In the order exploration finished them, which is the same for the same input.
    pub paths: Vec<Path>,
    pub branches: Branches,
    /// [`Exploration::branches`] by `JUMPI`: the account whose storage its frame uses (the
    /// caller's in a `DELEGATECALL`), and its pc.
    pub forks: BTreeMap<(Address, Pc), Fork>,
    /// Each side the branch checker proved can't hold: its path's constraints, then the
    /// condition. Nothing explores them, so tests confirm each one with a solver.
    pub infeasible: Vec<Vec<ExprId>>,
    /// With [`Config::record_inconclusive`], each side the branch checker couldn't decide;
    /// empty otherwise.
    pub inconclusive: Vec<Inconclusive>,
    /// Paths a `vm.assume` ended because its condition can't hold. A test whose every path
    /// ends this way checked nothing.
    pub assumed_away: u64,
    /// How many paths were left waiting when [`Config::hunt`] or `stop` ended the search.
    pub dropped: usize,
}

/// A side of a fork the branch checker couldn't decide, and where the fork was.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inconclusive {
    /// The account whose storage the fork's frame uses, as in [`Exploration::forks`].
    pub account: Address,
    pub pc: Pc,
    /// The path's constraints, then the side's condition.
    pub side: Vec<ExprId>,
}

/// Why a step ended the frame.
enum Exit {
    Halt(Halt),
    Stuck(StuckReason),
    /// A cheat needs this argument's value, which the path leaves open. The call splits on its
    /// values ([`Machine::cheat_with_values`]), so nothing past it sees one.
    Open(ExprId),
}

impl From<OverLimit> for Exit {
    fn from(OverLimit: OverLimit) -> Self {
        Self::Halt(Halt::MemoryLimit)
    }
}

impl From<SlotLimit> for Exit {
    fn from(SlotLimit: SlotLimit) -> Self {
        Self::Stuck(StuckReason::StorageSlotLimit)
    }
}

/// Where execution goes after a step.
enum Next {
    Continue,
    /// To the instruction at this index.
    Jump(usize),
    /// A `JUMPI` whose condition is symbolic: `taken` is the Bool that it jumps.
    Fork {
        taken: ExprId,
        target: Word,
    },
    /// Into a call's frame, which returns to the instruction after the call.
    Called,
    /// Nowhere yet: the instruction depends on `cond`, which the path doesn't decide, and
    /// runs again on each side.
    Split {
        cond: ExprId,
    },
    /// Nowhere yet: as [`Next::Split`], but `cond` holds on nearly every real input, so the side
    /// where it fails waits as a late group: behind the others, but for one turn in `LATE_SHARE`.
    Likely {
        cond: ExprId,
    },
    /// Nowhere yet: as [`Next::Split`], on where a write at a symbolic offset landed.
    Land(Landing),
    /// Nowhere yet: as [`Next::Split`], on `cond` that a call the path doesn't control
    /// reaches a contract the test reads ([`Machine::aim`]).
    Aim {
        cond: ExprId,
    },
    /// Nowhere yet: the instruction runs again under `cond`, which the engine assumes; a
    /// path where it can't hold ends.
    Restrict {
        cond: ExprId,
    },
    /// Nowhere yet: the instruction runs again under `cond`, and the side where `cond`
    /// fails ends there, stuck for `reason`, before anything on it runs.
    Cut {
        cond: ExprId,
        reason: StuckReason,
    },
    /// On to the next instruction under `cond`: with `own`, a `vm.assume` or a Kontrol
    /// cheat's assumption, whose paths are counted when `cond` can't hold; without, a
    /// cheat's constraint on what it returned, which never rules a path out by itself.
    Assume {
        cond: ExprId,
        own: bool,
    },
    /// On to the next instruction if `cond` holds; a `vm.assert*` failed if not.
    Assert {
        cond: ExprId,
    },
    /// A cheat that returns one of `choices`, each on a path of its own, or with `execute`
    /// runs one of them, or on one more path returns at once.
    Choose {
        choices: Vec<CalldataChoice>,
        ret: cheat::Ret,
        execute: bool,
    },
}

/// Why a machine stopped running.
enum Pause {
    Ended(Outcome),
    Fork {
        pc: Pc,
        taken: ExprId,
        target: Word,
    },
    /// The next instruction depends on `cond`, which the path doesn't decide, such as whether
    /// memory it accesses at a symbolic offset or size stays within the limit, whether an
    /// account can pay the value it sends, or which account a symbolic address is.
    Split {
        cond: ExprId,
    },
    /// As [`Next::Likely`].
    Likely {
        cond: ExprId,
    },
    /// The next instruction reads memory where a write at a symbolic offset may have landed.
    Land(Landing),
    /// As [`Next::Aim`].
    Aim {
        cond: ExprId,
    },
    /// The host's solver found no model of the path's constraints ([`Host::model`]).
    Unreachable,
    /// The frame's index is past an assumption at `pc` of `cond`, the test's `own` or a
    /// cheat's constraint.
    Assume {
        pc: Pc,
        cond: ExprId,
        own: bool,
    },
    /// The frame's index is still at `pc`, to run again under `cond`; the side where it
    /// fails ends stuck for `reason`.
    Cut {
        pc: Pc,
        cond: ExprId,
        reason: StuckReason,
    },
    /// The frame's index is past a `vm.assert*` at `pc` of `cond`.
    Assert {
        pc: Pc,
        cond: ExprId,
    },
    /// The `createCalldata` cheat at `pc` returns one of `choices`, or `executeFromHere`
    /// runs one if `execute`: the frame's index is still at its call.
    Choose {
        pc: Pc,
        choices: Vec<CalldataChoice>,
        ret: cheat::Ret,
        execute: bool,
    },
}

/// What the engine asks of whoever runs it: compiled contracts, for the cheats that deploy
/// them, their ABIs, for `createCalldata`, the cheats it doesn't run itself, the chain it forks
/// from, the test's own functions, and models of a path's constraints.
pub trait Host {
    /// The creation code of `id`, a Foundry artifact name such as `"src/Token.sol:Token"`.
    fn artifact(&self, id: &str) -> Option<Vec<u8>>;

    /// The calls `createCalldata` may return for `target`: one per function, and per
    /// combination of lengths of its dynamic parameters, in a fixed order. View and pure
    /// functions only if `include_view`. Fresh variables are named starting with
    /// `prefix`. `Err` says why there are none.
    fn calldata(
        &self,
        _pool: &mut ExprPool,
        _target: &CalldataTarget,
        _include_view: bool,
        _prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        Err(String::from("the host has no contract ABIs"))
    }

    /// A Foundry cheat the engine doesn't run itself, on concrete `args`: the data it
    /// returns, or reverts with, or `None` if the host doesn't run it either. It must be
    /// pure: it sees nothing but its arguments and changes nothing, so the engine's own
    /// cheats, which can, keep the exhaustive table. The engine asks only for selectors not
    /// in that table, so a host can't replace one of them.
    fn cheat(&self, _selector: [u8; 4], _args: &[u8]) -> Option<Result<Vec<u8>, Vec<u8>>> {
        None
    }

    /// The chain state the run forks from: accounts and slots no path holds are read from
    /// it. It never changes, so what a path reads doesn't depend on which path read first.
    fn fork(&self) -> Option<&Arc<ouroboros_fork::Fork>> {
        None
    }

    /// Whether [`Host::cheat`] runs `selector`.
    fn runs_cheat(&self, _selector: [u8; 4]) -> bool {
        false
    }

    /// `envOr(name, default)` with a static default type, run on `args` with the default
    /// zeroed, so that the engine can take a symbolic one; `None` for any other cheat. It
    /// must say nothing about the variable's value.
    fn env_or(&self, _selector: [u8; 4], _args: &[u8]) -> Option<EnvOr> {
        None
    }

    /// The test contract and the selectors of its tests and setup hooks, which a call to a
    /// symbolic address, or by another contract, is taken not to re-enter: the address may
    /// be the test contract, but a deployed protocol never calls a test.
    fn harness(&self) -> Option<(Address, &[[u8; 4]])> {
        None
    }

    /// A model of `constraints`, for a path that has no witness to take a symbolic size's
    /// value from ([`Config::size_values`]).
    fn model(&self, _pool: &mut ExprPool, _constraints: &[ExprId]) -> Solved {
        Solved::Unknown
    }
}

/// What [`Host::model`] found.
#[derive(Clone, Debug)]
pub enum Solved {
    Model(Model),
    /// No model: no input reaches the path.
    Unreachable,
    Unknown,
}

/// What an `envOr` cheat does whatever its default.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EnvOr {
    /// The variable is set: the data returned.
    Returns(Vec<u8>),
    /// The data reverted with, as for malformed arguments.
    Reverts(Vec<u8>),
    /// The default, decoded as the type.
    Default(EnvType),
}

/// A static `envOr` default type, by how decoding cleans the word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvType {
    /// Nonzero is true.
    Bool,
    /// The low 160 bits.
    Address,
    /// The whole word.
    Word,
}

/// The contract `createCalldata` makes calldata for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CalldataTarget {
    /// The one whose deployed code this is.
    Code(Vec<u8>),
    /// By name, optionally in `file`.
    Name {
        file: Option<String>,
        contract: String,
    },
    /// The one whose deployed code this is, as a handler `executeFromHere` runs: only the
    /// functions an invariant search would call, never `receive` or `fallback`. With the
    /// accounts that exist where it runs, in address order, each with whether it has code,
    /// and the addresses `vm.label` named, which a host may draw address arguments from.
    Handler {
        code: Vec<u8>,
        accounts: Vec<(Address, bool)>,
        labels: Vec<Address>,
    },
}

/// One call `createCalldata` may return.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalldataChoice {
    /// The function's signature, `foo(uint256[])`, or `receive()` or `fallback()`.
    pub signature: Rc<str>,
    pub bytes: Rc<[Byte]>,
    /// What the path must also assume for this call, if anything.
    pub condition: Option<ExprId>,
}

/// A host without artifacts.
pub struct NoArtifacts;

impl Host for NoArtifacts {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }
}

/// Explores the transaction `env` describes, from the accounts and block it describes.
pub fn explore(pool: &mut ExprPool, program: &Program, env: &Env, config: &Config) -> Exploration {
    let state = State::new(pool, program, env);
    explore_tx(pool, &state, &TxInput::new(env), config, &NoArtifacts)
}

/// Explores `tx` from `state`, which must come from `pool`.
pub fn explore_tx(
    pool: &mut ExprPool,
    state: &State,
    tx: &TxInput,
    config: &Config,
    host: &dyn Host,
) -> Exploration {
    explore_tx_until(pool, state, tx, config, host, &mut |_, _| false)
}

/// As [`explore_tx`], handing `stop` the paths ended so far, in the order
/// [`Exploration::paths`] lists them, before each machine it follows: at every fork, so a
/// call that splits for long without ending a path still stops. Once `stop` returns true,
/// the paths not yet followed are dropped, so the exploration has only the paths that
/// ended before then.
pub fn explore_tx_until(
    pool: &mut ExprPool,
    state: &State,
    tx: &TxInput,
    config: &Config,
    host: &dyn Host,
    stop: &mut dyn FnMut(&mut ExprPool, &[Path]) -> bool,
) -> Exploration {
    let mut lane = Lane::default();
    let mut paths = Vec::new();
    match start(pool, state, tx, config, host.fork()) {
        Ok(machine) => lane.group.pending.push(machine),
        Err(path) => paths.push(path),
    }
    let mut branches = Branches::default();
    let mut forks = BTreeMap::new();
    let mut recorded = Sides::default();
    let mut assumed_away = 0;
    let mut followed = 1;
    let mut reported = 0;
    let mut models = config.model_queries;
    let mut lanes = Lanes {
        turn: if config.hunt.is_some() { 1 } else { LANE_TURN },
        ..Lanes::default()
    };
    let mut built = pool.len();
    let mut hunt = Hunt::default();
    let mut valued = evaluated();
    let mut dropped = 0;
    loop {
        let spent = 1 + (pool.len() - built) as u64;
        lane.cost += spent;
        built = pool.len();
        let dives = config.hunt.is_some() && config.hunt_dives;
        if dives {
            let now = evaluated();
            hunt.spend(spent + (now - valued) / NODES_AN_EXPRESSION);
            valued = now;
        }
        // A hunt follows a path until one ends before another function or group has its turn, or
        // in a dive until it has cost enough or has none left: some calls fork for minutes before
        // a path ends.
        let started = hunt.ended != paths.len() + hunt.lost
            || lane.group.is_empty()
            || (dives && hunt.turn_over(&lane.group));
        if dives && started {
            hunt.end_turn(&mut lane.group, hunt.ended != paths.len() + hunt.lost);
        }
        if config.hunt.is_none() || started {
            lanes.turn(&mut lane);
            lane.queue.turn(&mut lane.group);
        }
        let next = if config.hunt.is_some() && started {
            hunt.ended = paths.len() + hunt.lost;
            if dives {
                hunt.dive(&mut lane.group)
            } else {
                hunt.start(&mut lane.group, config)
            }
        } else if dives {
            hunt.next(&mut lane.group)
        } else {
            lane.group.next()
        };
        let Some(mut machine) = next else {
            break;
        };
        if config.hunt.is_some_and(|most| hunt.taken >= most) {
            dropped = 1 + lanes.paths + lane.len();
            break;
        }
        hunt.taken += 1;
        // With `hunt_unwitnessed` the path a hunt starts runs even without a witness, and one
        // that was parked isn't parked again at each fork further on. Of the dives only a parked
        // path's runs so: a path without a witness that another comes to is parked.
        let waited = if dives {
            hunt.parked
        } else {
            config.hunt.is_some() && config.hunt_unwitnessed && (started || hunt.parked)
        };
        if !waited
            && config.defer_unwitnessed
            && machine.witness.is_none()
            && !lane.group.pending.is_empty()
        {
            lane.group.parked.push(machine);
            continue;
        }
        if dives {
            hunt.ran = true;
            machine.segment = hunt.follow(machine.segment);
        }
        lane.queue.spend(
            &mut lane.group,
            1 + CHAINED_WRITE_COST * machine.frame.memory.writes_chained(),
        );
        if stop(pool, &paths) {
            dropped = 1 + lanes.paths + lane.len();
            break;
        }
        // What `stop` builds is no lane's: how much depends on when the solvers answer, which
        // must not change the order.
        built = pool.len();
        valued = evaluated();
        if !machine.settle(pool, config, &mut branches, &mut recorded) {
            hunt.lost += 1;
            continue;
        }
        let waiting = lanes.paths + lane.len();
        crate::progress::update(paths.len() - reported, waiting + 1);
        reported = paths.len();
        let (pc, taken, target) = match machine.run(pool, config, host, &mut models) {
            Pause::Ended(outcome) => {
                paths.push(machine.finish(outcome));
                continue;
            }
            Pause::Fork { pc, taken, target } => (pc, taken, target),
            // The branch checker let it through, but no input reaches it.
            Pause::Unreachable => {
                hunt.lost += 1;
                branches.infeasible += 1;
                continue;
            }
            Pause::Split { cond } => {
                // The same instruction runs again on each side, now decided by the path;
                // the side where `cond` fails runs first.
                let not = well_sorted(pool.not(cond));
                let at = machine.here();
                let mut search = Search::Now;
                for cond in [cond, not] {
                    let side = machine.side_with(
                        pool,
                        config,
                        at,
                        cond,
                        &mut branches,
                        &mut recorded,
                        search,
                    );
                    if let Some(side) = side {
                        lane.group.pending.push(side);
                    } else if machine.witness.is_none() {
                        // The other side is then the whole path, which was searched for a
                        // witness when it lost its own.
                        search = Search::Never;
                    }
                }
                continue;
            }
            Pause::Likely { cond } => {
                let at = machine.here();
                let not = well_sorted(pool.not(cond));
                lane.queue.leave(machine.waiting(pool, at, not));
                if let Some(side) =
                    machine.side(pool, config, at, cond, &mut branches, &mut recorded)
                {
                    lane.group.pending.push(side);
                }
                continue;
            }
            Pause::Aim { cond } => {
                let at = machine.here();
                let not = well_sorted(pool.not(cond));
                if let Some(side) =
                    machine.side(pool, config, at, cond, &mut branches, &mut recorded)
                {
                    lane.queue.push(Group {
                        pending: Pending::from(side),
                        cost: 0,
                        kind: Kind::Aimed,
                        ..Group::default()
                    });
                }
                if let Some(side) =
                    machine.side(pool, config, at, not, &mut branches, &mut recorded)
                {
                    lane.group.pending.push(side);
                }
                continue;
            }
            Pause::Land(Landing { missed, hits }) => {
                let at = machine.here();
                let mut rest = pool.bool_const(true);
                for &side in missed.iter().chain(&hits) {
                    let not = well_sorted(pool.not(side));
                    rest = well_sorted(pool.and(rest, not));
                }
                for hit in hits {
                    lane.queue.push(Group {
                        pending: Pending::from(machine.waiting(pool, at, hit)),
                        cost: lane.group.cost,
                        kind: lane.group.kind,
                        ..Group::default()
                    });
                }
                if pool.bool_value(rest) != Some(false) {
                    let mut side = machine.waiting(pool, at, rest);
                    side.landed = true;
                    lane.queue.leave(side);
                }
                // Ruling out the places writes can land seldom rules out the path, so stage 2B
                // isn't worth its time: a side left open is followed, as any other is.
                if let Some(missed) = missed
                    && let Some(mut side) = machine.side_with(
                        pool,
                        config,
                        at,
                        missed,
                        &mut branches,
                        &mut recorded,
                        Search::Later,
                    )
                {
                    side.unchecked = None;
                    side.landed = true;
                    lane.group.pending.push(side);
                }
                continue;
            }
            Pause::Assume { pc, cond, own } => {
                // As in halmos and forge --symbolic, not concrete forge: a `vm.assume` holds
                // on the whole path, at any call depth. Where its condition fails, the path
                // is dropped, never a revert its caller could catch, so assumptions inside
                // a contract (halmos-helpers-lib's dozens) prune as their authors meant. The
                // excluded side ends there, as a path the runners count but never replay.
                if own {
                    let not = well_sorted(pool.not(cond));
                    if let Some(rejected) =
                        machine.side(pool, config, pc, not, &mut branches, &mut recorded)
                    {
                        paths.push(rejected.finish(Outcome::AssumedAway));
                    }
                }
                match machine.side(pool, config, pc, cond, &mut branches, &mut recorded) {
                    Some(side) => lane.group.pending.push(side),
                    None if own => assumed_away += 1,
                    None => {}
                }
                continue;
            }
            Pause::Cut { pc, cond, reason } => {
                let fails = well_sorted(pool.not(cond));
                if let Some(cut) =
                    machine.side(pool, config, pc, fails, &mut branches, &mut recorded)
                {
                    paths.push(cut.finish(Outcome::Stuck(Stuck { pc, reason })));
                }
                if let Some(side) =
                    machine.side(pool, config, pc, cond, &mut branches, &mut recorded)
                {
                    lane.group.pending.push(side);
                }
                continue;
            }
            Pause::Assert { pc, cond } => {
                let fails = well_sorted(pool.not(cond));
                if let Some(failed) =
                    machine.side(pool, config, pc, fails, &mut branches, &mut recorded)
                {
                    paths.push(failed.finish(Outcome::AssertionFailed { pc }));
                }
                if let Some(held) =
                    machine.side(pool, config, pc, cond, &mut branches, &mut recorded)
                {
                    lane.group.pending.push(held);
                }
                continue;
            }
            Pause::Choose {
                pc,
                choices,
                ret,
                execute,
            } => {
                let at = Picking { pc, ret, execute };
                let mut sides: Vec<(Rc<str>, Waiting)> = Vec::new();
                // The first side taken continues this path; each later one is a new path.
                let mut first = true;
                // `executeFromHere`'s path that calls nothing comes last.
                let choices = choices.into_iter().map(Some).chain(execute.then_some(None));
                // Only a path's first call in the transaction: a sequence of calls would leave
                // as many paths waiting as it has orders. A path from an aimed or late group
                // stays there, or its turns would be the plain ones'.
                let split = !execute
                    && lane.function.is_empty()
                    && matches!(lane.group.kind, Kind::Plain)
                    && !(machine.created.iter().skip(machine.tx.made))
                        .any(|created| matches!(created, Created::Calldata { .. }));
                for choice in choices {
                    let mut side = None;
                    if let Some(cond) = choice.as_ref().and_then(|choice| choice.condition) {
                        side = machine.side(pool, config, pc, cond, &mut branches, &mut recorded);
                        if side.is_none() {
                            continue;
                        }
                    }
                    if !std::mem::take(&mut first) {
                        if followed >= config.path_limit {
                            let side = side.unwrap_or_else(|| machine.clone());
                            paths.push(side.finish(Outcome::Stuck(Stuck {
                                pc,
                                reason: StuckReason::PathLimit,
                            })));
                            continue;
                        }
                        followed += 1;
                    }
                    let function = (choice.as_ref())
                        .map_or_else(Rc::default, |choice| Rc::clone(&choice.signature));
                    if let Some(mut side) = side {
                        side.pick = Some(Box::new(Pick { at, choice }));
                        sides.push((function, Waiting::from(side)));
                    } else if let Some((last, waiting)) = sides.last_mut()
                        && *last == function
                        && let Some(picks) = &mut waiting.picks
                    {
                        picks.choices.push_back(choice);
                    } else {
                        let waiting = Waiting {
                            machine: Box::new(machine.clone()),
                            picks: Some(Picks {
                                at,
                                choices: VecDeque::from([choice]),
                            }),
                        };
                        sides.push((function, waiting));
                    }
                }
                if split {
                    lanes.split(&lane, sides);
                    // Every function's calldata was built here, which is no lane's either: a
                    // function whose contract comes late would start behind by what the
                    // others' took. Puppet V2's `borrow`, 12 steps, waited for 28,000 steps of
                    // the router's functions.
                    built = pool.len();
                } else {
                    // The first choice runs first.
                    for (_, side) in sides.into_iter().rev() {
                        lane.group.pending.push_waiting(side);
                    }
                }
                continue;
            }
        };
        let not_taken = well_sorted(pool.not(taken));
        let picked = (lane.function.is_empty() && matches!(lane.group.kind, Kind::Plain))
            .then(|| machine.picked(pool, taken))
            .flatten();
        let site = (machine.frame.call.account, pc);
        let head = machine.frame.loop_head(pc);
        let mut bounded = |pool: &mut ExprPool,
                           side: Option<Machine>,
                           which,
                           branches: &mut Branches,
                           recorded: &mut Sides| {
            let mut side = side?;
            if side.frame.follow(&head, which, config.loop_bound) {
                Some(side)
            } else {
                if !side.settle(pool, config, branches, recorded) {
                    return None;
                }
                paths.push(side.finish(Outcome::Stuck(Stuck {
                    pc,
                    reason: StuckReason::LoopBound,
                })));
                None
            }
        };
        let mut decided = Branches::default();
        let jumped = machine.side_with(
            pool,
            config,
            pc,
            taken,
            &mut decided,
            &mut recorded,
            Search::Later,
        );
        let jumped = bounded(pool, jumped, Side::Jumped, &mut decided, &mut recorded);
        let fell_through = machine.side_with(
            pool,
            config,
            pc,
            not_taken,
            &mut decided,
            &mut recorded,
            Search::Later,
        );
        let fell_through = bounded(
            pool,
            fell_through,
            Side::FellThrough,
            &mut decided,
            &mut recorded,
        );
        branches += decided;
        let fork = forks.entry(site).or_insert_with(Fork::default);
        fork.both += u64::from(jumped.is_some() && fell_through.is_some());
        fork.branches += decided;
        if let Some(mut jumped) = jumped {
            jumped.branched(pc, true);
            if followed >= config.path_limit && fell_through.is_some() {
                // One that is infeasible after all is dropped alone: the side that falls
                // through goes on.
                if jumped.settle(pool, config, &mut branches, &mut recorded) {
                    paths.push(jumped.finish(Outcome::Stuck(Stuck {
                        pc,
                        reason: StuckReason::PathLimit,
                    })));
                }
            } else {
                if fell_through.is_some() {
                    followed += 1;
                }
                match jump(&jumped.frame.program, target) {
                    Ok(index) => {
                        jumped.frame.index = index;
                        match &picked {
                            Some((function, Side::Jumped)) => {
                                lanes.split(
                                    &lane,
                                    vec![(Rc::clone(function), Waiting::from(jumped))],
                                );
                            }
                            Some((_, Side::FellThrough)) | None => lane.group.pending.push(jumped),
                        }
                    }
                    Err(_) if !jumped.settle(pool, config, &mut branches, &mut recorded) => {}
                    // An invalid jump, with no revert data to judge.
                    Err(Exit::Halt(halt)) => match jumped.end_frame(pool, config, halt) {
                        Some(outcome) => paths.push(jumped.finish(outcome)),
                        None => lane.group.pending.push(jumped),
                    },
                    Err(Exit::Stuck(reason)) => {
                        paths.push(jumped.finish(Outcome::Stuck(Stuck { pc, reason })));
                    }
                    Err(Exit::Open(_)) => {
                        let reason = StuckReason::SymbolicCheatArgument;
                        paths.push(jumped.finish(Outcome::Stuck(Stuck { pc, reason })));
                    }
                }
            }
        }
        if let Some(mut fell_through) = fell_through {
            fell_through.branched(pc, false);
            fell_through.frame.index += 1;
            match picked {
                Some((function, Side::FellThrough)) => {
                    lanes.split(&lane, vec![(function, Waiting::from(fell_through))]);
                }
                Some((_, Side::Jumped)) | None => lane.group.pending.push(fell_through),
            }
        }
    }
    crate::progress::update(paths.len() - reported, 0);
    Exploration {
        paths,
        branches,
        forks,
        infeasible: recorded.infeasible,
        inconclusive: recorded.inconclusive,
        assumed_away,
        dropped,
    }
}

/// The machine that runs `tx` from `state`, reading `fork`'s chain state where it holds
/// none, or the path of a transaction that ends before its first instruction.
fn start(
    pool: &mut ExprPool,
    state: &State,
    tx: &TxInput,
    config: &Config,
    fork: Option<&Arc<ouroboros_fork::Fork>>,
) -> Result<Machine, Path> {
    debug_assert_eq!(state.pool, pool.id(), "a state from another pool");
    let mut constraints = state.constraints.clone();
    let mut witness = state.witness.clone();
    let mut verified = state.verified;
    let hint = state.hint.clone();
    let mut world = state.world.clone();
    let (machine_tx, call, program) = inputs(
        pool,
        config,
        state,
        tx,
        &mut world,
        &mut constraints,
        fork.map(Arc::as_ref),
    );
    if let Some(witness) = &mut witness
        && starting_witness(pool, tx, &call, witness)
    {
        verified = 0;
    }
    match program {
        Ok(program) => Ok(Machine {
            world,
            block: state.block,
            tx: Rc::new(machine_tx),
            frame: Frame::new(program, call),
            callers: Vector::new(),
            logs: Vector::new(),
            pranks: state.pranks.clone(),
            expected_revert: None,
            expected_emits: Vec::new(),
            expected_calls: Vec::new(),
            expected_creates: Vec::new(),
            assumed_no_revert: None,
            mocks: state.mocks.clone(),
            block_hashes: state.block_hashes.clone(),
            hooks: state.hooks.clone(),
            records: state.records.clone(),
            suspended: None,
            hashed: hook::Hashes::default(),
            halting: None,
            created: state.created.iter().cloned().collect(),
            nested_panics: Vector::new(),
            snapshots: state.snapshots.clone(),
            history_unknown: state.history_unknown,
            arbitrary: state.arbitrary.clone(),
            marks: state.marks,
            labels: state.labels.clone(),
            delegations: state.delegations.clone(),
            blob_hashes: state.blob_hashes.clone(),
            enables: 0,
            reentries: 0,
            harness_split: false,
            landed: false,
            pick: None,
            dive: 0,
            segment: 0,
            unpinned: false,
            swept: false,
            guessed: None,
            watched: OrdSet::new(),
            steps: 0,
            gas_reads: 0,
            constraints,
            index: Rc::clone(&state.index),
            bounds: alias::PathBounds::default(),
            witness,
            verified,
            hint,
            unchecked: None,
            size_splits: OrdMap::new(),
            trail: config.trail.then(Trail::new),
            access: config.access.then(Access::default),
            wraps: Vector::new(),
            hardfork: config.hardfork,
            fork: fork.cloned(),
        }),
        Err(outcome) => Err(Path {
            outcome,
            state: State {
                constraints,
                witness,
                verified,
                nested_panics: Vec::new(),
                ..state.clone()
            },
            logs: Vec::new(),
            trail: None,
            access: None,
            wraps: Vector::new(),
        }),
    }
}

/// Whether `cond` and the constraints past the first `verified`, which `witness` is known
/// to satisfy, hold under it.
fn witness_holds(
    pool: &ExprPool,
    constraints: &[ExprId],
    verified: usize,
    witness: &Model,
    cond: ExprId,
) -> bool {
    let mut evaluator = Evaluator::new(pool, witness);
    let mut holds = |id: ExprId| evaluator.eval(id) == Value::Bool(true);
    let (known, rest) = constraints.split_at(verified.min(constraints.len()));
    if cfg!(debug_assertions) {
        assert!(
            known.iter().all(|&id| holds(id)),
            "the witness breaks a constraint counted as verified"
        );
    }
    holds(cond) && rest.iter().all(|&id| holds(id))
}

/// The sides of forks [`Exploration`] reports with their constraints.
#[derive(Default)]
struct Sides {
    infeasible: Vec<Vec<ExprId>>,
    inconclusive: Vec<Inconclusive>,
}

/// What every frame of a transaction shares: its inputs, made symbolic once at the start so
/// every read sees the same value, and the state it started from.
struct Tx {
    pool: PoolId,
    gasprice: Word,
    /// The world before the transaction, which a failed one leaves as it was.
    start: World,
    /// For a transaction that creates a contract, where its code goes.
    creates: Option<Address>,
    /// How many values the transactions before made: [`Machine::created`] goes on from theirs.
    made: usize,
    /// The calls the host offered `createCalldata` and `executeFromHere`, by the name their
    /// variables start with: paths that reach the same cheat share them, as each path is a query
    /// of its own and none is offered the same ones twice. Kept no longer than the transaction:
    /// a reverted one leaves its constraints but not what it created, so the next one's names
    /// start over.
    offers: RefCell<Vec<Offer>>,
    /// The variables the `create*` cheats gave, by how many values their path had made, their
    /// name and their sort: shared and kept as `offers` are.
    inputs: RefCell<FxHashMap<(usize, String, Sort), ExprId>>,
}

/// What the host offered for one target.
struct Offer {
    target: CalldataTarget,
    include_view: bool,
    prefix: String,
    choices: Vec<CalldataChoice>,
}

/// The values `COINBASE`, `TIMESTAMP` and the other block instructions read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Block {
    coinbase: Word,
    timestamp: Word,
    number: Word,
    prevrandao: Word,
    gaslimit: Word,
    chainid: Word,
    basefee: Word,
    blobbasefee: Word,
}

/// The state calls change, and a failed call restores.
#[derive(Clone, PartialEq, Eq)]
struct World {
    /// Every account that exists, with its code, which may be empty.
    code: OrdMap<Address, Rc<Program>>,
    storage: OrdMap<Address, Storage>,
    /// Transient storage, which starts as zero in every transaction: empty between them.
    transient: OrdMap<Address, Storage>,
    /// The slots accessed in the transaction: empty between them.
    warm: arbitrary::Warm,
    /// By [`account_key`], so any address has one; missing accounts have none.
    balances: Storage,
    /// Missing accounts have nonce zero.
    nonces: OrdMap<Address, u64>,
    /// The symbolic senders of isolated calls whose nonce bump is still to apply, oldest
    /// first. Which account each one is gets settled only where a nonce or an account's
    /// existence is read ([`Machine::settle_nonces`]): splitting on it at every call
    /// multiplied the paths of a test that never reads a nonce by the number of accounts at
    /// each call.
    pending_nonces: Vector<Word>,
    /// The accounts a create made in the transaction, which `SELFDESTRUCT` deletes from
    /// Cancun on (EIP-6780): empty between transactions.
    created: OrdSet<Address>,
    /// The accounts `SELFDESTRUCT` deletes when the transaction ends: empty between them.
    destroyed: OrdSet<Address>,
    /// The accounts at symbolic addresses, which a create made or a symbolic sender
    /// created from: each one's id, which keys it everywhere above, with its address as a
    /// word, which is all the program ever sees.
    symbolic: OrdMap<Address, Word>,
}

impl World {
    /// Whether the two worlds hold the same code, storage, balances, transient storage and
    /// accounts, as halmos's `snapshotState` compares the first three. Not nonces or warm
    /// slots: a call `isolate` runs moves its sender's nonce even if it fails, and a read
    /// warms a slot, so with them no call would leave the world as it was.
    fn same_contents(&self, other: &Self) -> bool {
        self.code == other.code
            && self.storage == other.storage
            && self.balances == other.balances
            && self.transient == other.transient
            && self.symbolic == other.symbolic
            && self.created == other.created
            && self.destroyed == other.destroyed
    }

    /// Feeds `hasher` what later transactions can read of this world, by content: which
    /// accounts exist, storage, balances and nonces, each word by `word`. Not code: renaming
    /// a function changes its contract's code and not what the code does, and the order
    /// must not follow names. Transient storage and warm slots are empty between
    /// transactions.
    fn hash_content(&self, hasher: &mut impl Hasher, word: &impl Fn(Word) -> u64) {
        for address in self.code.keys() {
            address.hash(hasher);
        }
        for (address, storage) in &self.storage {
            address.hash(hasher);
            storage.hash_content(hasher, word);
        }
        self.balances.hash_content(hasher, word);
        self.nonces.hash(hasher);
        for &sender in &self.pending_nonces {
            word(sender).hash(hasher);
        }
        for (id, &address) in &self.symbolic {
            (id, word(address)).hash(hasher);
        }
    }

    /// This world with each expression it holds replaced by `f`'s image of it, code's
    /// symbolic bytes among them.
    fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        let storages = |storages: &OrdMap<Address, Storage>, f: &mut _| {
            storages
                .iter()
                .map(|(&address, storage)| (address, storage.map_exprs(f)))
                .collect()
        };
        Self {
            code: self
                .code
                .iter()
                .map(|(&address, program)| {
                    let mapped = if program.symbolic_bytes().is_some() {
                        Rc::new(program.map_exprs(f))
                    } else {
                        Rc::clone(program)
                    };
                    (address, mapped)
                })
                .collect(),
            storage: storages(&self.storage, f),
            transient: storages(&self.transient, f),
            warm: self.warm.map_exprs(f),
            balances: self.balances.map_exprs(f),
            nonces: self.nonces.clone(),
            pending_nonces: self
                .pending_nonces
                .iter()
                .map(|sender| sender.map_expr(f))
                .collect(),
            symbolic: self
                .symbolic
                .iter()
                .map(|(&id, &address)| (id, address.map_expr(f)))
                .collect(),
            created: self.created.clone(),
            destroyed: self.destroyed.clone(),
        }
    }

    /// [`World::map_exprs`] with each storage [`Storage::replayed`], so a key or value
    /// whose image is a constant is held as one, and writes back left out but in the
    /// accounts `marked` names, whose writes stop reads generating values.
    fn replayed(
        &self,
        pool: &mut ExprPool,
        f: &mut impl FnMut(ExprId) -> ExprId,
        marked: &impl Fn(Address) -> bool,
    ) -> Self {
        let mut storages = |storages: &OrdMap<Address, Storage>, f: &mut _| {
            storages
                .iter()
                .map(|(&address, storage)| (address, storage.replayed(pool, f, !marked(address))))
                .collect()
        };
        let storage = storages(&self.storage, f);
        let transient = storages(&self.transient, f);
        Self {
            storage,
            transient,
            balances: self.balances.replayed(pool, f, true),
            pending_nonces: self
                .pending_nonces
                .iter()
                .map(|sender| sender.map_folded(pool, f))
                .collect(),
            symbolic: self
                .symbolic
                .iter()
                .map(|(&id, &address)| (id, address.map_folded(pool, f)))
                .collect(),
            ..self.map_exprs(f)
        }
    }

    /// The nonces that can change what code does. Only a create, as its sender's, and some
    /// cheats (`cheat::nonce_use`) read a nonce's value, so an account's counts if its own code can
    /// create, or can delegate where any code can create, as a proxy's. Every account's counts
    /// if some code can both prank and create, itself or by delegating, which picks any account
    /// as the sender, or can call one of those cheats. An EIP-7702 account's code is the one it
    /// delegates to. Code that isn't in the world yet, as what `deployCode` will deploy, isn't
    /// seen: two states that only it can tell apart count as one. An `EXTCODEHASH` reads whether an account without code has a
    /// nonce at all, and so does a create at its address, which fails if it has one: where some
    /// code can do either, such an account's counts as 1.
    fn usable_nonces(&self) -> OrdMap<Address, u64> {
        let uses = |program: &Program| match cheats::delegated_to(program.code()) {
            Some(implementation) => (self.code.get(&implementation))
                .map_or(NonceUses::ALL, |program| {
                    program.nonce_uses(cheat::nonce_use)
                }),
            None => program.nonce_uses(cheat::nonce_use),
        };
        let any_creates = self.code.values().any(|program| uses(program).creates);
        let any_sender = self.code.values().any(|program| {
            let uses = uses(program);
            let creates = uses.creates || (uses.delegates && any_creates);
            (creates && uses.pranks) || uses.reads
        });
        if any_sender {
            return self.nonces.clone();
        }
        let any_hashes = self.code.values().any(|program| uses(program).hashes);
        let any_sees = any_creates || any_hashes;
        self.nonces
            .iter()
            .filter_map(|(&address, &nonce)| {
                let program = self.code.get(&address);
                let used = program.is_some_and(|program| {
                    let uses = uses(program);
                    uses.creates || (uses.delegates && any_creates)
                });
                let no_code = program.is_none_or(|program| program.code().is_empty());
                if used {
                    Some((address, nonce))
                } else {
                    (any_sees && no_code && nonce != 0).then_some((address, 1))
                }
            })
            .collect()
    }

    /// This world with each storage in [`Storage::canonical`] form, and without the
    /// storages that then read zero as untouched, which a missing one reads too, and with
    /// only [`World::usable_nonces`].
    fn canonical(&self) -> Self {
        let storages = |storages: &OrdMap<Address, Storage>| {
            storages
                .iter()
                .map(|(&address, storage)| (address, storage.canonical()))
                .filter(|(_, storage)| !storage.is_untouched_zero())
                .collect()
        };
        Self {
            storage: storages(&self.storage),
            transient: storages(&self.transient),
            balances: self.balances.canonical(),
            nonces: self.usable_nonces(),
            ..self.clone()
        }
    }
}

impl Block {
    /// Every value the block holds, in a fixed order.
    fn words(&self) -> [Word; 8] {
        [
            self.coinbase,
            self.timestamp,
            self.number,
            self.prevrandao,
            self.gaslimit,
            self.chainid,
            self.basefee,
            self.blobbasefee,
        ]
    }

    /// This block with each symbolic value replaced by `f`'s image of it.
    fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            coinbase: self.coinbase.map_expr(f),
            timestamp: self.timestamp.map_expr(f),
            number: self.number.map_expr(f),
            prevrandao: self.prevrandao.map_expr(f),
            gaslimit: self.gaslimit.map_expr(f),
            chainid: self.chainid.map_expr(f),
            basefee: self.basefee.map_expr(f),
            blobbasefee: self.blobbasefee.map_expr(f),
        }
    }
}

/// Shows each account's code by its length: the bytes would bury everything else.
impl std::fmt::Debug for World {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let code: BTreeMap<_, _> = self
            .code
            .iter()
            .map(|(address, program)| (address, program.code().len()))
            .collect();
        f.debug_struct("World")
            .field("code_sizes", &code)
            .field("storage", &self.storage)
            .field("transient", &self.transient)
            .field("warm", &self.warm)
            .field("balances", &self.balances)
            .field("nonces", &self.nonces)
            .field("pending_nonces", &self.pending_nonces)
            .field("symbolic", &self.symbolic)
            .field("created", &self.created)
            .field("destroyed", &self.destroyed)
            .finish()
    }
}

impl World {
    /// At the end of a transaction: the accounts `SELFDESTRUCT` destroyed lose their code,
    /// storage, nonce and balance. Not at the end of a call forge's `isolate` runs as a
    /// transaction of its own: forge 1.8.6 merges its state, self-destructed accounts
    /// among it, into the outer transaction's, and keeps the accounts that transaction
    /// created marked as created.
    fn end_tx(&mut self) {
        for address in std::mem::take(&mut self.destroyed) {
            self.code.remove(&address);
            self.storage.remove(&address);
            self.nonces.remove(&address);
            let word = self.account_word(address);
            self.balances.store(word, Word::Concrete(U256::ZERO));
        }
        self.created = OrdSet::new();
    }

    /// Copies the account at `address` from `fork` into this world, if the world doesn't
    /// have it and the fork has one.
    fn load_remote(&mut self, fork: &ouroboros_fork::Fork, address: Address) -> Result<(), Exit> {
        // The cheat, svm and console addresses are the test runner's, not the chain's.
        if self.code.contains_key(&address) || [CHEATCODES, SVM, CONSOLE].contains(&address) {
            return Ok(());
        }
        let remote = fork
            .account(address)
            .map_err(|_| Exit::Stuck(StuckReason::ForkFetch))?;
        if remote.is_empty() {
            return Ok(());
        }
        self.code
            .insert(address, Rc::new(Program::decode(&remote.code)));
        self.storage.insert(address, Storage::remote(address));
        if remote.nonce != 0 {
            self.nonces.insert(address, remote.nonce);
        }
        if let Word::Concrete(key) = address_word(address) {
            self.balances.seed(key, remote.balance);
        }
        Ok(())
    }

    /// Makes the account at `address` exist, without code if it had none.
    fn exist(&mut self, address: Address) {
        self.code
            .entry(address)
            .or_insert_with(|| Rc::new(Program::decode(&[])));
    }

    fn nonce(&self, address: Address) -> u64 {
        debug_assert!(
            self.pending_nonces.is_empty(),
            "a nonce read before the pending bumps were settled"
        );
        self.nonces.get(&address).copied().unwrap_or(0)
    }

    /// The address of the account `account` keys, as a word: its symbolic address for an
    /// account at one. Every word the program sees for an account, and
    /// every balance key, goes through here, so an id never reaches either.
    fn account_word(&self, account: Address) -> Word {
        self.symbolic
            .get(&account)
            .copied()
            .unwrap_or_else(|| address_word(account))
    }

    /// The id for the next account at a symbolic address.
    fn next_id(&self) -> Address {
        let count = U256::from(self.symbolic.len());
        Address::from_word(B256::from((ACCOUNT_ID_PREFIX << 64usize) | count))
    }
}

/// Whether `address` is in the range the engine keeps for ids of accounts at symbolic
/// addresses. A program reaches one with probability about `2^-96`, and the path is stuck.
fn reserved(address: Address) -> bool {
    U256::from_be_slice(address.as_slice()) >> 64usize == ACCOUNT_ID_PREFIX
}

/// What one frame runs with.
struct Call {
    /// Whose storage and logs the frame uses: the callee's, or the caller's for
    /// `DELEGATECALL` and `CALLCODE`.
    account: Address,
    /// Whose code the frame runs: the callee's, its EIP-7702 delegate's, or for a create
    /// the new account's.
    code: Address,
    /// `ADDRESS`: `account` as a word.
    address: Word,
    caller: Word,
    /// `ORIGIN`: the transaction's, unless a prank changed it for this call.
    origin: Word,
    callvalue: Word,
    calldata: CallInput,
    /// Inside a `STATICCALL`, where nothing may change state.
    is_static: bool,
    /// What `GAS` reads no more than, if the call or one around it named so little gas that it
    /// matters.
    most_gas: Option<ExprId>,
}

/// The transaction's inputs, its own frame's, and the code that frame runs: the target's,
/// or the initcode, whose contract `world` then holds. If the transaction can't start, the
/// outcome it ends with instead: a creating transaction with too much initcode, or at an
/// address already in use, fails, and one from a symbolic caller is stuck, because the
/// address it creates is symbolic. One whose target `fork` can't give, or whose new contract's
/// balance has too many writes to read, is stuck too.
fn inputs(
    pool: &mut ExprPool,
    config: &Config,
    state: &State,
    tx: &TxInput,
    world: &mut World,
    constraints: &mut Vec<ExprId>,
    fork: Option<&ouroboros_fork::Fork>,
) -> (Tx, Call, Result<Rc<Program>, Outcome>) {
    let start = state.world.clone();
    let mut address = |input: Input<Address>, name: &str| match input {
        Input::Concrete(address) => address_word(address),
        Input::Symbolic => word::fresh_address(pool, name),
        Input::Given(id) => Word::from_expr(pool, id),
    };
    let caller = address(tx.caller, "caller");
    let origin = address(tx.origin, "origin");
    let callvalue = value(pool, tx.callvalue, "callvalue");
    let (account, calldata, program, creates) = match &tx.to {
        To::Call { address, calldata } => {
            let calldata = CallInput::new(pool, calldata, constraints);
            let fetched = fork.map_or(Ok(()), |fork| world.load_remote(fork, *address));
            let program = fetched
                .map(|()| {
                    world
                        .code
                        .get(address)
                        .cloned()
                        .unwrap_or_else(|| Rc::new(Program::decode(&[])))
                })
                .map_err(|_| {
                    Outcome::Stuck(Stuck {
                        pc: Pc::START,
                        reason: StuckReason::ForkFetch,
                    })
                });
            (*address, calldata, program, None)
        }
        To::Create { initcode } => {
            let calldata = CallInput::Concrete(Vec::new());
            let program = match tx.caller {
                Input::Concrete(sender) => {
                    let nonce = world.nonce(sender);
                    let address = sender.create(nonce);
                    let collides = world.nonce(address) != 0
                        || world
                            .code
                            .get(&address)
                            .is_some_and(|program| !program.code().is_empty());
                    if initcode.len() > config.initcode_size_limit() {
                        Err(Outcome::Halted(Halt::InitCodeSizeLimit))
                    } else if collides {
                        Err(Outcome::Halted(Halt::CreateCollision))
                    } else {
                        world.nonces.insert(sender, nonce.saturating_add(1));
                        world
                            .nonces
                            .insert(address, config.hardfork.created_nonce());
                        world.code.insert(address, Rc::new(Program::decode(&[])));
                        // Credited, not moved from the caller, as for a call.
                        let key = address_word(address);
                        let facts = &mut alias::PathFacts::new(constraints);
                        match world.balances.load(pool, key, facts) {
                            Ok(balance) => {
                                let credited = word::bin(pool, BinOp::Add, balance, callvalue);
                                world.balances.store(key, credited);
                                Ok((address, Rc::new(Program::decode(initcode))))
                            }
                            Err(SlotLimit) => Err(Outcome::Stuck(Stuck {
                                pc: Pc::START,
                                reason: StuckReason::StorageSlotLimit,
                            })),
                        }
                    }
                }
                Input::Symbolic | Input::Given(_) => Err(Outcome::Stuck(Stuck {
                    pc: Pc::START,
                    reason: StuckReason::SymbolicAddress,
                })),
            };
            match program {
                Ok((address, program)) => (address, calldata, Ok(program), Some(address)),
                Err(outcome) => (Address::ZERO, calldata, Err(outcome), None),
            }
        }
    };
    let tx = Tx {
        pool: state.pool,
        gasprice: Word::Concrete(tx.gasprice),
        start,
        creates,
        made: state.created.len(),
        offers: RefCell::default(),
        inputs: RefCell::default(),
    };
    let code = match world
        .code
        .get(&account)
        .map(|program| cheats::delegated_to(program.code()))
    {
        Some(Some(delegate)) => delegate,
        Some(None) | None => account,
    };
    let call = Call {
        account,
        code,
        address: world.account_word(account),
        caller,
        origin,
        callvalue,
        calldata,
        is_static: false,
        most_gas: None,
    };
    (tx, call, program)
}

/// Sets a symbolic calldata size in `witness` to its maximum, and says whether the witness had
/// a value for it. If it had none, it is still a model of the state's constraints, and of the
/// bound on the size, the only constraint the transaction adds at its start. At the maximum
/// every calldata byte reads the array, so repair can change bytes to reach a branch.
fn starting_witness(pool: &ExprPool, tx: &TxInput, call: &Call, witness: &mut Model) -> bool {
    if let (
        To::Call {
            address: _,
            calldata: Calldata::Symbolic { max_size },
        },
        CallInput::Symbolic { bytes: _, size },
    ) = (&tx.to, &call.calldata)
        && let Node::Var(var) = pool.node(*size)
    {
        let changed = witness.var(*var).is_some();
        #[expect(
            clippy::expect_used,
            reason = "the calldata size is a word variable, and a word holds any memory size"
        )]
        witness
            .assign(pool, *var, Value::word(U256::from(max_size.get())))
            .expect("a word for a word variable");
        return changed;
    }
    false
}

fn value(pool: &mut ExprPool, input: Input<U256>, name: &str) -> Word {
    match input {
        Input::Concrete(value) => Word::Concrete(value),
        Input::Symbolic => word::fresh(pool, name),
        Input::Given(id) => Word::from_expr(pool, id),
    }
}

/// `EXTCODEHASH` of an account with no code and nonce zero: zero while it holds no wei
/// (EIP-161), else `hash`.
fn empty_unless_funded(pool: &mut ExprPool, balance: Word, hash: U256) -> Word {
    let balance = match balance {
        Word::Concrete(balance) if balance.is_zero() => return Word::Concrete(U256::ZERO),
        Word::Concrete(_) => return Word::Concrete(hash),
        Word::Symbolic(balance) => balance,
    };
    let zero = pool.word(U256::ZERO);
    let empty = well_sorted(pool.eq(balance, zero));
    let hash = pool.word(hash);
    let id = well_sorted(pool.ite(empty, zero, hash));
    Word::from_expr(pool, id)
}

fn address_word(address: Address) -> Word {
    Word::Concrete(address.into_word().into())
}

/// The gas a `CALL` or `CALLCODE` that moves value gives its callee besides what it names.
const STIPEND: u64 = 2300;

/// What the names of the variables `GAS` pushes start with, before their ordinal.
pub const GAS_PREFIX: &str = "gas.";

/// Whether `gas` is what `GAS` pushed: all the gas left, which forge makes far more than a
/// call can use.
fn is_gas_left(pool: &ExprPool, gas: Word) -> bool {
    match gas {
        Word::Symbolic(id) => {
            matches!(pool.node(id), Node::Var(var) if pool.var_name(*var).starts_with(GAS_PREFIX))
        }
        Word::Concrete(_) => false,
    }
}

/// `word` as an address, if it fits in one; if not, a cheat or prank gave one that doesn't.
fn word_address(word: U256) -> Result<Address, Exit> {
    if word >> 160 != U256::ZERO {
        return Err(Exit::Stuck(StuckReason::InvalidCheatArgument));
    }
    let address = Address::from_word(B256::from(word));
    if reserved(address) {
        return Err(Exit::Stuck(StuckReason::ReservedAddress));
    }
    Ok(address)
}

/// The program a create that returned `data` deploys, whose symbolic bytes, such as
/// immutables set from symbolic values, are push data or code it can't run. `None` if the
/// first byte, which EIP-3541 checks, is symbolic.
fn deployed_code(data: &[Byte]) -> Option<Program> {
    if let Some(Byte::Symbolic(_)) = data.first() {
        return None;
    }
    Some(Program::from_bytes(data))
}

/// Whether `code` may be deployed: from Spurious Dragon the configured size limit (EIP-170's by
/// default), and from London EIP-3541's ban on a leading `0xef`.
fn deployable(config: &Config, code: &[u8]) -> bool {
    let fork = config.hardfork;
    (fork < Hardfork::SpuriousDragon || code.len() <= config.code_size_limit)
        && (fork < Hardfork::London || code.first() != Some(&0xef))
}

/// A `vm.prank` or `vm.startPrank`: calls and creates that `setter` makes from the frame
/// at `depth` come from `sender`, and with `origin` set, see it as `ORIGIN`. As in forge,
/// a frame at that depth running other code doesn't get the prank.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Prank {
    sender: Word,
    origin: Option<Word>,
    setter: Address,
    depth: usize,
    /// `startPrank`, which lasts until `stopPrank`; `prank` lasts for one call.
    persistent: bool,
    /// A `DELEGATECALL` runs in `sender`'s account, from it, as `prank(address,bool)` asks.
    delegate: bool,
    /// Whether a call or create got it, which forge requires before another prank replaces
    /// it. A `DELEGATECALL` counts only for a delegate prank, as in forge 1.9.
    used: bool,
}

impl Prank {
    fn map_exprs(self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            sender: self.sender.map_expr(f),
            origin: self.origin.map(|origin| origin.map_expr(f)),
            ..self
        }
    }
}

/// One call's execution state.
#[derive(Clone)]
struct Frame {
    program: Rc<Program>,
    call: Rc<Call>,
    stack: Vec<Word>,
    memory: Memory,
    /// The next instruction's index.
    index: usize,
    /// What the frame's last call returned or reverted with.
    returndata: ReturnData,
    /// How often the frame followed each side of the forks at each loop head: jumped,
    /// then fell through.
    loops: OrdMap<LoopHead, [u32; 2]>,
}

/// A `JUMPI`, and the instructions that the jump destinations on the stack lead to, from
/// the bottom: return addresses, which tell the calls of an internal function apart.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct LoopHead {
    pc: Pc,
    context: Rc<[usize]>,
}

/// A side of a fork, indexing [`Frame::loops`].
#[derive(Clone, Copy)]
enum Side {
    Jumped,
    FellThrough,
}

impl Frame {
    fn new(program: Rc<Program>, call: Call) -> Self {
        Self {
            program,
            call: Rc::new(call),
            stack: Vec::new(),
            memory: Memory::default(),
            index: 0,
            returndata: ReturnData::empty(),
            loops: OrdMap::new(),
        }
    }

    fn loop_head(&self, pc: Pc) -> LoopHead {
        let context = self
            .stack
            .iter()
            .filter_map(|value| self.program.jump_dest(value.concrete()?))
            .collect();
        LoopHead { pc, context }
    }

    /// Counts following `side` of the fork at `head`, unless the frame already did so
    /// `bound` times.
    fn follow(&mut self, head: &LoopHead, side: Side, bound: Option<u32>) -> bool {
        let counts = self.loops.entry(head.clone()).or_default();
        let count = match side {
            Side::Jumped => &mut counts[0],
            Side::FellThrough => &mut counts[1],
        };
        if bound.is_some_and(|bound| *count >= bound) {
            return false;
        }
        *count += 1;
        true
    }
}

/// A frame waiting for its call or create to return.
#[derive(Clone)]
struct Caller {
    frame: Frame,
    resume: Resume,
    /// The state before the call, which a failed one leaves as it was.
    world: World,
    logs: Vector<Log>,
    /// Where `recordLogs`'s logs stood at the call, taken back to if it fails.
    recorded: record::LogMark,
    /// The writes [`Machine::access`] and the wraps [`Machine::wraps`] had recorded at the
    /// call, which a failed one leaves as they were.
    writes: (Option<Vector<Slot>>, Vector<Wrap>),
    /// [`Machine::enables`] at the call.
    enables: u32,
    /// Whether the call runs as a transaction of its own: see [`Config::isolate`].
    isolated: bool,
}

/// What a returning frame gives its caller.
#[derive(Clone, Copy)]
enum Resume {
    /// Return data, at most `ret_size` bytes of it copied to `ret_offset`.
    Call { ret_offset: Word, ret_size: Word },
    /// The code to deploy at `address`, for the `CREATE` or `CREATE2` (`create2`) at `pc`.
    Create {
        address: Address,
        pc: Pc,
        create2: bool,
    },
    /// The code to deploy at `address` for the `vm.deployCode` call at `pc`, which returns
    /// the address to `ret`. With a salt (`create2`), forge deploys it as a `CREATE2`.
    DeployCode {
        address: Address,
        pc: Pc,
        ret: Ret,
        create2: bool,
    },
    /// The handler function `executeFromHere` called: the cheat returns nothing either way.
    Execute,
    /// A storage hook's callback, after the access at the instruction before the frame's
    /// index.
    StorageHook,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallKind {
    Call,
    CallCode,
    DelegateCall,
    StaticCall,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CreateKind {
    Create,
    Create2,
}

/// Which of an instruction's memory accesses need a size that is a value.
#[derive(Clone, Copy)]
enum Fixed {
    None,
    /// A call's output, its second access: what takes its input reads any size of it, or
    /// splits on it once the callee is known ([`Machine::split_size`]).
    Output,
    All,
}

/// Where an operand of a memory access gives its size.
#[derive(Clone, Copy)]
enum Extent {
    /// A fixed size: a word for `MLOAD`, a byte for `MSTORE8`.
    Bytes(u8),
    /// The stack operand at this depth.
    Operand(usize),
}

/// The memory regions `op` accesses, each as the stack depth of its offset and where its
/// size is, whether the opcode needs the sizes concrete (copies take symbolic ones), and how
/// many stack items it takes.
type MemoryOperands = ([Option<(usize, Extent)>; 2], Fixed, usize);

/// `None` for an opcode that doesn't touch memory, so the interpreter skips the check.
fn memory_operands(op: &Opcode) -> Option<MemoryOperands> {
    Some(match op {
        Opcode::MLoad => ([Some((0, Extent::Bytes(32))), None], Fixed::None, 1),
        Opcode::MStore => ([Some((0, Extent::Bytes(32))), None], Fixed::None, 2),
        Opcode::MStore8 => ([Some((0, Extent::Bytes(1))), None], Fixed::None, 2),
        Opcode::MCopy => (
            [Some((0, Extent::Operand(2))), Some((1, Extent::Operand(2)))],
            Fixed::None,
            3,
        ),
        Opcode::CallDataCopy | Opcode::CodeCopy | Opcode::ReturnDataCopy => {
            ([Some((0, Extent::Operand(2))), None], Fixed::None, 3)
        }
        Opcode::ExtCodeCopy => ([Some((1, Extent::Operand(3))), None], Fixed::None, 4),
        Opcode::Call | Opcode::CallCode => (
            [Some((3, Extent::Operand(4))), Some((5, Extent::Operand(6)))],
            Fixed::Output,
            7,
        ),
        Opcode::Create => ([Some((1, Extent::Operand(2))), None], Fixed::All, 3),
        Opcode::Create2 => ([Some((1, Extent::Operand(2))), None], Fixed::All, 4),
        Opcode::DelegateCall | Opcode::StaticCall => (
            [Some((2, Extent::Operand(3))), Some((4, Extent::Operand(5)))],
            Fixed::Output,
            6,
        ),
        Opcode::Return | Opcode::Revert | Opcode::Keccak256 => {
            ([Some((0, Extent::Operand(1))), None], Fixed::All, 2)
        }
        Opcode::Log { topics } => (
            [Some((0, Extent::Operand(1))), None],
            Fixed::All,
            2 + usize::from(*topics),
        ),
        Opcode::Stop
        | Opcode::Add
        | Opcode::Mul
        | Opcode::Sub
        | Opcode::Div
        | Opcode::SDiv
        | Opcode::Mod
        | Opcode::SMod
        | Opcode::AddMod
        | Opcode::MulMod
        | Opcode::Exp
        | Opcode::SignExtend
        | Opcode::Lt
        | Opcode::Gt
        | Opcode::Slt
        | Opcode::Sgt
        | Opcode::Eq
        | Opcode::IsZero
        | Opcode::And
        | Opcode::Or
        | Opcode::Xor
        | Opcode::Not
        | Opcode::Byte
        | Opcode::Shl
        | Opcode::Shr
        | Opcode::Sar
        | Opcode::Clz
        | Opcode::Address
        | Opcode::Balance
        | Opcode::Origin
        | Opcode::Caller
        | Opcode::CallValue
        | Opcode::CallDataLoad
        | Opcode::CallDataSize
        | Opcode::CodeSize
        | Opcode::GasPrice
        | Opcode::ExtCodeSize
        | Opcode::ReturnDataSize
        | Opcode::ExtCodeHash
        | Opcode::BlockHash
        | Opcode::Coinbase
        | Opcode::Timestamp
        | Opcode::Number
        | Opcode::PrevRandao
        | Opcode::GasLimit
        | Opcode::ChainId
        | Opcode::SelfBalance
        | Opcode::BaseFee
        | Opcode::BlobHash
        | Opcode::BlobBaseFee
        | Opcode::Pop
        | Opcode::SLoad
        | Opcode::SStore
        | Opcode::Jump
        | Opcode::JumpI
        | Opcode::Pc
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::JumpDest
        | Opcode::TLoad
        | Opcode::TStore
        | Opcode::Push { size: _, value: _ }
        | Opcode::Dup(_)
        | Opcode::Swap(_)
        | Opcode::Invalid
        | Opcode::SelfDestruct
        | Opcode::Unknown(_) => return None,
    })
}

enum Bounds {
    Within,
    Over,
    /// That the accesses are within the memory limit, to split on first.
    Unknown(ExprId),
    /// That they end well below the limit, to split on before [`Bounds::Unknown`].
    Likely(ExprId),
    /// That a size which must be concrete has a value, to split on first; `witnessed` if
    /// the value is the witness's.
    Size {
        cond: ExprId,
        size: ExprId,
        witnessed: bool,
    },
}

/// Accounts a mapping's unknown address is tried as ([`Machine::fetch_flags`]).
const FLAG_ACCOUNTS: usize = 64;

/// How many times a path split one size ([`Machine::size_splits`]).
#[derive(Clone, Copy, Default)]
struct SizeSplits {
    witnessed: u32,
    smallest: u32,
}

/// A symbolic size's value on the path ([`Config::size_values`]).
enum SizeValue {
    Is(U256),
    Split {
        cond: ExprId,
        size: ExprId,
        witnessed: bool,
    },
    /// None of the values tried: the path is stuck.
    Unknown,
}

/// A memory access, grown into: concrete, or with a symbolic offset or size.
#[derive(Clone, Copy)]
enum Region {
    Concrete { offset: MemSize, size: MemSize },
    Symbolic { offset: Word, size: Word },
}

impl Region {
    fn offset(self) -> Word {
        match self {
            Self::Concrete { offset, size: _ } => Word::Concrete(U256::from(offset.get())),
            Self::Symbolic { offset, size: _ } => offset,
        }
    }

    fn size(self) -> Word {
        match self {
            Self::Concrete { offset: _, size } => Word::Concrete(U256::from(size.get())),
            Self::Symbolic { offset: _, size } => size,
        }
    }

    fn is_empty(self) -> bool {
        match self {
            Self::Concrete { offset: _, size } => size.get() == 0,
            Self::Symbolic { offset: _, size: _ } => false,
        }
    }
}

/// Where `CALLDATACOPY`, `CODECOPY` and `EXTCODECOPY` copy from.
#[derive(Clone, Copy)]
enum CopyFrom<'a> {
    Calldata,
    Code(&'a [u8]),
    /// Code with symbolic bytes.
    Bytes(&'a [Byte]),
}

/// The most instructions each side of a fork runs ahead to find where the sides meet again.
const DIAMOND_STEPS: u32 = 64;
/// The most forks inside one another that [`Machine::merged_diamond`] merges.
const DIAMOND_DEPTH: usize = 4;
/// The most steps of binary exponentiation [`exponent_step`] merges into one word: Uniswap
/// TickMath takes 20, v4's 21.
const EXPONENT_STEPS: usize = 24;
/// The least constant [`constant_leaves`] reads as a fixed-point value: above any index, offset
/// or count.
const FIXED_POINT_FLOOR: U256 = U256::from_limbs([0, 1, 0, 0]);
/// The branch checker's work on a fork inside a side of [`Machine::merged_diamond`], decided
/// from the sides' conditions alone. No witness to repair, as only a refutation decides the
/// fork. The exact stage runs: refuting checked subtraction's `a - b > a` from `b < a` needs
/// it, and the conditions are few.
const SIDE_BUDGET: Budget = Budget {
    repairs: 0,
    exact: true,
    sweeps: false,
};

/// Whether every path from instruction `at` reverts, known from the code alone: it runs
/// straight, through jumps to targets pushed right before them, to a `REVERT` or `INVALID`
/// within [`REVERT_SCAN`] instructions. A fork with such a side has no join in the
/// [`Flow`](crate::flow), which drops the places whose paths all revert, so
/// [`Machine::merged_diamond`] asks it nothing and a program whose forks all have one never
/// builds it.
fn reverts_ahead(program: &Program, mut at: usize) -> bool {
    let instrs = program.instrs();
    for _ in 0..REVERT_SCAN {
        let Some(instr) = instrs.get(at) else {
            return false;
        };
        if matches!(instr.op, Opcode::Revert | Opcode::Invalid) {
            return true;
        }
        if matches!(
            instr.op,
            Opcode::Stop
                | Opcode::Return
                | Opcode::SelfDestruct
                | Opcode::Unknown(_)
                | Opcode::JumpI
        ) {
            return false;
        }
        if instr.op == Opcode::Jump {
            let pushed = at.checked_sub(1).and_then(|before| instrs.get(before));
            let Some(Instr {
                op: Opcode::Push { size: _, value },
                ..
            }) = pushed
            else {
                return false;
            };
            let Some(dest) = program.jump_dest(*value) else {
                return false;
            };
            at = dest;
        } else {
            at += 1;
        }
    }
    false
}

/// How far [`reverts_ahead`] looks.
const REVERT_SCAN: u32 = 256;

/// Whether `op` only reads and writes the stack and moves the program counter, so a side of
/// a fork that runs only these changes nothing but its stack.
pub(crate) fn stack_only(op: &Opcode) -> bool {
    matches!(
        op,
        Opcode::Add
            | Opcode::Mul
            | Opcode::Sub
            | Opcode::Div
            | Opcode::SDiv
            | Opcode::Mod
            | Opcode::SMod
            | Opcode::AddMod
            | Opcode::MulMod
            | Opcode::Exp
            | Opcode::SignExtend
            | Opcode::Lt
            | Opcode::Gt
            | Opcode::Slt
            | Opcode::Sgt
            | Opcode::Eq
            | Opcode::IsZero
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Not
            | Opcode::Byte
            | Opcode::Shl
            | Opcode::Shr
            | Opcode::Sar
            | Opcode::Clz
            | Opcode::Pop
            | Opcode::Push { .. }
            | Opcode::Dup(_)
            | Opcode::Swap(_)
            | Opcode::JumpDest
            | Opcode::Jump
            | Opcode::JumpI
    )
}

/// The word that is `then` where `taken` holds and `otherwise` where it doesn't. Two truth
/// values, 0 or 1 as comparisons push them, merge into the truth value of one condition
/// built with `and` and `or`, each side's simplified by what `taken` says on it: `a && b`
/// becomes the conjunction path bounds and the branch checker split, not an `ite` they
/// can't see into.
fn merged_word(pool: &mut ExprPool, taken: ExprId, then: Word, otherwise: Word) -> Word {
    let not_taken = well_sorted(pool.not(taken));
    if let Some(t) = truth(pool, then, taken, not_taken)
        && let Some(o) = truth(pool, otherwise, not_taken, taken)
    {
        let cond = match (pool.bool_value(t), pool.bool_value(o)) {
            (Some(true), _) => pool.or(taken, o),
            (Some(false), _) => pool.and(not_taken, o),
            (None, _) => pool.ite(taken, t, o),
        };
        return Word::from_bool(pool, well_sorted(cond));
    }
    let (then, otherwise) = (then.expr(pool), otherwise.expr(pool));
    let merged = well_sorted(pool.ite(taken, then, otherwise));
    Word::from_expr(pool, merged)
}

/// Whether a fork on `taken` whose sides leave `word` and `other` in a slot is a step of binary
/// exponentiation: a test of one bit of an exponent, one side's word the other's scaled by
/// constants (`(w * c) >> 128`), and fewer than [`EXPONENT_STEPS`] such steps in it already; or,
/// for the first steps, both words fixed-point constants or choices among them
/// ([`constant_leaves`]).
/// Such a merge is admitted whatever sinks the word reaches, as TickMath's `ratio` reaches the
/// next step's product and at last a division: the steps multiply by constants only, so the
/// merge adds no product of unknowns, and each bit's fork would double the paths. Joins of
/// other words keep [`Sinks::refuse`](crate::flow::Sinks::refuse): admitting covered sinks in
/// general cost 12 to 35% on code that isn't of this shape.
fn exponent_step(pool: &ExprPool, taken: ExprId, word: Word, other: Word) -> bool {
    if !tests_one_bit(pool, taken) {
        return false;
    }
    if constant_leaves(pool, word) && constant_leaves(pool, other) {
        return true;
    }
    let (Word::Symbolic(word), Word::Symbolic(other)) = (word, other) else {
        return false;
    };
    (scales(pool, word, other) || scales(pool, other, word))
        && exponent_depth(pool, word).max(exponent_depth(pool, other)) < EXPONENT_STEPS
}

/// Whether `word` is a constant or a choice among constants, each at least
/// [`FIXED_POINT_FLOOR`]: the first steps of binary exponentiation in fixed point, as
/// TickMath's `absTick & 0x1 != 0 ? C1 : C2` with both near 2^128, before the pool's folding
/// of a product of a choice into a choice of products stops past its leaf cap and the words
/// left scale ([`scales`]). The floor keeps out indices, offsets and counts, whose joins
/// [`Sinks::refuse`](crate::flow::Sinks::refuse) refuses on purpose.
fn constant_leaves(pool: &ExprPool, word: Word) -> bool {
    let Word::Symbolic(word) = word else {
        return word
            .concrete()
            .is_some_and(|value| value >= FIXED_POINT_FLOOR);
    };
    let mut work = vec![word];
    // A choice the pool folded has at most its leaf cap of leaves; past this many nodes the
    // word is something else.
    for _ in 0..64 {
        let Some(at) = work.pop() else {
            return true;
        };
        if let &Node::Ite(_, a, b) = pool.node(at) {
            work.extend([a, b]);
        } else if pool
            .const_value(at)
            .is_none_or(|value| value < FIXED_POINT_FLOOR)
        {
            return false;
        }
    }
    false
}

/// Whether `cond` is `t & 2^k == 0`, or its negation.
fn tests_one_bit(pool: &ExprPool, cond: ExprId) -> bool {
    let cond = if let &Node::Not(inner) = pool.node(cond) {
        inner
    } else {
        cond
    };
    let &Node::Eq(a, b) = pool.node(cond) else {
        return false;
    };
    let masked = if pool.const_value(a).is_some_and(|z| z.is_zero()) {
        b
    } else if pool.const_value(b).is_some_and(|z| z.is_zero()) {
        a
    } else {
        return false;
    };
    let &Node::Bin(BinOp::And, x, y) = pool.node(masked) else {
        return false;
    };
    // The pool folds a mask of a constant, so the other operand is a term.
    [x, y]
        .into_iter()
        .any(|mask| pool.const_value(mask).is_some_and(|m| m.count_ones() == 1))
}

/// Whether `word` is `base` through at least one product with a constant, shift by a constant
/// or mask with a constant, and nothing else.
fn scales(pool: &ExprPool, word: ExprId, base: ExprId) -> bool {
    let mut at = word;
    for _ in 0..8 {
        let &Node::Bin(op, a, b) = pool.node(at) else {
            return false;
        };
        at = match op {
            // A shift's amount is its first operand.
            BinOp::Mul | BinOp::And | BinOp::Shr | BinOp::Shl if pool.const_value(a).is_some() => b,
            BinOp::Mul | BinOp::And if pool.const_value(b).is_some() => a,
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::SDiv
            | BinOp::Mod
            | BinOp::SMod
            | BinOp::Exp
            | BinOp::SignExtend
            | BinOp::And
            | BinOp::Or
            | BinOp::Xor
            | BinOp::Byte
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Sar => return false,
        };
        if at == base {
            return true;
        }
    }
    false
}

/// How many steps of binary exponentiation `word` holds: `ite`s, one inside another, each of a
/// word and that word scaled ([`scales`]).
fn exponent_depth(pool: &ExprPool, word: ExprId) -> usize {
    let mut depth = 0;
    let mut at = word;
    while let &Node::Ite(_, a, b) = pool.node(at) {
        at = if scales(pool, a, b) {
            b
        } else if scales(pool, b, a) {
            a
        } else {
            break;
        };
        depth += 1;
    }
    depth
}

/// The condition `word` is the truth value of, if it is 0 or 1, on a side where `holds`
/// holds and `fails` doesn't.
fn truth(pool: &mut ExprPool, word: Word, holds: ExprId, fails: ExprId) -> Option<ExprId> {
    let cond = match word {
        Word::Concrete(value) => match u8::try_from(value).ok()? {
            0 => return Some(pool.bool_const(false)),
            1 => return Some(pool.bool_const(true)),
            _ => return None,
        },
        Word::Symbolic(id) => {
            if !zero_or_one(pool, id) {
                return None;
            }
            let zero = pool.word(U256::ZERO);
            let is_zero = well_sorted(pool.eq(zero, id));
            well_sorted(pool.not(is_zero))
        }
    };
    Some(if cond == holds {
        pool.bool_const(true)
    } else if cond == fails {
        pool.bool_const(false)
    } else {
        cond
    })
}

/// Whether word `id` is 0 or 1 for every input: a constant, a one-bit value widened, as a
/// `bool` argument is, or a choice between such words, as an earlier merge of truth values
/// is.
fn zero_or_one(pool: &ExprPool, id: ExprId) -> bool {
    let mut work = vec![id];
    while let Some(id) = work.pop() {
        let widened_bit = matches!(pool.node(id), &Node::ZeroExtend { by: _, arg }
            if matches!(pool.sort(arg), Sort::BitVec(width) if width.bits() == 1));
        if let &Node::Ite(_, a, b) = pool.node(id) {
            work.extend([a, b]);
        } else if !(widened_bit
            || pool
                .const_value(id)
                .is_some_and(|value| value <= U256::from(1u8)))
        {
            return false;
        }
    }
    true
}

/// The instruction index `target` jumps to.
fn jump(program: &Program, target: Word) -> Result<usize, Exit> {
    let Some(target) = target.concrete() else {
        return Err(Exit::Stuck(StuckReason::SymbolicJumpTarget));
    };
    if let Some(undetermined) = program.undetermined()
        && target >= U256::from(undetermined.get())
    {
        // Past the end, no bytes make a JUMPDEST.
        if target >= U256::from(program.size()) {
            return Err(Exit::Halt(Halt::InvalidJump));
        }
        return Err(Exit::Stuck(StuckReason::SymbolicCode));
    }
    program
        .jump_dest(target)
        .ok_or(Exit::Halt(Halt::InvalidJump))
}

/// The largest size a path splits on before the smallest it allows
/// ([`Machine::size_value`]): 64 KiB, more than code copies in practice.
const LARGE_SIZE: U256 = U256::from_limbs([1 << 16, 0, 0, 0]);

/// What a write in a path's symbolic memory adds to the cost of a step ([`Group::cost`]). On
/// ButterRouterV3 a step with some 30 of them took about 100 times one on plain memory.
const CHAINED_WRITE_COST: u64 = 4;

/// When the checker's costly stages, the solver and the search for a witness, run on a side
/// ([`Machine::side_with`]).
#[derive(Clone, Copy)]
enum Search {
    Now,
    /// Once the side runs.
    Later,
    /// Not at all: they have run on the same path already.
    Never,
}

/// Where [`Machine::tail_split`] looks for an offset's own word.
#[derive(Clone, Copy)]
enum Head {
    Memory,
    CallData,
}

/// How many nodes an operand has before [`Machine::guess_operand`] tries one value of it first.
/// Every branch check past it walks the operand again: after one Uniswap v4 swap the terms had
/// 70,000 nodes, and a path took a minute.
const GUESSED_OPERAND: usize = 1024;

/// How many words of a head [`Machine::tail_split`] looks for the offset in.
const HEAD_WORDS: usize = 16;

/// How far below the memory limit a path's pointers are first taken to stay
/// ([`Machine::unknown_bounds`]): more than contracts add to one pointer.
const MEMORY_ROOM: usize = 1 << 16;

/// That every one of `accesses`, an offset and a size each, is within `limit`; `None` for no
/// accesses.
fn all_in_bounds(pool: &mut ExprPool, accesses: &[(Word, Word)], limit: MemSize) -> Option<ExprId> {
    let mut all = None;
    for &(offset, size) in accesses {
        let within = memory::in_bounds(pool, offset, size, limit);
        all = Some(match all {
            None => within,
            Some(all) => well_sorted(pool.and(all, within)),
        });
    }
    all
}

/// Paths followed depth first, apart from the other groups ([`explore_tx_until`]).
#[derive(Default)]
struct Group {
    pending: Pending,
    /// Paths whose last side the branch checker left without a witness wait until every
    /// path of the group with one has run: as forge --symbolic parks its hard branches, the
    /// cheap paths first. A hunt may give them turns before that ([`Config::hunt_unwitnessed`],
    /// [`Config::hunt_dives`]).
    parked: Vec<Machine>,
    /// What following it has cost, in steps weighed by the symbolic memory they ran on and
    /// counted from the start of the group it split from. Counted, not timed, so that every
    /// run follows the same order.
    cost: u64,
    kind: Kind,
    /// The dives under way in a hunt, oldest first ([`Hunt::dive`]).
    dives: Vec<Dive>,
    /// The turns the parked paths had, and the others, in a hunt by dives ([`PARKED_SHARE`]).
    parked_turns: u64,
    other_turns: u64,
}

/// Which turns a [`Group`] is followed in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Kind {
    #[default]
    Plain,
    /// Its paths made a call they don't control to a contract the test reads
    /// ([`Machine::aim`]).
    Aimed,
    /// Left over: where a guess that nearly always holds fails ([`Next::Likely`]), or a
    /// write landed in no place the memory names. `came` numbers them.
    Late { came: u64 },
}

impl Group {
    fn next(&mut self) -> Option<Machine> {
        self.pending.pop().or_else(|| self.parked.pop())
    }

    fn is_empty(&self) -> bool {
        self.pending.is_empty() && self.parked.is_empty()
    }

    /// Where it stands among the groups of its kind: the lowest runs first.
    fn rank(&self) -> u64 {
        match self.kind {
            Kind::Plain | Kind::Aimed => self.cost,
            Kind::Late { came } => came + self.cost / LATE_TURN,
        }
    }
}

/// The groups of one [`Lane`] waiting, by cost and then by when they came. Where a write at a
/// symbolic offset may have landed splits a path into many ([`Memory::landing`]), and each
/// starts a group of its own. The group that has cost the least runs, so one place that leads
/// somewhere isn't left behind a path whose memory stays symbolic, which costs many times more a
/// step. The aimed groups, which can change what the test asserts, take turns with the plain
/// ones by what each kind has cost: half the search for them, however many the others are.
///
/// The late ones come after every other group, but for one turn in [`LATE_SHARE`] once the
/// others have cost [`LATE_AFTER`]: a search that never runs out of paths would otherwise
/// never see where its guesses fail, as calldata laid out as no ABI lays it out.
#[derive(Default)]
struct Queue {
    aimed: BTreeMap<(u64, u64), Group>,
    plain: BTreeMap<(u64, u64), Group>,
    /// By when each came, a turn of [`LATE_TURN`] counting as one that came later, so each
    /// goes on in time however many come after it.
    late: BTreeMap<(u64, u64), Group>,
    /// What the groups of each kind have cost.
    aimed_cost: u64,
    plain_cost: u64,
    late_cost: u64,
    started: u64,
    left: u64,
}

/// What the search costs before a late group takes a turn beside the others.
const LATE_AFTER: u64 = 2048;

/// The late groups' part of the search while others wait: one in this many.
const LATE_SHARE: u64 = 4;

/// What a late group may cost before the one that came next goes first.
const LATE_TURN: u64 = 256;

impl Queue {
    /// Makes `group` the one to follow next, putting it back if another's turn has come.
    fn turn(&mut self, group: &mut Group) {
        let going = |kind: Kind| {
            !group.is_empty()
                && std::mem::discriminant(&group.kind) == std::mem::discriminant(&kind)
        };
        let late_kind = Kind::Late { came: 0 };
        let aimed = !self.aimed.is_empty() || going(Kind::Aimed);
        let plain = !self.plain.is_empty() || going(Kind::Plain);
        let late = !self.late.is_empty() || going(late_kind);
        let others_cost = self.aimed_cost + self.plain_cost;
        let kind = if late
            && (!(aimed || plain)
                || (others_cost > LATE_AFTER && self.late_cost * (LATE_SHARE - 1) < others_cost))
        {
            late_kind
        } else if aimed && (!plain || self.aimed_cost <= self.plain_cost) {
            Kind::Aimed
        } else {
            Kind::Plain
        };
        let keep = going(kind);
        let waiting = match kind {
            Kind::Aimed => &mut self.aimed,
            Kind::Plain => &mut self.plain,
            Kind::Late { came: _ } => &mut self.late,
        };
        let keep =
            keep && (waiting.first_key_value()).is_none_or(|(&(rank, _), _)| group.rank() <= rank);
        if !keep && let Some((_, next)) = waiting.pop_first() {
            let last = std::mem::replace(group, next);
            if !last.is_empty() {
                self.push(last);
            }
        }
    }

    fn push(&mut self, group: Group) {
        let key = (group.rank(), self.started);
        self.started += 1;
        match group.kind {
            Kind::Aimed => {
                if self.aimed.is_empty() {
                    // Time that no aimed group was there to use isn't owed to the next one.
                    self.aimed_cost = self.aimed_cost.max(self.plain_cost);
                }
                self.aimed.insert(key, group);
            }
            Kind::Plain => {
                self.plain.insert(key, group);
            }
            Kind::Late { came: _ } => {
                self.late.insert(key, group);
            }
        }
    }

    /// Leaves `machine` for later, as a late group of its own.
    fn leave(&mut self, machine: Machine) {
        let came = self.left;
        self.left += 1;
        self.push(Group {
            pending: Pending::from(machine),
            kind: Kind::Late { came },
            ..Group::default()
        });
    }

    fn spend(&mut self, group: &mut Group, cost: u64) {
        group.cost += cost;
        match group.kind {
            Kind::Aimed => self.aimed_cost += cost,
            Kind::Plain => self.plain_cost += cost,
            Kind::Late { came: _ } => self.late_cost += cost,
        }
    }

    fn len(&self) -> usize {
        self.aimed.len() + self.plain.len() + self.late.len()
    }
}

/// The paths that called one function, picked by `createCalldata` or by the called contract's
/// comparison of a symbolic selector ([`Machine::picked`]), or the ones before any did.
#[derive(Default)]
struct Lane {
    /// The function's signature or selector, or empty before any was picked.
    function: Rc<str>,
    group: Group,
    queue: Queue,
    /// The expressions built and the paths taken up following it, counted from the start of
    /// the lane it split from. What the checker evaluates without building isn't counted.
    /// [`Group::cost`] is no measure across functions: at
    /// the same cost, ButterRouterV3's `swapAndBridge` had run six times as
    /// long as its `swapAndCall`. By expressions the two are within a factor of two.
    cost: u64,
}

impl Lane {
    fn is_empty(&self) -> bool {
        self.group.is_empty() && self.queue.len() == 0
    }

    fn len(&self) -> usize {
        self.group.pending.len() + self.queue.len()
    }

    /// Where it stands among the lanes: the lowest runs first. A lane keeps its turn until it
    /// has cost `turn` more, so a function with few paths ends before the next one starts.
    fn rank(&self, turn: u64) -> u64 {
        self.cost / turn
    }
}

/// What a lane may cost before the next one goes on: about a tenth of a second on
/// ButterRouterV3.
const LANE_TURN: u64 = 1 << 12;

/// Where a hunt starts its paths ([`Config::hunt`]).
#[derive(Default)]
struct Hunt {
    /// How many times a path was taken up.
    taken: u64,
    /// The paths ended or lost when the one followed was started: it goes on until there are
    /// more, or in a dive until [`Hunt::turn_over`].
    ended: usize,
    /// Paths found to have no input, which end without being listed.
    lost: usize,
    starts: usize,
    /// Whether the start last made, or the dive being followed, is a parked path's.
    parked: bool,
    /// How often a path was started at each `JUMPI`'s sides, but for those that `parked` tells.
    from: FxHashMap<(Address, usize), u32>,
    /// What the turn under way has cost, and whether a path ran in it.
    turn: u64,
    ran: bool,
    /// The dive being followed, and the last number given to one. A group's first keeps the
    /// number its paths came with.
    dive: u32,
    begun: u32,
    /// The stretches of paths run between forks, each after its parent: the tree of forks.
    segments: Vec<Segment>,
}

/// What a turn may cost in a hunt by dives, if no path ends and the dive doesn't run out of them
/// first, before another dive, group or function has its own.
const HUNT_TURN: u64 = LANE_TURN;

/// How many of a group's turns go to its parked paths while others wait, in a hunt by dives:
/// one in this many.
const PARKED_SHARE: u64 = 4;

/// How many evaluated nodes ([`evaluated`]) cost a turn as much as an expression built. A rough
/// guess at what each takes, not a measurement.
const NODES_AN_EXPRESSION: u64 = 256;

/// Paths a hunt follows newest first from one it started at.
struct Dive {
    id: u32,
    /// How many turns it had, but for the search's first, which runs before the dive is listed.
    turns: u64,
    /// Whether it started at a parked path and no path has ended since: until then its paths
    /// without a witness run too.
    parked: bool,
}

struct Segment {
    parent: u32,
    /// How many dives were begun at paths below it, but for a group's first.
    dives: u64,
}

/// What waits below a segment.
#[derive(Clone, Copy)]
enum Below {
    Waiting(usize),
    Segment(u32),
}

impl Hunt {
    fn spend(&mut self, cost: u64) {
        self.turn += cost;
    }

    fn climb(&mut self, mut at: u32, mut f: impl FnMut(&mut Segment)) {
        while let Some(segment) = self.segments.get_mut(at as usize) {
            f(segment);
            if at == segment.parent {
                break;
            }
            at = segment.parent;
        }
    }

    /// Starts the segment that goes on from `parent`.
    fn follow(&mut self, parent: u32) -> u32 {
        if self.segments.is_empty() {
            self.segments.push(Segment {
                parent: 0,
                dives: 0,
            });
        }
        let segment = u32::try_from(self.segments.len()).unwrap_or(u32::MAX);
        self.segments.push(Segment { parent, dives: 0 });
        segment
    }

    /// Whether the dive's turn is over though no path has ended: it has cost enough, or the paths
    /// that ran left none waiting, as when each went to another group. One parked before it ran
    /// is no turn.
    fn turn_over(&self, group: &Group) -> bool {
        self.turn >= HUNT_TURN || (self.ran && group.pending.newest_of(self.dive).is_none())
    }

    /// Counts the turn that ended, because a path did or by [`Hunt::turn_over`]. A parked path's
    /// dive has the parked paths' turns until a path ends, itself or a side it left. From then
    /// on it is a dive like any other, whose paths without a witness are parked again: when such
    /// a dive was searched to its last path, one that led nowhere kept the rest parked.
    fn end_turn(&self, group: &mut Group, path_ended: bool) {
        if let Some(dive) = group.dives.iter_mut().find(|dive| dive.id == self.dive) {
            dive.turns += 1;
            if dive.parked {
                group.parked_turns += 1;
            } else {
                group.other_turns += 1;
            }
            dive.parked &= !path_ended;
        }
    }

    /// The next path of the dive under way, or of another once it has none waiting.
    fn next(&mut self, group: &mut Group) -> Option<Machine> {
        match group.pending.newest_of(self.dive) {
            Some(index) => group.pending.take(index, VecDeque::pop_front),
            None => self.dive(group),
        }
    }

    /// The next path of the dive whose turn it is, or of a new one. In the order they began,
    /// the dives have turns as 1, 1/2, 1/3 and so on, so the one a proof would follow gets the
    /// most. With n under way another begins once the first has had n + 1 turns, the second
    /// half as many, and so on. Parked paths have a share of their own, one dive at a time.
    fn dive(&mut self, group: &mut Group) -> Option<Machine> {
        self.turn = 0;
        self.ran = false;
        let live: FxHashSet<u32> = (group.pending.waiting.iter())
            .map(|waiting| waiting.machine.dive)
            .collect();
        group.dives.retain(|dive| live.contains(&dive.id));
        // A group's first dive is all it holds, newest first, as a proof follows it.
        if group.dives.is_empty()
            && let Some(newest) = group.pending.waiting.last()
        {
            let id = newest.machine.dive;
            group.dives.push(Dive {
                id,
                turns: 0,
                parked: false,
            });
        }
        // The paths a parked path's dive left are its own: another would park them again, behind
        // the rest.
        let held = (group.dives.iter().find(|dive| dive.parked)).map(|dive| dive.id);
        let can = |group: &Group, parked: bool| {
            group.dives.iter().any(|dive| dive.parked == parked)
                || if parked {
                    !group.parked.is_empty()
                } else {
                    let mut waiting = group.pending.waiting.iter();
                    waiting.any(|waiting| Some(waiting.machine.dive) != held)
                }
        };
        let owed = group.parked_turns * (PARKED_SHARE - 1) < group.other_turns;
        self.parked = can(group, true) && (owed || !can(group, false));
        let going = || group.dives.iter().filter(|dive| dive.parked == self.parked);
        let least = (going().zip(1u64..))
            .map(|(dive, place)| (dive.turns * place, dive.id))
            .min();
        let room = going().count() as u64 + 1;
        // A parked path's goes on however many turns it had, as only one is under way at a time.
        if let Some((turns, id)) = least
            && (self.parked || turns < room)
        {
            self.dive = id;
            return self.next(group);
        }
        self.begun += 1;
        self.dive = self.begun;
        let mut machine = if self.parked {
            group.parked.remove(0)
        } else {
            let index = self.pick(&group.pending, held)?;
            group.pending.remove_oldest(index)?
        };
        machine.dive = self.dive;
        self.climb(machine.segment, |segment| segment.dives += 1);
        group.dives.push(Dive {
            id: self.dive,
            turns: 0,
            parked: self.parked,
        });
        Some(machine)
    }

    /// Which of `pending`, but for the dive `held`'s, a dive starts at: from the first fork on, a path waiting right there,
    /// or else down the side after which the fewest dives were begun, the oldest first among
    /// equals. As in KLEE's random-path search, what a side gets doesn't grow with how many paths
    /// wait on it, so a loop that forks for long doesn't keep the rest waiting. The side is
    /// chosen by count, not at random, so the order repeats.
    fn pick(&self, pending: &Pending, held: Option<u32>) -> Option<usize> {
        let mut below: FxHashMap<u32, Vec<Below>> = FxHashMap::default();
        for (index, waiting) in pending.waiting.iter().enumerate() {
            if Some(waiting.machine.dive) == held {
                continue;
            }
            let mut at = waiting.machine.segment;
            let mut child = Below::Waiting(index);
            loop {
                let children = below.entry(at).or_default();
                children.push(child);
                if children.len() > 1 || at == 0 {
                    break;
                }
                child = Below::Segment(at);
                at = self
                    .segments
                    .get(at as usize)
                    .map_or(0, |segment| segment.parent);
            }
        }
        let mut at = 0;
        loop {
            let next = below.get(&at)?.iter().min_by_key(|child| match child {
                Below::Waiting(_) => 0,
                Below::Segment(id) => {
                    1 + (self.segments.get(*id as usize)).map_or(0, |segment| segment.dives)
                }
            })?;
            match *next {
                Below::Waiting(index) => return Some(index),
                Below::Segment(id) => at = id,
            }
        }
    }

    /// The path to start: the newest, the oldest, the one where fewest were started, or the
    /// one parked longest.
    fn start(&mut self, group: &mut Group, config: &Config) -> Option<Machine> {
        let at = |machine: &Machine| (machine.frame.call.code, machine.frame.index);
        self.starts += 1;
        self.parked =
            config.hunt_unwitnessed && self.starts.is_multiple_of(4) && !group.parked.is_empty();
        if self.parked {
            return Some(group.parked.remove(0));
        }
        let chosen = match self.starts % 3 {
            0 => group.pending.pop(),
            1 => group.pending.remove_oldest(0),
            _ => {
                let rarest = (group.pending.waiting.iter().enumerate())
                    .min_by_key(|(_, waiting)| self.from.get(&at(&waiting.machine)).copied())
                    .map(|(index, _)| index);
                rarest.and_then(|index| group.pending.remove_oldest(index))
            }
        };
        let machine = match chosen {
            Some(machine) => machine,
            None => group.parked.pop()?,
        };
        *self.from.entry(at(&machine)).or_default() += 1;
        Some(machine)
    }
}

/// The lanes waiting, by rank and then by when they came. Each function has the same share of
/// the search: followed one after the other, ButterRouterV3's `swapAndBridge`, whose paths
/// don't run out, kept `swapAndCall` and its bug from ever running.
#[derive(Default)]
struct Lanes {
    waiting: BTreeMap<(u64, u64), Lane>,
    /// The sum of [`Lane::len`] over them.
    paths: usize,
    started: u64,
    /// What a lane may cost before the next one goes on.
    turn: u64,
}

impl Lanes {
    /// Makes `lane` the one to follow next, putting it back if another's turn has come.
    fn turn(&mut self, lane: &mut Lane) {
        let Some((&(rank, _), _)) = self.waiting.first_key_value() else {
            return;
        };
        if (lane.is_empty() || rank < lane.rank(self.turn))
            && let Some((_, next)) = self.waiting.pop_first()
        {
            self.paths -= next.len();
            let last = std::mem::replace(lane, next);
            if !last.is_empty() {
                self.push(last);
            }
        }
    }

    fn push(&mut self, lane: Lane) {
        self.paths += lane.len();
        self.waiting
            .insert((lane.rank(self.turn), self.started), lane);
        self.started += 1;
    }

    /// Gives each function in `sides`, the paths of `from` that called it, a lane, or a group
    /// in the lane an earlier path started for it: a lane each would share the search by how
    /// many paths came before the call.
    fn split(&mut self, from: &Lane, sides: Vec<(Rc<str>, Waiting)>) {
        // The host lists one function's calls together.
        let mut functions: Vec<(Rc<str>, Vec<Waiting>)> = Vec::new();
        for (function, side) in sides {
            match functions.last_mut() {
                Some((last, sides)) if *last == function => sides.push(side),
                _ => functions.push((function, vec![side])),
            }
        }
        for (function, sides) in functions {
            let mut pending = Pending::default();
            // The first of them runs first.
            for side in sides.into_iter().rev() {
                pending.push_waiting(side);
            }
            let group = Group {
                pending,
                ..Group::default()
            };
            let started = (self.waiting.values_mut()).find(|lane| lane.function == function);
            if let Some(lane) = started {
                lane.queue.push(Group {
                    cost: lane.group.cost,
                    ..group
                });
                self.paths += 1;
            } else {
                self.push(Lane {
                    function,
                    group,
                    queue: Queue::default(),
                    cost: from.cost,
                });
            }
        }
    }
}

/// The answer of `createCalldata`, or of `executeFromHere` if `execute`, that a path took at
/// `pc`. The path gives it once it runs, as a cheat with thousands of answers leaves nearly all
/// of their paths waiting: on Climber 134,000 of them held 2.8 GB of calldata and return data.
#[derive(Clone)]
struct Pick {
    at: Picking,
    /// The call, or `None` for the path on which `executeFromHere` calls nothing.
    choice: Option<CalldataChoice>,
}

/// The `createCalldata`, or `executeFromHere` if `execute`, at `pc` that a path picks a call at.
#[derive(Clone, Copy)]
struct Picking {
    pc: Pc,
    ret: Ret,
    execute: bool,
}

/// The paths of a group still to run, oldest first.
#[derive(Default)]
struct Pending {
    waiting: Vec<Waiting>,
    /// How many paths they are.
    paths: usize,
}

/// A path still to run, or one for each call it can pick, which differ in nothing else until
/// they run. A state each took most of a hunt's memory: 640 for each `createCalldata` on Climber
/// with arrays of up to 3, over 2 GB of a worker's 4. Taken up without a witness they are
/// parked, a state each again.
struct Waiting {
    machine: Box<Machine>,
    picks: Option<Picks>,
}

struct Picks {
    at: Picking,
    /// In the order offered, in which they run: the first is the newest path. Never empty.
    choices: VecDeque<Option<CalldataChoice>>,
}

impl From<Machine> for Waiting {
    fn from(machine: Machine) -> Self {
        Self {
            machine: Box::new(machine),
            picks: None,
        }
    }
}

impl From<Machine> for Pending {
    fn from(machine: Machine) -> Self {
        Self {
            waiting: vec![Waiting::from(machine)],
            paths: 1,
        }
    }
}

impl Pending {
    fn push(&mut self, machine: Machine) {
        self.push_waiting(Waiting::from(machine));
    }

    fn push_waiting(&mut self, waiting: Waiting) {
        self.paths += waiting
            .picks
            .as_ref()
            .map_or(1, |picks| picks.choices.len());
        self.waiting.push(waiting);
    }

    /// The newest path.
    fn pop(&mut self) -> Option<Machine> {
        let index = self.waiting.len().checked_sub(1)?;
        self.take(index, VecDeque::pop_front)
    }

    /// The oldest path of those at `index`.
    fn remove_oldest(&mut self, index: usize) -> Option<Machine> {
        self.take(index, VecDeque::pop_back)
    }

    fn take(
        &mut self,
        index: usize,
        next: fn(&mut VecDeque<Option<CalldataChoice>>) -> Option<Option<CalldataChoice>>,
    ) -> Option<Machine> {
        let waiting = self.waiting.get_mut(index)?;
        let pick = waiting.picks.as_mut().and_then(|picks| {
            let choice = next(&mut picks.choices)?;
            let at = picks.at;
            Some(Box::new(Pick { at, choice }))
        });
        let last = (waiting.picks.as_ref()).is_none_or(|picks| picks.choices.is_empty());
        let mut machine = if last {
            *self.waiting.remove(index).machine
        } else {
            (*waiting.machine).clone()
        };
        if pick.is_some() {
            machine.pick = pick;
        }
        self.paths -= 1;
        Some(machine)
    }

    fn newest_of(&self, dive: u32) -> Option<usize> {
        self.waiting
            .iter()
            .rposition(|waiting| waiting.machine.dive == dive)
    }

    fn len(&self) -> usize {
        self.paths
    }

    fn is_empty(&self) -> bool {
        self.waiting.is_empty()
    }
}

/// One path's state. Forking clones it; the transaction's inputs are shared.
#[derive(Clone)]
struct Machine {
    tx: Rc<Tx>,
    /// The frame running.
    frame: Frame,
    /// The frames waiting on calls, the innermost last.
    callers: Vector<Rc<Caller>>,
    world: World,
    block: Block,
    logs: Vector<Log>,
    /// The pranks in force, by the depth each was set at, as forge keeps them.
    pranks: OrdMap<usize, Prank>,
    /// Outside the world, as in forge, so a frame that fails doesn't undo them.
    expected_revert: Option<expect::ExpectedRevert>,
    expected_emits: Vec<expect::ExpectedEmit>,
    expected_calls: Vec<expect::ExpectedCall>,
    expected_creates: Vec<expect::ExpectedCreate>,
    assumed_no_revert: Option<expect::AssumedNoRevert>,
    /// [`State`]'s, outside the world as forge's are.
    mocks: mock::Mocks,
    /// [`State`]'s, outside the world as forge's are.
    block_hashes: OrdMap<u64, Word>,
    /// [`State`]'s, outside the world as forge's are.
    hooks: hook::Hooks,
    /// [`State`]'s, outside the world as forge's are.
    records: record::Records,
    /// What a storage hook's callback running set aside, while one runs.
    suspended: Option<Rc<hook::Suspended>>,
    /// The 64-byte hashes that accounts with mapping hooks computed in this transaction.
    hashed: hook::Hashes,
    /// The frame running ends with this once the path decides whether it reverted as
    /// expected.
    halting: Option<Halt>,
    /// What [`State::created`] reports.
    created: Vector<Created>,
    /// What [`State::nested_panics`] reports.
    nested_panics: Vector<Vec<Byte>>,
    /// Outside the world, so a frame that fails doesn't undo them.
    snapshots: snapshot::Snapshots,
    /// What [`State::history_unconstrained`] reports, outside the world for the same reason.
    history_unknown: bool,
    /// The accounts `setArbitraryStorage` marked, outside the world for the same reason.
    arbitrary: OrdMap<Address, arbitrary::Arbitrary>,
    marks: u32,
    /// The addresses `vm.label` named, outside the world for the same reason.
    labels: OrdSet<Address>,
    /// The delegations attached, outside the world for the same reason.
    delegations: OrdMap<Address, u64>,
    /// What `blobhashes` set, outside the world for the same reason.
    blob_hashes: Option<Rc<[Word]>>,
    /// How many times `enableSymbolicStorage` made an account's storage symbolic.
    enables: u32,
    /// The `executeFromHere` calls running, inside one another.
    reentries: u32,
    /// Whether the call about to run again split on its symbolic target being the test
    /// contract: on that side it runs with the address concrete, and still mustn't enter
    /// the test's own functions ([`Host::harness`]). A split runs the same instruction
    /// again at once, and every call takes the mark, so it never outlives it.
    harness_split: bool,
    /// Whether the instruction about to run again split on where writes landed
    /// ([`Memory::landing`]) and is on a side that doesn't split so again.
    landed: bool,
    /// The cheat's answer this path took, still to be given: see [`Pick`].
    pick: Option<Box<Pick>>,
    /// The hunt's dive that left it waiting, and the segment it goes on from.
    dive: u32,
    segment: u32,
    /// Whether [`Machine::pin`] still has to run for the last constraint, which
    /// [`Machine::waiting`] added.
    unpinned: bool,
    /// Whether the constant sweep has failed on this path since it lost its witness. It
    /// starts from the last witness and changes one variable, so a model it found further
    /// down would nearly always have held here already.
    swept: bool,
    /// The last value [`Machine::guess_operand`] guessed, as the equality it split on.
    guessed: Option<ExprId>,
    /// The contracts the test's own frame has read with a `STATICCALL`.
    watched: OrdSet<Address>,
    /// Instructions executed, in every frame.
    steps: u64,
    /// The `GAS` instructions executed, in every frame: the `n`th pushes `gas.n#i`, so a
    /// replay can give it the value the `n`th `GAS` of a concrete run pushed.
    gas_reads: u32,
    constraints: Vec<ExprId>,
    /// `constraints` as the branch checker last indexed them, caught up at each check.
    index: Rc<PathIndex>,
    /// The bounds `constraints` give, for the questions memory and storage ask.
    bounds: alias::PathBounds,
    /// A model of `constraints`, while the branch checker has found one at every fork.
    witness: Option<Model>,
    /// How many leading `constraints` the witness is known to satisfy.
    verified: usize,
    /// The last witness, once `witness` is gone (see `State::hint`'s field).
    hint: Option<Model>,
    /// Where the path last forked, if the side it took there awaits a check: the cheap stages
    /// left it open or none has run, and the rest run once the path is taken up
    /// ([`Machine::settle`]).
    unchecked: Option<Pc>,
    /// How many times the path has split each size that must be concrete, on its witness's
    /// value and on the smallest values ([`Config::size_values`]).
    size_splits: OrdMap<ExprId, SizeSplits>,
    trail: Option<Trail>,
    access: Option<Access>,
    /// [`Path::wraps`].
    wraps: Vector<Wrap>,
    /// [`Config::hardfork`].
    hardfork: Hardfork,
    /// [`Host::fork`]: where accounts and slots the world doesn't hold come from.
    fork: Option<Arc<ouroboros_fork::Fork>>,
}

impl Machine {
    /// Fetches slot `key` of `account` from the fork if the account is the fork's and the
    /// slot isn't known yet. A symbolic key fetches nothing: where it equals no fetched
    /// slot it reads [`crate::fork_slots`], which refinement pins to fetched values. Fetching
    /// the slot at its witness value too made paths that differ only in which slots they
    /// fetched stop merging (INUMI k1: 109 paths became 180).
    fn fetch_slot(&mut self, account: Address, key: Word) -> Result<(), Exit> {
        let (Some(fork), Some(storage)) = (&self.fork, self.world.storage.get_mut(&account)) else {
            return Ok(());
        };
        match key {
            Word::Concrete(key) if storage.unseeded(key) => {
                let value = fork
                    .slot(account, key)
                    .map_err(|_| Exit::Stuck(StuckReason::ForkFetch))?;
                storage.seed(key, value);
                Ok(())
            }
            Word::Concrete(_) | Word::Symbolic(_) => Ok(()),
        }
    }

    /// Fetches the flags a read at the symbolic `key` of `account` tests, from a fork: an
    /// entry of a mapping whose one unknown key is an address, for each account the path
    /// knows, or a `bytes4`, for each selector the program names. A path that calls one of
    /// those accounts then has the chain's answer to `approved[target]` rather than an
    /// unknown one that only the final query would refute. Other values (balances) decide
    /// few branches and would only lengthen every read, so a mapping that holds any is left
    /// unknown.
    ///
    /// An unknown key that is itself a hash is an id made of a struct's fields, such as a
    /// pool's, a market's or an order's. The chain holds something only under ids somebody
    /// used, so the entries fetched are those of the ids the run has hashed: a test names the
    /// ones in scope by reading them in `setUp`. Their values can be anything.
    ///
    /// Where some of those flags are set, or the key is an id, returns what holds of nearly every
    /// other key, unless the path decides it: that the read gives zero or `key` is one of the
    /// set ones. The other side, a whitelisted contract or a pool nobody named, waits as a
    /// late group ([`Next::Likely`]): the final query would guess one such address after
    /// another.
    fn fetch_flags(&mut self, pool: &mut ExprPool, key: Word) -> Option<ExprId> {
        let Word::Symbolic(key) = key else {
            return None;
        };
        let account = self.frame.call.account;
        let fork = self.fork.clone()?;
        if !(self.world.storage.get(&account)).is_some_and(Storage::reads_unfetched) {
            return None;
        }
        let accounts: Vec<U256> = self
            .world
            .code
            .keys()
            .filter(|&&known| !reserved(known))
            .map(|known| U256::from_be_slice(known.as_slice()))
            .take(FLAG_ACCOUNTS)
            .collect();
        let id = Cell::new(false);
        let values = |pool: &ExprPool, entry| {
            if let Some(len) = alias::unknown_hash_len(pool, entry) {
                id.set(true);
                pool.keccaks_of_len(len).take(FLAG_ACCOUNTS).collect()
            } else if pool.known_zero(entry, 255, 160) {
                accounts.clone()
            } else if pool.known_zero(entry, 223, 0) {
                pool.selector_keys().to_vec()
            } else {
                Vec::new()
            }
        };
        let slots = alias::guessed_slots(
            pool,
            key,
            &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
            &values,
        );
        let id = id.get();
        if slots.is_empty() && !id {
            return None;
        }
        // Left unknown, as without a try, where the chain doesn't answer.
        let Ok(fetched) = fork.slots(account, &slots) else {
            return None;
        };
        let one = U256::from(1u8);
        if !id && fetched.iter().any(|&value| value > one) {
            return None;
        }
        // Hundreds of selectors would each add a comparison to the read, so past the
        // accounts' number only the flags that are set are recorded.
        let all = slots.len() <= FLAG_ACCOUNTS;
        let storage = self.world.storage.get_mut(&account)?;
        let mut set = Vec::new();
        for (slot, value) in slots.into_iter().zip(fetched) {
            let is_set = !value.is_zero();
            if is_set {
                set.push(slot);
            }
            if storage.unseeded(slot) && (all || is_set) {
                storage.seed(slot, value);
            }
        }
        if set.is_empty() && !id {
            return None;
        }
        let bounds = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        let read = storage.load(pool, Word::Symbolic(key), bounds).ok()?;
        let read = read.expr(pool);
        let zero = pool.word(U256::ZERO);
        let mut likely = well_sorted(pool.eq(read, zero));
        for slot in set {
            let slot = pool.word(slot);
            let same = well_sorted(alias::slot_eq(pool, slot, key, bounds));
            likely = well_sorted(pool.or(likely, same));
        }
        self.decided(pool, likely).is_none().then_some(likely)
    }

    /// Runs until the path ends or reaches a fork, which leaves the frame's index at the
    /// `JUMPI`. `models` is how many more models of a path the exploration may ask `host`
    /// for ([`Config::model_queries`]).
    fn run(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        models: &mut u32,
    ) -> Pause {
        if let Some(trail) = &mut self.trail {
            trail.break_off();
        }
        if let Some(pick) = self.pick.take() {
            let Pick { at, choice } = *pick;
            let Picking { pc, ret, execute } = at;
            let done = match choice {
                Some(choice) if !execute => self.chosen(pool, ret, choice),
                choice => self.execute(pool, ret, choice),
            };
            match done {
                Ok(()) => {}
                Err(Exit::Halt(halt)) => self.halting = Some(halt),
                Err(Exit::Stuck(reason)) => {
                    return Pause::Ended(Outcome::Stuck(Stuck { pc, reason }));
                }
                Err(Exit::Open(_)) => {
                    let reason = StuckReason::SymbolicCheatArgument;
                    return Pause::Ended(Outcome::Stuck(Stuck { pc, reason }));
                }
            }
        }
        let mut program = Rc::clone(&self.frame.program);
        loop {
            if let Some(halt) = self.halting.take() {
                if let Some(cond) = self.revert_split(pool, &halt) {
                    self.halting = Some(halt);
                    return Pause::Split { cond };
                }
                match self.create_met(pool, config, &halt) {
                    Ok(Some(index)) => {
                        // forge's order, which picks the unmet one it reports.
                        self.expected_creates.swap_remove(index);
                    }
                    Ok(None) => {}
                    Err(cond) => {
                        self.halting = Some(halt);
                        return Pause::Split { cond };
                    }
                }
                if let Some(outcome) = self.end_frame(pool, config, halt) {
                    return Pause::Ended(outcome);
                }
                self.break_trail();
                continue;
            }
            // Cloned only when the frame's code changes, not on every instruction.
            if !Rc::ptr_eq(&program, &self.frame.program) {
                program = Rc::clone(&self.frame.program);
            }
            let Some(instr) = program.instrs().get(self.frame.index) else {
                if let Some(pc) = program.undetermined() {
                    return Pause::Ended(Outcome::Stuck(Stuck {
                        pc,
                        reason: StuckReason::SymbolicCode,
                    }));
                }
                if let Some(outcome) = self.end_frame(pool, config, Halt::Stop) {
                    return Pause::Ended(outcome);
                }
                self.break_trail();
                continue;
            };
            if let Some(trail) = &mut self.trail {
                trail.step(&program, self.frame.index, self.callers.len());
            }
            if self.steps == config.step_limit {
                return Pause::Ended(Outcome::Stuck(Stuck {
                    pc: instr.pc,
                    reason: StuckReason::StepLimit,
                }));
            }
            let operands = memory_operands(&instr.op);
            let mut bounds = match operands {
                Some(operands) => self.bounds(pool, operands, config),
                None => Bounds::Within,
            };
            // A size split without a witness would try only the smallest values: a model
            // gives the value first, as the witness would.
            if let Bounds::Size {
                cond: _,
                size,
                witnessed: false,
            } = bounds
                && self.witness.is_none()
                && self.witness_tries(size, config)
                && *models > 0
            {
                *models -= 1;
                match host.model(pool, &self.constraints) {
                    Solved::Model(model) => {
                        // A solver's model reads Keccak as an unknown function, so it is
                        // checked again under the real one at the next branch.
                        self.witness = Some(model);
                        self.verified = 0;
                        self.hint = None;
                        self.swept = false;
                        if let Some(operands) = operands {
                            bounds = self.bounds(pool, operands, config);
                        }
                    }
                    Solved::Unreachable => return Pause::Unreachable,
                    Solved::Unknown => {}
                }
            }
            let result = match bounds {
                Bounds::Within => self.step(pool, &program, config, host, instr),
                Bounds::Over => Err(Exit::Halt(Halt::MemoryLimit)),
                Bounds::Unknown(cond) => Ok(Next::Split { cond }),
                Bounds::Likely(cond) => Ok(Next::Likely { cond }),
                Bounds::Size {
                    cond,
                    size,
                    witnessed,
                } => {
                    let splits = self.size_splits.entry(size).or_default();
                    if witnessed {
                        splits.witnessed += 1;
                    } else {
                        splits.smallest += 1;
                    }
                    Ok(Next::Split { cond })
                }
            };
            self.steps += 1;
            match result {
                Ok(Next::Continue) => self.frame.index += 1,
                Ok(Next::Jump(to)) => {
                    self.frame.index = to;
                    self.break_trail();
                }
                Ok(Next::Called) => self.break_trail(),
                Ok(Next::Split { cond }) => {
                    // Not run: it runs again on each side.
                    self.steps -= 1;
                    return Pause::Split { cond };
                }
                Ok(Next::Likely { cond }) => {
                    self.steps -= 1;
                    return Pause::Likely { cond };
                }
                Ok(Next::Land(landing)) => {
                    self.steps -= 1;
                    return Pause::Land(landing);
                }
                Ok(Next::Aim { cond }) => {
                    self.steps -= 1;
                    return Pause::Aim { cond };
                }
                Ok(Next::Assume { cond, own }) => {
                    self.frame.index += 1;
                    return Pause::Assume {
                        pc: instr.pc,
                        cond,
                        own,
                    };
                }
                Ok(Next::Restrict { cond }) => {
                    return Pause::Assume {
                        pc: instr.pc,
                        cond,
                        own: false,
                    };
                }
                Ok(Next::Cut { cond, reason }) => {
                    return Pause::Cut {
                        pc: instr.pc,
                        cond,
                        reason,
                    };
                }
                Ok(Next::Assert { cond }) => {
                    self.frame.index += 1;
                    return Pause::Assert { pc: instr.pc, cond };
                }
                Ok(Next::Choose {
                    choices,
                    ret,
                    execute,
                }) => {
                    return Pause::Choose {
                        pc: instr.pc,
                        choices,
                        ret,
                        execute,
                    };
                }
                Ok(Next::Fork { taken, target }) => {
                    if config.merge_diamonds
                        && self.merged_diamond(
                            pool,
                            &program,
                            config,
                            host,
                            taken,
                            target,
                            &mut Vec::new(),
                        )
                    {
                        continue;
                    }
                    return Pause::Fork {
                        pc: instr.pc,
                        taken,
                        target,
                    };
                }
                Err(Exit::Halt(halt)) => self.halting = Some(halt),

                Err(Exit::Stuck(reason)) => {
                    return Pause::Ended(Outcome::Stuck(Stuck {
                        pc: instr.pc,
                        reason,
                    }));
                }
                Err(Exit::Open(_)) => {
                    return Pause::Ended(Outcome::Stuck(Stuck {
                        pc: instr.pc,
                        reason: StuckReason::SymbolicCheatArgument,
                    }));
                }
            }
        }
    }

    /// The path past a fork whose sides meet again, if they only compute stack words until
    /// then. Where they meet is the branch's join in the contextual graph, its immediate
    /// post-dominator ([`Flow::join`](crate::flow::Flow::join)), found before either side
    /// runs; a branch with none forks at once. The side that jumps to `target` (when
    /// `taken` holds) and the one that falls through each run ahead to the join, at most
    /// [`DIAMOND_STEPS`] instructions of [`stack_only`] opcodes, and must
    /// arrive with as many words. From there it is one path whose words are
    /// `ite(taken, jumped, fell_through)` where the sides differ, so for every input it is the
    /// path the fork would have followed. A fork inside a side that the conditions of the
    /// sides it is in decide, `assumed`, follows its one way, as checked arithmetic's
    /// overflow check does in `a > b ? a - b : b - a`; any other merges the same way, at
    /// most [`DIAMOND_DEPTH`] deep. A helper both sides call is two nodes of the graph, each
    /// returning to its own side, so the sides still meet past it. Sides whose differing words
    /// may reach a sink from the join fork instead ([`Flow`](crate::flow)), unless they are a
    /// step of an exponentiation ([`exponent_step`]), two different constants as much as
    /// computed words: a constant there is often a return address or a size that later code
    /// needs concrete, which Foundry's merge refuses every constant pair for. Elsewhere the pair
    /// merges into an `ite`. An `ite` inside a product or a memory offset puts both sides' terms
    /// into every query after it, and costs more than the paths it saves.
    #[expect(
        clippy::too_many_arguments,
        reason = "the step loop's context, passed on to the sides' steps"
    )]
    fn merged_diamond(
        &mut self,
        pool: &mut ExprPool,
        program: &Program,
        config: &Config,
        host: &dyn Host,
        taken: ExprId,
        target: Word,
        assumed: &mut Vec<ExprId>,
    ) -> bool {
        // A merged path runs both sides, so it has no one trail or branch record to keep.
        if self.trail.is_some() || self.access.is_some() {
            return false;
        }
        let Ok(to) = jump(program, target) else {
            return false;
        };
        if to <= self.frame.index {
            return false;
        }
        if reverts_ahead(program, self.frame.index + 1) || reverts_ahead(program, to) {
            return false;
        }
        let Some(join) = program.flow().join(
            program,
            self.frame.index,
            &self.frame.stack,
            tests_one_bit(pool, taken),
        ) else {
            return false;
        };
        // Stack-only steps change nothing else but the step count, the values created and the
        // wraps recorded, so the sides run on the machine itself and a failed attempt puts back
        // just these.
        let (index, steps, created) = (self.frame.index, self.steps, self.created.clone());
        let (stack, wraps) = (self.frame.stack.clone(), self.wraps.clone());
        let merged = self
            .merge_sides(pool, program, config, host, (taken, to, join), assumed)
            .is_some();
        if !merged {
            self.frame.stack = stack;
            self.frame.index = index;
            self.steps = steps;
            self.created = created;
            self.wraps = wraps;
        }
        merged
    }

    /// The sides of [`Machine::merged_diamond`] run to `join`, the one falling through
    /// first, each with its condition pushed on `assumed`, leaving the merged stack, or
    /// `None` with the machine part-way and `assumed` as it was.
    fn merge_sides(
        &mut self,
        pool: &mut ExprPool,
        program: &Program,
        config: &Config,
        host: &dyn Host,
        (taken, to, join): (ExprId, usize, Join),
        assumed: &mut Vec<ExprId>,
    ) -> Option<()> {
        let flow = program.flow();
        let (stack, steps) = (self.frame.stack.clone(), self.steps);
        let not_taken = pool.not(taken).ok()?;
        self.frame.index += 1;
        assumed.push(not_taken);
        let before = self.wraps.len();
        let ran = self.run_side(pool, program, config, host, join, assumed);
        assumed.pop();
        ran?;
        self.wraps_on(pool, not_taken, before)?;
        let fell_through = std::mem::replace(&mut self.frame.stack, stack);
        self.frame.index = to;
        self.steps = steps;
        assumed.push(taken);
        let before = self.wraps.len();
        let ran = self.run_side(pool, program, config, host, join, assumed);
        assumed.pop();
        ran?;
        self.wraps_on(pool, taken, before)?;
        if self.frame.stack.len() != fell_through.len() {
            return None;
        }
        let sinks = flow.sinks(join, &self.frame.stack, &fell_through);
        let height = fell_through.len();
        for (at, (word, other)) in self.frame.stack.iter_mut().zip(&fell_through).enumerate() {
            if *word != *other {
                if sinks.refuse(height - 1 - at) && !exponent_step(pool, taken, *word, *other) {
                    return None;
                }
                *word = merged_word(pool, taken, *word, *other);
            }
        }
        Some(())
    }

    /// The wraps a side of [`Machine::merged_diamond`] recorded, from `from` on, made to hold
    /// only where the side runs, under `side`.
    fn wraps_on(&mut self, pool: &mut ExprPool, side: ExprId, from: usize) -> Option<()> {
        for at in from..self.wraps.len() {
            let wrap = self.wraps.get_mut(at)?;
            wrap.cond = pool.and(side, wrap.cond).ok()?;
            wrap.other = pool.and(side, wrap.other).ok()?;
        }
        Some(())
    }

    /// Runs a side of [`Machine::merged_diamond`] to `join`.
    fn run_side(
        &mut self,
        pool: &mut ExprPool,
        program: &Program,
        config: &Config,
        host: &dyn Host,
        join: Join,
        assumed: &mut Vec<ExprId>,
    ) -> Option<()> {
        let flow = program.flow();
        let mut steps = 0;
        while !flow.reached(program, join, self.frame.index, &self.frame.stack) {
            steps += 1;
            if steps > DIAMOND_STEPS {
                return None;
            }
            self.diamond_step(pool, program, config, host, assumed)?;
        }
        Some(())
    }

    /// Runs one instruction of a side of [`Machine::merged_diamond`], or `None` if the side
    /// can't go on as one: an opcode outside [`stack_only`], a fork it can't merge, or
    /// anything else the step loop would have to handle.
    fn diamond_step(
        &mut self,
        pool: &mut ExprPool,
        program: &Program,
        config: &Config,
        host: &dyn Host,
        assumed: &mut Vec<ExprId>,
    ) -> Option<()> {
        let instr = program.instrs().get(self.frame.index)?;
        if !stack_only(&instr.op) || self.steps == config.step_limit {
            return None;
        }
        self.steps += 1;
        match self.step(pool, program, config, host, instr).ok()? {
            Next::Continue => self.frame.index += 1,
            // Back too, as a helper's return goes: the join has no loop before it.
            Next::Jump(to) => self.frame.index = to,
            Next::Fork { taken, target } => {
                let model = Model::new();
                let never = |pool: &ExprPool, cond| {
                    matches!(
                        ouroboros_branch::check(pool, assumed, &model, cond, SIDE_BUDGET),
                        Feasibility::Infeasible
                    )
                };
                let not_taken = pool.not(taken).ok()?;
                if never(pool, taken) {
                    self.frame.index += 1;
                } else if never(pool, not_taken) {
                    self.frame.index = jump(program, target).ok()?;
                } else if assumed.len() > DIAMOND_DEPTH
                    || !self.merged_diamond(pool, program, config, host, taken, target, assumed)
                {
                    return None;
                }
            }
            Next::Called
            | Next::Split { .. }
            | Next::Likely { .. }
            | Next::Land(_)
            | Next::Aim { .. }
            | Next::Assume { .. }
            | Next::Restrict { .. }
            | Next::Cut { .. }
            | Next::Assert { .. }
            | Next::Choose { .. } => return None,
        }
        Some(())
    }

    /// Records, for [`Config::access`], that the `JUMPI` at `pc` of this frame went one
    /// way.
    fn branched(&mut self, pc: Pc, jumped: bool) {
        if let Some(access) = &mut self.access {
            access.branches.push_back(Branch {
                account: self.frame.call.account,
                code: self.frame.call.code,
                pc,
                jumped,
            });
        }
    }

    /// The next instruction isn't the one after the last: a new segment of the trail.
    fn break_trail(&mut self) {
        if let Some(trail) = &mut self.trail {
            trail.break_off();
        }
    }

    /// Ends the transaction with `halt` from its own frame. A creating transaction that
    /// returns deploys what it returned, or fails if that can't be deployed.
    fn end_tx(&mut self, config: &Config, halt: Halt) -> Outcome {
        let (Some(address), Halt::Return(data)) = (self.tx.creates, &halt) else {
            return Outcome::Halted(halt);
        };
        let Some(code) = data.bytes().and_then(deployed_code) else {
            return Outcome::Stuck(Stuck {
                pc: Pc::START,
                reason: StuckReason::SymbolicDeployedCode,
            });
        };
        if !deployable(config, code.code()) {
            return Outcome::Halted(Halt::InvalidDeployedCode);
        }
        self.world.code.insert(address, Rc::new(code));
        Outcome::Halted(halt)
    }

    /// Ends the frame running with `halt`. If a frame called it, that frame continues
    /// after the call and this returns `None`; if not, the transaction ends with `halt`.
    fn end_frame(&mut self, pool: &mut ExprPool, config: &Config, halt: Halt) -> Option<Outcome> {
        let Some(caller) = self.callers.pop_back().map(Rc::unwrap_or_clone) else {
            let Some(halt) = self.tx_ended(pool, halt) else {
                return Some(Outcome::Stuck(Stuck {
                    pc: Pc::START,
                    reason: StuckReason::SymbolicRevertReason,
                }));
            };
            if let Halt::Revert(data) = &halt
                && data.bytes().is_some_and(|data| {
                    data.iter()
                        .map(|byte| byte.concrete())
                        .eq(expect::ASSUME.iter().copied().map(Some))
                })
            {
                // As forge's runner: the test reverts with what a call `assumeNoRevert`
                // assumed away returned, which rejects these inputs.
                return Some(Outcome::AssumedAway);
            }
            return Some(self.end_tx(config, halt));
        };
        let is_static = self.frame.call.is_static;
        let reverter = matches!(halt, Halt::Revert(_)).then_some(self.frame.call.address);
        let failed_by = self.failed_by(&halt, caller.resume);
        let is_call = matches!(caller.resume, Resume::Call { .. });
        self.frame = caller.frame;
        // `executeFromHere` and storage hooks are no calls of forge's.
        match caller.resume {
            Resume::Call { .. } | Resume::Create { .. } | Resume::DeployCode { .. } => {
                self.end_call_prank();
            }
            Resume::Execute | Resume::StorageHook => {}
        }
        if caller.isolated {
            // As forge merges an isolated call's state back: the caller's transient storage,
            // and the slots warm in either.
            self.world.transient = caller.world.transient.clone();
            self.world.warm = caller.world.warm.union(&self.world.warm);
        }
        if let Halt::Revert(ReturnData::Bytes(data)) = &halt
            && data.len() == PANIC_DATA_SIZE
        {
            self.nested_panics.push_back(data.clone());
        }
        let (success, data) = match halt {
            Halt::Stop => (true, ReturnData::empty()),
            Halt::Return(data) => (true, data),
            Halt::Revert(data) => (false, data),
            Halt::InvalidOpcode(_)
            | Halt::InvalidJump
            | Halt::StackUnderflow
            | Halt::StackOverflow
            | Halt::MemoryLimit
            | Halt::StateChangeInStaticCall
            | Halt::ReturnDataOutOfBounds
            | Halt::InitCodeSizeLimit
            | Halt::InvalidDeployedCode
            | Halt::CreateCollision => (false, ReturnData::empty()),
        };
        if matches!(caller.resume, Resume::StorageHook) {
            self.resume_from_hook();
            if !success {
                if self.enables != caller.enables {
                    let pc = (self.frame.program.instrs().get(self.frame.index))
                        .map_or(Pc::START, |instr| instr.pc);
                    return Some(Outcome::Stuck(Stuck {
                        pc,
                        reason: StuckReason::EnableReverted,
                    }));
                }
                self.world = caller.world;
                self.logs = caller.logs;
                let (writes, wraps) = caller.writes;
                if let (Some(access), Some(writes)) = (&mut self.access, writes) {
                    access.writes = writes;
                }
                self.wraps = wraps;
                // The frame that accessed storage reverts with the callback's data.
                self.halting = Some(Halt::Revert(data));
            }
            return None;
        }
        let (ret, create) = match caller.resume {
            Resume::Call {
                ret_offset,
                ret_size,
            } => (
                Some(Ret {
                    offset: ret_offset,
                    size: ret_size,
                }),
                false,
            ),
            Resume::Create { .. } => (None, true),
            Resume::DeployCode { ret, .. } => (Some(ret), true),
            Resume::Execute | Resume::StorageHook => (None, false),
        };
        let pushed = match caller.resume {
            Resume::Call {
                ret_offset,
                ret_size,
            } => {
                self.copy_out(pool, ret_offset, ret_size, &data);
                self.frame.returndata = data;
                success.then_some(Word::Concrete(U256::from(1u8)))
            }
            Resume::Create { address, pc, .. } => {
                if success {
                    let Some(code) = data.bytes().and_then(deployed_code) else {
                        return Some(Outcome::Stuck(Stuck {
                            pc,
                            reason: StuckReason::SymbolicDeployedCode,
                        }));
                    };
                    self.frame.returndata = ReturnData::empty();
                    deployable(config, code.code()).then(|| {
                        self.world.code.insert(address, Rc::new(code));
                        self.world.account_word(address)
                    })
                } else {
                    // A revert's data is the return data; any other failure leaves none.
                    self.frame.returndata = data;
                    None
                }
            }
            Resume::DeployCode {
                address, pc, ret, ..
            } => {
                let deployed = if success {
                    let Some(code) = data.bytes().and_then(deployed_code) else {
                        return Some(Outcome::Stuck(Stuck {
                            pc,
                            reason: StuckReason::SymbolicDeployedCode,
                        }));
                    };
                    deployable(config, code.code()).then(|| {
                        self.world.code.insert(address, Rc::new(code));
                    })
                } else {
                    None
                };
                let data = match deployed {
                    Some(()) => {
                        ReturnData::Bytes(word::to_bytes(pool, self.world.account_word(address)))
                    }
                    None if success => ReturnData::empty(),
                    None => data,
                };
                self.copy_out(pool, ret.offset, ret.size, &data);
                self.frame.returndata = data;
                deployed.map(|()| Word::Concrete(U256::from(1u8)))
            }
            // Ended before.
            Resume::StorageHook => None,
            Resume::Execute => {
                self.reentries -= 1;
                self.frame.returndata = ReturnData::empty();
                success.then_some(Word::Concrete(U256::from(1u8)))
            }
        };
        let pushed = match pushed {
            Some(pushed) => pushed,
            None if self.enables != caller.enables => {
                // The caller's index is still at its call.
                let pc = (self.frame.program.instrs().get(self.frame.index))
                    .map_or(Pc::START, |instr| instr.pc);
                return Some(Outcome::Stuck(Stuck {
                    pc,
                    reason: StuckReason::EnableReverted,
                }));
            }
            None => {
                self.world = caller.world;
                self.logs = caller.logs;
                self.records.fail(caller.recorded);
                let (writes, wraps) = caller.writes;
                if let (Some(access), Some(writes)) = (&mut self.access, writes) {
                    access.writes = writes;
                }
                self.wraps = wraps;
                // `executeFromHere` returns whatever the call it made did.
                let executed = matches!(caller.resume, Resume::Execute);
                Word::Concrete(U256::from(u8::from(executed)))
            }
        };
        let ended = expect::Ended {
            pushed,
            ret,
            create,
            is_static,
            call: is_call
                .then_some(reverter.map_or(expect::CallEnd::Kept, expect::CallEnd::Reverted)),
            failed_by,
        };
        // `run` split on any condition this needs before the frame ended.
        let Ok(pushed) = self.call_ended(pool, &ended) else {
            let pc = (self.frame.program.instrs().get(self.frame.index))
                .map_or(Pc::START, |instr| instr.pc);
            return Some(Outcome::Stuck(Stuck {
                pc,
                reason: StuckReason::SymbolicRevertReason,
            }));
        };
        // The call popped more than it pushes back.
        self.frame.stack.push(pushed);
        self.frame.index += 1;
        None
    }

    /// What to split on before a load through a free ABI offset, the word on top of the
    /// stack being a base plus the offset: that the tail starts right after the offset's own
    /// word, as encoders lay out the last dynamic value of a head. Where the path rules that
    /// out, as it does once the next word is another argument that is no length, and the head
    /// is calldata of a known size: that the tail starts in the middle of what follows, clear
    /// of any head and with as much room again. The offset then has a value, where every read
    /// through it chose among all the bytes there are.
    fn tail_split(&self, pool: &mut ExprPool, head: Head) -> Option<ExprId> {
        let at = self.peek(0)?;
        let Word::Symbolic(at) = at else {
            return None;
        };
        let Node::Bin(BinOp::Add, a, b) = *pool.node(at) else {
            return None;
        };
        let (offset, base) = match (pool.const_value(a), pool.const_value(b)) {
            (Some(base), None) => (b, base),
            (None, Some(base)) => (a, base),
            (Some(_), Some(_)) | (None, None) => return None,
        };
        let base = usize::try_from(base).ok()?;
        let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        for word in 0..HEAD_WORDS {
            let own = base.checked_add(word * 32)?;
            let read = match head {
                Head::Memory => self.frame.memory.plain_word(pool, own)?,
                Head::CallData => {
                    let own = Word::Concrete(U256::from(own));
                    self.frame.call.calldata.load(pool, own, facts)
                }
            };
            if read == Word::Symbolic(offset) {
                let after = (word + 1) * 32;
                let middle = match (head, self.frame.call.calldata.size().concrete()) {
                    (Head::CallData, Some(size)) => usize::try_from(size)
                        .ok()
                        .and_then(|size| size.checked_sub(base + after))
                        .map(|rest| after + (rest / 64) * 32),
                    (Head::CallData, None) | (Head::Memory, _) => None,
                };
                for tail in [Some(after), middle].into_iter().flatten() {
                    let tail = pool.word(U256::from(tail));
                    let cond = well_sorted(pool.eq(offset, tail));
                    match pool.bool_value(cond).or_else(|| self.truth(pool, cond)) {
                        None => return Some(cond),
                        Some(true) => return None,
                        Some(false) => {}
                    }
                }
                return None;
            }
        }
        None
    }

    /// Before a product or quotient of an operand past [`GUESSED_OPERAND`] nodes: that the
    /// operand has the value the path's witness gives it, for the path to go on with numbers
    /// instead of terms that grow with every operation. Every other value waits as a late
    /// group ([`Next::Likely`]), and guesses no more: one value after another would
    /// never end. An operand whose value the path has is replaced by it.
    fn guess_operand(&mut self, pool: &mut ExprPool, operands: usize) -> Option<ExprId> {
        for depth in 0..operands {
            let Some(Word::Symbolic(term)) = self.peek(depth) else {
                continue;
            };
            if !larger_than(pool, term, GUESSED_OPERAND) {
                continue;
            }
            if let Some(last) = self.guessed
                && self.decided(pool, last) != Some(true)
            {
                return None;
            }
            let value = match Evaluator::new(pool, self.witness.as_ref()?).eval(term) {
                Value::Bv { value, width: _ } => value,
                Value::Bool(_) | Value::Array(_) => return None,
            };
            let constant = pool.word(value);
            let cond = well_sorted(pool.eq(term, constant));
            match self.decided(pool, cond) {
                None => {
                    self.guessed = Some(cond);
                    return Some(cond);
                }
                Some(true) => {
                    let at = self.frame.stack.len().checked_sub(depth + 1)?;
                    *self.frame.stack.get_mut(at)? = Word::Concrete(value);
                }
                Some(false) => return None,
            }
        }
        None
    }

    /// What to split on where the path leaves it open whether `accesses` are within the
    /// limit, which `exact` says: first whether they end well below it. A path that goes
    /// on that side has an answer for every small offset from the same pointer, where each
    /// was a split of its own; the few pointers near the limit wait. Only where writes at
    /// symbolic offsets are chained, and one pointer serves many accesses: a lone symbolic
    /// load gets one split.
    fn unknown_bounds(
        &self,
        pool: &mut ExprPool,
        accesses: &[(Word, Word)],
        exact: ExprId,
        config: &Config,
    ) -> Bounds {
        let limit = config.memory_limit.get();
        let roomy = (self.frame.memory.chained())
            .then(|| limit.checked_sub(MEMORY_ROOM))
            .flatten()
            .and_then(|limit| all_in_bounds(pool, accesses, MemSize::new(limit)))
            .filter(|&roomy| pool.bool_value(roomy).is_none() && self.truth(pool, roomy).is_none());
        match roomy {
            Some(cond) => Bounds::Likely(cond),
            None => Bounds::Unknown(exact),
        }
    }

    /// Whether the memory accesses `operands` describe are within the limit, for the
    /// operands on the stack. Only an operand that is symbolic can leave this unknown.
    fn bounds(&self, pool: &mut ExprPool, operands: MemoryOperands, config: &Config) -> Bounds {
        let stack = &self.frame.stack;
        let peek = |depth: usize| {
            stack
                .len()
                .checked_sub(depth + 1)
                .and_then(|index| stack.get(index))
                .copied()
        };
        let (places, fixed, inputs) = operands;
        // Too few items: the step underflows, as evm2 checks the stack before memory.
        if stack.len() < inputs {
            return Bounds::Within;
        }
        let regions = places.map(|place| {
            let (offset, extent) = place?;
            let size = match extent {
                Extent::Bytes(n) => Some(Word::Concrete(U256::from(n))),
                Extent::Operand(depth) => peek(depth),
            };
            peek(offset).zip(size)
        });
        // `region` checks concrete accesses itself.
        let symbolic: Vec<(Word, Word)> = regions
            .into_iter()
            .flatten()
            .filter(|(offset, size)| offset.concrete().is_none() || size.concrete().is_none())
            .collect();
        let all = all_in_bounds(pool, &symbolic, config.memory_limit);
        let within = match all.map(|all| (all, pool.bool_value(all))) {
            None | Some((_, Some(true))) => true,
            Some((_, Some(false))) => false,
            // Already on the path: the within side of an earlier fork, or of an earlier
            // access with the same operands.
            Some((all, None)) if self.constraints.contains(&all) => true,
            Some((all, None)) if self.constraints.contains(&well_sorted(pool.not(all))) => false,
            Some((all, None)) => match self.truth(pool, all) {
                Some(known) => known,
                None => return self.unknown_bounds(pool, &symbolic, all, config),
            },
        };
        if !within {
            return Bounds::Over;
        }
        let skipped = match fixed {
            Fixed::None => regions.len(),
            Fixed::Output => 1,
            Fixed::All => 0,
        };
        for (_, size) in regions.into_iter().skip(skipped).flatten() {
            if let SizeValue::Split {
                cond,
                size,
                witnessed,
            } = self.size_value(pool, size, config)
            {
                return Bounds::Size {
                    cond,
                    size,
                    witnessed,
                };
            }
        }
        Bounds::Within
    }

    /// Whether `size` may still split on its witness's value.
    fn witness_tries(&self, size: ExprId, config: &Config) -> bool {
        self.size_splits
            .get(&size)
            .map_or(0, |splits| splits.witnessed)
            < config.size_values / 2
    }

    /// A jump to `target`. A symbolic target splits on each `JUMPDEST` it may be, the
    /// witness's value first, then ascending; once none is left, the jump is invalid. The
    /// instruction runs again on each side of a split.
    fn jump_to(&self, pool: &mut ExprPool, program: &Program, target: Word) -> Result<Next, Exit> {
        let Word::Symbolic(sym_target) = target else {
            return jump(program, target).map(Next::Jump);
        };
        if program.undetermined().is_some() {
            return Err(Exit::Stuck(StuckReason::SymbolicJumpTarget));
        }
        let witnessed = self.witness.as_ref().and_then(|witness| {
            match ouroboros_expr::eval(pool, witness, sym_target) {
                Value::Bv { value, width: _ } => Some(value),
                Value::Bool(_) | Value::Array(_) => None,
            }
        });
        let candidates = witnessed
            .filter(|&value| program.jump_dest(value).is_some())
            .into_iter()
            .chain(program.jump_dest_offsets());
        for candidate in candidates {
            let destination = pool.word(candidate);
            let cond = well_sorted(pool.eq(sym_target, destination));
            match self.decided(pool, cond) {
                Some(true) => return jump(program, Word::Concrete(candidate)).map(Next::Jump),
                Some(false) => {}
                None => return Ok(Next::Split { cond }),
            }
        }
        Err(Exit::Halt(Halt::InvalidJump))
    }

    /// The value the path gave a size that must be concrete, or the next one to split it on
    /// (see [`Config::size_values`]): the witness's value first, which is the size when it
    /// is constant but folding can't show it, as `end - start` with `start` read back
    /// through a symbolic write, and on each other side the next model's, up to half the
    /// limit; then the smallest values. A witness's value past [`LARGE_SIZE`] comes last: a
    /// model is as likely to pick megabytes as any other size, and each of their bytes is
    /// one the path carries from then on.
    fn size_value(&self, pool: &mut ExprPool, size: Word, config: &Config) -> SizeValue {
        if let Some(value) = size.concrete() {
            return SizeValue::Is(value);
        }
        let size = size.expr(pool);
        let mut last = SizeValue::Unknown;
        if let Some(witness) = &self.witness
            && let Value::Bv { value, width: _ } = ouroboros_expr::eval(pool, witness, size)
        {
            let candidate = pool.word(value);
            let cond = well_sorted(pool.eq(size, candidate));
            match self.decided(pool, cond) {
                Some(true) => return SizeValue::Is(value),
                None if self.witness_tries(size, config) => {
                    let split = SizeValue::Split {
                        cond,
                        size,
                        witnessed: true,
                    };
                    if value <= LARGE_SIZE {
                        return split;
                    }
                    last = split;
                }
                Some(false) | None => {}
            }
        }
        let zero_bits = (0u16..5)
            .take_while(|&hi| pool.known_zero(size, hi, 0))
            .count();
        let step = U256::from(1u8) << zero_bits;
        // The smallest values the path allows: below its lower bound none is.
        let lower = self
            .bounds
            .ask(pool, &self.constraints, |bounds| bounds.lower(pool, size))
            .unwrap_or(U256::ZERO);
        let mut value = lower.div_ceil(step).saturating_mul(step);
        // Counted on the path, not from the lower bound: each split's other side excludes
        // the value tried, which can raise the bound past it, so there would always be
        // one more value to split on.
        if self
            .size_splits
            .get(&size)
            .map_or(0, |splits| splits.smallest)
            >= config.size_values
        {
            return last;
        }
        for _ in 0..config.size_values {
            let candidate = pool.word(value);
            let cond = well_sorted(pool.eq(size, candidate));
            match self.decided(pool, cond) {
                Some(true) => return SizeValue::Is(value),
                Some(false) => {}
                None => {
                    return SizeValue::Split {
                        cond,
                        size,
                        witnessed: false,
                    };
                }
            }
            value = value.saturating_add(step);
        }
        last
    }

    /// The condition that gives `size` a value to try next, counted as tried, unless it has
    /// one or none is left.
    fn split_size(&mut self, pool: &mut ExprPool, size: Word, config: &Config) -> Option<ExprId> {
        let SizeValue::Split {
            cond,
            size,
            witnessed,
        } = self.size_value(pool, size, config)
        else {
            return None;
        };
        let splits = self.size_splits.entry(size).or_default();
        if witnessed {
            splits.witnessed += 1;
        } else {
            splits.smallest += 1;
        }
        Some(cond)
    }

    /// This path continued under `cond`, unless the branch checker proves it can't hold.
    fn side(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        at: Pc,
        cond: ExprId,
        branches: &mut Branches,
        sides: &mut Sides,
    ) -> Option<Self> {
        self.side_with(pool, config, at, cond, branches, sides, Search::Now)
    }

    /// The function a `JUMPI` on `taken` picks, by its selector, and the side that calls it,
    /// where `taken` compares a symbolic selector of the test's call, or of the transaction,
    /// with a constant. Proxies between, which pass their calldata on by `DELEGATECALL`, count
    /// as the contract called; its own calls to others don't.
    fn picked(&self, pool: &mut ExprPool, taken: ExprId) -> Option<(Rc<str>, Side)> {
        let (equal, side) = if let &Node::Not(equal) = pool.node(taken) {
            (equal, Side::FellThrough)
        } else {
            (taken, Side::Jumped)
        };
        let &Node::Eq(a, b) = pool.node(equal) else {
            return None;
        };
        let selector = pool.const_value(a).or_else(|| pool.const_value(b))?;
        let selector = u32::try_from(selector).ok()?;
        let account = self.frame.call.account;
        if (self.callers.get(1)).is_some_and(|called| called.frame.call.account != account) {
            return None;
        }
        let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        let word = (self.frame.call.calldata).load(pool, Word::Concrete(U256::ZERO), facts);
        let Word::Symbolic(word) = word else {
            return None;
        };
        let shift = pool.word(U256::from(224u8));
        let first = well_sorted(pool.bin(BinOp::Shr, shift, word));
        let constant = pool.word(U256::from(selector));
        (well_sorted(pool.eq(first, constant)) == equal)
            .then(|| (format!("{selector:#010x}").into(), side))
    }

    /// [`Machine::side`], with the checker's costly stages when `search` says. A side
    /// that waits for them comes back unchecked, for [`Machine::settle`].
    #[expect(
        clippy::too_many_arguments,
        reason = "the side's state, passed down once"
    )]
    fn side_with(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        at: Pc,
        cond: ExprId,
        branches: &mut Branches,
        sides: &mut Sides,
        search: Search,
    ) -> Option<Self> {
        // As KLEE does with its seeds: the witness satisfies the first `verified`
        // constraints, so it decides the side from `cond` and the rest alone, on the
        // constraints as they are, before the checker's substitution.
        if let Some(witness) = &self.witness
            && witness_holds(pool, &self.constraints, self.verified, witness, cond)
        {
            branches.feasible += 1;
            let mut side = self.clone();
            side.constraints.push(cond);
            side.verified = side.constraints.len();
            side.pin(pool, cond);
            return Some(side);
        }
        Rc::make_mut(&mut self.index).catch_up(pool, &self.constraints);
        let fallback = Model::new();
        // Without a witness, the hint starts the checker's repair: it took every fork but the
        // last few, where an empty model satisfies almost nothing. The checker evaluates
        // every conjunct before it answers, so a hint that fails some is only a start.
        let witness = self
            .witness
            .as_ref()
            .or(self.hint.as_ref())
            .unwrap_or(&fallback);
        let defer = matches!(search, Search::Later)
            && config.defer_unwitnessed
            && config.branch_budget.exact;
        let budget = match search {
            Search::Now | Search::Later => Budget {
                exact: config.branch_budget.exact && !defer,
                ..config.branch_budget
            },
            Search::Never => Budget {
                repairs: 0,
                exact: false,
                sweeps: false,
            },
        };
        let budget = Budget {
            sweeps: budget.sweeps && !self.swept,
            ..budget
        };
        let witness = match ouroboros_branch::check_indexed(
            pool,
            &self.index,
            witness,
            cond,
            budget,
            &mut branches.stage2,
        ) {
            Feasibility::Infeasible => {
                branches.infeasible += 1;
                let mut side = self.constraints.clone();
                side.push(cond);
                sides.infeasible.push(side);
                return None;
            }
            Feasibility::Feasible(model) => {
                branches.feasible += 1;
                Some(model)
            }
            Feasibility::Inconclusive if defer => None,
            Feasibility::Inconclusive => {
                branches.inconclusive += 1;
                if config.record_inconclusive {
                    let mut side = self.constraints.clone();
                    side.push(cond);
                    sides.inconclusive.push(Inconclusive {
                        account: self.frame.call.account,
                        pc: at,
                        side,
                    });
                }
                None
            }
        };
        // The side replaces the witness, so cloning the old one would be wasted.
        let kept = self.witness.take();
        let mut side = self.clone();
        side.constraints.push(cond);
        // A side the checker gave no model keeps the path's last witness as its hint.
        if witness.is_some() {
            side.hint = None;
        } else if let Some(kept) = &kept {
            side.hint = Some(kept.clone());
        }
        self.witness = kept;
        side.unchecked = (defer && witness.is_none()).then_some(at);
        side.swept = witness.is_none() && (self.swept || budget.sweeps);
        side.witness = witness;
        side.verified = 0;
        side.pin(pool, cond);
        Some(side)
    }

    /// This path continued under `cond` with nothing checked yet: [`Machine::settle`] does all
    /// of it once the path runs, so a path never reached costs only its clone.
    fn waiting(&mut self, pool: &mut ExprPool, at: Pc, cond: ExprId) -> Self {
        Rc::make_mut(&mut self.index).catch_up(pool, &self.constraints);
        let mut side = self.clone();
        side.constraints.push(cond);
        if let Some(witness) = side.witness.take() {
            side.hint = Some(witness);
        }
        side.verified = 0;
        side.unchecked = Some(at);
        side.unpinned = true;
        side
    }

    /// Runs the check [`Machine::side_with`] or [`Machine::waiting`] deferred, on the path's
    /// last constraint, with stage 2B: false where the side is infeasible after all.
    fn settle(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        branches: &mut Branches,
        sides: &mut Sides,
    ) -> bool {
        let Some(at) = self.unchecked.take() else {
            return true;
        };
        let Some((&cond, _)) = self.constraints.split_last() else {
            return true;
        };
        let fallback = Model::new();
        let hint = self.hint.as_ref().unwrap_or(&fallback);
        let holds = match ouroboros_branch::check_indexed(
            pool,
            &self.index,
            hint,
            cond,
            Budget {
                sweeps: config.branch_budget.sweeps && !self.swept,
                ..config.branch_budget
            },
            &mut branches.stage2,
        ) {
            Feasibility::Infeasible => {
                branches.infeasible += 1;
                sides.infeasible.push(self.constraints.clone());
                false
            }
            Feasibility::Feasible(model) => {
                branches.feasible += 1;
                self.witness = Some(model);
                self.hint = None;
                self.swept = false;
                true
            }
            Feasibility::Inconclusive => {
                self.swept = true;
                branches.inconclusive += 1;
                if config.record_inconclusive {
                    sides.inconclusive.push(Inconclusive {
                        account: self.frame.call.account,
                        pc: at,
                        side: self.constraints.clone(),
                    });
                }
                true
            }
        };
        if holds && std::mem::take(&mut self.unpinned) {
            self.pin(pool, cond);
        }
        holds
    }

    /// After the path takes `cond`: a term `cond` equates with a constant is that constant
    /// on every input left, so the stacks hold the constant in its place. An offset, size
    /// or cheat argument that `vm.assume(x == c)` pins is then concrete where it must be.
    /// A remainder is replaced only in words that become constant: `mulDiv` subtracts
    /// `mulmod(a, b, d)` from the product, and without it the final query's laws
    /// ([`ExprPool::unoptimize`]) no longer find the quotient the word computes. The path
    /// keeps `cond`, so nothing it says is lost.
    fn pin(&mut self, pool: &mut ExprPool, cond: ExprId) {
        let Node::Eq(a, b) = *pool.node(cond) else {
            return;
        };
        let (term, constant) = match (pool.const_value(a), pool.const_value(b)) {
            (Some(_), None) => (b, a),
            (None, Some(_)) => (a, b),
            (Some(_), Some(_)) | (None, None) => return,
        };
        if !matches!(
            pool.node(term),
            Node::MulMod(..) | Node::Bin(BinOp::Mod, _, _)
        ) {
            self.pin_memory(pool, term, constant);
        }
        let frames = std::iter::once(&self.frame).chain(self.callers.iter().map(|c| &c.frame));
        let roots: Vec<ExprId> = frames
            .flat_map(|frame| &frame.stack)
            .filter_map(|word| match *word {
                Word::Symbolic(id) => Some(id),
                Word::Concrete(_) => None,
            })
            .collect();
        if roots.is_empty() {
            return;
        }
        let terms = FxHashMap::from_iter([(term, constant)]);
        let Ok(mut image) = pool.replace(&roots, &terms) else {
            return;
        };
        if let Node::MulMod(..) | Node::Bin(BinOp::Mod, _, _) = pool.node(term) {
            image.retain(|_, replaced| pool.const_value(*replaced).is_some());
        }
        let pinned = |pool: &ExprPool, word: &mut Word| {
            if let Word::Symbolic(id) = *word
                && let Some(&replaced) = image.get(&id)
            {
                *word = Word::from_expr(pool, replaced);
            }
        };
        for word in &mut self.frame.stack {
            pinned(pool, word);
        }
        // Writing through `callers` copies the caller out of every state that shares it,
        // so only a caller whose stack the pin changes is written.
        let changes = |word: &Word| matches!(*word, Word::Symbolic(id) if image.get(&id).is_some_and(|&replaced| replaced != id));
        for depth in 0..self.callers.len() {
            let stale = self
                .callers
                .get(depth)
                .is_some_and(|caller| caller.frame.stack.iter().any(changes));
            if stale && let Some(caller) = self.callers.get_mut(depth) {
                for word in &mut Rc::make_mut(caller).frame.stack {
                    pinned(pool, word);
                }
            }
        }
    }

    /// [`Machine::pin`] for the writes frames made at symbolic offsets: one whose offset is
    /// now known is a plain write again.
    fn pin_memory(&mut self, pool: &mut ExprPool, term: ExprId, constant: ExprId) {
        let terms = FxHashMap::from_iter([(term, constant)]);
        let pinned = |pool: &mut ExprPool, memory: &Memory| {
            if !memory.chained() {
                return None;
            }
            let image = pool.replace(&memory.chain_exprs(), &terms).ok()?;
            image.iter().any(|(id, to)| id != to).then_some(image)
        };
        if let Some(image) = pinned(pool, &self.frame.memory) {
            self.frame.memory.collapse(pool, &image);
        }
        for depth in 0..self.callers.len() {
            let image = self
                .callers
                .get(depth)
                .and_then(|caller| pinned(pool, &caller.frame.memory));
            if let Some(image) = image
                && let Some(caller) = self.callers.get_mut(depth)
            {
                Rc::make_mut(caller).frame.memory.collapse(pool, &image);
            }
        }
    }

    /// The pc of the instruction the frame is at: for a split, the one that runs again
    /// on each side.
    fn here(&self) -> Pc {
        self.frame
            .program
            .instrs()
            .get(self.frame.index)
            .map_or(Pc::START, |instr| instr.pc)
    }

    fn finish(self, outcome: Outcome) -> Path {
        let (mut world, logs, succeeded) = match &outcome {
            Outcome::Halted(Halt::Stop | Halt::Return(_)) => {
                (self.world, self.logs.into_iter().collect(), true)
            }
            Outcome::Halted(
                Halt::Revert(_)
                | Halt::InvalidOpcode(_)
                | Halt::InvalidJump
                | Halt::StackUnderflow
                | Halt::StackOverflow
                | Halt::MemoryLimit
                | Halt::StateChangeInStaticCall
                | Halt::ReturnDataOutOfBounds
                | Halt::InitCodeSizeLimit
                | Halt::InvalidDeployedCode
                | Halt::CreateCollision,
            )
            | Outcome::Stuck(_)
            | Outcome::AssertionFailed { pc: _ }
            | Outcome::AssumedAway => (self.tx.start.clone(), Vec::new(), false),
        };
        let access = self.access.map(|mut access| {
            if !succeeded {
                access.writes = Vector::new();
            }
            access
        });
        let wraps = if succeeded { self.wraps } else { Vector::new() };
        world.transient = OrdMap::new();
        world.warm = arbitrary::Warm::default();
        world.end_tx();
        Path {
            outcome,
            state: State {
                pool: self.tx.pool,
                world,
                block: self.block,
                constraints: self.constraints,
                index: self.index,
                witness: self.witness,
                verified: self.verified,
                hint: self.hint,
                created: self.created.into_iter().collect(),
                nested_panics: self.nested_panics.into_iter().collect(),
                snapshots: self.snapshots,
                history_unknown: self.history_unknown,
                arbitrary: self.arbitrary,
                marks: self.marks,
                labels: self.labels,
                delegations: self.delegations,
                blob_hashes: self.blob_hashes,
                pranks: self.pranks,
                mocks: self.mocks,
                block_hashes: self.block_hashes,
                hooks: self.hooks,
                records: self.records,
            },
            logs,
            trail: self.trail,
            access,
            wraps,
        }
    }

    fn push_tx(&mut self, word: fn(&Tx) -> Word) -> Result<Next, Exit> {
        self.push(word(&self.tx))?;
        Ok(Next::Continue)
    }

    fn push_block(&mut self, word: fn(&Block) -> Word) -> Result<Next, Exit> {
        self.push(word(&self.block))?;
        Ok(Next::Continue)
    }

    fn push_call(&mut self, word: fn(&Call) -> Word) -> Result<Next, Exit> {
        self.push(word(&self.frame.call))?;
        Ok(Next::Continue)
    }

    /// Halts a frame inside a `STATICCALL`, where `SSTORE`, `TSTORE`, `LOG`, creates and
    /// `SELFDESTRUCT` may not run.
    fn writable(&self) -> Result<(), Exit> {
        if self.frame.call.is_static {
            return Err(Exit::Halt(Halt::StateChangeInStaticCall));
        }
        Ok(())
    }

    /// Copies the start of `data`, at most `size` bytes, to `offset` in memory, as a call
    /// copies its callee's return data out. Memory already covers them.
    fn copy_out(&mut self, pool: &mut ExprPool, offset: Word, size: Word, data: &ReturnData) {
        if size == Word::Concrete(U256::ZERO) {
            return;
        }
        if let (Word::Concrete(size), ReturnData::Bytes(bytes)) = (size, data) {
            // Within the memory the call expanded, so it fits.
            let size = usize::try_from(size).unwrap_or(usize::MAX);
            let copied = bytes.get(..size).unwrap_or(bytes);
            self.frame.memory.write_bytes(pool, offset, copied);
            return;
        }
        // One copy of the shorter of the two, either of them symbolic.
        let (source, len) = match data {
            ReturnData::Bytes(bytes) => {
                let (array, len) = byte_array(pool, bytes);
                (Source::Array { array, size: len }, len)
            }
            ReturnData::Returned(returned) => {
                (Source::Returned(Rc::clone(returned)), returned.size())
            }
        };
        let most = size.expr(pool);
        let shorter = well_sorted(pool.ult(len, most));
        let copied = well_sorted(pool.ite(shorter, len, most));
        let copied = Word::from_expr(pool, copied);
        self.frame
            .memory
            .copy_chained(pool, offset, copied, Word::Concrete(U256::ZERO), source);
    }

    /// Copies `size` bytes at `offset` in calldata or code to `dest` in memory.
    fn copy(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        from: CopyFrom<'_>,
        [dest, offset, size]: [Word; 3],
    ) -> Result<Next, Exit> {
        let region = self.region(pool, dest, size, config)?;
        if region.is_empty() {
            return Ok(Next::Continue);
        }
        if let (Region::Concrete { offset: dest, size }, Word::Concrete(offset), false) =
            (region, offset, self.frame.memory.chained())
        {
            let data = match from {
                CopyFrom::Calldata => self.frame.call.calldata.bytes(
                    pool,
                    offset,
                    size.get(),
                    &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
                ),
                CopyFrom::Code(code) => padded(code, offset, size.get(), 0)
                    .into_iter()
                    .map(Byte::Concrete)
                    .collect(),
                CopyFrom::Bytes(bytes) => padded(bytes, offset, size.get(), Byte::Concrete(0)),
            };
            self.frame.memory.write(dest, &data);
            return Ok(Next::Continue);
        }
        let source = match from {
            CopyFrom::Calldata => self.frame.call.calldata.source(pool),
            CopyFrom::Code(code) => {
                let (array, size) = as_array(pool, code);
                Source::Array { array, size }
            }
            CopyFrom::Bytes(bytes) => {
                let (array, size) = byte_array(pool, bytes);
                Source::Array { array, size }
            }
        };
        self.frame
            .memory
            .copy_chained(pool, region.offset(), region.size(), offset, source);
        Ok(Next::Continue)
    }

    fn pop(&mut self) -> Result<Word, Exit> {
        self.frame
            .stack
            .pop()
            .ok_or(Exit::Halt(Halt::StackUnderflow))
    }

    fn pops<const N: usize>(&mut self) -> Result<[Word; N], Exit> {
        let mut words = [Word::Concrete(U256::ZERO); N];
        for word in &mut words {
            *word = self.pop()?;
        }
        Ok(words)
    }

    fn push(&mut self, word: Word) -> Result<(), Exit> {
        if self.frame.stack.len() >= STACK_LIMIT {
            return Err(Exit::Halt(Halt::StackOverflow));
        }
        self.frame.stack.push(word);
        Ok(())
    }

    fn push_value(&mut self, value: U256) -> Result<(), Exit> {
        self.push(Word::Concrete(value))
    }

    fn binary(&mut self, pool: &mut ExprPool, op: BinOp) -> Result<Next, Exit> {
        let a = self.pop()?;
        let b = self.pop()?;
        self.push(word::bin(pool, op, a, b))?;
        Ok(Next::Continue)
    }

    /// `ADD`, `SUB` or `MUL` at `pc`, recording when it may wrap as `wraps` reads wrapping
    /// ([`Path::wraps`]).
    fn arithmetic(
        &mut self,
        pool: &mut ExprPool,
        op: BinOp,
        wraps: Option<Wraps>,
        pc: Pc,
    ) -> Result<Next, Exit> {
        let a = self.pop()?;
        let b = self.pop()?;
        let result = word::bin(pool, op, a, b);
        if let Some(wraps) = wraps {
            let other = match wraps {
                Wraps::Unsigned => Wraps::Signed,
                Wraps::Signed => Wraps::Unsigned,
            };
            let (op, a, b) = as_written(op, a, b);
            let (cond, other) = if let (Word::Concrete(x), Word::Concrete(y)) = (a, b) {
                let cond = evm::wraps(wraps == Wraps::Signed, op, x, y);
                let other = evm::wraps(other == Wraps::Signed, op, x, y);
                (pool.bool_const(cond), pool.bool_const(other))
            } else {
                let cond = word::wraps(pool, wraps, op, (a, b), result);
                (cond, word::wraps(pool, other, op, (a, b), result))
            };
            if pool.bool_value(cond) != Some(false) {
                self.wraps.push_back(Wrap {
                    code: self.frame.call.code,
                    pc,
                    op,
                    cond,
                    other,
                });
            }
        }
        self.push(result)?;
        Ok(Next::Continue)
    }

    /// `AND` and `SHR`, which casts to narrower types are written with, less a mask the path's
    /// facts show changes nothing ([`difference::unmasked`]).
    fn narrow(&mut self, pool: &mut ExprPool, op: BinOp) -> Result<Next, Exit> {
        let a = self.pop()?;
        let b = self.pop()?;
        let word = word::bin(pool, op, a, b);
        let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        let word = difference::unmasked(pool, word, facts).unwrap_or(word);
        self.push(word)?;
        Ok(Next::Continue)
    }

    /// `MOD`. In the transaction's own frame, an invariant handler's number argument
    /// ([`ExprPool::mark_argument`]) modulo a divisor is read as a clamp, as `vm.assume`: the
    /// argument itself, assumed below the divisor. A clamp (`low + x % range`, `x %= y + 1`,
    /// `list[x % list.length]`) reaches each value it can give that way, and a
    /// counterexample replays through the real clamp, since its argument is in range and so
    /// its own remainder. A divisor of zero, where the EVM gives zero, is assumed away.
    fn modulo(&mut self, pool: &mut ExprPool) -> Result<Next, Exit> {
        let a = self.pop()?;
        let b = self.pop()?;
        if self.callers.is_empty()
            && let Word::Symbolic(dividend) = a
            && let Some(argument) = argument_of(pool, dividend)
            && b.concrete().is_none_or(|divisor| !divisor.is_zero())
        {
            // Below a bound the path compared it with, this is a clamp's wrapping arm
            // (`if (x < low || x > high) x = low + x % range`): the in-range arm gives
            // every value this one can, so the path is dropped.
            let below = self.constraints.iter().any(
                |&c| matches!(pool.node(c), &Node::Ult(x, _) if x == dividend || x == argument),
            );
            let cond = if below {
                pool.bool_const(false)
            } else {
                let divisor = b.expr(pool);
                well_sorted(pool.ult(dividend, divisor))
            };
            self.push(a)?;
            return Ok(Next::Assume { cond, own: false });
        }
        self.push(word::bin(pool, BinOp::Mod, a, b))?;
        Ok(Next::Continue)
    }

    /// `DIV`, cancelled where the path's facts allow ([`quotient::cancelled`]).
    fn divide(&mut self, pool: &mut ExprPool) -> Result<Next, Exit> {
        let a = self.pop()?;
        let b = self.pop()?;
        let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        let quotient = quotient::cancelled(pool, a, b, facts)
            .unwrap_or_else(|| word::bin(pool, BinOp::Div, a, b));
        self.push(quotient)?;
        Ok(Next::Continue)
    }

    fn compare(
        &mut self,
        pool: &mut ExprPool,
        pc: Pc,
        relation: Relation,
        swapped: Swapped,
    ) -> Result<Next, Exit> {
        let top = self.pop()?;
        let next = self.pop()?;
        let (a, b) = match swapped {
            Swapped::No => (top, next),
            Swapped::Yes => (next, top),
        };
        self.compared(pc, relation, a, b);
        let result = match relation {
            Relation::Lt => word::lt(pool, a, b),
            Relation::Slt => word::slt(pool, a, b),
            Relation::Eq => self.tested_eq(pool, pc, a, b),
        };
        self.push(result)?;
        Ok(Next::Continue)
    }

    /// `a == b` as the program tests it at `pc`, recording when the answer rests on
    /// assuming no input hashes to a constant.
    fn tested_eq(&mut self, pool: &mut ExprPool, pc: Pc, a: Word, b: Word) -> Word {
        if let (Word::Symbolic(_), _) | (_, Word::Symbolic(_)) = (a, b) {
            let (x, y) = (a.expr(pool), b.expr(pool));
            if pool.assumes_no_preimage(x, y) {
                self.record_assumed(Created::PreimageAssumed(pc));
            }
        }
        word::eq(pool, a, b)
    }

    /// Records, for [`Config::access`], how the comparison at `pc` of this frame came out
    /// and how far it was from the other outcome, when both operands are concrete.
    fn compared(&mut self, pc: Pc, relation: Relation, a: Word, b: Word) {
        if let Some(access) = &mut self.access
            && let (Word::Concrete(a), Word::Concrete(b)) = (a, b)
        {
            let (held, distance) = relation.distance(a, b);
            access.comparisons.push_back(Comparison {
                account: self.frame.call.account,
                pc,
                held,
                distance,
            });
        }
    }

    /// The region `size` bytes at `offset`, with memory grown to cover it. A symbolic
    /// offset or size is within the limit: [`Machine::bounds`] put that on the path.
    fn region(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        size: Word,
        config: &Config,
    ) -> Result<Region, Exit> {
        let empty = Region::Concrete {
            offset: MemSize::new(0),
            size: MemSize::new(0),
        };
        let (Word::Concrete(offset), Word::Concrete(size)) = (offset, size) else {
            if size == Word::Concrete(U256::ZERO) {
                return Ok(empty);
            }
            self.frame.memory.expand_symbolic(pool, offset, size);
            return Ok(Region::Symbolic { offset, size });
        };
        if size.is_zero() {
            return Ok(empty);
        }
        let (Ok(offset), Ok(size)) = (usize::try_from(offset), usize::try_from(size)) else {
            return Err(Exit::Halt(Halt::MemoryLimit));
        };
        let (offset, size) = (MemSize::new(offset), MemSize::new(size));
        self.frame
            .memory
            .expand(offset, size, config.memory_limit)?;
        Ok(Region::Concrete { offset, size })
    }

    /// The `size` bytes of memory at `offset`, grown to cover them. Their number must be
    /// concrete: if it isn't, the path is stuck for `reason`.
    fn read_region(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        size: Word,
        config: &Config,
        reason: StuckReason,
    ) -> Result<Vec<Byte>, Exit> {
        let size = self.resolved_size(pool, size, config, reason)?;
        self.read_resolved(pool, offset, size, config)
    }

    /// The bytes a frame returns or reverts with: read out where the path gives their
    /// number a value, else left in memory, shared by every copy of them.
    fn return_data(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        size: Word,
        config: &Config,
    ) -> Result<ReturnData, Exit> {
        let size = match size {
            Word::Concrete(_) => size,
            Word::Symbolic(_) => {
                let Some(value) = self.fixed_size(pool, size, config) else {
                    let region = self.region(pool, offset, size, config)?;
                    let returned = self.frame.memory.view(pool, region.offset(), size);
                    return Ok(ReturnData::Returned(Rc::new(returned)));
                };
                Word::Concrete(U256::from(value))
            }
        };
        self.read_resolved(pool, offset, size, config)
            .map(ReturnData::Bytes)
    }

    /// The `size` bytes of memory at `offset`, grown to cover them, with `size` concrete.
    fn read_resolved(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        size: Word,
        config: &Config,
    ) -> Result<Vec<Byte>, Exit> {
        let region = self.region(pool, offset, size, config)?;
        let size = match region {
            Region::Concrete { offset, size } => {
                if let Some(bytes) = self.frame.memory.concrete(offset, size) {
                    return Ok(bytes.iter().copied().map(Byte::Concrete).collect());
                }
                size.get()
            }
            // A size this large couldn't be paid for.
            Region::Symbolic { offset: _, size } => size
                .concrete()
                .and_then(|size| usize::try_from(size).ok())
                .ok_or(Exit::Halt(Halt::MemoryLimit))?,
        };
        let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        Ok(self.frame.memory.read(pool, region.offset(), size, facts))
    }

    /// Where a call to `to` goes first if `to` may be the test contract while the program
    /// chose it symbolically, or another contract makes the call, and its input starts with a
    /// selector: a deployed protocol never calls the test's own tests and setup hooks
    /// ([`Host::harness`]). A symbolic `to` splits
    /// on being the test, marking the call; on the side where it is, the address is concrete
    /// as a test's own `this.f()` is, and the mark has the call cut where its selector is one
    /// of them. A side where `to` is another account carries no condition. `None` to go on.
    fn harness_reentry(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        pays: bool,
        to: Word,
    ) -> Result<Option<Next>, Exit> {
        let marked = std::mem::take(&mut self.harness_split);
        let Some((test, entries)) = host.harness() else {
            return Ok(None);
        };
        let key = account_key(pool, to);
        let test_word = self.world.account_word(test);
        let at_test = match (key, test_word) {
            (Word::Symbolic(_), _) | (_, Word::Symbolic(_)) => {
                let (key, test_word) = (key.expr(pool), test_word.expr(pool));
                let same = well_sorted(pool.eq(key, test_word));
                let Some(at_test) = self.decided(pool, same) else {
                    self.harness_split = true;
                    return Ok(Some(Next::Split { cond: same }));
                };
                at_test
            }
            // Another contract's frame got the address from the program too, however it is
            // held by now: a proxy the test's address went into reads it from its slot.
            (Word::Concrete(key), Word::Concrete(test_word)) => {
                key == test_word && (marked || self.frame.call.account != test)
            }
        };
        if !at_test {
            return Ok(None);
        }
        let (Some(in_offset), Some(in_size)) = (
            self.peek(2 + usize::from(pays)),
            self.peek(3 + usize::from(pays)),
        ) else {
            return Ok(None);
        };
        // The cut reads the selector, so it needs a size, and the mark again on each side.
        if let Some(cond) = self.split_size(pool, in_size, config) {
            self.harness_split = true;
            return Ok(Some(Next::Split { cond }));
        }
        // Without one, the call might enter the test's own functions unseen.
        let SizeValue::Is(in_size) = self.size_value(pool, in_size, config) else {
            return Err(Exit::Stuck(StuckReason::SymbolicCallSize));
        };
        if in_size < U256::from(4u8) {
            return Ok(None);
        }
        let selector = self
            .frame
            .memory
            .view(pool, in_offset, Word::Concrete(U256::from(4u8)));
        let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
        let head = selector.bytes(pool, U256::ZERO, 4, facts);
        let Some(entered) = harness_entry(pool, &head, entries) else {
            return Ok(None);
        };
        match self.decided(pool, entered) {
            Some(false) => Ok(None),
            Some(true) => Err(Exit::Stuck(StuckReason::HarnessReentry)),
            None => Ok(Some(Next::Cut {
                cond: well_sorted(pool.not(entered)),
                reason: StuckReason::HarnessReentry,
            })),
        }
    }

    /// A call's input: its bytes, or, where the path leaves its size symbolic, a view of
    /// the frame's memory that the callee reads as zero past the size. Nothing is copied
    /// up front, so the size needs no bound: the memory limit already caps it, and a read
    /// past what the caller wrote reads what memory holds there, as on chain.
    fn call_input(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        size: Word,
        config: &Config,
    ) -> Result<Result<Vec<Byte>, CallInput>, Exit> {
        if size.concrete().is_some() || self.fixed_size(pool, size, config).is_some() {
            return self
                .read_region(pool, offset, size, config, StuckReason::SymbolicCallSize)
                .map(Ok);
        }
        let region = self.region(pool, offset, size, config)?;
        let input = self.frame.memory.view(pool, region.offset(), size);
        Ok(Err(CallInput::Passed(Rc::new(input))))
    }

    /// `size` as the value the path gave it, so memory grows to cover that value: grown for
    /// a symbolic size, it would cover nothing, and reads and writes past its end would
    /// come up short. Stuck for `reason` if the path gave it none.
    fn resolved_size(
        &self,
        pool: &mut ExprPool,
        size: Word,
        config: &Config,
        reason: StuckReason,
    ) -> Result<Word, Exit> {
        match size {
            Word::Concrete(_) => Ok(size),
            Word::Symbolic(_) => {
                let size = self
                    .fixed_size(pool, size, config)
                    .ok_or(Exit::Stuck(reason))?;
                Ok(Word::Concrete(U256::from(size)))
            }
        }
    }

    /// The value the path gave `size`, if [`Self::bounds`] split it into one. Within the
    /// memory limit, so it fits.
    fn fixed_size(&self, pool: &mut ExprPool, size: Word, config: &Config) -> Option<usize> {
        match self.size_value(pool, size, config) {
            SizeValue::Is(value) => usize::try_from(value).ok(),
            SizeValue::Split {
                cond: _,
                size: _,
                witnessed: _,
            }
            | SizeValue::Unknown => None,
        }
    }

    /// The code at `address` if an account exists there.
    fn code_of(&self, address: Resolved) -> Option<Rc<Program>> {
        match address {
            Resolved::Account(address) => self.world.code.get(&address).cloned(),
            Resolved::Fresh(_) => None,
        }
    }

    /// The address on top of the stack, resolved for an `EXTCODE*` opcode, or the
    /// condition to split on first.
    fn code_address(
        &mut self,
        pool: &mut ExprPool,
        lookup: Lookup,
    ) -> Result<Result<Resolved, ExprId>, Exit> {
        let address = self.peek(0).ok_or(Exit::Halt(Halt::StackUnderflow))?;
        self.resolve(pool, address, lookup)
    }

    /// `EXTCODEHASH`: zero for an account that doesn't exist or is empty (EIP-161: no code,
    /// nonce zero and balance zero), else the keccak of its code.
    fn code_hash(&mut self, pool: &mut ExprPool, address: Resolved) -> Result<Word, Exit> {
        let address = match address {
            Resolved::Account(address) => address,
            // No code and nonce zero, so empty unless it holds wei.
            Resolved::Fresh(key) => {
                let balance = self.balance(pool, key)?;
                let hash = U256::from_be_bytes(alloy_primitives::KECCAK256_EMPTY.0);
                return Ok(empty_unless_funded(pool, balance, hash));
            }
        };
        // An account may have a nonce or wei and no entry here, as a pranked sender's.
        let program = (self.world.code.get(&address).cloned())
            .unwrap_or_else(|| Rc::new(Program::decode(&[])));
        // The cheat accounts' hashes don't follow from their code; halmos gives svm's as zero.
        if address == CHEATCODES {
            return Ok(Word::Concrete(U256::from_be_bytes(
                crate::forge_env::CHEATCODES_CODE_HASH.0,
            )));
        }
        if address == SVM {
            return Ok(Word::Concrete(U256::ZERO));
        }
        if let Some(bytes) = program.symbolic_bytes() {
            return Ok(hash(pool, bytes));
        }
        let hash = U256::from_be_bytes(alloy_primitives::keccak256(program.code()).0);
        if !program.code().is_empty() || self.world.nonce(address) != 0 {
            return Ok(Word::Concrete(hash));
        }
        let balance = self.balance(pool, self.world.account_word(address))?;
        Ok(empty_unless_funded(pool, balance, hash))
    }

    /// Whether `payer` can pay the value `depth` items down the stack, if the
    /// path decides it; if not, the condition that it can. Too short a stack can pay: the
    /// instruction underflows anyway.
    fn funds(
        &mut self,
        pool: &mut ExprPool,
        depth: usize,
        payer: Word,
    ) -> Result<Result<bool, ExprId>, Exit> {
        let stack = &self.frame.stack;
        let Some(&value) = stack
            .len()
            .checked_sub(depth + 1)
            .and_then(|index| stack.get(index))
        else {
            return Ok(Ok(true));
        };
        let balance = self.balance(pool, payer)?;
        let short = match word::lt(pool, balance, value) {
            Word::Concrete(short) => return Ok(Ok(short.is_zero())),
            Word::Symbolic(short) => short,
        };
        let zero = pool.word(U256::ZERO);
        let enough = well_sorted(pool.eq(short, zero));
        Ok(match pool.bool_value(enough) {
            Some(enough) => Ok(enough),
            None if self.constraints.contains(&enough) => Ok(true),
            None if self.constraints.contains(&well_sorted(pool.not(enough))) => Ok(false),
            None => Err(enough),
        })
    }

    /// The condition, if the path doesn't decide it, that a `CALL` to the symbolic address
    /// `to` reaches a contract the test itself has read, where the call's selector isn't the
    /// caller's own constant: such a call can do anything there, and what the test asserts
    /// changes only through the contracts it reads. Followed apart from the rest
    /// ([`Queue`]), as a call that could go to every contract in scope seldom goes there.
    fn aim(&self, pool: &mut ExprPool, to: Word) -> Option<ExprId> {
        if self.watched.is_empty() || to.concrete().is_some() || self.frame.call.is_static {
            return None;
        }
        let selector = (self.peek(3))
            .and_then(|at| at.concrete())
            .and_then(|at| usize::try_from(at).ok())
            .and_then(|at| self.frame.memory.plain_word(pool, at));
        if let Some(word) = selector {
            let selector = word::bin(pool, BinOp::Shr, word, Word::Concrete(U256::from(224u8)));
            if selector.concrete().is_some() {
                return None;
            }
        }
        let key = account::account_key(pool, to).expr(pool);
        self.watched.iter().find_map(|&read| {
            let read = self.world.account_word(read).expr(pool);
            let same = well_sorted(pool.eq(key, read));
            self.decided(pool, same).is_none().then_some(same)
        })
    }

    /// `CALL`, `CALLCODE`, `DELEGATECALL` or `STATICCALL`. Calls that run code enter a
    /// frame; the rest finish here, cheats among them.
    fn call(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        kind: CallKind,
        pc: Pc,
    ) -> Result<Next, Exit> {
        let pays = matches!(kind, CallKind::Call | CallKind::CallCode);
        // As in evm2, a `CALL` with value inside a `STATICCALL` halts before anything about
        // its target or its payer is looked at.
        if kind == CallKind::Call
            && self.frame.call.is_static
            && let Some(value) = self.peek(2)
        {
            let free = match value {
                Word::Concrete(value) => value.is_zero(),
                Word::Symbolic(value) => {
                    let zero = pool.word(U256::ZERO);
                    let free = well_sorted(pool.eq(value, zero));
                    match self.decided(pool, free) {
                        Some(free) => free,
                        None => return Ok(Next::Split { cond: free }),
                    }
                }
            };
            if !free {
                return Err(Exit::Halt(Halt::StateChangeInStaticCall));
            }
        }
        let to = self.peek(1).ok_or(Exit::Halt(Halt::StackUnderflow))?;
        if let Some(next) = self.harness_reentry(pool, config, host, pays, to)? {
            return Ok(next);
        }
        if kind == CallKind::Call
            && let Some(cond) = self.aim(pool, to)
        {
            return Ok(Next::Aim { cond });
        }
        let target = match self.resolve(pool, to, Lookup::Call)? {
            Ok(target) => target,
            Err(cond) => return Ok(Next::Split { cond }),
        };
        if kind == CallKind::StaticCall
            && self.callers.is_empty()
            && let Resolved::Account(read) = target
            && !account::special(read, self.hardfork)
        {
            self.watched.insert(read);
        }
        if let Resolved::Fresh(key) = target {
            let test_only = account::test_only(pool, key);
            if self.decided(pool, test_only) != Some(false) {
                let cond = well_sorted(pool.not(test_only));
                return Ok(Next::Restrict { cond });
            }
        }
        let cheat = matches!(target, Resolved::Account(to) if to == CHEATCODES || to == SVM);
        // The account whose nonce an isolated `CALL` moves: a prank's sender, as the
        // transaction forge runs it in comes from that account.
        // A symbolic prank sender stays a word until something reads a nonce.
        let isolated = kind == CallKind::Call && !cheat && self.isolates(config);
        let sender = match self.prank_here() {
            _ if !isolated => None,
            None => Some(Ok(self.frame.call.account)),
            Some(prank) => Some(match prank.sender.concrete() {
                Some(sender) => Ok(word_address(sender)?),
                None => Err(prank.sender),
            }),
        };
        // The account a `DELEGATECALL` that `prank(address,bool)` pranks runs in: the prank's
        // sender's.
        let delegator = match self.prank_here() {
            Some(prank) if kind == CallKind::DelegateCall && prank.delegate && !cheat => {
                match self.creator(pool)? {
                    Ok((account, _)) => Some(account),
                    Err(next) => return Ok(next),
                }
            }
            Some(_) | None => None,
        };
        // A prank's sender pays for the call.
        let payer = match self.prank_here() {
            None => self.world.account_word(self.frame.call.account),
            Some(prank) => account_key(pool, prank.sender),
        };
        // `CALLCODE` sends value to the account running, which must still hold it.
        let receiver = match (kind, target) {
            (CallKind::Call, Resolved::Account(to)) => self.world.account_word(to),
            (CallKind::Call, Resolved::Fresh(key)) => key,
            (CallKind::CallCode | CallKind::DelegateCall | CallKind::StaticCall, _) => {
                self.world.account_word(self.frame.call.account)
            }
        };
        let enough = if pays {
            match self.funds(pool, 2, payer)? {
                Ok(enough) => enough,
                Err(cond) => return Ok(Next::Split { cond }),
            }
        } else {
            true
        };
        let callee = match target {
            Resolved::Account(to) => Some(to),
            Resolved::Fresh(_) => None,
        };
        // Code reads calldata of any size; what isn't code reads its bytes, or matches them.
        let needs_size = !self.expected_calls.is_empty()
            || self.mocks.any()
            || callee.is_some_and(|to| {
                to == CHEATCODES
                    || to == SVM
                    || to == ECRECOVER
                    || precompile::modelled(to, self.hardfork).is_some()
            });
        if needs_size
            && let Some(size) = self.peek(3 + usize::from(pays))
            && let Some(cond) = self.split_size(pool, size, config)
        {
            return Ok(Next::Split { cond });
        }
        if let Some(cond) = self.validity_split(pool, config, callee, pays)? {
            return Ok(Next::Split { cond });
        }
        let [gas, to_word] = self.pops()?;
        let value = if pays {
            self.pop()?
        } else {
            Word::Concrete(U256::ZERO)
        };
        let [in_offset, in_size, out_offset, out_size] = self.pops()?;
        let (input, sized) = match self.call_input(pool, in_offset, in_size, config)? {
            Ok(input) => (input, None),
            Err(sized) => (Vec::new(), Some(sized)),
        };
        // A size the path fixes grows memory to that value; an open one stays symbolic, and
        // the return data is copied as one copy of the shorter of it and the data.
        let out_size = self
            .fixed_size(pool, out_size, config)
            .map_or(out_size, |size| Word::Concrete(U256::from(size)));
        let out = self.region(pool, out_offset, out_size, config)?;
        let ret_size = out.size();
        let to = callee;
        // Cheats and precompiles read their input's bytes, so they need its size.
        if sized.is_some()
            && to.is_some_and(|to| {
                to == CHEATCODES
                    || to == SVM
                    || to == ECRECOVER
                    || precompile::modelled(to, self.hardfork).is_some()
            })
        {
            return Err(Exit::Stuck(StuckReason::SymbolicCallSize));
        }
        // What the CALL popped, which it gets back to run again once the path decides a
        // condition.
        let popped: Vec<Word> = [out_size, out_offset, in_size, in_offset]
            .into_iter()
            .chain(pays.then_some(value))
            .chain([to_word, gas])
            .collect();
        if let Some(cheats) = to.filter(|&to| to == CHEATCODES || to == SVM) {
            let ret = Ret {
                offset: out.offset(),
                size: ret_size,
            };
            // forge refuses a `deployCode` in a static context, the call's own included.
            let is_static = self.frame.call.is_static || kind == CallKind::StaticCall;
            let callee = (cheats, is_static);
            let next = self.cheat_with_values(pool, config, host, callee, &input, ret, pc)?;
            if matches!(next, Next::Split { .. } | Next::Restrict { .. }) {
                for word in popped {
                    self.push(word)?;
                }
            }
            return Ok(next);
        }
        let code_address = match target {
            Resolved::Account(to) => self.world.account_word(to),
            Resolved::Fresh(key) => key,
        };
        // forge's `call.target_address`, which it takes for the reverter.
        let reverter = match kind {
            CallKind::Call | CallKind::StaticCall => code_address,
            CallKind::CallCode | CallKind::DelegateCall => self.frame.call.address,
        };
        // A `DELEGATECALL` has no value of its own.
        let call_value = (kind != CallKind::DelegateCall).then_some(value);
        // A `mockFunction` runs another account's code in the callee's place, set before
        // forge's cheatcode inspector sees the call, and again in the transaction of its
        // own that `isolate` runs (forge 1.9). With an input of symbolic size, `call_cheats`
        // leaves the path stuck if one may apply.
        let redirected = if sized.is_some() {
            Ok(None)
        } else {
            self.redirected(pool, code_address, &input)
        };
        let redirected = match redirected {
            Ok(None) => Ok((code_address, to)),
            Ok(Some(target)) => match self.resolve(pool, target, Lookup::Code)? {
                Ok(Resolved::Account(account)) => {
                    Ok((self.world.account_word(account), Some(account)))
                }
                Ok(Resolved::Fresh(key)) => Ok((key, None)),
                Err(cond) => Err(cond),
            },
            Err(cond) => Err(cond),
        };
        let (code_address, code_to) = match redirected {
            Ok(redirected) => redirected,
            Err(cond) => {
                for word in popped {
                    self.push(word)?;
                }
                return Ok(Next::Split { cond });
            }
        };
        // As forge's cheatcode inspector, before the call runs: it counts toward the expected
        // calls, and then a mock may answer it.
        let looked = self.call_cheats(
            pool,
            code_address,
            &input,
            sized.is_some(),
            call_value,
            kind == CallKind::DelegateCall,
        )?;
        let (met, mock) = match looked {
            Ok(found) => found,
            Err(cond) => {
                for word in popped {
                    self.push(word)?;
                }
                return Ok(Next::Split { cond });
            }
        };
        if let Some(mock) = mock
            && let Some(cond) = self.mocked_answer_split(pool, mock, reverter, pays && !enough)
        {
            for word in popped {
                self.push(word)?;
            }
            return Ok(Next::Split { cond });
        }
        // Decided before the call changes anything, as a split runs it again. A mock
        // answers whatever gas the call names.
        let starved = if mock.is_none() && !is_gas_left(pool, gas) {
            match self.starved(pool, code_to, &input, gas, value, pc) {
                Ok(starved) => starved,
                Err(cond) => {
                    for word in popped {
                        self.push(word)?;
                    }
                    return Ok(Next::Split { cond });
                }
            }
        } else {
            false
        };
        self.count_calls(&met);
        self.frame.returndata = ReturnData::empty();
        let ret = Ret {
            offset: out.offset(),
            size: ret_size,
        };
        let is_static = self.frame.call.is_static || kind == CallKind::StaticCall;
        let ended = |pushed, reverted: bool| expect::Ended {
            pushed,
            ret: Some(ret),
            create: false,
            is_static,
            call: Some(if reverted {
                expect::CallEnd::Reverted(reverter)
            } else {
                expect::CallEnd::Kept
            }),
            failed_by: (pushed == Word::Concrete(U256::ZERO)).then_some(reverter),
        };
        if let Some(mock) = mock {
            // forge answers before it would run the call as a transaction of its own, so the
            // sender's nonce stays, and before the depth limit.
            let _ = self.call_prank(kind);
            if pays && !enough {
                // evm2's `OutOfFunds`, a revert, and the mock's answer stays for next time.
                return self.ended_at_once(pool, &ended(Word::Concrete(U256::ZERO), true));
            }
            let (ok, data) = self.answer(mock);
            if ok && pays {
                self.transfer(pool, payer, receiver, value)?;
            }
            let data = ReturnData::Bytes(data);
            self.copy_out(pool, out.offset(), ret_size, &data);
            self.frame.returndata = data;
            return self.ended_at_once(pool, &ended(Word::Concrete(U256::from(u8::from(ok))), !ok));
        }
        // forge spends a prank on a call that fails before it runs too, but leaves a call to
        // `console.log` alone.
        let prank = if to == Some(CONSOLE) {
            None
        } else {
            self.call_prank(kind)
        };
        if let Some(sender) = sender {
            // Before the world a failed call goes back to: the transaction still happened,
            // even one whose value its sender can't pay, as forge runs it without checking
            // the balance first.
            // Bumps add one each, so a known account's can go before the pending ones.
            match sender {
                Ok(account) => self.bump_nonce(account),
                Err(sym_sender) => self.world.pending_nonces.push_back(sym_sender),
            }
        }
        if self.callers.len() >= CALL_DEPTH_LIMIT || !enough {
            // evm2's `CallTooDeep` or `OutOfFunds`, both reverts.
            return self.ended_at_once(pool, &ended(Word::Concrete(U256::ZERO), true));
        }
        if starved {
            // A precompile out of gas: a failure, but not a revert.
            return self.ended_at_once(pool, &ended(Word::Concrete(U256::ZERO), false));
        }
        let current = Rc::clone(&self.frame.call);
        let caller = prank.map_or(current.address, |prank| prank.sender);
        let origin = prank
            .and_then(|prank| prank.origin)
            .unwrap_or(current.origin);
        let world = self.world.clone();
        let precompiled = if code_to == Some(ECRECOVER) {
            Some(self.ecrecover_call(pool, &input, ret)?)
        } else if let Some(index) =
            code_to.and_then(|code_to| precompile::modelled(code_to, self.hardfork))
        {
            Some(self.precompile_call(pool, index, &input, ret)?)
        } else {
            None
        };
        if let Some(next) = precompiled {
            if !matches!(next, Next::Continue) {
                return Ok(next);
            }
            let pushed = self.pop()?;
            // A failed precompile call gives the value back, as a failed call does: what
            // moves is the value times its success flag, 0 or 1.
            let moved = word::bin(pool, BinOp::Mul, value, pushed);
            self.transfer(pool, payer, receiver, moved)?;
            return self.ended_at_once(pool, &ended(pushed, false));
        }
        self.transfer(pool, payer, receiver, value)?;
        // A target holding an EIP-7702 delegation runs its delegate's code in its own
        // account, one step only. evm2 follows a delegation only from Prague; this follows
        // it at every fork, which differs only for delegation-shaped code before Prague,
        // which `vm.etch` or a Berlin `CREATE` can put there.
        let program = code_to.and_then(|code_to| {
            let program = self.world.code.get(&code_to)?;
            let (code, program) = match cheats::delegated_to(program.code()) {
                Some(delegate) => (delegate, self.world.code.get(&delegate)?),
                None => (code_to, program),
            };
            (!program.code().is_empty()).then(|| (code, Rc::clone(program)))
        });
        let (Some(to), Some((code, program))) = (to, program) else {
            // Nothing to run: the call succeeds at once. forge's cheats take a call to
            // `console.log` as one of theirs, which no expectation judges.
            if to == Some(CONSOLE) {
                self.push(Word::Concrete(U256::from(1u8)))?;
                return Ok(Next::Continue);
            }
            return self.ended_at_once(pool, &ended(Word::Concrete(U256::from(1u8)), false));
        };
        let calldata = sized.unwrap_or_else(|| CallInput::from_bytes(input));
        let most_gas = match (self.named_gas(pool, gas, value), current.most_gas) {
            (Some(named), Some(around)) => {
                let less = well_sorted(pool.ult(named, around));
                Some(well_sorted(pool.ite(less, named, around)))
            }
            (named, around) => named.or(around),
        };
        let call = match kind {
            CallKind::Call | CallKind::StaticCall => Call {
                account: to,
                code,
                address: self.world.account_word(to),
                caller,
                origin,
                callvalue: value,
                calldata,
                is_static: current.is_static || kind == CallKind::StaticCall,
                most_gas,
            },
            CallKind::CallCode => Call {
                account: current.account,
                code,
                address: current.address,
                caller,
                origin,
                callvalue: value,
                calldata,
                is_static: current.is_static,
                most_gas,
            },
            CallKind::DelegateCall => match delegator {
                Some(account) => Call {
                    account,
                    code,
                    address: caller,
                    caller,
                    origin,
                    callvalue: current.callvalue,
                    calldata,
                    is_static: current.is_static,
                    most_gas,
                },
                None => Call {
                    account: current.account,
                    code,
                    address: current.address,
                    caller: current.caller,
                    origin: current.origin,
                    callvalue: current.callvalue,
                    calldata,
                    is_static: current.is_static,
                    most_gas,
                },
            },
        };
        let callee = self.call_frame(program, call);
        self.enter(
            callee,
            Resume::Call {
                ret_offset: out.offset(),
                ret_size,
            },
            world,
            isolated,
        );
        Ok(Next::Called)
    }

    /// A call or create that ends without a frame of its own, as `ended` says, judged as
    /// [`Machine::call_ended`] judges one that had a frame.
    fn ended_at_once(&mut self, pool: &mut ExprPool, ended: &expect::Ended) -> Result<Next, Exit> {
        self.end_call_prank();
        let pushed = self
            .call_ended(pool, ended)
            .map_err(|_| Exit::Stuck(StuckReason::SymbolicRevertReason))?;
        self.push(pushed)?;
        Ok(Next::Continue)
    }

    /// The prank in force at `depth`: as forge's `get_prank`, the one set at the deepest
    /// depth not below it, which a frame deeper than its own may have left.
    fn prank_at(&self, depth: usize) -> Option<Prank> {
        self.pranks
            .range(..=depth)
            .next_back()
            .map(|(_, &prank)| prank)
    }

    /// The prank on calls and creates from the running frame, if there is one.
    fn prank_here(&self) -> Option<Prank> {
        self.prank_at(self.callers.len()).filter(|prank| {
            prank.depth == self.callers.len() && prank.setter == self.frame.call.account
        })
    }

    /// Marks `prank` used. A `vm.prank` stays in force until its call returns, as in forge,
    /// so the callee's `readCallers` sees it and its `startPrank` is refused.
    fn use_prank(&mut self, prank: Prank) {
        self.pranks.insert(
            prank.depth,
            Prank {
                used: true,
                ..prank
            },
        );
    }

    /// The prank on a call or create the running frame makes now.
    fn spend_prank(&mut self) -> Option<Prank> {
        let prank = self.prank_here()?;
        self.use_prank(prank);
        Some(prank)
    }

    /// The prank on a call of `kind` the running frame makes now. forge pranks a
    /// `DELEGATECALL` only when `prank(address,bool)` asked, which forge 1.9 counts as used.
    fn call_prank(&mut self, kind: CallKind) -> Option<Prank> {
        match kind {
            CallKind::Call | CallKind::CallCode | CallKind::StaticCall => self.spend_prank(),
            CallKind::DelegateCall => {
                let prank = self.prank_here()?;
                prank.delegate.then(|| {
                    self.use_prank(prank);
                    prank
                })
            }
        }
    }

    /// The end of a call or create the running frame made: as forge's `call_end` and
    /// `create_end`, a `vm.prank` made at this depth ends, whichever call it went to.
    fn end_call_prank(&mut self) {
        let depth = self.callers.len();
        if self
            .pranks
            .get(&depth)
            .is_some_and(|prank| !prank.persistent)
        {
            self.pranks.remove(&depth);
        }
    }

    /// The account a create from the running frame comes from, and that account as a
    /// word: the frame's own, or its prank's. A symbolic prank sender is the account the
    /// path says it is, or a step to take first: a split on which one, or the assumption
    /// that it is no cheat, svm or console address. One that is none of them is a fresh
    /// account, which becomes an account at a symbolic address here, so that its nonce is
    /// kept from this create on.
    fn creator(&mut self, pool: &mut ExprPool) -> Result<Result<(Address, Word), Next>, Exit> {
        let Some(prank) = self.prank_here() else {
            return Ok(Ok((self.frame.call.account, self.frame.call.address)));
        };
        let sender = prank.sender;
        Ok(self
            .sender_account(pool, sender)?
            .map(|account| (account, sender)))
    }

    /// The account the sender `sender` is, as for [`Machine::creator`].
    fn sender_account(
        &mut self,
        pool: &mut ExprPool,
        sender: Word,
    ) -> Result<Result<Address, Next>, Exit> {
        if let Some(sender) = sender.concrete() {
            return Ok(Ok(word_address(sender)?));
        }
        let key = match self.resolve(pool, sender, Lookup::Sender)? {
            Ok(Resolved::Account(account)) => return Ok(Ok(account)),
            Ok(Resolved::Fresh(key)) => key,
            Err(cond) => return Ok(Err(Next::Split { cond })),
        };
        let test_only = account::test_only(pool, key);
        if self.decided(pool, test_only) != Some(false) {
            let cond = well_sorted(pool.not(test_only));
            return Ok(Err(Next::Restrict { cond }));
        }
        let account = self.world.next_id();
        self.world.symbolic.insert(account, key);
        self.world
            .code
            .insert(account, Rc::new(Program::decode(&[])));
        Ok(Ok(account))
    }

    /// Applies the pending nonce bumps of [`World::pending_nonces`], oldest first, or
    /// returns the step to take first: a split on which account a sender is, after which
    /// the instruction runs again. For every instruction that reads a nonce or whether an
    /// account exists, or writes a nonce, which must come after the bumps before it.
    fn settle_nonces(&mut self, pool: &mut ExprPool) -> Result<Option<Next>, Exit> {
        while let Some(&sender) = self.world.pending_nonces.front() {
            let account = match self.sender_account(pool, sender)? {
                Ok(account) => account,
                Err(next) => return Ok(Some(next)),
            };
            self.world.pending_nonces.pop_front();
            self.bump_nonce(account);
        }
        Ok(None)
    }

    /// Adds one to the nonce of `account`; one at the maximum stays there (EIP-2681).
    fn bump_nonce(&mut self, account: Address) {
        let nonces = &mut self.world.nonces;
        if let Some(bumped) = nonces.get(&account).copied().unwrap_or(0).checked_add(1) {
            nonces.insert(account, bumped);
        }
    }

    /// Where a create from `sender` deploys, from its `target`, or a step to take first: a
    /// split on whether the address is an account already, or the assumption that the
    /// address isn't the deployer's nor a symbolic transaction caller's. A hash of the
    /// deployer's address can't be it, and the caller, which signed the transaction, is
    /// at a hash only by a collision. Splitting on the caller instead, whose nonce the
    /// transaction bumped, so a create there collides, would split every create in two.
    fn deploy_target(
        &self,
        pool: &mut ExprPool,
        sender: Address,
        target: Result<CreateTarget, ExprId>,
    ) -> Result<CreateTarget, Next> {
        let target = target.map_err(|cond| Next::Split { cond })?;
        let address = match target {
            CreateTarget::Concrete(address) => address_word(address),
            CreateTarget::Symbolic { address, .. } => {
                let deployer = self.world.account_word(sender);
                self.assume_differs(pool, address, deployer)?;
                address
            }
        };
        let root = self
            .callers
            .front()
            .map_or(&self.frame, |caller| &caller.frame);
        let tx_caller = root.call.caller;
        if tx_caller.concrete().is_none() {
            self.assume_differs(pool, address, tx_caller)?;
        }
        Ok(target)
    }

    /// Nothing, or the assumption that `a` and `b` differ, if the path doesn't decide it.
    fn assume_differs(&self, pool: &mut ExprPool, a: Word, b: Word) -> Result<(), Next> {
        let (a, b) = (a.expr(pool), b.expr(pool));
        let differs = well_sorted(pool.eq(a, b));
        let differs = well_sorted(pool.not(differs));
        if self.decided(pool, differs) == Some(true) {
            Ok(())
        } else {
            Err(Next::Restrict { cond: differs })
        }
    }

    /// As in evm2: storage alone doesn't make a collision, though EIP-7610 says it should.
    /// Only a few mainnet accounts have storage without code or a nonce.
    fn collides(&self, address: Address) -> bool {
        self.world.nonce(address) != 0
            || self
                .world
                .code
                .get(&address)
                .is_some_and(|program| !program.code().is_empty())
    }

    /// Starts a create of `code` from `sender`: bumps its nonce, and unless the address is
    /// taken, makes the new account, moves `value` to it (wrapping what it held, as evm2
    /// does) and returns the frame that runs the initcode, with the world to restore if that
    /// fails. `caller` is `sender` as a word, which the initcode sees as `CALLER`, and it
    /// sees `origin` as `ORIGIN`.
    #[expect(
        clippy::too_many_arguments,
        reason = "the create's parts, each from the frame or a prank"
    )]
    fn begin_create(
        &mut self,
        pool: &mut ExprPool,
        sender: Address,
        caller: Word,
        origin: Word,
        value: Word,
        code: &[Byte],
        target: CreateTarget,
    ) -> Result<Option<(Address, Frame, World)>, Exit> {
        let nonce = self.world.nonce(sender);
        let Some(bumped) = nonce.checked_add(1) else {
            return Ok(None);
        };
        // The nonce stays bumped even if the create fails.
        self.world.nonces.insert(sender, bumped);
        let (address, symbolic) = match target {
            CreateTarget::Concrete(address) => (address, None),
            CreateTarget::Symbolic { collides: true, .. } => return Ok(None),
            CreateTarget::Symbolic {
                address,
                collides: false,
            } => (self.world.next_id(), Some(address)),
        };
        if self.collides(address) {
            return Ok(None);
        }
        // An account at the address may hold wei already, from a deal or a transfer.
        let from = self.world.account_word(sender);
        let to = symbolic.unwrap_or_else(|| address_word(address));
        let world = self.world.clone();
        if let Some(symbolic) = symbolic {
            self.world.symbolic.insert(address, symbolic);
        }
        self.world
            .nonces
            .insert(address, self.hardfork.created_nonce());
        self.world.created.insert(address);
        self.world
            .code
            .insert(address, Rc::new(Program::decode(&[])));
        self.endow(pool, from, to, value)?;
        let call = Call {
            account: address,
            code: address,
            address: to,
            caller,
            origin,
            callvalue: value,
            calldata: CallInput::Concrete(Vec::new()),
            is_static: false,
            most_gas: self.frame.call.most_gas,
        };
        Ok(Some((
            address,
            Frame::new(Rc::new(Program::from_bytes(code)), call),
            world,
        )))
    }

    /// The frame a call runs `program` in. If a frame running the same code is still on the
    /// call stack, the new one starts with that frame's loop counts: recursion through calls
    /// is a loop, so a symbolic branch it comes back to at each level counts toward
    /// [`Config::loop_bound`] as a loop's does. Gas isn't modelled, so otherwise a recursion
    /// that branches on symbolic values (a hook with a symbolic target that bids, whose
    /// refund runs the hook again) runs to the 1024-call limit on every path. Calls one
    /// after another don't share counts: only frames still running pass theirs on.
    fn call_frame(&self, program: Rc<Program>, call: Call) -> Frame {
        let mut frame = Frame::new(program, call);
        let outer = std::iter::once(&self.frame)
            .chain(self.callers.iter().rev().map(|caller| &caller.frame))
            .find(|outer| Rc::ptr_eq(&outer.program, &frame.program));
        if let Some(outer) = outer {
            frame.loops = outer.loops.clone();
        }
        frame
    }

    /// Runs `callee`, which resumes this frame with `resume`, and restores `world` if it
    /// fails. An `isolated` one starts with no transient storage and every slot cold.
    fn enter(&mut self, callee: Frame, resume: Resume, world: World, isolated: bool) {
        if isolated {
            self.world.transient = OrdMap::new();
            self.world.warm.cool();
        }
        let frame = std::mem::replace(&mut self.frame, callee);
        self.callers.push_back(Rc::new(Caller {
            frame,
            resume,
            world,
            logs: self.logs.clone(),
            recorded: self.records.mark(),
            writes: (
                self.access.as_ref().map(|access| access.writes.clone()),
                self.wraps.clone(),
            ),
            enables: self.enables,
            isolated,
        }));
    }

    /// Whether a call to `to` with `input` and `value` that names `gas` for its callee runs
    /// out of it, or a condition the path must decide first. Gas isn't modelled: forge
    /// gives far more than a call can use, unless the call names less. A precompile's cost
    /// is known, so it runs out as in evm2. Code is assumed to get enough, which the path
    /// records for the call at `pc`, as does a precompile whose cost the path leaves open.
    fn starved(
        &mut self,
        pool: &mut ExprPool,
        to: Option<Address>,
        input: &[Byte],
        gas: Word,
        value: Word,
        pc: Pc,
    ) -> Result<bool, ExprId> {
        let precompile =
            to.filter(|&to| to == ECRECOVER || precompile::modelled(to, self.hardfork).is_some());
        let runs_code = to.is_some_and(|to| {
            self.world
                .code
                .get(&to)
                .is_some_and(|program| !program.code().is_empty())
        });
        let cost = match precompile.map(|to| precompile::cost(to, input, self.hardfork)) {
            Some(precompile::Cost::Known(cost)) => cost,
            Some(precompile::Cost::Fails) => return Ok(false),
            Some(precompile::Cost::Unknown) => {
                self.record_assumed(Created::GasAssumed(pc));
                return Ok(false);
            }
            None => {
                if runs_code {
                    self.record_assumed(Created::GasAssumed(pc));
                }
                return Ok(false);
            }
        };
        // A `CALL` or `CALLCODE` that moves value gives its callee 2300 more.
        let (gas, value) = (gas.expr(pool), value.expr(pool));
        let zero = pool.word(U256::ZERO);
        let free = well_sorted(pool.eq(value, zero));
        let paid = well_sorted(pool.not(free));
        let cost_word = pool.word(U256::from(cost));
        let short = well_sorted(pool.ult(gas, cost_word));
        let less = pool.word(U256::from(cost.saturating_sub(STIPEND)));
        let short_paid = well_sorted(pool.ult(gas, less));
        let short = well_sorted(pool.and(free, short));
        let short_paid = well_sorted(pool.and(paid, short_paid));
        let cond = well_sorted(pool.or(short, short_paid));
        self.decided(pool, cond).ok_or(cond)
    }

    /// The most gas a callee has whose call names `gas` and moves `value`, unless it names all
    /// the gas left or so much that code can't run out of it. `transfer` and `send` leave 2300,
    /// under which a receiver that looks at `gasleft()` does less.
    fn named_gas(&self, pool: &mut ExprPool, gas: Word, value: Word) -> Option<ExprId> {
        if is_gas_left(pool, gas) {
            return None;
        }
        let gas = gas.expr(pool);
        let upper = (self.bounds).ask(pool, &self.constraints, |bounds| bounds.upper(pool, gas));
        if upper.is_none_or(|upper| upper > U256::from(u64::MAX)) {
            return None;
        }
        let zero = pool.word(U256::ZERO);
        let value = value.expr(pool);
        let free = well_sorted(pool.eq(value, zero));
        let stipend = pool.word(U256::from(STIPEND));
        let stipend = well_sorted(pool.ite(free, zero, stipend));
        Some(well_sorted(pool.bin(BinOp::Add, gas, stipend)))
    }

    /// Bounds `var`, which the path has just made and nothing else reads, by `cond`, which holds
    /// for it at 0.
    fn bound_fresh(&mut self, pool: &ExprPool, var: ExprId, cond: ExprId) {
        let before = self.constraints.len();
        self.constraints.push(cond);
        self.bounds = alias::PathBounds::default();
        let &Node::Var(var) = pool.node(var) else {
            unreachable!("a fresh variable is a variable")
        };
        let zero = Value::Bv {
            value: U256::ZERO,
            width: Width::WORD,
        };
        if let Some(witness) = &mut self.witness
            && witness.assign(pool, var, zero).is_ok()
            && self.verified == before
        {
            self.verified = self.constraints.len();
        }
    }

    /// Records an assumption the path's verdict rests on, once.
    fn record_assumed(&mut self, assumed: Created) {
        if !self.created.contains(&assumed) {
            self.created.push_back(assumed);
        }
    }

    /// Whether a call or create from the frame running is one [`Config::isolate`] runs as a
    /// transaction of its own.
    fn isolates(&self, config: &Config) -> bool {
        config.isolate && self.callers.is_empty()
    }

    /// `CREATE` or `CREATE2`, which deploys what the initcode returns.
    fn create(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        kind: CreateKind,
        pc: Pc,
    ) -> Result<Next, Exit> {
        let (sender, caller) = match self.creator(pool)? {
            Ok(creator) => creator,
            Err(next) => return Ok(next),
        };
        let enough = match self.funds(pool, 0, self.world.account_word(sender))? {
            Ok(enough) => enough,
            Err(cond) => return Ok(Next::Split { cond }),
        };
        self.writable()?;
        // evm2's `prepare_create` pops CREATE2's salt with the other operands, before the
        // size or any gas.
        if matches!(kind, CreateKind::Create2) && self.frame.stack.len() < 4 {
            return Err(Exit::Halt(Halt::StackUnderflow));
        }
        // Where a CREATE2 deploys may be an account already, which splits the path before
        // anything is popped.
        let target = match (kind, self.peek(1), self.peek(2), self.peek(3)) {
            (CreateKind::Create2, Some(offset), Some(size), Some(salt))
                if offset.concrete().is_some()
                    && matches!(self.size_value(pool, size, config), SizeValue::Is(len)
                        if usize::try_from(len).is_ok_and(|len| len <= config.initcode_size_limit())) =>
            {
                let initcode =
                    self.read_region(pool, offset, size, config, StuckReason::SymbolicInitCode)?;
                Some(self.create2_target(pool, caller, salt, &initcode)?)
            }
            (CreateKind::Create, ..) => Some(self.create_target(pool, sender)?),
            (CreateKind::Create2, ..) => None,
        };
        let target = match target.map(|target| self.deploy_target(pool, sender, target)) {
            Some(Ok(target)) => Some(target),
            Some(Err(next)) => return Ok(next),
            None => None,
        };
        let [value, offset, size] = self.pops()?;
        let (SizeValue::Is(len), Some(_)) =
            (self.size_value(pool, size, config), offset.concrete())
        else {
            return Err(Exit::Stuck(StuckReason::SymbolicInitCode));
        };
        // A size this large couldn't be paid for.
        let Ok(len) = usize::try_from(len) else {
            return Err(Exit::Halt(Halt::MemoryLimit));
        };
        if len > config.initcode_size_limit() {
            return Err(Exit::Halt(Halt::InitCodeSizeLimit));
        }
        let initcode =
            self.read_region(pool, offset, size, config, StuckReason::SymbolicInitCode)?;
        if kind == CreateKind::Create2 {
            self.pop()?;
        }
        self.frame.returndata = ReturnData::empty();
        let failed = expect::Ended {
            pushed: Word::Concrete(U256::ZERO),
            ret: None,
            create: true,
            is_static: false,
            call: None,
            // forge's `create_end` sees no address for a create that never started.
            failed_by: None,
        };
        // forge spends a prank on a create that never starts too.
        let origin = self.spend_prank().and_then(|prank| prank.origin);
        if self.callers.len() >= CALL_DEPTH_LIMIT || !enough {
            return self.ended_at_once(pool, &failed);
        }
        // Only a `CREATE2` whose initcode couldn't be read has none, and it stopped above.
        let Some(target) = target else {
            return Err(Exit::Stuck(StuckReason::SymbolicInitCode));
        };
        let origin = origin.unwrap_or(self.frame.call.origin);
        let Some((address, frame, world)) =
            self.begin_create(pool, sender, caller, origin, value, &initcode, target)?
        else {
            return self.ended_at_once(pool, &failed);
        };
        let isolated = kind == CreateKind::Create && self.isolates(config);
        let resume = Resume::Create {
            address,
            pc,
            create2: kind == CreateKind::Create2,
        };
        self.enter(frame, resume, world, isolated);
        Ok(Next::Called)
    }

    /// `SELFDESTRUCT`, as evm2 runs it: the balance goes to the target as a transfer, which
    /// stops at `2^256 - 1`, and the account is
    /// destroyed when the transaction ends if a create made it in the same transaction or
    /// the fork is before Cancun (EIP-6780). A destroyed account's balance is zero at
    /// once, so one sent to itself is burned; one that isn't destroyed and is its own
    /// target keeps it. The frame ends as `STOP` does.
    fn self_destruct(&mut self, pool: &mut ExprPool) -> Result<Next, Exit> {
        self.writable()?;
        let target = self.pop()?;
        let target = account_key(pool, target);
        let account = self.frame.call.account;
        let me = self.world.account_word(account);
        let balance = self.balance(pool, me)?;
        self.transfer(pool, me, target, balance)?;
        if self.world.created.contains(&account) || self.hardfork < Hardfork::Cancun {
            self.world.balances.store(me, Word::Concrete(U256::ZERO));
            self.world.destroyed.insert(account);
        }
        Err(Exit::Halt(Halt::Stop))
    }

    /// `RETURNDATACOPY`, which fails past the end of the return data.
    fn return_data_copy(&mut self, pool: &mut ExprPool, config: &Config) -> Result<Next, Exit> {
        let (Some(dest), Some(offset), Some(size)) = (self.peek(0), self.peek(1), self.peek(2))
        else {
            return Err(Exit::Halt(Halt::StackUnderflow));
        };
        if let (ReturnData::Bytes(bytes), Word::Concrete(offset), Word::Concrete(size)) =
            (&self.frame.returndata, offset, size)
        {
            // A size this large couldn't be paid for.
            let Ok(size) = usize::try_from(size) else {
                return Err(Exit::Halt(Halt::MemoryLimit));
            };
            let start = usize::try_from(offset).unwrap_or(usize::MAX);
            let Some(data) = bytes
                .get(start..start.saturating_add(size))
                .map(<[Byte]>::to_vec)
            else {
                return Err(Exit::Halt(Halt::ReturnDataOutOfBounds));
            };
            self.pops::<3>()?;
            let region = self.region(pool, dest, Word::Concrete(U256::from(size)), config)?;
            if !region.is_empty() {
                self.frame.memory.write_bytes(pool, region.offset(), &data);
            }
            return Ok(Next::Continue);
        }
        // Whether the copy ends within the data, which splits the path before anything is
        // popped: past the end, it halts.
        let len = self.frame.returndata.size(pool);
        let (offset_expr, size_expr, len) = (offset.expr(pool), size.expr(pool), len.expr(pool));
        let end = well_sorted(pool.bin(BinOp::Add, offset_expr, size_expr));
        let wraps = well_sorted(pool.ult(end, offset_expr));
        let past = well_sorted(pool.ult(len, end));
        let out = well_sorted(pool.or(wraps, past));
        let fits = well_sorted(pool.not(out));
        match self.decided(pool, fits) {
            None => return Ok(Next::Split { cond: fits }),
            Some(false) => return Err(Exit::Halt(Halt::ReturnDataOutOfBounds)),
            Some(true) => {}
        }
        self.pops::<3>()?;
        let region = self.region(pool, dest, size, config)?;
        if region.is_empty() {
            return Ok(Next::Continue);
        }
        if let (
            ReturnData::Returned(returned),
            Word::Concrete(offset),
            Region::Concrete { offset: at, size },
            false,
        ) = (
            &self.frame.returndata,
            offset,
            region,
            self.frame.memory.chained(),
        ) {
            let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
            let data = returned.bytes(pool, offset, size.get(), facts);
            self.frame.memory.write(at, &data);
            return Ok(Next::Continue);
        }
        let source = match &self.frame.returndata {
            ReturnData::Bytes(bytes) => {
                let (array, size) = byte_array(pool, bytes);
                Source::Array { array, size }
            }
            ReturnData::Returned(returned) => Source::Returned(Rc::clone(returned)),
        };
        self.frame
            .memory
            .copy_chained(pool, region.offset(), region.size(), offset, source);
        Ok(Next::Continue)
    }

    /// solc's loop that copies `bytes` a word at a time, before `MCOPY`, run as the one copy
    /// it is where the length is symbolic: followed as a loop, each length is a path and
    /// the loop bound cuts the longer ones. `None` if the `JUMPI` at `pc`, whose operands
    /// are popped, isn't that loop's test before its first word, the length is concrete and
    /// within the memory limit, or the copy would read what it wrote.
    fn copy_loop(
        &mut self,
        pool: &mut ExprPool,
        program: &Program,
        config: &Config,
        pc: Pc,
        exit: U256,
    ) -> Option<Result<Next, Exit>> {
        // `JUMPDEST DUP4 DUP2 LT ISZERO PUSH2 exit`, then after the `JUMPI`
        // `DUP2 DUP2 ADD MLOAD DUP4 DUP3 ADD MSTORE PUSH1 32 ADD PUSH2 head JUMP`.
        const TEST: [u8; 6] = [0x5b, 0x83, 0x81, 0x10, 0x15, 0x61];
        const BODY: [u8; 13] = [
            0x57, 0x81, 0x81, 0x01, 0x51, 0x83, 0x82, 0x01, 0x52, 0x60, 0x20, 0x01, 0x61,
        ];
        let at = pc.get();
        let head = at.checked_sub(TEST.len() + 2)?;
        let code = program.code();
        let after = at + BODY.len();
        let back = code.get(after..after + 2)?;
        if code.get(head..head + TEST.len())? != TEST.as_slice()
            || code.get(at..after)? != BODY.as_slice()
            || usize::from(u16::from_be_bytes([*back.first()?, *back.get(1)?])) != head
            || *code.get(after + 2)? != 0x56
        {
            return None;
        }
        let (index, src, dst, len) = (self.peek(0)?, self.peek(1)?, self.peek(2)?, self.peek(3)?);
        if index != Word::Concrete(U256::ZERO) {
            return None;
        }
        // A length read from bytes that aren't one, such as text, is past any limit, and
        // the loop would touch every word below the limit before it halts.
        if let Some(len) = len.concrete() {
            return (len > U256::from(config.memory_limit.get()))
                .then_some(Err(Exit::Halt(Halt::MemoryLimit)));
        }
        let exit = program.jump_dest(exit)?;
        let len = len.expr(pool);
        let size = memory::round_up(pool, len);
        // Past the limit the loop always reaches a word that halts it. The length first, so
        // that rounding it can't wrap.
        let zero = Word::Concrete(U256::ZERO);
        let size = Word::from_expr(pool, size);
        let (src_expr, dst_expr, size_expr) = (src.expr(pool), dst.expr(pool), size.expr(pool));
        let end = well_sorted(pool.bin(BinOp::Add, src_expr, size_expr));
        let dst_first = well_sorted(pool.ult(src_expr, dst_expr));
        let dst_first = well_sorted(pool.not(dst_first));
        let inside = well_sorted(pool.ult(dst_expr, end));
        let past = well_sorted(pool.not(inside));
        let ordered = well_sorted(pool.or(dst_first, past));
        let len_word = Word::from_expr(pool, len);
        // The length alone first: rounding one that isn't bounded yet could wrap.
        for accesses in [&[(zero, len_word)][..], &[(src, size), (dst, size)][..]] {
            let exact = all_in_bounds(pool, accesses, config.memory_limit)?;
            match self.truth(pool, exact) {
                Some(true) => {}
                Some(false) => return Some(Err(Exit::Halt(Halt::MemoryLimit))),
                None => {
                    return Some(Ok(
                        match self.unknown_bounds(pool, accesses, exact, config) {
                            Bounds::Likely(cond) => Next::Likely { cond },
                            Bounds::Within
                            | Bounds::Over
                            | Bounds::Unknown(_)
                            | Bounds::Size { .. } => Next::Split { cond: exact },
                        },
                    ));
                }
            }
        }
        match self.truth(pool, ordered) {
            Some(true) => {}
            Some(false) => return None,
            None => {
                return Some(Ok(Next::Land(Landing {
                    missed: Some(ordered),
                    hits: Vec::new(),
                })));
            }
        }
        self.frame.memory.expand_symbolic(pool, src, size);
        self.frame.memory.expand_symbolic(pool, dst, size);
        self.frame
            .memory
            .copy_chained(pool, dst, size, src, Source::Memory);
        *self.frame.stack.last_mut()? = size;
        Some(Ok(Next::Jump(exit)))
    }

    /// What the path or its bounds make of `cond`, if they decide it.
    fn truth(&self, pool: &ExprPool, cond: ExprId) -> Option<bool> {
        self.decided(pool, cond).or_else(|| {
            self.bounds
                .ask(pool, &self.constraints, |bounds| bounds.truth(pool, cond))
        })
    }

    fn step(
        &mut self,
        pool: &mut ExprPool,
        program: &Program,
        config: &Config,
        host: &dyn Host,
        instr: &Instr,
    ) -> Result<Next, Exit> {
        let landed = std::mem::take(&mut self.landed);
        // Every instruction is in the newest forks, so most runs skip the lookup.
        if config.hardfork < Opcode::NEWEST_ADDED
            && let Some((added, byte)) = instr.op.added()
            && added > config.hardfork
        {
            return Err(Exit::Halt(Halt::InvalidOpcode(byte)));
        }
        // A create reads its sender's nonce and whether its address has one, `EXTCODEHASH`
        // whether an account exists, and `SELFDESTRUCT` takes the account's nonce with it.
        if matches!(
            instr.op,
            Opcode::Create | Opcode::Create2 | Opcode::ExtCodeHash | Opcode::SelfDestruct
        ) && let Some(next) = self.settle_nonces(pool)?
        {
            return Ok(next);
        }
        let modular = matches!(instr.op, Opcode::AddMod | Opcode::MulMod);
        if (modular
            || matches!(
                instr.op,
                Opcode::Mul | Opcode::Div | Opcode::SDiv | Opcode::Mod | Opcode::SMod | Opcode::Exp
            ))
            && let Some(cond) = self.guess_operand(pool, 2 + usize::from(modular))
        {
            return Ok(Next::Likely { cond });
        }
        match &instr.op {
            Opcode::Stop => Err(Exit::Halt(Halt::Stop)),
            Opcode::Add => self.arithmetic(pool, BinOp::Add, config.wraps, instr.pc),
            Opcode::Mul => self.arithmetic(pool, BinOp::Mul, config.wraps, instr.pc),
            Opcode::Sub => {
                let wraps = config
                    .wraps
                    .filter(|_| !compared(program, self.frame.index));
                self.arithmetic(pool, BinOp::Sub, wraps, instr.pc)
            }
            Opcode::Div => self.divide(pool),
            Opcode::SDiv => self.binary(pool, BinOp::SDiv),
            Opcode::Mod => self.modulo(pool),
            Opcode::SMod => self.binary(pool, BinOp::SMod),
            Opcode::Exp => self.binary(pool, BinOp::Exp),
            Opcode::SignExtend => self.binary(pool, BinOp::SignExtend),
            Opcode::And => self.narrow(pool, BinOp::And),
            Opcode::Or => self.binary(pool, BinOp::Or),
            Opcode::Xor => self.binary(pool, BinOp::Xor),
            Opcode::Byte => self.binary(pool, BinOp::Byte),
            Opcode::Shl => self.binary(pool, BinOp::Shl),
            Opcode::Shr => self.narrow(pool, BinOp::Shr),
            Opcode::Sar => self.binary(pool, BinOp::Sar),
            Opcode::AddMod | Opcode::MulMod => {
                let a = self.pop()?;
                let b = self.pop()?;
                let n = self.pop()?;
                let result = if instr.op == Opcode::AddMod {
                    word::addmod(pool, a, b, n)
                } else {
                    word::mulmod(pool, a, b, n)
                };
                self.push(result)?;
                Ok(Next::Continue)
            }
            Opcode::Lt => self.compare(pool, instr.pc, Relation::Lt, Swapped::No),
            Opcode::Gt => self.compare(pool, instr.pc, Relation::Lt, Swapped::Yes),
            Opcode::Slt => self.compare(pool, instr.pc, Relation::Slt, Swapped::No),
            Opcode::Sgt => self.compare(pool, instr.pc, Relation::Slt, Swapped::Yes),
            Opcode::Eq => self.compare(pool, instr.pc, Relation::Eq, Swapped::No),
            Opcode::IsZero => {
                let a = self.pop()?;
                let zero = Word::Concrete(U256::ZERO);
                self.compared(instr.pc, Relation::Eq, a, zero);
                let is_zero = self.tested_eq(pool, instr.pc, a, zero);
                self.push(is_zero)?;
                Ok(Next::Continue)
            }
            Opcode::Not => {
                let a = self.pop()?;
                self.push(word::not(pool, a))?;
                Ok(Next::Continue)
            }
            Opcode::Clz => {
                let a = self.pop()?;
                self.push(word::clz(pool, a))?;
                Ok(Next::Continue)
            }
            Opcode::Pop => {
                self.pop()?;
                Ok(Next::Continue)
            }
            Opcode::MLoad => {
                if let Some(cond) = self.tail_split(pool, Head::Memory) {
                    return Ok(Next::Likely { cond });
                }
                if !landed
                    && self.frame.memory.chained()
                    && let Some(at) = self
                        .peek(0)
                        .and_then(|offset| offset.concrete())
                        .and_then(|offset| usize::try_from(offset).ok())
                        .filter(|&at| at < config.memory_limit.get())
                {
                    let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
                    if let Some(landing) = self.frame.memory.landing(pool, at, facts) {
                        return Ok(Next::Land(landing));
                    }
                }
                let offset = self.pop()?;
                let region = self.region(pool, offset, WORD_SIZE, config)?;
                let concrete = match region {
                    Region::Concrete { offset, size } => self.frame.memory.concrete(offset, size),
                    Region::Symbolic { offset: _, size: _ } => None,
                };
                let word = if let Some(bytes) = concrete {
                    Word::Concrete(U256::from_be_slice(bytes))
                } else {
                    let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
                    self.frame.memory.read_word(pool, region.offset(), facts)
                };
                self.push(word)?;
                Ok(Next::Continue)
            }
            Opcode::MStore => {
                let offset = self.pop()?;
                let value = self.pop()?;
                // The region first: an offset past the limit halts whatever the value.
                let region = self.region(pool, offset, WORD_SIZE, config)?;
                self.frame.memory.store_word(pool, region.offset(), value);
                Ok(Next::Continue)
            }
            Opcode::MStore8 => {
                let offset = self.pop()?;
                let value = self.pop()?;
                let one = Word::Concrete(U256::from(1u8));
                let region = self.region(pool, offset, one, config)?;
                let byte = word::low_byte(pool, value);
                self.frame.memory.store_byte(pool, region.offset(), byte);
                Ok(Next::Continue)
            }
            Opcode::MSize => {
                let size = self.frame.memory.size(pool);
                self.push(size)?;
                Ok(Next::Continue)
            }
            Opcode::MCopy => {
                let dst = self.pop()?;
                let src = self.pop()?;
                let size = self.pop()?;
                let dst = self.region(pool, dst, size, config)?;
                let src = self.region(pool, src, size, config)?;
                if dst.is_empty() {
                    return Ok(Next::Continue);
                }
                if let (
                    Region::Concrete { offset: dst, size },
                    Region::Concrete {
                        offset: src,
                        size: _,
                    },
                    false,
                ) = (dst, src, self.frame.memory.chained())
                {
                    self.frame.memory.copy(dst, src, size);
                } else {
                    self.frame.memory.copy_chained(
                        pool,
                        dst.offset(),
                        dst.size(),
                        src.offset(),
                        Source::Memory,
                    );
                }
                Ok(Next::Continue)
            }
            Opcode::Jump => {
                let target = self.pop()?;
                let next = self.jump_to(pool, program, target)?;
                if let Next::Split { cond: _ } = next {
                    self.push(target)?;
                }
                Ok(next)
            }
            Opcode::JumpI => {
                let target = self.pop()?;
                let cond = self.pop()?;
                if let Word::Concrete(cond) = cond {
                    self.branched(instr.pc, !word::limbs_eq(cond, U256::ZERO));
                }
                match cond {
                    Word::Concrete(cond) if word::limbs_eq(cond, U256::ZERO) => {
                        if self
                            .peek(3)
                            .and_then(|len| len.concrete())
                            .is_some_and(|len| len > U256::from(config.memory_limit.get()))
                            && let Word::Concrete(exit) = target
                            && let Some(next) =
                                self.copy_loop(pool, program, config, instr.pc, exit)
                        {
                            return next;
                        }
                        Ok(Next::Continue)
                    }
                    Word::Concrete(_) => {
                        let next = self.jump_to(pool, program, target)?;
                        if let Next::Split { cond: _ } = next {
                            self.push(cond)?;
                            self.push(target)?;
                        }
                        Ok(next)
                    }
                    Word::Symbolic(sym_cond) => {
                        let zero = pool.word(U256::ZERO);
                        if pool.assumes_no_preimage(sym_cond, zero) {
                            self.record_assumed(Created::PreimageAssumed(instr.pc));
                        }
                        let is_zero = well_sorted(pool.eq_tested(sym_cond, zero));
                        let taken = well_sorted(pool.not(is_zero));
                        if let Word::Concrete(exit) = target {
                            if let Some(next) =
                                self.copy_loop(pool, program, config, instr.pc, exit)
                            {
                                if let Ok(
                                    Next::Split { cond: _ }
                                    | Next::Likely { cond: _ }
                                    | Next::Land(_),
                                ) = next
                                {
                                    self.push(cond)?;
                                    self.push(target)?;
                                }
                                return next;
                            }
                            return Ok(Next::Fork { taken, target });
                        }
                        // The taken side resolves the target, so the condition is split
                        // on first, and the instruction runs again on each side.
                        let next = match self.decided(pool, taken) {
                            Some(true) => self.jump_to(pool, program, target)?,
                            Some(false) => Next::Continue,
                            None => Next::Split { cond: taken },
                        };
                        if let Next::Split { cond: _ } = next {
                            self.push(cond)?;
                            self.push(target)?;
                        }
                        Ok(next)
                    }
                }
            }
            Opcode::Pc => {
                self.push_value(U256::from(instr.pc.get()))?;
                Ok(Next::Continue)
            }
            Opcode::Gas => {
                let gas = word::fresh(pool, &format!("{GAS_PREFIX}{}", self.gas_reads));
                self.gas_reads += 1;
                if let Some(most) = self.frame.call.most_gas {
                    let gas = gas.expr(pool);
                    let over = well_sorted(pool.ult(most, gas));
                    let within = well_sorted(pool.not(over));
                    self.bound_fresh(pool, gas, within);
                }
                self.push(gas)?;
                Ok(Next::Continue)
            }
            Opcode::JumpDest => Ok(Next::Continue),
            Opcode::Push { size, value } => {
                match program.symbolic_push(instr.pc, *size) {
                    Some(data) => {
                        let mut bytes = vec![Byte::Concrete(0); 32 - data.len()];
                        bytes.extend(data);
                        let word = word::from_bytes(pool, &bytes);
                        self.push(word)?;
                    }
                    None => self.push_value(*value)?,
                }
                Ok(Next::Continue)
            }
            Opcode::Dup(depth) => {
                let Some(&word) = self
                    .frame
                    .stack
                    .len()
                    .checked_sub(depth.get())
                    .and_then(|i| self.frame.stack.get(i))
                else {
                    return Err(Exit::Halt(Halt::StackUnderflow));
                };
                self.push(word)?;
                Ok(Next::Continue)
            }
            Opcode::Swap(depth) => {
                let top = self.frame.stack.len().checked_sub(1);
                let other = self.frame.stack.len().checked_sub(depth.get() + 1);
                let (Some(top), Some(other)) = (top, other) else {
                    return Err(Exit::Halt(Halt::StackUnderflow));
                };
                self.frame.stack.swap(top, other);
                Ok(Next::Continue)
            }
            Opcode::Return | Opcode::Revert => {
                let offset = self.pop()?;
                let size = self.pop()?;
                let data = self.return_data(pool, offset, size, config)?;
                Err(Exit::Halt(if instr.op == Opcode::Return {
                    Halt::Return(data)
                } else {
                    Halt::Revert(data)
                }))
            }
            Opcode::Address => self.push_call(|call| call.address),
            Opcode::Caller => self.push_call(|call| call.caller),
            Opcode::Origin => self.push_call(|call| call.origin),
            Opcode::CallValue => self.push_call(|call| call.callvalue),
            Opcode::GasPrice => self.push_tx(|tx| tx.gasprice),
            Opcode::Coinbase => self.push_block(|block| block.coinbase),
            Opcode::Timestamp => self.push_block(|block| block.timestamp),
            Opcode::Number => self.push_block(|block| block.number),
            Opcode::PrevRandao => self.push_block(|block| block.prevrandao),
            Opcode::GasLimit => self.push_block(|block| block.gaslimit),
            Opcode::ChainId => self.push_block(|block| block.chainid),
            Opcode::BaseFee => self.push_block(|block| block.basefee),
            Opcode::BlobBaseFee => self.push_block(|block| block.blobbasefee),
            Opcode::CallDataSize => self.push_call(|call| call.calldata.size()),
            Opcode::BlobHash => {
                // The transaction carries no blobs: only what `blobhashes` set is read.
                let index = self.pop()?;
                let hash = match &self.blob_hashes {
                    Some(hashes) => blob_hash(pool, hashes, index),
                    None => Word::Concrete(U256::ZERO),
                };
                self.push(hash)?;
                Ok(Next::Continue)
            }
            Opcode::CallDataLoad => {
                if let Some(cond) = self.tail_split(pool, Head::CallData) {
                    return Ok(Next::Likely { cond });
                }
                let offset = self.pop()?;
                let facts = &mut alias::PathFacts::shared(&self.constraints, &self.bounds);
                let word = self.frame.call.calldata.load(pool, offset, facts);
                self.push(word)?;
                Ok(Next::Continue)
            }
            Opcode::CallDataCopy => {
                let operands = self.pops()?;
                self.copy(pool, config, CopyFrom::Calldata, operands)
            }
            Opcode::CodeSize => {
                self.push_value(U256::from(program.size()))?;
                Ok(Next::Continue)
            }
            Opcode::CodeCopy => {
                let operands = self.pops()?;
                let from = program
                    .symbolic_bytes()
                    .map_or_else(|| CopyFrom::Code(program.code()), CopyFrom::Bytes);
                self.copy(pool, config, from, operands)
            }
            Opcode::SLoad | Opcode::TLoad => {
                if instr.op == Opcode::SLoad
                    && let Some(key) = self.peek(0)
                    && let Some(cond) = self.fetch_flags(pool, key)
                {
                    return Ok(Next::Likely { cond });
                }
                let key = self.pop()?;
                if let Some(key) = key.concrete() {
                    pool.storage_key(key);
                }
                if instr.op == Opcode::SLoad {
                    self.fetch_slot(self.frame.call.account, key)?;
                }
                let storages = if instr.op == Opcode::SLoad {
                    &self.world.storage
                } else {
                    &self.world.transient
                };
                let account = self.frame.call.account;
                let value = match storages.get(&account) {
                    Some(storage) => storage.load(
                        pool,
                        key,
                        &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
                    )?,
                    None => Word::Concrete(U256::ZERO),
                };
                let value = if instr.op == Opcode::SLoad {
                    self.records.access(account, key, false);
                    if let Some(access) = &mut self.access {
                        access.reads.push_back(Slot { account, key });
                    }
                    self.load_arbitrary(pool, account, key, value, true)?
                } else {
                    value
                };
                self.push(value)?;
                if instr.op == Opcode::SLoad {
                    return self.storage_hook(pool, false, key, &[value], None);
                }
                Ok(Next::Continue)
            }
            Opcode::SStore | Opcode::TStore => {
                let mapping = if instr.op == Opcode::SStore {
                    // Before the operands are popped, so each side of a split stores again.
                    match self.mapping_hook(pool) {
                        Ok(mapping) => mapping,
                        Err(cond) => return Ok(Next::Split { cond }),
                    }
                } else {
                    None
                };
                // Before the store can fail, as forge records it.
                if instr.op == Opcode::SStore
                    && let Some(key) = self.peek(0)
                {
                    self.records.access(self.frame.call.account, key, true);
                }
                self.writable()?;
                let key = self.pop()?;
                if let Some(key) = key.concrete() {
                    pool.storage_key(key);
                }
                if instr.op == Opcode::SStore {
                    self.fetch_slot(self.frame.call.account, key)?;
                }
                let value = self.pop()?;
                let account = self.frame.call.account;
                let marked =
                    self.arbitrary.contains_key(&account) || self.copy_source(account).is_some();
                let storages = if instr.op == Opcode::SStore {
                    self.world.warm.touch(account, key);
                    &mut self.world.storage
                } else {
                    &mut self.world.transient
                };
                let storage = storages.entry(account).or_insert_with(Storage::zero);
                let old = storage.load(
                    pool,
                    key,
                    &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
                );
                // Writing back what the slot reads changes nothing a read can see, and
                // left in the chain, `x[k] = x[k] - 0` at a symbolic `k` would keep two
                // otherwise equal states apart. Under an arbitrary-storage mark a write
                // also stops later reads generating values, so it stays.
                let unchanged = !marked && old == Ok(value);
                if !unchanged {
                    storage.store(key, value);
                    if let Some(access) = &mut self.access
                        && instr.op == Opcode::SStore
                    {
                        access.writes.push_back(Slot { account, key });
                    }
                }
                if instr.op == Opcode::SStore {
                    return self.storage_hook(pool, true, key, &[old?, value], mapping);
                }
                Ok(Next::Continue)
            }
            Opcode::Invalid => Err(Exit::Halt(Halt::InvalidOpcode(0xfe))),
            Opcode::Unknown(byte) => Err(Exit::Halt(Halt::InvalidOpcode(*byte))),
            Opcode::Keccak256 => {
                let offset = self.pop()?;
                let size = self.pop()?;
                let data =
                    self.read_region(pool, offset, size, config, StuckReason::SymbolicKeccakSize)?;
                let hash = hash(pool, &data);
                self.record_hash(pool, hash, &data);
                self.push(hash)?;
                Ok(Next::Continue)
            }
            Opcode::Log { topics } => {
                self.writable()?;
                let offset = self.pop()?;
                let size = self.pop()?;
                let mut words = Vec::with_capacity(usize::from(*topics));
                for _ in 0..*topics {
                    words.push(self.pop()?);
                }
                let data =
                    self.read_region(pool, offset, size, config, StuckReason::SymbolicLogSize)?;
                let log = Log {
                    address: self.world.account_word(self.frame.call.account),
                    topics: words,
                    data,
                };
                let refused = match self.observe_log(pool, &log) {
                    Ok(refused) => refused,
                    Err(cond) => {
                        // The `LOG` runs again once the path decides it, so it gets back what
                        // it popped.
                        for &word in log.topics.iter().rev().chain([&size, &offset]) {
                            self.push(word)?;
                        }
                        return Ok(Next::Split { cond });
                    }
                };
                self.records.log(&log);
                self.logs.push_back(log);
                match refused {
                    // forge reverts the frame once the log is in.
                    Some(reason) => Err(Exit::Halt(Halt::Revert(
                        cheat::cheatcode_error(reason).into(),
                    ))),
                    None => Ok(Next::Continue),
                }
            }
            Opcode::Call => self.call(pool, config, host, CallKind::Call, instr.pc),
            Opcode::CallCode => self.call(pool, config, host, CallKind::CallCode, instr.pc),
            Opcode::DelegateCall => self.call(pool, config, host, CallKind::DelegateCall, instr.pc),
            Opcode::StaticCall => self.call(pool, config, host, CallKind::StaticCall, instr.pc),
            Opcode::ReturnDataSize => {
                let size = self.frame.returndata.size(pool);
                self.push(size)?;
                Ok(Next::Continue)
            }
            Opcode::ReturnDataCopy => self.return_data_copy(pool, config),
            Opcode::ExtCodeSize => {
                let address = self.peek(0).ok_or(Exit::Halt(Halt::StackUnderflow))?;
                if let Some(size) = self.size_choice(pool, address) {
                    self.pop()?;
                    self.push(size)?;
                    return Ok(Next::Continue);
                }
                let address = match self.code_address(pool, Lookup::Code)? {
                    Ok(address) => address,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                self.pop()?;
                let size = self
                    .code_of(address)
                    .map_or(0, |program| program.code().len());
                self.push_value(U256::from(size))?;
                Ok(Next::Continue)
            }
            Opcode::ExtCodeHash => {
                let address = match self.code_address(pool, Lookup::Nonce)? {
                    Ok(address) => address,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                self.pop()?;
                let hash = self.code_hash(pool, address)?;
                self.push(hash)?;
                Ok(Next::Continue)
            }
            Opcode::ExtCodeCopy => {
                let address = match self.code_address(pool, Lookup::Code)? {
                    Ok(address) => address,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                let [_, dest, offset, size] = self.pops()?;
                let program = self.code_of(address);
                let from = program.as_ref().map_or(CopyFrom::Code(&[]), |program| {
                    program
                        .symbolic_bytes()
                        .map_or_else(|| CopyFrom::Code(program.code()), CopyFrom::Bytes)
                });
                self.copy(pool, config, from, [dest, offset, size])
            }
            Opcode::Create => self.create(pool, config, CreateKind::Create, instr.pc),
            Opcode::Create2 => self.create(pool, config, CreateKind::Create2, instr.pc),
            Opcode::Balance => {
                let address = self.pop()?;
                let key = account_key(pool, address);
                let balance = self.balance(pool, key)?;
                self.push(balance)?;
                Ok(Next::Continue)
            }
            Opcode::SelfBalance => {
                let balance =
                    self.balance(pool, self.world.account_word(self.frame.call.account))?;
                self.push(balance)?;
                Ok(Next::Continue)
            }
            Opcode::BlockHash => {
                let number = self.pop()?;
                let hash = self.block_hash(pool, number);
                self.push(hash)?;
                Ok(Next::Continue)
            }
            Opcode::SelfDestruct => self.self_destruct(pool),
        }
    }
}

/// Keccak-256 of `data`, computed directly when every byte is concrete.
pub(super) fn hash(pool: &mut ExprPool, data: &[Byte]) -> Word {
    let mut concrete = Vec::with_capacity(data.len());
    for byte in data {
        match byte.concrete() {
            Some(byte) => concrete.push(byte),
            None => break,
        }
    }
    if concrete.len() == data.len() {
        return Word::Concrete(pool.keccak_bytes(&concrete));
    }
    let mut bytes = Vec::with_capacity(data.len());
    for &byte in data {
        bytes.push(match byte {
            Byte::Concrete(byte) => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
            Byte::Symbolic(id) => id,
        });
    }
    let hash = well_sorted(pool.keccak(&bytes));
    Word::from_expr(pool, hash)
}

/// Whether a comparison takes its operands in stack order (`LT`) or reversed (`GT`).
#[derive(Clone, Copy)]
enum Swapped {
    No,
    Yes,
}

/// The hash at `index` of `hashes`, zero past them, as forge 1.9 answers `BLOBHASH` once
/// `blobhashes` set them.
fn blob_hash(pool: &mut ExprPool, hashes: &[Word], index: Word) -> Word {
    if let Some(index) = index.concrete() {
        let at = usize::try_from(index).ok();
        return at
            .and_then(|at| hashes.get(at))
            .copied()
            .unwrap_or(Word::Concrete(U256::ZERO));
    }
    let index = index.expr(pool);
    let mut hash = pool.word(U256::ZERO);
    for (at, word) in hashes.iter().enumerate().rev() {
        let position = pool.word(U256::from(at));
        let here = well_sorted(pool.eq(index, position));
        let word = word.expr(pool);
        hash = well_sorted(pool.ite(here, word, hash));
    }
    Word::from_expr(pool, hash)
}

const _: () = assert!(
    size_of::<Machine>() == 2928,
    "a machine is 2928 bytes, copied at every fork"
);

const _: () = assert!(
    size_of::<State>() == 1504,
    "a state is 1504 bytes, kept per invariant state and path"
);

const _: () = assert!(
    size_of::<Frame>() == 384,
    "a frame is 384 bytes, moved into a Caller at each call"
);

const _: () = assert!(
    size_of::<Caller>() == 1256,
    "a caller is 1256 bytes, held behind an Rc on the call stack"
);

const _: () = assert!(
    size_of::<World>() == 544,
    "a world is 544 bytes, copied with every machine"
);

/// Whether `id` has more than `limit` distinct nodes, looking at no more than that.
fn larger_than(pool: &ExprPool, id: ExprId, limit: usize) -> bool {
    let mut seen = FxHashSet::default();
    let mut stack = vec![id];
    while let Some(id) = stack.pop() {
        if seen.insert(id) {
            if seen.len() > limit {
                return true;
            }
            pool.for_each_child(id, |child| stack.push(child));
        }
    }
    false
}

/// The handler argument `id` is, itself or widened to a word, if it is one.
fn argument_of(pool: &ExprPool, id: ExprId) -> Option<ExprId> {
    let inner = if let &Node::ZeroExtend { by: _, arg } = pool.node(id) {
        arg
    } else {
        id
    };
    pool.is_argument(inner).then_some(inner)
}

/// Whether `input` starts with one of `selectors`, as a Bool; `None` if it is too short to
/// hold one. The selector is read as a dispatcher reads it, `CALLDATALOAD(0) >> 224`, so the
/// callee's comparisons with each selector are the same atoms as these.
fn harness_entry(pool: &mut ExprPool, input: &[Byte], selectors: &[[u8; 4]]) -> Option<ExprId> {
    let head = input.get(..4)?;
    let mut first = [Byte::Concrete(0); 32];
    first[..4].copy_from_slice(head);
    let word = word::from_bytes(pool, &first);
    let selector = word::bin(pool, BinOp::Shr, Word::Concrete(U256::from(224u16)), word);
    let selector = selector.expr(pool);
    let mut any = pool.bool_const(false);
    for expected in selectors {
        let expected = pool.word(U256::from(u32::from_be_bytes(*expected)));
        // As `EQ` tests it, for the same atom.
        let same = well_sorted(pool.eq_tested(selector, expected));
        any = well_sorted(pool.or(any, same));
    }
    Some(any)
}

/// Whether the instruction after `index` only tests the `SUB` at `index` for zero: solc
/// compiles `a != b` in a branch as `a - b` and a `JUMPI` on it, so its wrap is no
/// arithmetic.
fn compared(program: &Program, index: usize) -> bool {
    let ops = |at: usize| program.instrs().get(at).map(|instr| &instr.op);
    matches!(
        (ops(index + 1), ops(index + 2)),
        (Some(Opcode::IsZero | Opcode::JumpI), _)
            | (
                Some(Opcode::Push { size: _, value: _ }),
                Some(Opcode::JumpI)
            )
    )
}

/// `ADD`, `SUB` or `MUL` on `a`, the top of the stack, and `b` as the source most likely wrote
/// it: compilers write `x - k` as `x + -k`, an `ADD` that wraps as unsigned words exactly when
/// the subtraction doesn't, so an `ADD` of such a constant ([`evm::negated_addend`]) is read
/// as the `SUB`. The same result either way; only which wrap it has differs.
fn as_written(op: BinOp, a: Word, b: Word) -> (BinOp, Word, Word) {
    let negated = |word| match word {
        Word::Concrete(c) => evm::negated_addend(c),
        Word::Symbolic(_) => None,
    };
    if op != BinOp::Add {
        return (op, a, b);
    }
    if let Some(k) = negated(b) {
        (BinOp::Sub, a, Word::Concrete(k))
    } else if let Some(k) = negated(a) {
        (BinOp::Sub, b, Word::Concrete(k))
    } else {
        (op, a, b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A path at the start of a `STOP`, left waiting by `dive`.
    fn path_of(dive: u32) -> Machine {
        let mut pool = ExprPool::new();
        let env = Env::default();
        let state = State::new(&mut pool, &Program::decode(&[0x00]), &env);
        let tx = TxInput::new(&env);
        let machine = start(&mut pool, &state, &tx, &Config::default(), None);
        let mut machine = machine.unwrap_or_else(|path| panic!("{path:?}"));
        machine.dive = dive;
        machine
    }

    #[test]
    fn a_dives_turn_is_over_once_its_paths_ran_out_or_it_cost_enough() {
        let mut hunt = Hunt::default();
        let mut group = Group::default();
        group.pending.push(path_of(0));
        assert!(hunt.dive(&mut group).is_some());
        assert!(!hunt.turn_over(&group), "parked before it ran");
        hunt.ran = true;
        assert!(hunt.turn_over(&group));
        group.pending.push(path_of(hunt.dive));
        assert!(!hunt.turn_over(&group), "it left a path");
        hunt.spend(HUNT_TURN);
        assert!(hunt.turn_over(&group));
    }

    #[test]
    fn parked_paths_have_one_turn_in_four_though_none_ends() {
        let mut hunt = Hunt::default();
        let mut group = Group::default();
        for _ in 0..40 {
            group.pending.push(path_of(0));
            group.parked.push(path_of(0));
        }
        // The first dive's turns aren't counted before it is listed.
        let mut parked = 0;
        for _ in 0..40 {
            assert!(hunt.dive(&mut group).is_some());
            parked += usize::from(hunt.parked);
            hunt.end_turn(&mut group, false);
        }
        assert!((9..=11).contains(&parked), "{parked}");
    }

    #[test]
    fn another_dive_leaves_a_parked_dives_paths_alone() {
        let mut hunt = Hunt {
            dive: 1,
            begun: 1,
            ..Hunt::default()
        };
        let parked = Dive {
            id: 1,
            turns: 1,
            parked: true,
        };
        let mut group = Group {
            dives: vec![parked],
            parked_turns: 1,
            ..Group::default()
        };
        for dive in [1, 1, 0] {
            group.pending.push(path_of(dive));
        }
        let left = |group: &Group| -> Vec<u32> {
            let waiting = group.pending.waiting.iter();
            waiting.map(|waiting| waiting.machine.dive).collect()
        };
        // The parked paths aren't owed a turn, so a new dive begins, at the only path not theirs.
        assert!(hunt.dive(&mut group).is_some());
        assert!(!hunt.parked);
        assert_eq!(left(&group), [1, 1]);
        // With nothing else left, their dive goes on.
        assert!(hunt.dive(&mut group).is_some());
        assert!(hunt.parked);
        assert_eq!((hunt.dive, left(&group)), (1, vec![1]));
    }

    #[test]
    fn a_side_reverts_ahead_through_writes_and_pushed_jumps() {
        let reverts = |code: &[u8]| reverts_ahead(&Program::decode(code), 0);
        // PUSH0 PUSH0 REVERT; INVALID; PUSH0 PUSH0 MSTORE PUSH1 32 PUSH0 REVERT.
        assert!(reverts(&[0x5f, 0x5f, 0xfd]));
        assert!(reverts(&[0xfe]));
        assert!(reverts(&[0x5f, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xfd]));
        // PUSH1 4 JUMP STOP JUMPDEST PUSH0 PUSH0 REVERT: the jump skips the STOP.
        assert!(reverts(&[0x60, 0x04, 0x56, 0x00, 0x5b, 0x5f, 0x5f, 0xfd]));
    }

    #[test]
    fn a_side_that_may_not_revert_is_not_known_to() {
        let reverts = |code: &[u8]| reverts_ahead(&Program::decode(code), 0);
        // RETURN, STOP, SELFDESTRUCT, a byte that is no instruction, off the end.
        assert!(!reverts(&[0x5f, 0x5f, 0xf3]));
        assert!(!reverts(&[0x00, 0xfd]));
        assert!(!reverts(&[0x5f, 0xff, 0xfd]));
        assert!(!reverts(&[0x0c, 0xfd]));
        assert!(!reverts(&[0x5f]));
        // CALLDATASIZE PUSH1 5 JUMPI PUSH0 PUSH0 REVERT: past a JUMPI, a path may not.
        assert!(!reverts(&[0x36, 0x60, 0x05, 0x57, 0x5f, 0x5f, 0xfd]));
        // PUSH0 CALLDATALOAD JUMP: a target off the stack, as a helper's return.
        assert!(!reverts(&[0x5f, 0x35, 0x56, 0x5b, 0x5f, 0x5f, 0xfd]));
        // PUSH1 0 JUMP to no JUMPDEST, and JUMPDEST PUSH0 JUMP forever.
        assert!(!reverts(&[0x60, 0x00, 0x56, 0xfd]));
        assert!(!reverts(&[0x5b, 0x5f, 0x56, 0xfd]));
    }

    #[test]
    fn a_revert_further_than_the_scan_is_not_seen() {
        let reverts_after = |dests: usize| {
            let mut code = vec![0x5b; dests];
            code.push(0xfd);
            reverts_ahead(&Program::decode(&code), 0)
        };
        let scan = REVERT_SCAN as usize;
        assert!(reverts_after(scan - 1));
        assert!(!reverts_after(scan));
    }

    #[test]
    fn a_chain_of_ands_on_a_bool_argument_merges_into_one_conjunction() {
        let mut pool = ExprPool::new();
        let bit = pool.fresh_var("p", Sort::BitVec(Width::new(1).unwrap()));
        let p = well_sorted(pool.zero_extend(255, bit));
        let q = pool.fresh_var("q", Sort::Bool);
        let r = pool.fresh_var("r", Sort::Bool);
        let (q_word, r_word) = (Word::from_bool(&mut pool, q), Word::from_bool(&mut pool, r));
        let zero = pool.word(U256::ZERO);
        // `p && q`, then `(p && q) && r`: each time the side where the left operand is zero
        // jumps with it on the stack.
        let p_zero = well_sorted(pool.eq(zero, p));
        let p_word = Word::from_expr(&pool, p);
        let first = merged_word(&mut pool, p_zero, p_word, q_word);
        let first_expr = first.expr(&mut pool);
        let first_zero = well_sorted(pool.eq(zero, first_expr));
        let second = merged_word(&mut pool, first_zero, first, r_word);
        let p_set = well_sorted(pool.not(p_zero));
        let p_and_q = well_sorted(pool.and(p_set, q));
        let all = well_sorted(pool.and(p_and_q, r));
        assert_eq!(second, Word::from_bool(&mut pool, all));
    }

    #[test]
    fn words_of_zero_or_one_are_constants_widened_bits_and_choices_of_them() {
        let mut pool = ExprPool::new();
        let bit = pool.fresh_var("b", Sort::BitVec(Width::new(1).unwrap()));
        let pair = pool.fresh_var("t", Sort::BitVec(Width::new(2).unwrap()));
        let c = pool.fresh_var("c", Sort::Bool);
        let widened = well_sorted(pool.zero_extend(255, bit));
        let wide_pair = well_sorted(pool.zero_extend(254, pair));
        let (zero, one, two) = (
            pool.word(U256::ZERO),
            pool.word(U256::from(1u8)),
            pool.word(U256::from(2u8)),
        );
        let inner = well_sorted(pool.ite(c, widened, one));
        let nested = well_sorted(pool.ite(c, zero, inner));
        assert!(zero_or_one(&pool, nested));
        assert!(!zero_or_one(&pool, wide_pair));
        let with_two = well_sorted(pool.ite(c, widened, two));
        assert!(!zero_or_one(&pool, with_two));
    }

    #[test]
    fn merged_truth_values_of_and_and_or_are_a_conjunction_and_a_disjunction() {
        let mut pool = ExprPool::new();
        let p = pool.fresh_var("p", Sort::Bool);
        let q = pool.fresh_var("q", Sort::Bool);
        let (p_word, q_word) = (Word::from_bool(&mut pool, p), Word::from_bool(&mut pool, q));
        // `p && q`: the side where `p` fails jumps with `p` on the stack.
        let not_p = well_sorted(pool.not(p));
        let and = well_sorted(pool.and(p, q));
        assert_eq!(
            merged_word(&mut pool, not_p, p_word, q_word),
            Word::from_bool(&mut pool, and)
        );
        // `p || q`: the side where `p` holds jumps with `p` on the stack.
        let or = well_sorted(pool.or(p, q));
        assert_eq!(
            merged_word(&mut pool, p, p_word, q_word),
            Word::from_bool(&mut pool, or)
        );
    }

    /// `!(t & 2^bit == 0)`, as solc tests one bit of TickMath's `absTick`.
    fn bit_set(pool: &mut ExprPool, t: ExprId, mask: u64) -> ExprId {
        let mask = pool.word(U256::from(mask));
        let masked = well_sorted(pool.bin(BinOp::And, t, mask));
        let zero = pool.word(U256::ZERO);
        let clear = well_sorted(pool.eq(masked, zero));
        well_sorted(pool.not(clear))
    }

    /// `(word * factor) >> 128`, one TickMath step.
    fn scaled(pool: &mut ExprPool, word: ExprId, factor: ExprId) -> ExprId {
        let product = well_sorted(pool.bin(BinOp::Mul, word, factor));
        let by = pool.word(U256::from(128u8));
        well_sorted(pool.bin(BinOp::Shr, by, product))
    }

    #[test]
    fn a_bit_test_choosing_a_word_or_its_scaled_value_is_an_exponent_step() {
        let mut pool = ExprPool::new();
        let t = pool.fresh_var("t", Sort::BitVec(Width::WORD));
        let price = pool.fresh_var("price", Sort::BitVec(Width::WORD));
        let factor = pool.word(U256::from(0xfff9_7272_373d_4132_u64));
        let taken = bit_set(&mut pool, t, 2);
        let step = scaled(&mut pool, price, factor);
        let (word, other) = (Word::Symbolic(step), Word::Symbolic(price));
        assert!(exponent_step(&pool, taken, word, other));
        assert!(exponent_step(&pool, taken, other, word));
        let Node::Not(clear) = *pool.node(taken) else {
            panic!("{:?}", pool.node(taken));
        };
        assert!(exponent_step(&pool, clear, word, other));
    }

    #[test]
    fn near_misses_of_an_exponent_step_are_not_one() {
        let mut pool = ExprPool::new();
        let t = pool.fresh_var("t", Sort::BitVec(Width::WORD));
        let price = pool.fresh_var("price", Sort::BitVec(Width::WORD));
        let unknown = pool.fresh_var("unknown", Sort::BitVec(Width::WORD));
        let factor = pool.word(U256::from(0xfff9_7272_373d_4132_u64));
        let one_bit = bit_set(&mut pool, t, 2);
        let step = scaled(&mut pool, price, factor);
        let (word, other) = (Word::Symbolic(step), Word::Symbolic(price));
        // A mask of two bits, and a comparison that isn't a bit test.
        let two_bits = bit_set(&mut pool, t, 3);
        assert!(!exponent_step(&pool, two_bits, word, other));
        let below = well_sorted(pool.ult(t, factor));
        assert!(!exponent_step(&pool, below, word, other));
        // A product of two unknowns, and a word not built from the other.
        let by_unknown = scaled(&mut pool, price, unknown);
        assert!(!exponent_step(
            &pool,
            one_bit,
            Word::Symbolic(by_unknown),
            other
        ));
        let elsewhere = scaled(&mut pool, unknown, factor);
        assert!(!exponent_step(
            &pool,
            one_bit,
            Word::Symbolic(elsewhere),
            other
        ));
        // A constant side.
        assert!(!exponent_step(
            &pool,
            one_bit,
            word,
            Word::Concrete(U256::from(1u8))
        ));
    }

    #[test]
    fn a_bit_test_choosing_constants_or_choices_of_them_is_an_exponent_step() {
        let mut pool = ExprPool::new();
        let t = pool.fresh_var("t", Sort::BitVec(Width::WORD));
        let unknown = pool.fresh_var("unknown", Sort::BitVec(Width::WORD));
        let first = bit_set(&mut pool, t, 1);
        let second = bit_set(&mut pool, t, 2);
        let (one, other) = (U256::from(1u8) << 128, U256::from(0xfffc_b933_u64) << 96);
        let constants = (Word::Concrete(one), Word::Concrete(other));
        assert!(exponent_step(&pool, first, constants.0, constants.1));
        let (high, low) = (pool.word(one), pool.word(other));
        let choice = well_sorted(pool.ite(first, high, low));
        let (seven, nine) = (
            pool.word(U256::from(7u8) << 120),
            pool.word(U256::from(9u8) << 120),
        );
        let scaled_choice = well_sorted(pool.ite(first, seven, nine));
        assert!(exponent_step(
            &pool,
            second,
            Word::Symbolic(scaled_choice),
            Word::Symbolic(choice)
        ));
        // A choice with an unknown leaf, and a condition that isn't a bit test.
        let open = well_sorted(pool.ite(first, high, unknown));
        assert!(!exponent_step(
            &pool,
            second,
            Word::Symbolic(open),
            Word::Symbolic(choice)
        ));
        let below = well_sorted(pool.ult(t, high));
        assert!(!exponent_step(&pool, below, constants.0, constants.1));
        // Small constants, as an index chosen by a bit.
        let small = (
            Word::Concrete(U256::from(1u8)),
            Word::Concrete(U256::from(2u8)),
        );
        assert!(!exponent_step(&pool, first, small.0, small.1));
        let (three, small_seven) = (pool.word(U256::from(3u8)), pool.word(U256::from(7u8)));
        let index = well_sorted(pool.ite(first, three, small_seven));
        assert!(
            matches!(pool.node(index), Node::Ite(..)),
            "{:?}",
            pool.node(index)
        );
        assert!(!exponent_step(
            &pool,
            second,
            Word::Symbolic(index),
            small.1
        ));
        let swapped = well_sorted(pool.ite(first, small_seven, three));
        assert!(!exponent_step(
            &pool,
            second,
            Word::Symbolic(index),
            Word::Symbolic(swapped)
        ));
    }

    #[test]
    fn exponent_steps_merge_up_to_their_cap() {
        let mut pool = ExprPool::new();
        let t = pool.fresh_var("t", Sort::BitVec(Width::WORD));
        let mut price = pool.fresh_var("price", Sort::BitVec(Width::WORD));
        let factor = pool.word(U256::from(0xfff9_7272_373d_4132_u64));
        for bit in 0..EXPONENT_STEPS {
            let taken = bit_set(&mut pool, t, 1 << bit);
            let step = scaled(&mut pool, price, factor);
            assert!(
                exponent_step(&pool, taken, Word::Symbolic(step), Word::Symbolic(price)),
                "step {bit}"
            );
            price = well_sorted(pool.ite(taken, step, price));
        }
        let taken = bit_set(&mut pool, t, 1 << EXPONENT_STEPS);
        let step = scaled(&mut pool, price, factor);
        assert!(!exponent_step(
            &pool,
            taken,
            Word::Symbolic(step),
            Word::Symbolic(price)
        ));
    }

    #[test]
    fn a_selector_enters_only_when_all_four_bytes_match() {
        let mut pool = ExprPool::new();
        let selectors = [[0xb6, 0x01, 0x50, 0x11], [0x0a, 0x92, 0x54, 0xe4]];
        let mut enters = |input: &[u8]| {
            let input: Vec<Byte> = input.iter().copied().map(Byte::Concrete).collect();
            let entered = harness_entry(&mut pool, &input, &selectors)?;
            pool.bool_value(entered)
        };
        assert_eq!(enters(&[0xb6, 0x01, 0x50, 0x11, 0x00]), Some(true));
        assert_eq!(enters(&[0x0a, 0x92, 0x54, 0xe4]), Some(true));
        // One byte off of either selector, and too short to hold one.
        assert_eq!(enters(&[0xb6, 0x01, 0x50, 0x12]), Some(false));
        assert_eq!(enters(&[0x0b, 0x92, 0x54, 0xe4]), Some(false));
        assert_eq!(enters(&[0xb6, 0x01, 0x50]), None);
        let byte = pool.var("b", Sort::BitVec(Width::BYTE)).unwrap();
        let input = [
            Byte::Symbolic(byte),
            Byte::Concrete(0x01),
            Byte::Concrete(0x50),
            Byte::Concrete(0x11),
        ];
        let entered = harness_entry(&mut pool, &input, &selectors).unwrap();
        assert_eq!(pool.bool_value(entered), None);
    }
}
