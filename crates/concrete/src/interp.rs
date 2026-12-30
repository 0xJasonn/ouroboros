//! The interpreter: [`Interp::transact`] runs the frames of one transaction on an explicit
//! frame stack, and `run` is the loop over one frame, which ends at a halt or hands a call
//! back to `transact`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

use alloy_primitives::{Address, B256, U256, keccak256};
use ouroboros_evm::Hardfork;
use ouroboros_evm::cheats::{
    self, Assertion, BlockCheat, Cheat, DelegationArg, Draw, Filters, Fresh, Kevm, Reason, Route,
    Signer, StateSnapshot,
};
use ouroboros_evm::forge_env::{CHEATCODES, CHEATCODES_CODE_HASH, CONSOLE, CREATE2_DEPLOYER, SVM};
use ouroboros_evm::{HISTORY, HISTORY_CODE};
use ouroboros_evm::{OVERRUN, block_hash_preimage, cheat_args_overrun, in_block_hash_window};
use ouroboros_expr::precompile::{self, Called};
use ouroboros_expr::{ArrayValue, evm as arith};

use crate::calls::ExpectedCalls;
use crate::code::{
    Heights, Inst, NO_TRANSLATION, NONE, Op, PAD, STACK_LIMIT, TARGET, Translation, heights,
    jump_gas,
};
use crate::emit::Emits;
use crate::expect::{End, Expects, Filter, Status};
use crate::gas::{SStoreGas, Schedule};
use crate::hook::{Hook, Hooks};
use crate::mock::Mocks;
use crate::origin::Cmp;
use crate::record::{LogMark, Records};
use crate::storage::{Access, Generated, StorageCheats, Symbolic};
use crate::word::{self, eq, flag, is_zero};
use crate::world::SStore;
use crate::{
    Block, Code, Config, Divergence, Executing, Halt, Log, Outcome, PathValue, Recorder, Rejected,
    Semantics, To, Tx, TxLists, Unsupported, World, selector,
};

/// The deepest frame a call may start: the transaction's own frame is depth 0, so 1025
/// frames can run (evm2's `CALL_DEPTH_LIMIT`, checked as `depth > limit`).
const DEPTH_LIMIT: usize = 1024;
/// The most bytes `vm.randomBytes` draws in a campaign.
const MAX_RANDOM_BYTES: usize = 1 << 16;

// Gas every fork charges alike, as evm2's `GasParams` has it; what forks change is in
// `gas::Schedule`.
/// A transaction's base cost.
const TX_BASE: u64 = 21_000;
/// Gas per calldata token: a zero byte is one token, any other byte four (from Istanbul,
/// seventeen before).
const TX_TOKEN: u64 = 4;
/// EIP-7623 (Prague): what a transaction pays at least, per calldata token.
const TX_FLOOR_TOKEN: u64 = 10;
/// EIP-7825 (Osaka): the most gas a transaction may have.
const TX_GAS_CAP: u64 = 1 << 24;
/// EIP-2930: what an access list adds to the intrinsic gas, per account and per slot.
const ACCESS_LIST_ACCOUNT: u64 = 2_400;
const ACCESS_LIST_SLOT: u64 = 1_900;
/// EIP-4844: the blob gas a blob costs.
const BLOB_GAS: u64 = 1 << 17;
/// EIP-7702 (Prague): an authorization's intrinsic gas, and what comes back for an authority
/// that exists.
const AUTHORIZATION: u64 = 25_000;
const AUTHORIZATION_REFUND: u64 = 12_500;
/// What reading a warm account costs: a call pays it for the code its target delegates to
/// (EIP-7702), on top of the target's own access.
const WARM_READ: u64 = 100;
/// EIP-2200: `SSTORE` fails with this much gas left or less (the call stipend).
const SSTORE_SENTRY: i64 = 2_300;
const CALL_VALUE: u64 = 9_000;
const NEW_ACCOUNT: u64 = 25_000;
const CALL_STIPEND: u64 = 2_300;
const COPY_WORD: u64 = 3;
const KECCAK_WORD: u64 = 6;
const LOG_TOPIC: u64 = 375;
const LOG_BYTE: u64 = 8;
/// `CREATE`'s cost.
const CREATE: u64 = 32_000;
/// EIP-3860 (Shanghai): gas per word of initcode, for `CREATE`, `CREATE2` and create
/// transactions.
const INITCODE_WORD: u64 = 2;
/// Gas per byte of code a create deploys.
const CODE_DEPOSIT: u64 = 200;

pub struct Interp<'a, R> {
    pub world: World,
    pub block: Block,
    /// The cheats' state that lasts from one transaction to the next.
    carried: Carried,
    pub config: Config,
    pub rec: R,
    /// The logs of the last transaction.
    pub logs: Vec<Log>,
    /// The gas the last transaction paid for, after its refund and calldata floor.
    pub gas_used: u64,
    /// The codes of the panics that frames below the last transaction's own reverted with,
    /// in the order they ended, whatever an expectation made of them.
    pub nested_panics: Vec<U256>,
    /// The account whose code first ran out of gas in any transaction this interpreter ran:
    /// the replay's sign that gas, which the symbolic engine doesn't charge,
    /// changed what ran. A precompile that runs out of gas isn't one: the engine models it.
    pub out_of_gas: Option<Address>,
    /// Whether the first prank made since this was last cleared lasts until `stopPrank`, as
    /// `startPrank`'s does; `None` if none was.
    pub first_prank_persistent: Option<bool>,
    /// The refund the last transaction got.
    pub gas_refunded: u64,
    empty: Rc<Code>,
    origin: Address,
    gas_price: U256,
    jumps: u64,
    /// The transaction's refund counter so far, which can drop below a frame's start.
    refund: i64,
    /// What the transaction's authorizations refund, which a failed call keeps (EIP-7702).
    authorization_refund: u64,
    /// The transaction's blob hashes as words, which `BLOBHASH` reads.
    blob_hashes: Vec<U256>,
    /// Buffers of frames that ended, reused by the next ones.
    stacks: Vec<Box<Words>>,
    memories: Vec<Vec<u8>>,
    /// The frame stack, kept between transactions so that it isn't allocated for each.
    frames: Vec<Frame>,
    /// The pending `expectRevert` and `assumeNoRevert`.
    expects: Expects,
    /// The call [`Config::isolate`] runs as a transaction of its own, while it runs.
    isolated: Option<Isolated>,
    /// The cheats in forge's `Vm` that the cheat table doesn't hold, run on concrete
    /// arguments: the engine's `Host::cheat`, such as the env cheats. `None` runs none.
    pub host: Option<Rc<HostCheat<'a>>>,
    /// The values of the path a counterexample came from, for the cheats that take one, in
    /// the order the path asked; `None` leaves those cheats unsupported.
    pub path_values: Option<VecDeque<PathValue>>,
    /// The values the path's `setArbitraryStorage` marks generated, which a replay looks up
    /// by account, slot and mark rather than taking in order.
    pub arbitrary_values: Generated,
    /// What a storage hook's callback runs without while it runs, as forge sets it aside.
    suspended: Option<Box<Suspended>>,
    /// The data of a callback that failed, with which the frame that accessed storage
    /// reverts.
    hook_reverted: Option<Vec<u8>>,
    /// The creation code `getCode` and `deployCode` take for an artifact name. `None`, or a
    /// name it doesn't know, leaves them unsupported.
    pub artifacts: Option<Rc<ArtifactCode<'a>>>,
    /// The create a `deployCode` asked for, which [`Interp::enter`] starts.
    deploy: Option<Create>,
    /// The calldata of the call an `executeFromHere` makes, which [`Interp::enter`] starts.
    execute: Option<Vec<u8>>,
}

/// The bytes of the dynamic `bytes` argument at head position `index` of `args`, which
/// [`cheat_args_overrun`] has checked fit.
fn dynamic(args: &[u8], index: usize) -> &[u8] {
    sequence(args, index, 1)
}

/// The items of the `bytes[]` argument at head position `index` of `args`.
fn bytes_items(args: &[u8], index: usize) -> Vec<Vec<u8>> {
    let word = |at: usize| {
        args.get(at..at.saturating_add(32)).map_or(0, |bytes| {
            usize::try_from(U256::from_be_slice(bytes)).unwrap_or(usize::MAX)
        })
    };
    let offset = word(32 * index);
    let items = args.get(offset.saturating_add(32)..).unwrap_or_default();
    // Each item takes a word of offsets at least.
    let n = word(offset).min(items.len() / 32);
    (0..n).map(|item| dynamic(items, item).to_vec()).collect()
}

/// The bytes of the dynamic argument at head position `index` of `args`: a `bytes`, a
/// `string` or an array, `element` bytes per item.
fn sequence(args: &[u8], index: usize, element: usize) -> &[u8] {
    let word = |at: usize| {
        args.get(at..at + 32).map_or(0, |bytes| {
            usize::try_from(U256::from_be_slice(bytes)).unwrap_or(usize::MAX)
        })
    };
    let offset = word(32 * index);
    let len = word(offset).saturating_mul(element);
    offset
        .checked_add(32)
        .and_then(|start| args.get(start..start.checked_add(len)?))
        .unwrap_or_default()
}

/// The encoding at the offset in head position `index` of `args`: a dynamic tuple's, or an
/// array's from its length on.
fn tail(args: &[u8], index: usize) -> &[u8] {
    let offset = args
        .get(32 * index..32 * index + 32)
        .map_or(usize::MAX, |bytes| {
            usize::try_from(U256::from_be_slice(bytes)).unwrap_or(usize::MAX)
        });
    args.get(offset..).unwrap_or_default()
}

/// `assumeNoRevert`'s `PotentialRevert`, an `(address,bool,bytes)` encoded in `tuple`.
fn potential_revert(tuple: &[u8]) -> Filter {
    let word = |i: usize| U256::from_be_slice(tuple.get(32 * i..32 * i + 32).unwrap_or_default());
    let reverter = address_of(word(0));
    Filter {
        reverter: (!reverter.is_zero()).then_some(reverter),
        partial: !word(1).is_zero(),
        data: dynamic(tuple, 2).to_vec(),
    }
}

/// What [`Interp::host`] runs: the data a cheat returns, or reverts with, or `None` if the
/// host doesn't run it.
pub type HostCheat<'a> = dyn Fn([u8; 4], &[u8]) -> Option<Result<Vec<u8>, Vec<u8>>> + 'a;

/// What [`Interp::artifacts`] runs: an artifact's creation code by the name forge's
/// `getCode` and `deployCode` take, or `None` if there is no such artifact.
pub type ArtifactCode<'a> = dyn Fn(&str) -> Option<Vec<u8>> + 'a;

/// What the cheats leave from one transaction to the next besides the world and the block:
/// pranks, mocks, snapshots, recordings, hooks, labels and the like. A fuzzer that keeps a
/// state keeps this with it ([`Interp::carried`], [`Interp::resume`]).
#[derive(Clone, PartialEq)]
pub struct Carried {
    /// The pranks in force, each at the depth that made it, as forge 1.9 keeps them: kept from
    /// one transaction to the next, so a prank `setUp` made applies in the test.
    pranks: BTreeMap<usize, Prank>,
    /// The `snapshotState`s not deleted, by ID, which forge keeps from one transaction to the
    /// next, and the next ID, which never goes back.
    snapshots: BTreeMap<u64, Snapshot>,
    next_snapshot: u64,
    /// How many words `vm.random*` drew in a campaign.
    drawn: u64,
    /// What `record` and `recordLogs` recorded.
    records: Records,
    /// The mocks the cheats made, which forge keeps from one transaction to the next.
    mocks: Mocks,
    /// The pending `expectEmit`s.
    emits: Emits,
    calls: ExpectedCalls,
    /// Symbolic and arbitrary storage, which no revert undoes.
    storage_cheats: StorageCheats,
    /// The addresses `vm.label` named, which no revert undoes, as the engine keeps them:
    /// the actors an invariant run sends from beside its default senders.
    labels: BTreeSet<Address>,
    hooks: Hooks,
    /// The hashes `setBlockhash` gave blocks, which `BLOCKHASH` reads within its window: kept
    /// outside the world, as forge keeps them in its database, so a failed frame doesn't undo
    /// them.
    block_hashes: BTreeMap<u64, U256>,
    /// What `vm.fee` set, which forge has `BASEFEE` read even inside a call `isolate` runs,
    /// where the block's base fee is zero.
    basefee_override: Option<U256>,
    /// The nonce of each authority's last attached EIP-7702 delegation, which forge keeps for
    /// the test outside a broadcast and no revert undoes.
    delegations: BTreeMap<Address, u64>,
    /// What `blobhashes` set `BLOBHASH` to read, which no revert undoes and `revertTo` puts
    /// back as it was.
    blob_hashes: Option<Vec<U256>>,
    /// Whether a revert to a state snapshot found ds-test's `failed` flag set, which fails
    /// the test though the revert clears the flag. No later revert or transaction unsets it.
    snapshot_failure: bool,
}

/// A `snapshotState`, as forge 1.9's backend keeps it: the world and the block, with the
/// cheats' base fee and block hashes, as they were then.
#[derive(Clone)]
struct Snapshot {
    world: World,
    block: Block,
    basefee_override: Option<U256>,
    block_hashes: BTreeMap<u64, U256>,
    blob_hashes: Option<Vec<U256>>,
    /// Taken in a call `isolate` runs as a transaction of its own.
    isolated: bool,
    /// How many takes hold its ID, which a delete lets go one at a time: always one but
    /// under [`Semantics::Engine`], whose IDs repeat.
    holds: u32,
    /// The symbolic accounts then, whose slot values are the world's.
    symbolic: Symbolic,
}

/// Two with the same ID, as [`Carried`] compares them: what one took never changes, only how
/// many hold it.
impl PartialEq for Snapshot {
    fn eq(&self, other: &Self) -> bool {
        self.holds == other.holds
    }
}

/// A `prank` or `startPrank`, as forge 1.9's `Prank`.
#[derive(Clone, Copy, PartialEq)]
struct Prank {
    /// The contract that made it, whose calls and creates it changes.
    setter: Address,
    /// `tx.origin` when it was made, which the end of each call at its depth puts back.
    origin_before: Address,
    sender: Address,
    origin: Option<Address>,
    depth: usize,
    /// `startPrank`, which lasts until `stopPrank`; `prank` ends with the next call.
    persistent: bool,
    /// A `DELEGATECALL` runs in `sender`'s account, from it.
    delegate: bool,
    /// Whether a call or create got it, which another prank at its depth requires.
    used: bool,
}

/// A call or create from the transaction's own frame that forge's `isolate` runs as a
/// transaction of its own, as its `transact_inner` does.
struct Isolated {
    /// The gas the call or create gave, from which the caller pays the inner transaction's.
    given: u64,
    /// The inner transaction's gas limit: `given` and its intrinsic gas, at most the block's.
    limit: u64,
    /// The inner transaction's calldata floor (EIP-7623).
    floor: u64,
    /// The caller's refund counter.
    refund: i64,
    /// The block's base fee and the transaction's gas price, both zero inside.
    basefee: U256,
    gas_price: U256,
}

/// A frame's stack: `height` of these are in use.
type Words = [U256; STACK_LIMIT];

struct Frame {
    code: Rc<Code>,
    index: usize,
    stack: Box<Words>,
    height: usize,
    memory: Vec<u8>,
    return_data: Vec<u8>,
    /// The account whose storage and balance the code acts on.
    address: Address,
    /// The index of `address` in the world's accounts. No revert while the frame runs
    /// removes that account, so the index stays valid: it exists before the frame's
    /// snapshot, since it holds the code that runs or is the caller's, or a create made it
    /// after the snapshot, which only the frame's own end reverts to.
    account: usize,
    /// The account whose code runs: `address`, except under `DELEGATECALL` and `CALLCODE`.
    code_address: Address,
    caller: Address,
    value: U256,
    input: Vec<u8>,
    is_static: bool,
    /// Where in the caller's memory the output goes: offset and size.
    out: (usize, usize),
    /// The world's snapshot when the call began, restored if it fails.
    snapshot: usize,
    logs: usize,
    /// Where `recordLogs`'s logs stood when the call began, taken back to if it fails.
    recorded: LogMark,
    /// Gas left. In `fast` it can be below zero by up to the static gas a segment charged ahead
    /// for its rest, which evm2 hasn't spent yet: evm2's remaining gas is this plus that.
    gas: i64,
    /// The refund counter when the call began, restored if it fails.
    refund: i64,
    /// Runs initcode: when it halts, the code it returns is deployed at `address`.
    create: bool,
    /// A create's by `CREATE2`.
    create2: bool,
    /// The first frame of the call [`Interp::isolated`] describes.
    isolated: bool,
    /// Runs the create a `deployCode` made, whose end the cheat call returns to where in
    /// the caller's memory its output goes.
    deploy: Option<(usize, usize)>,
    /// Runs the call an `executeFromHere` made, which isn't one of forge's: its caller gets
    /// an empty success whatever it does, and its end leaves pranks as they are.
    execute: bool,
    /// Runs a storage hook's callback, which isn't one of forge's calls either: its caller
    /// gets back its gas and refund and keeps its return data, and reverts with the
    /// callback's data if it fails.
    hook: bool,
}

/// The cheat state a storage hook's callback runs without, to put back after.
struct Suspended {
    expects: Expects,
    emits: Emits,
    calls: ExpectedCalls,
    mocks: Mocks,
    records: Records,
}

#[derive(Clone, Copy)]
enum Kind {
    Call,
    CallCode,
    DelegateCall,
    StaticCall,
}

struct Call {
    kind: Kind,
    to: Address,
    value: U256,
    input: Vec<u8>,
    out: (usize, usize),
    /// What the callee gets, with the stipend.
    gas: u64,
}

/// A `CREATE` or `CREATE2` past its own checks and gas.
struct Create {
    value: U256,
    init: Vec<u8>,
    /// `CREATE2`'s salt.
    salt: Option<U256>,
    /// What the initcode gets.
    gas: u64,
    /// A `deployCode`'s: [`Frame::deploy`].
    deploy: Option<(usize, usize)>,
}

/// Why a cheat or a call ends the transaction instead of returning.
enum Stop {
    Unsupported(Unsupported),
    /// [`Outcome::AssertionFailed`].
    AssertionFailed,
    /// [`Outcome::AssumedAway`].
    AssumedAway,
    /// [`Outcome::Diverged`].
    Diverged(Divergence),
}

impl From<Unsupported> for Stop {
    fn from(what: Unsupported) -> Self {
        Self::Unsupported(what)
    }
}

enum Exit {
    Halt(Halt),
    Call(Call),
    Create(Create),
    Diverged(Divergence),
    JumpLimit,
    /// After a hooked storage access: the callback to start, the frame at the next
    /// instruction.
    Hook(Hook),
    /// The careful loop's jump made the code worth translating: the frame goes on in the
    /// fast loop at the jump's target. Through the driver, not a call from the careful loop,
    /// so a frame that keeps falling back doesn't nest loops.
    Fast,
}

/// The selector of Solidity's `Panic(uint256)`.
const PANIC: [u8; 4] = [0x4e, 0x48, 0x7b, 0x71];

/// ds-test's `failed` slot in the cheat account.
fn ds_test_failed() -> U256 {
    let mut slot = [0u8; 32];
    slot[..6].copy_from_slice(b"failed");
    U256::from_be_bytes(slot)
}

fn word_of(address: Address) -> U256 {
    U256::from_be_bytes(address.into_word().0)
}

fn address_of(word: U256) -> Address {
    Address::from_word(B256::from(word.to_be_bytes::<32>()))
}

/// The words `n` bytes take.
fn words(n: usize) -> u64 {
    (n as u64).div_ceil(32)
}

/// What `words` words of memory cost (evm2's `GasParams::memory_cost`).
fn memory_gas(words: u64) -> u64 {
    words
        .saturating_mul(3)
        .saturating_add(words.saturating_mul(words) / 512)
}

/// `EXP`'s cost for the bytes of `exponent`, at `per_byte` a byte.
fn exp_gas(exponent: U256, per_byte: u64) -> u64 {
    per_byte * exponent.byte_len() as u64
}

/// What an `SSTORE` of `new` adds to its static gas (evm2's `GasParams::sstore_dynamic_gas`):
/// before EIP-2200 by the present value alone.
fn sstore_gas(s: SStore, new: U256, gas: &SStoreGas) -> u64 {
    if !gas.net {
        return if is_zero(s.present) && !is_zero(new) {
            gas.set
        } else {
            gas.reset
        };
    }
    let cold = if s.cold { gas.cold } else { 0 };
    let write = if !eq(new, s.present) && eq(s.original, s.present) {
        if is_zero(s.original) {
            gas.set
        } else {
            gas.reset
        }
    } else {
        0
    };
    cold + write
}

/// What an `SSTORE` of `new` adds to the refund counter (evm2's `GasParams::sstore_refund`):
/// before EIP-2200 only clearing a slot earns one.
fn sstore_refund(s: SStore, new: U256, gas: &SStoreGas) -> i64 {
    let SStore {
        original, present, ..
    } = s;
    let clears = gas.clears;
    if !gas.net {
        return if !is_zero(present) && is_zero(new) {
            clears
        } else {
            0
        };
    }
    if eq(new, present) {
        return 0;
    }
    if eq(original, present) && is_zero(new) {
        return clears;
    }
    let mut refund = 0;
    if !is_zero(original) {
        if is_zero(present) {
            refund -= clears;
        } else if is_zero(new) {
            refund += clears;
        }
    }
    if eq(original, new) {
        refund += if is_zero(original) {
            gas.set.cast_signed()
        } else {
            gas.reset.cast_signed()
        };
    }
    refund
}

/// A transaction's intrinsic gas, and what EIP-7623 makes it pay at least (0 before Prague).
/// A create also pays for making the account (from Homestead) and, from Shanghai, for its
/// initcode.
fn intrinsic_gas(input: &[u8], fork: Hardfork, create: bool) -> (u64, u64) {
    let schedule = Schedule::of(fork);
    // Counted in byte-wide lanes, at most 255 bytes at a time so that none overflows: counted
    // into `usize` lanes, the loop took 2 bytes per step.
    let zeros: u64 = input
        .chunks(255)
        .map(|chunk| u64::from(chunk.iter().fold(0u8, |n, &b| n + u8::from(b == 0))))
        .sum();
    let tokens = zeros + (input.len() as u64 - zeros) * schedule.nonzero_tokens;
    let floor = if fork >= Hardfork::Prague {
        TX_BASE + TX_FLOOR_TOKEN * tokens
    } else {
        0
    };
    let mut gas = TX_BASE + TX_TOKEN * tokens;
    if create {
        gas += schedule.create_tx;
        if fork >= Hardfork::Shanghai {
            gas += INITCODE_WORD * words(input.len());
        }
    }
    (gas, floor)
}

/// What a typed transaction's lists add to its intrinsic gas.
fn list_gas(lists: &TxLists) -> u64 {
    let slots: usize = lists.access_list.iter().map(|(_, slots)| slots.len()).sum();
    ACCESS_LIST_ACCOUNT * lists.access_list.len() as u64
        + ACCESS_LIST_SLOT * slots as u64
        + AUTHORIZATION * lists.authorizations.len() as u64
}

/// The blob gas a transaction's blobs cost.
fn blob_gas(lists: &TxLists) -> u64 {
    BLOB_GAS * lists.blob_hashes.len() as u64
}

/// `gas` at `price` per unit, if it fits: in `u128` when the price fits in one limb, where
/// ruint's multiply would work through all four.
fn fee(gas: u64, price: U256) -> Option<U256> {
    let [low, l1, l2, l3] = price.into_limbs();
    if (l1 | l2 | l3) == 0 {
        Some(U256::from(u128::from(gas) * u128::from(low)))
    } else {
        U256::from(gas).checked_mul(price)
    }
}

/// `offset` as an index, if it fits in one limb.
#[inline]
fn small(offset: U256) -> Option<usize> {
    let [low, l1, l2, l3] = offset.into_limbs();
    if (l1 | l2 | l3) == 0 {
        usize::try_from(low).ok()
    } else {
        None
    }
}

/// Fills `dst` from `src` at `from`, with zeros past the end of `src`.
fn copy_padded(dst: &mut [u8], src: &[u8], from: U256) {
    let start = usize::try_from(from).ok().filter(|&at| at < src.len());
    let available = start.map_or(&[][..], |at| src.get(at..).unwrap_or_default());
    let n = available.len().min(dst.len());
    let (copied, zeroed) = dst.split_at_mut(n);
    copied.copy_from_slice(available.get(..n).unwrap_or_default());
    zeroed.fill(0);
}

fn words_buffer() -> Box<Words> {
    vec![U256::ZERO; STACK_LIMIT]
        .into_boxed_slice()
        .try_into()
        .unwrap_or_else(|_| unreachable!("the length is the limit"))
}

/// Stack slot `at`; callers keep `at` below the limit, and the `%` lets the compiler see it.
#[inline]
fn peek(stack: &Words, at: usize) -> U256 {
    stack.get(at % STACK_LIMIT).copied().unwrap_or_default()
}

#[inline]
fn poke(stack: &mut Words, at: usize, value: U256) {
    if let Some(slot) = stack.get_mut(at % STACK_LIMIT) {
        *slot = value;
    }
}

/// The jumps a `JUMP` or `JUMPI` stands for: in `fast`, those its trace folded and itself.
fn dynamic_jumps(careful: bool, inst: Inst) -> u64 {
    if careful { 1 } else { u64::from(inst.arg) }
}

/// The halt for `op` at stack `height` outside its heights: evm2 checks a static call
/// before the stack for `LOG` and the creates (`log_common`, `create_with`), and the stack
/// first for everything else, `SSTORE`, `TSTORE`, `SELFDESTRUCT` and a `CALL` sending value
/// included (their operands pop in the instruction's preamble, and `call_inner` pops all
/// seven before its check). Its caller sees only that the frame failed with all its gas.
#[cold]
fn stack_halt(op: Op, height: usize, need: usize, is_static: bool) -> Halt {
    if is_static && matches!(op, Op::Log | Op::Create | Op::Create2) {
        Halt::StateChangeInStaticCall
    } else if height < need {
        Halt::StackUnderflow
    } else {
        Halt::StackOverflow
    }
}

/// The address a create that reverts as expected returns, as forge gives it.
const EXPECTED_REVERT_ADDRESS: U256 = U256::from_limbs([1, 0, 0, 0]);

/// `data` ABI-encoded as `bytes`.
fn abi_bytes(data: &[u8]) -> Vec<u8> {
    let mut encoded = U256::from(32u8).to_be_bytes::<32>().to_vec();
    encoded.extend(U256::from(data.len()).to_be_bytes::<32>());
    encoded.extend_from_slice(data);
    encoded.resize(64 + data.len().div_ceil(32) * 32, 0);
    encoded
}

/// Gives `caller` the end of a call that ran no frame of its own, with `left` gas back: its
/// output, copied to `out` in memory, and its flag.
fn write_back(caller: &mut Frame, out: (usize, usize), end: End, left: u64) {
    let n = end.output.len().min(out.1);
    slice_mut(&mut caller.memory, (out.0, n))
        .copy_from_slice(end.output.get(..n).unwrap_or_default());
    caller.return_data = end.output;
    caller.push(flag(end.status.is_ok()));
    caller.gas += left.cast_signed();
}

fn slice(memory: &[u8], (offset, size): (usize, usize)) -> &[u8] {
    memory.get(offset..offset + size).unwrap_or_default()
}

fn slice_mut(memory: &mut [u8], (offset, size): (usize, usize)) -> &mut [u8] {
    memory.get_mut(offset..offset + size).unwrap_or_default()
}

impl<'a, R> Interp<'a, R> {
    /// The same interpreter with `rec` as its recorder, and the one it had: to rerun a call
    /// under another recorder, with the cheats' state a campaign carries.
    pub fn with_recorder<S>(self, rec: S) -> (Interp<'a, S>, R) {
        let Self {
            world,
            block,
            carried,
            config,
            rec: had,
            logs,
            gas_used,
            nested_panics,
            out_of_gas,
            first_prank_persistent,
            gas_refunded,
            empty,
            origin,
            gas_price,
            jumps,
            refund,
            authorization_refund,
            blob_hashes,
            stacks,
            memories,
            frames,
            expects,
            isolated,
            host,
            path_values,
            arbitrary_values,
            suspended,
            hook_reverted,
            artifacts,
            deploy,
            execute,
        } = self;
        let interp = Interp {
            world,
            block,
            carried,
            config,
            rec,
            logs,
            gas_used,
            nested_panics,
            out_of_gas,
            first_prank_persistent,
            gas_refunded,
            empty,
            origin,
            gas_price,
            jumps,
            refund,
            authorization_refund,
            blob_hashes,
            stacks,
            memories,
            frames,
            expects,
            isolated,
            host,
            path_values,
            arbitrary_values,
            suspended,
            hook_reverted,
            artifacts,
            deploy,
            execute,
        };
        (interp, had)
    }
}

impl<R: Recorder> Interp<'_, R> {
    pub fn new(world: World, block: Block, config: Config, rec: R) -> Self {
        Self {
            world,
            block,
            config,
            carried: Carried {
                pranks: BTreeMap::new(),
                snapshots: BTreeMap::new(),
                next_snapshot: 0,
                drawn: 0,
                records: Records::default(),
                mocks: Mocks::default(),
                emits: Emits::default(),
                calls: ExpectedCalls::default(),
                storage_cheats: StorageCheats::default(),
                labels: BTreeSet::new(),
                hooks: Hooks::default(),
                block_hashes: BTreeMap::new(),
                basefee_override: None,
                delegations: BTreeMap::new(),
                blob_hashes: None,
                snapshot_failure: false,
            },
            rec,
            logs: Vec::new(),
            gas_used: 0,
            gas_refunded: 0,
            empty: Rc::new(Code::new(&[], config.hardfork)),
            origin: Address::ZERO,
            gas_price: U256::ZERO,
            jumps: 0,
            refund: 0,
            authorization_refund: 0,
            blob_hashes: Vec::new(),
            // The first frame's, made here so that executions don't pay for zeroing it.
            stacks: vec![words_buffer()],
            memories: Vec::new(),
            frames: Vec::new(),
            expects: Expects::default(),
            isolated: None,
            host: None,
            path_values: None,
            arbitrary_values: Generated::new(),
            nested_panics: Vec::new(),
            out_of_gas: None,
            first_prank_persistent: None,
            suspended: None,
            hook_reverted: None,
            artifacts: None,
            deploy: None,
            execute: None,
        }
    }

    /// A call from `caller` to the cheat address or svm's, `to`, with `input`: whether it
    /// succeeds and what it returns, decoded with the engine's table
    /// ([`ouroboros_evm::cheats`]), so the two agree on which cheat a call makes and on the
    /// calls forge reverts. A cheat this interpreter doesn't run is `Err`.
    fn cheat(
        &mut self,
        to: Address,
        (caller, is_static): (Address, bool),
        (input, at): (&[u8], Option<(Address, u32)>),
        depth: usize,
    ) -> Result<(bool, Vec<u8>), Stop> {
        let unsupported = || {
            Stop::Unsupported(if to == SVM {
                Unsupported::svm(input)
            } else {
                Unsupported::cheatcode(input)
            })
        };
        let selector = selector(input);
        let args = input.get(4..).unwrap_or_default();
        let cheat = match cheats::route(to, selector, input.len()) {
            Route::Cheat(cheat) => cheat,
            Route::Host => {
                let host = self.host.as_ref().ok_or_else(unsupported)?;
                return match host(selector, args) {
                    Some(Ok(data)) => Ok((true, data)),
                    Some(Err(data)) => Ok((false, data)),
                    None => Err(unsupported()),
                };
            }
            Route::Revert(message) => return Ok((false, cheats::cheatcode_error(&message))),
            Route::UnknownSvm => return Err(unsupported()),
        };
        if to == CHEATCODES && cheat_args_overrun(selector, args) {
            return Ok((false, cheats::cheatcode_error(OVERRUN)));
        }
        let word = |i: usize| {
            let bytes = args.get(32 * i..32 * i + 32).unwrap_or_default();
            U256::from_be_slice(bytes)
        };
        let address = |i: usize| Address::from_word(B256::from(word(i)));
        let done = Ok((true, Vec::new()));
        let returns = |value: U256| Ok((true, value.to_be_bytes::<32>().to_vec()));
        let refuse = |message: &str| Ok((false, cheats::cheatcode_error(message)));
        let engine = self.config.semantics == Semantics::Engine;
        let campaign = self.in_campaign();
        let fail = |holds: bool| match (holds, engine) {
            (true, _) => Ok((true, Vec::new())),
            (false, true) => Err(Stop::AssertionFailed),
            (false, false) => refuse(&cheats::assertion_failure(selector, args)),
        };
        match cheat {
            Cheat::Assume if engine && word(0).is_zero() => Err(Stop::AssumedAway),
            // forge's marker for an assumption that failed, which rejects the inputs.
            Cheat::Assume => Ok((
                !word(0).is_zero(),
                if word(0).is_zero() {
                    ouroboros_evm::expect::ASSUME.to_vec()
                } else {
                    Vec::new()
                },
            )),
            Cheat::ExpectEmit { flags, emitter } => {
                let mut checks = [true; 5];
                if flags {
                    for (index, check) in checks.iter_mut().skip(1).enumerate() {
                        *check = !word(index).is_zero();
                    }
                }
                let emitter = emitter.then(|| address(if flags { 4 } else { 0 }));
                self.carried.emits.expect(depth, checks, emitter);
                done
            }
            Cheat::ExpectCall {
                value,
                count,
                delegate,
            } => {
                let at = 1 + usize::from(value);
                let count = if count {
                    // forge's ABI decoding takes no count beyond a `uint64`.
                    Some(u64::try_from(word(at + 1)).map_err(|_| unsupported())?)
                } else {
                    None
                };
                let value = value.then(|| word(1));
                match self.carried.calls.expect_call(
                    address(0),
                    dynamic(args, at).to_vec(),
                    value,
                    delegate,
                    count,
                ) {
                    Ok(()) => done,
                    Err(message) => refuse(message),
                }
            }
            Cheat::ExpectCreate { create2 } => {
                self.carried
                    .calls
                    .expect_create(dynamic(args, 0).to_vec(), address(1), create2);
                done
            }
            Cheat::ExpectRevert(reason, reverter) => {
                let (expected, partial) = match reason {
                    Reason::Any => (None, false),
                    Reason::Bytes => (Some(dynamic(args, 0).to_vec()), false),
                    Reason::Selector | Reason::PartialSelector => (
                        Some(args.get(..4).unwrap_or_default().to_vec()),
                        reason == Reason::PartialSelector,
                    ),
                };
                // The reverter comes after the reason, if there is one.
                let reverter = reverter.then(|| address(usize::from(expected.is_some())));
                match self
                    .expects
                    .expect_revert(expected, partial, reverter, depth)
                {
                    Ok(()) => done,
                    Err(message) => refuse(&message),
                }
            }
            Cheat::AssumeNoRevert(filters) => {
                let filters = match filters {
                    Filters::None => Vec::new(),
                    Filters::One => vec![potential_revert(tail(args, 0))],
                    Filters::Many => {
                        let array = tail(args, 0);
                        let items = array.get(32..).unwrap_or_default();
                        let n = usize::try_from(U256::from_be_slice(
                            array.get(..32).unwrap_or_default(),
                        ))
                        .unwrap_or(usize::MAX)
                        .min(items.len() / 32);
                        (0..n).map(|i| potential_revert(tail(items, i))).collect()
                    }
                };
                match self.expects.assume_no_revert(filters, depth) {
                    Ok(()) => done,
                    Err(message) => refuse(message),
                }
            }
            // As forge 1.9, the sender's account is loaded, which warms it, before any refusal.
            Cheat::Prank {
                origin,
                persistent,
                delegate,
            } => {
                let name = cheats::prank_name(persistent);
                let sender = address(0);
                let id = self.load_account(sender);
                let delegate = delegate && !word(1 + usize::from(origin)).is_zero();
                let has_code = id
                    .and_then(|id| self.world.accounts.get_index(id))
                    .is_some_and(|(_, account)| !account.code.bytes().is_empty());
                if delegate && !has_code {
                    return refuse(&format!("vm.{name}: {}", cheats::PRANK_DELEGATE_FROM_EOA));
                }
                let current = self
                    .prank_at(depth)
                    .map(|current| (current.used, current.persistent));
                if let Some(message) = cheats::prank_refusal(current, persistent) {
                    return refuse(&format!("vm.{name}: {message}"));
                }
                let prank = Prank {
                    setter: caller,
                    origin_before: self.origin,
                    sender,
                    origin: origin.then(|| address(1)),
                    depth,
                    persistent,
                    delegate,
                    used: false,
                };
                self.first_prank_persistent.get_or_insert(persistent);
                self.carried.pranks.insert(depth, prank);
                done
            }
            Cheat::StopPrank => {
                self.carried.pranks.remove(&depth);
                done
            }
            // Reverting keeps the logs, the pranks and the calls in progress, as forge does.
            Cheat::StateSnapshot(snapshot) => {
                let id = u64::try_from(word(0)).ok();
                match snapshot {
                    StateSnapshot::Take => {
                        // The engine's IDs follow halmos's, from states compared as the
                        // replay can't, so they come from the path.
                        let id = if engine && !campaign {
                            u64::try_from(self.next_word(unsupported)?)
                                .map_err(|_| unsupported())?
                        } else {
                            let id = self.carried.next_snapshot;
                            self.carried.next_snapshot += 1;
                            id
                        };
                        let holds = self
                            .carried
                            .snapshots
                            .get(&id)
                            .map_or(0, |taken| taken.holds);
                        let taken = Snapshot {
                            world: self.world.clone(),
                            block: self.block.clone(),
                            basefee_override: self.carried.basefee_override,
                            block_hashes: self.carried.block_hashes.clone(),
                            blob_hashes: self.carried.blob_hashes.clone(),
                            isolated: self.isolated.is_some(),
                            holds: holds + 1,
                            symbolic: self.carried.storage_cheats.symbolic.clone(),
                        };
                        self.carried.snapshots.insert(id, taken);
                        returns(U256::from(id))
                    }
                    StateSnapshot::Revert { delete } => {
                        let Some((id, snapshot)) =
                            id.and_then(|id| Some((id, self.carried.snapshots.get(&id)?)))
                        else {
                            // Taken in an earlier transaction of a campaign, or deleted.
                            if campaign && id.is_some_and(|id| id < self.carried.next_snapshot) {
                                return Err(unsupported());
                            }
                            return returns(U256::ZERO);
                        };
                        // forge swaps its whole journal in then, which the checkpoints of the
                        // calls in progress, or of an isolated call's transaction, don't follow.
                        // The engine restores the world as it was at the take all the same,
                        // the isolated call's transient storage included: the caller's, which
                        // the call's end put back, is gone again.
                        if depth != 1
                            || (snapshot.isolated && self.config.semantics == Semantics::Forge)
                        {
                            return Err(unsupported());
                        }
                        let failed = self.world.find(CHEATCODES).and_then(|id| {
                            let (_, account) = self.world.accounts.get_index(id)?;
                            account.storage.get(&ds_test_failed()).copied()
                        });
                        self.carried.snapshot_failure |= failed.is_some_and(|flag| !flag.is_zero());
                        let running = self.world.transaction();
                        self.world = snapshot.world.clone();
                        if self.world.transaction() != running {
                            self.world.accept_earlier(running);
                        }
                        self.block = snapshot.block.clone();
                        self.carried.basefee_override = snapshot.basefee_override;
                        self.carried.storage_cheats.symbolic = snapshot.symbolic.clone();
                        self.carried.block_hashes.clone_from(&snapshot.block_hashes);
                        self.carried.blob_hashes.clone_from(&snapshot.blob_hashes);
                        if delete {
                            self.release(id);
                        }
                        returns(U256::from(1u8))
                    }
                    StateSnapshot::Delete => {
                        let deleted = id.is_some_and(|id| self.release(id));
                        // Taken in an earlier transaction of a campaign, or deleted already.
                        if !deleted
                            && campaign
                            && id.is_some_and(|id| id < self.carried.next_snapshot)
                        {
                            return Err(unsupported());
                        }
                        returns(U256::from(u8::from(deleted)))
                    }
                    StateSnapshot::DeleteAll => {
                        self.carried.snapshots.clear();
                        done
                    }
                }
            }
            Cheat::Record(cheat) => Ok((true, self.carried.records.cheat(cheat, address(0)))),
            Cheat::Mock {
                returns,
                value,
                selector,
                many,
                inject_arg,
            } => {
                let callee = address(0);
                let at = 1 + usize::from(value);
                let data = if selector {
                    // Left-aligned in its word.
                    args.get(32 * at..32 * at + 4).unwrap_or_default().to_vec()
                } else {
                    dynamic(args, at).to_vec()
                };
                let answers = if many {
                    bytes_items(args, at + 1)
                } else {
                    vec![dynamic(args, at + 1).to_vec()]
                };
                // As forge, an account without code gets a `STOP`, so Solidity's check for
                // code before a call passes; loading it warms it.
                if !inject_arg || !word(3).is_zero() {
                    let id = self.load_account(callee);
                    if self.runnable_at_opt(id).is_none() {
                        let id = self.world.id(callee, &self.empty);
                        let stop = Rc::new(Code::new(&[0], self.config.hardfork));
                        self.world.set_code_at(id, stop);
                    }
                }
                let answers = answers.into_iter().map(|data| (returns, data)).collect();
                self.carried
                    .mocks
                    .add(callee, data, value.then(|| word(1)), answers);
                done
            }
            Cheat::ClearMockedCalls => {
                self.carried.mocks.clear();
                done
            }
            Cheat::MockFunction => {
                self.carried
                    .mocks
                    .add_function(address(0), address(1), dynamic(args, 2).to_vec());
                done
            }
            Cheat::ReadCallers => {
                let (mode, sender, origin) = match self.prank_at(depth) {
                    Some(prank) => (
                        cheats::caller_mode(prank.persistent),
                        prank.sender,
                        prank.origin.unwrap_or(self.origin),
                    ),
                    None => (0, self.origin, self.origin),
                };
                let mut out = U256::from(mode).to_be_bytes::<32>().to_vec();
                out.extend(word_of(sender).to_be_bytes::<32>());
                out.extend(word_of(origin).to_be_bytes::<32>());
                Ok((true, out))
            }
            // As forge 1.9 each of these loads the account, which warms it.
            Cheat::Deal => {
                let id = self.world.id(address(0), &self.empty);
                self.world.touch_at(id);
                self.world.set_balance_at(id, |_| word(1));
                done
            }
            // The slot is loaded through the journal too, which warms it.
            Cheat::Load => {
                let Some(id) = self.load_account(address(0)) else {
                    return returns(U256::ZERO);
                };
                self.before_storage((address(0), id), word(1), Access::Load)
                    .map_err(Stop::Diverged)?;
                returns(self.world.sload(id, word(1)).0)
            }
            Cheat::GetNonce => {
                let id = self.load_account(address(0));
                returns(id.map_or(U256::ZERO, |id| U256::from(self.world.nonce_at(id))))
            }
            Cheat::SetNonce { checked } => {
                // forge's decoder refuses a `uint64` past its range, which Solidity never
                // passes.
                let nonce = u64::try_from(word(1)).map_err(|_| unsupported())?;
                let id = self.world.id(address(0), &self.empty);
                self.world.touch_at(id);
                let current = self.world.nonce_at(id);
                if let Some(message) = cheats::set_nonce_refusal(nonce, current, checked) {
                    return refuse(&message);
                }
                self.world.set_nonce_at(id, nonce);
                done
            }
            Cheat::ResetNonce => {
                let id = self.world.id(address(0), &self.empty);
                self.world.touch_at(id);
                let code = self
                    .world
                    .accounts
                    .get_index(id)
                    .map_or(&[][..], |(_, account)| account.code.bytes());
                let nonce = cheats::reset_nonce(code);
                self.world.set_nonce_at(id, nonce);
                done
            }
            Cheat::CloneAccount => {
                self.clone_account(address(0), address(1));
                done
            }
            Cheat::CopyStorage => {
                if self.carried.storage_cheats.is_marked(address(1)) {
                    return refuse("vm.copyStorage: target address cannot have arbitrary storage");
                }
                self.copy_storage(address(0), address(1));
                self.carried.storage_cheats.copied(address(0), address(1));
                done
            }
            Cheat::ComputeCreateAddress => match u64::try_from(word(1)) {
                Ok(nonce) => returns(word_of(address(0).create(nonce))),
                Err(_) => refuse(cheats::CREATE_NONCE_TOO_LARGE),
            },
            Cheat::ComputeCreate2Address { deployer } => {
                let deployer = if deployer {
                    address(2)
                } else {
                    CREATE2_DEPLOYER
                };
                let (salt, hash) = (B256::from(word(0)), B256::from(word(1)));
                returns(word_of(deployer.create2(salt, hash)))
            }
            Cheat::Roll => {
                self.roll(word(0));
                done
            }
            Cheat::SetBlockhash => {
                let (number, hash, current) = (word(0), word(1), self.block.number);
                let key = match cheats::set_blockhash_block(number, current) {
                    Ok(key) => key,
                    Err(message) => return refuse(&format!("vm.setBlockhash: {message}")),
                };
                self.carried.block_hashes.insert(key, hash);
                let window = U256::from(cheats::HISTORY_SERVE_WINDOW);
                if number < current
                    && current - number <= window
                    && let Some(id) = self.history()
                {
                    self.world.poke_slot(id, number % window, hash);
                }
                done
            }
            Cheat::Label => {
                self.carried.labels.insert(address(0));
                done
            }
            Cheat::Warp => {
                self.block.timestamp = word(0);
                done
            }
            Cheat::Store => {
                // As forge 1.9: the account is loaded, then the journal's `sstore` warms the
                // slot and keeps its original value.
                let target = address(0);
                if self.config.hardfork.has_precompile(target) {
                    return refuse(&format!(
                        "vm.store: cannot use precompile {target} as an argument"
                    ));
                }
                let id = self.world.id(target, &self.empty);
                self.before_storage((target, id), word(1), Access::Store)
                    .map_err(Stop::Diverged)?;
                self.world.touch_at(id);
                self.world.sstore(id, word(1), word(2));
                done
            }
            Cheat::IsIsolateMode => returns(U256::from(u8::from(self.config.isolate))),
            Cheat::SignDelegation { attach, third } => {
                let name = if attach {
                    "signAndAttachDelegation"
                } else {
                    "signDelegation"
                };
                let (implementation, key) = (address(0), word(1));
                // alloy's signer refuses a key outside [1, n), with k256's words.
                let Some(signer) = ouroboros_expr::crypto::address(key) else {
                    return refuse(&format!("vm.{name}: signature error"));
                };
                let signer = Address::from_word(B256::from(signer));
                let (nonce, cross_chain) = match third {
                    DelegationArg::Nonce => (
                        Some(u64::try_from(word(2)).map_err(|_| unsupported())?),
                        false,
                    ),
                    DelegationArg::CrossChain => {
                        (None, cheats::bool_arg(word(2)).ok_or_else(unsupported)?)
                    }
                    DelegationArg::Absent => (None, false),
                };
                let nonce = match nonce {
                    Some(nonce) => nonce,
                    None => self.next_delegation_nonce(signer),
                };
                let chain_id = self.delegation_chain(cross_chain);
                let digest =
                    ouroboros_expr::crypto::delegation_digest(chain_id, implementation, nonce);
                let signed = ouroboros_expr::crypto::sign(key, digest).ok_or_else(unsupported)?;
                let parity = u8::from(signed.v == U256::from(28u8));
                if attach
                    && let Err(message) = self.write_delegation(
                        name,
                        (implementation, nonce, chain_id),
                        (parity, signed.r, signed.s),
                    )
                {
                    return refuse(&message);
                }
                let words = [
                    U256::from(parity),
                    signed.r,
                    signed.s,
                    U256::from(nonce),
                    word_of(implementation),
                ];
                Ok((
                    true,
                    words.iter().flat_map(U256::to_be_bytes::<32>).collect(),
                ))
            }
            // forge 1.9.0 and 1.10.1 keep the list for transactions a test doesn't run: no call
            // sees it, isolated or not, in its gas or its warm accounts (measured: a listed
            // account's `BALANCE` in an isolated call costs what an unlisted one's does).
            Cheat::AccessList | Cheat::NoAccessList => done,
            Cheat::Blobhashes => {
                if self.config.hardfork < Hardfork::Cancun {
                    return refuse(&cheats::blob_hashes_before_cancun("blobhashes"));
                }
                let hashes = sequence(args, 0, 32).chunks(32).map(U256::from_be_slice);
                self.carried.blob_hashes = Some(hashes.collect());
                done
            }
            Cheat::GetBlobhashes => {
                if self.config.hardfork < Hardfork::Cancun {
                    return refuse(&cheats::blob_hashes_before_cancun("getBlobhashes"));
                }
                let hashes = self.carried.blob_hashes.as_deref().unwrap_or_default();
                let head = [U256::from(32u8), U256::from(hashes.len())];
                let words = head.iter().chain(hashes);
                Ok((true, words.flat_map(U256::to_be_bytes::<32>).collect()))
            }
            Cheat::AttachDelegation { cross_chain_arg } => {
                let parity = u8::try_from(word(0)).map_err(|_| unsupported())?;
                let nonce = u64::try_from(word(3)).map_err(|_| unsupported())?;
                let cross_chain = if cross_chain_arg {
                    cheats::bool_arg(word(5)).ok_or_else(unsupported)?
                } else {
                    false
                };
                let chain_id = self.delegation_chain(cross_chain);
                match self.write_delegation(
                    "attachDelegation",
                    (address(4), nonce, chain_id),
                    (parity, word(1), word(2)),
                ) {
                    Ok(()) => done,
                    Err(message) => refuse(&message),
                }
            }
            Cheat::Etch => {
                // As forge 1.9: the account is loaded, which warms it, before the code is
                // checked and set.
                let target = address(0);
                if self.config.hardfork.has_precompile(target) {
                    return refuse(&format!(
                        "vm.etch: cannot use precompile {target} as an argument"
                    ));
                }
                // Clearing the history contract's storage, which forge does when its code is
                // replaced, isn't modelled; the engine keeps the storage.
                if target == HISTORY && self.config.semantics == Semantics::Forge {
                    return Err(unsupported());
                }
                let id = self.world.id(target, &self.empty);
                self.world.touch_at(id);
                let code = dynamic(args, 1);
                if let Some(reason) = cheats::malformed_delegation(code) {
                    return refuse(&format!("vm.etch: failed to create bytecode: {reason}"));
                }
                let code = Rc::new(Code::new(code, self.config.hardfork));
                self.world.set_code_at(id, code);
                done
            }
            Cheat::GetCode => {
                let code = self.artifact(args).ok_or_else(unsupported)?;
                Ok((true, abi_bytes(&code)))
            }
            Cheat::DeployCode {
                args: with_args,
                value,
                salt,
            } => {
                // forge's create skips the opcode's own check of a static context.
                if is_static {
                    return Ok((false, Vec::new()));
                }
                let mut init = self.artifact(args).ok_or_else(unsupported)?;
                let mut at = 1;
                if with_args {
                    init.extend_from_slice(dynamic(args, at));
                    at += 1;
                }
                let value = if value {
                    at += 1;
                    word(at - 1)
                } else {
                    U256::ZERO
                };
                self.deploy = Some(Create {
                    value,
                    init,
                    salt: salt.then(|| word(at)),
                    gas: 0,
                    deploy: None,
                });
                done
            }
            // forge 1.9 reverts a failing one with its message, `assertions_revert` being on
            // by default.
            Cheat::Assert(assertion) => {
                let (a, b) = (word(0), word(1));
                // forge-std's `assert*` compare in the cheat, not with an opcode of the
                // caller's frame: recorded at the call, the campaign sees an invariant
                // written with them come closer to failing. One that holds when the
                // comparison doesn't (`Le` is not `Gt`) is that comparison, flipped.
                let kind = match assertion {
                    Assertion::True | Assertion::False => None,
                    Assertion::Eq | Assertion::NotEq => Some(Cmp::Eq),
                    Assertion::Lt { signed } | Assertion::Ge { signed } => {
                        Some(if signed { Cmp::Slt } else { Cmp::Lt })
                    }
                    Assertion::Gt { signed } | Assertion::Le { signed } => {
                        Some(if signed { Cmp::Sgt } else { Cmp::Gt })
                    }
                };
                if R::COMPARE
                    && let Some(kind) = kind
                {
                    self.rec.compare(at, kind, a, b);
                }
                fail(cheats::assertion_holds(assertion, a, b))
            }
            Cheat::AssertApproxAbs { signed } => {
                let (a, b) = (word(0), word(1));
                if R::COMPARE {
                    // It holds unless their distance is above the bound.
                    let apart = cheats::approx_abs_delta(signed, a, b);
                    self.rec.compare(at, Cmp::Gt, apart, word(2));
                }
                fail(cheats::approx_abs_holds(signed, a, b, word(2)))
            }
            Cheat::AssertSame { equal, element } => {
                fail((sequence(args, 0, element) == sequence(args, 1, element)) == equal)
            }
            Cheat::Signer(signer) => {
                let key = word(0);
                if let Some(message) = cheats::key_error(key) {
                    return refuse(&format!("vm.{}: {message}", signer.name()));
                }
                let words = match signer {
                    Signer::Addr => {
                        vec![ouroboros_expr::crypto::address(key).ok_or_else(unsupported)?]
                    }
                    Signer::Sign | Signer::SignCompact => {
                        let signed =
                            ouroboros_expr::crypto::sign(key, word(1)).ok_or_else(unsupported)?;
                        if signer == Signer::Sign {
                            vec![signed.v, signed.r, signed.s]
                        } else {
                            cheats::compact_signature(signed.v, signed.r, signed.s).to_vec()
                        }
                    }
                };
                let data = words.iter().flat_map(U256::to_be_bytes::<32>).collect();
                Ok((true, data))
            }
            Cheat::Block(cheat) => {
                let value = word(0);
                if let Some(message) = cheats::block_cheat_refusal(cheat, value) {
                    return refuse(&message);
                }
                match cheat {
                    BlockCheat::GetBlockNumber => return returns(self.block.number),
                    BlockCheat::GetBlockTimestamp => return returns(self.block.timestamp),
                    BlockCheat::Coinbase => self.block.coinbase = address(0),
                    // `BASEFEE` reads the override even inside a call `isolate` runs, whose
                    // end puts the outer transaction's base fee back.
                    BlockCheat::Fee => {
                        self.carried.basefee_override = Some(value);
                        self.block.basefee = value;
                    }
                    BlockCheat::ChainId => self.block.chain_id = value,
                    BlockCheat::Prevrandao => self.block.prevrandao = value,
                    // Refused above.
                    BlockCheat::Difficulty => {}
                }
                done
            }
            // The svm and Kontrol cheats the engine answers with a variable, which the path's
            // value replaces, extended as the engine extends it.
            Cheat::CreateSized { signed } => {
                // The engine is stuck on another width, so no path has one.
                let bits = usize::try_from(word(0))
                    .ok()
                    .filter(|bits| (1..=256).contains(bits))
                    .ok_or_else(unsupported)?;
                let value = self.next_word(unsupported)?;
                let shift = 256 - bits;
                returns(if signed {
                    (value << shift).arithmetic_shr(shift)
                } else {
                    value
                })
            }
            Cheat::Create(fresh) => {
                let value = self.next_word(unsupported)?;
                returns(match fresh {
                    // Left-aligned, as `bytes4` is in a word.
                    Fresh::Bytes4 => value << 224,
                    Fresh::Word | Fresh::Address | Fresh::Bool => value,
                })
            }
            Cheat::Kevm { fresh, .. } => match fresh {
                // The engine is stuck on a concrete size outside 1..=32 bytes.
                Kevm::UInt if !(U256::from(1u8)..=U256::from(32u8)).contains(&word(0)) => {
                    Err(unsupported())
                }
                Kevm::UInt | Kevm::Bool | Kevm::Address => returns(self.next_word(unsupported)?),
                Kevm::Bytes => Ok((true, abi_bytes(&self.next_bytes(word(0), unsupported)?))),
            },
            Cheat::CreateBytes => Ok((true, abi_bytes(&self.next_bytes(word(0), unsupported)?))),
            Cheat::CreateCalldata { .. } => match self.next_value(unsupported)? {
                PathValue::Calldata(calldata) => Ok((true, abi_bytes(&calldata))),
                PathValue::Word(_)
                | PathValue::Bytes(_)
                | PathValue::Reentry(_)
                | PathValue::Storage { .. } => Err(Stop::Diverged(Divergence::Kind)),
            },
            // The engine's hash of the storage, which only the path has.
            Cheat::SnapshotStorage => returns(self.next_word(unsupported)?),
            Cheat::Random(random) => match random.draw(word) {
                Draw::Refused(message) => refuse(&format!("vm.{}: {message}", random.name())),
                Draw::Zero => returns(U256::ZERO),
                Draw::Word(fits) if campaign => returns(fits.pick(self.random_word())),
                Draw::Word(fits) => {
                    let value = self.next_word(unsupported)?;
                    if fits.holds(value) {
                        returns(value)
                    } else {
                        Err(Stop::Diverged(Divergence::Random {
                            cheat: random.name(),
                            value,
                        }))
                    }
                }
                Draw::Bytes(len) if campaign => {
                    let len = usize::try_from(len).map_err(|_| unsupported())?;
                    if len > MAX_RANDOM_BYTES {
                        return Err(unsupported());
                    }
                    let words = std::iter::repeat_with(|| self.random_word().to_be_bytes::<32>());
                    let bytes: Vec<u8> = words.take(len.div_ceil(32)).flatten().take(len).collect();
                    Ok((true, abi_bytes(&bytes)))
                }
                Draw::Bytes(len) => Ok((true, abi_bytes(&self.next_bytes(len, unsupported)?))),
            },
            // The call the path made, from the running contract to itself, or none.
            Cheat::ExecuteFromHere => match self.next_value(unsupported)? {
                PathValue::Reentry(calldata) => {
                    self.execute = calldata;
                    done
                }
                PathValue::Word(_)
                | PathValue::Bytes(_)
                | PathValue::Calldata(_)
                | PathValue::Storage { .. } => Err(Stop::Diverged(Divergence::Kind)),
            },
            // The engine makes an account's storage symbolic once; again changes nothing.
            Cheat::EnableSymbolicStorage if self.carried.storage_cheats.is_symbolic(address(0)) => {
                done
            }
            Cheat::EnableSymbolicStorage => {
                let storage = self.next_storage(unsupported)?;
                self.carried
                    .storage_cheats
                    .enable(address(0), storage, depth);
                done
            }
            Cheat::SymbolicStorage => {
                let (array, _) = self.next_storage(unsupported)?;
                let id = self.world.id(address(0), &self.empty);
                self.world.touch_at(id);
                let storage = &mut self.carried.storage_cheats;
                storage.kontrol(&mut self.world, (address(0), id), array, depth);
                done
            }
            // Its values come from the path, so only a replay runs it.
            Cheat::SetArbitraryStorage { .. } if self.path_values.is_none() => Err(unsupported()),
            Cheat::SetArbitraryStorage { overwrite_arg } => {
                let overwrite = overwrite_arg && !word(1).is_zero();
                self.carried.storage_cheats.mark(address(0), overwrite);
                done
            }
            Cheat::RegisterHook { store } => {
                match self
                    .carried
                    .hooks
                    .register((address(0), word(1)), caller, store)
                {
                    Some(message) => refuse(message),
                    None => done,
                }
            }
            Cheat::RegisterMappingHook => {
                let hook = (address(0), word(1), word(2));
                match self.carried.hooks.register_mapping(hook, caller) {
                    Some(message) => refuse(message),
                    None => done,
                }
            }
        }
    }

    /// Whether the transactions are a fuzzer's: the engine's semantics, with no path to follow.
    fn in_campaign(&self) -> bool {
        self.config.semantics == Semantics::Engine && self.path_values.is_none()
    }

    /// A word for a `vm.random*` in a campaign: by how many it drew before, the block and the
    /// sender, so that the same calls draw the same again in a replay.
    fn random_word(&mut self) -> U256 {
        let mut seed = self.carried.drawn.to_be_bytes().to_vec();
        self.carried.drawn += 1;
        seed.extend(self.block.timestamp.to_be_bytes::<32>());
        seed.extend(self.block.number.to_be_bytes::<32>());
        seed.extend(self.origin);
        keccak256(&seed).into()
    }

    /// The path's next value, for a cheat that takes one; without a path, `unsupported`.
    fn next_value(&mut self, unsupported: impl Fn() -> Stop) -> Result<PathValue, Stop> {
        let values = self.path_values.as_mut().ok_or_else(&unsupported)?;
        values
            .pop_front()
            .ok_or(Stop::Diverged(Divergence::Exhausted))
    }

    fn next_word(&mut self, unsupported: impl Fn() -> Stop) -> Result<U256, Stop> {
        match self.next_value(unsupported)? {
            PathValue::Word(value) => Ok(value),
            PathValue::Bytes(_)
            | PathValue::Calldata(_)
            | PathValue::Reentry(_)
            | PathValue::Storage { .. } => Err(Stop::Diverged(Divergence::Kind)),
        }
    }

    /// The path's next bytes, which must be `len` long.
    fn next_bytes(&mut self, len: U256, unsupported: impl Fn() -> Stop) -> Result<Vec<u8>, Stop> {
        let len = usize::try_from(len).map_err(|_| unsupported())?;
        match self.next_value(unsupported)? {
            PathValue::Bytes(array) => Ok((0..len)
                .map(|index| u8::try_from(array.get(U256::from(index))).unwrap_or(0))
                .collect()),
            PathValue::Word(_)
            | PathValue::Calldata(_)
            | PathValue::Reentry(_)
            | PathValue::Storage { .. } => Err(Stop::Diverged(Divergence::Kind)),
        }
    }

    /// The path's storage for an account a cheat makes symbolic.
    fn next_storage(
        &mut self,
        unsupported: impl Fn() -> Stop,
    ) -> Result<(ArrayValue, BTreeSet<U256>), Stop> {
        match self.next_value(unsupported)? {
            PathValue::Storage { array, kept } => Ok((array, kept)),
            PathValue::Word(_)
            | PathValue::Bytes(_)
            | PathValue::Calldata(_)
            | PathValue::Reentry(_) => Err(Stop::Diverged(Divergence::Kind)),
        }
    }

    /// Before `access` reaches slot `key` of `address`, at index `id`: what symbolic and
    /// arbitrary storage do to it.
    fn before_storage(
        &mut self,
        (address, id): (Address, usize),
        key: U256,
        access: Access,
    ) -> Result<(), Divergence> {
        if !self.carried.storage_cheats.active() {
            return Ok(());
        }
        let generated = &self.arbitrary_values;
        self.carried
            .storage_cheats
            .before(&mut self.world, generated, (address, id), key, access)
    }

    /// Lets one take of snapshot `id` go, and the snapshot with the last; whether one held it.
    fn release(&mut self, id: u64) -> bool {
        let Some(taken) = self.carried.snapshots.get_mut(&id) else {
            return false;
        };
        taken.holds -= 1;
        if taken.holds == 0 {
            self.carried.snapshots.remove(&id);
        }
        true
    }

    /// Whether the ends of calls must be judged, for an expectation pending.
    fn judging(&self) -> bool {
        self.expects.pending() || !self.carried.emits.is_empty() || !self.carried.calls.is_empty()
    }

    /// `end`, of a call that ended back in a frame at `depth` (0 for the transaction's own),
    /// running as `reverter`, as forge's `call_end` judges it against the pending
    /// `expectRevert`, `assumeNoRevert` and `expectEmit`; `cheat` for a call to the cheats or
    /// to `console.log`.
    fn call_end(
        &mut self,
        depth: usize,
        (cheat, is_static): (bool, bool),
        reverter: Address,
        mut end: End,
    ) -> End {
        if self.judging() {
            self.judge_call(depth, (cheat, is_static), reverter, &mut end);
        }
        end
    }

    /// [`Interp::call_end`]'s judgment, in forge's order: whether `end` changed. A call an
    /// expected revert or an assumption judged, a cheat's, and one that reverted aren't
    /// checked for emits.
    fn judge_call(
        &mut self,
        depth: usize,
        (cheat, is_static): (bool, bool),
        reverter: Address,
        end: &mut End,
    ) -> bool {
        if self.expects.call_ended(depth, cheat, reverter, end) {
            return true;
        }
        if cheat || end.status.is_revert() {
            return false;
        }
        let unmet = match self.carried.emits.call_ended(depth, is_static) {
            None if depth == 0 => {
                // forge checks the expected calls, then emits, then creates.
                let succeeded = end.status.is_ok();
                self.carried
                    .calls
                    .unmet_call(succeeded)
                    .map(|message| cheats::cheatcode_error(&message))
                    .or_else(|| self.carried.emits.tx_ended(succeeded))
                    .or_else(|| {
                        self.carried
                            .calls
                            .unmet_create()
                            .map(|message| cheats::cheatcode_error(&message))
                    })
            }
            unmet => unmet,
        };
        let Some(output) = unmet else {
            return false;
        };
        end.status = Status::Revert;
        end.output = output;
        true
    }

    /// The prank in force at `depth`: as forge's `get_prank`, the one made at the deepest
    /// depth not below it.
    fn prank_at(&self, depth: usize) -> Option<Prank> {
        self.carried
            .pranks
            .range(..=depth)
            .next_back()
            .map(|(_, &prank)| prank)
    }

    /// Applies the prank in force at `depth` to a call or create whose caller is `from`, as
    /// forge 1.9's `changes_for`: from the contract that made it, the sender it gets
    /// instead at the prank's depth, and its `tx.origin` there and deeper.
    fn apply_prank(&mut self, depth: usize, from: Address) -> Option<Address> {
        let prank = self.prank_at(depth)?;
        if depth < prank.depth || from != prank.setter {
            return None;
        }
        let sender = (depth == prank.depth).then_some(prank.sender);
        if let Some(sender) = sender {
            self.load_account(sender);
        }
        if let Some(origin) = prank.origin {
            self.origin = origin;
        }
        if !prank.used && (sender.is_some() || prank.origin.is_some()) {
            self.carried.pranks.insert(
                depth,
                Prank {
                    used: true,
                    ..prank
                },
            );
        }
        sender
    }

    /// The sender a delegate prank at `depth` runs a call of `kind` from, in its account.
    fn delegate_prank(&mut self, depth: usize, kind: Kind) -> Option<Address> {
        let prank = self.prank_at(depth)?;
        if !prank.delegate || prank.depth != depth || !matches!(kind, Kind::DelegateCall) {
            return None;
        }
        if let Some(origin) = prank.origin {
            self.origin = origin;
        }
        self.carried.pranks.insert(
            depth,
            Prank {
                used: true,
                ..prank
            },
        );
        Some(prank.sender)
    }

    /// The end of a call or create made at `depth`: the prank made there puts `tx.origin`
    /// back, and a `prank` ends.
    fn prank_end(&mut self, depth: usize) {
        if let Some(prank) = self.prank_at(depth)
            && prank.depth == depth
        {
            self.origin = prank.origin_before;
            if !prank.persistent {
                self.carried.pranks.remove(&depth);
            }
        }
    }

    /// Loads `address` as forge's journal does, which warms it, without making an account
    /// where there is none: its index, if it has one.
    fn load_account(&mut self, address: Address) -> Option<usize> {
        let id = self.world.find(address);
        if let Some(id) = id {
            self.world.touch_at(id);
        } else {
            self.world.touch(address);
        }
        id
    }

    /// The chain ID a delegation signs: 0 for every chain.
    fn delegation_chain(&self, cross_chain: bool) -> U256 {
        if cross_chain {
            U256::ZERO
        } else {
            self.block.chain_id
        }
    }

    /// The nonce `authority`'s next delegation must have, as forge 1.9 finds it outside a
    /// broadcast: its account is loaded, which warms it.
    fn next_delegation_nonce(&mut self, authority: Address) -> u64 {
        let account_nonce = self
            .load_account(authority)
            .map_or(0, |id| self.world.nonce_at(id));
        let last = self.carried.delegations.get(&authority).copied();
        cheats::next_delegation_nonce(last, account_nonce)
    }

    /// forge 1.9's `write_delegation`: from Prague on, the signature's authority gets the
    /// delegation's code if `nonce` is its next one, or forge's error.
    fn write_delegation(
        &mut self,
        name: &str,
        (implementation, nonce, chain_id): (Address, u64, U256),
        (parity, r, s): (u8, U256, U256),
    ) -> Result<(), String> {
        if self.config.hardfork < Hardfork::Prague {
            return Err(format!("vm.{name}: {}", cheats::DELEGATION_BEFORE_PRAGUE));
        }
        let digest = ouroboros_expr::crypto::delegation_digest(chain_id, implementation, nonce);
        let authority = ouroboros_expr::crypto::delegation_authority(digest, parity, r, s)
            .map_err(|message| format!("vm.{name}: {message}"))?;
        let authority = Address::from_word(B256::from(authority));
        let expected = self.next_delegation_nonce(authority);
        if expected != nonce {
            return Err(cheats::delegation_nonce_refusal(
                name, authority, expected, nonce,
            ));
        }
        let id = self.world.id(authority, &self.empty);
        self.world.touch_at(id);
        let code = cheats::delegation_code(implementation);
        self.world
            .set_code_at(id, Rc::new(Code::new(&code, self.config.hardfork)));
        self.carried.delegations.insert(authority, nonce);
        Ok(())
    }

    /// `cloneAccount(source, target)`, as forge 1.9 runs it: both accounts are loaded, and
    /// `target` gets `source`'s code, balance and nonce, and its value at each slot this
    /// transaction has loaded of it, with the slot's value in `target` until now as its
    /// original (zero if `target` hadn't loaded it). `target`'s other slots stay.
    fn clone_account(&mut self, source: Address, target: Address) {
        let from = self.load_account(source);
        let (code, balance, nonce) = from
            .and_then(|from| self.world.accounts.get_index(from))
            .map_or_else(
                || (Rc::clone(&self.empty), U256::ZERO, 0),
                |(_, account)| (Rc::clone(&account.code), account.balance, account.nonce),
            );
        let slots = from.map_or_else(Vec::new, |from| self.world.loaded_slots(from));
        let to = self.world.id(target, &self.empty);
        self.world.touch_at(to);
        self.world.set_code_at(to, code);
        self.world.set_balance_at(to, |_| balance);
        let loaded: BTreeMap<U256, U256> = self
            .world
            .loaded_slots(to)
            .into_iter()
            .map(|slot| (slot.key, slot.value))
            .collect();
        for slot in slots {
            let original = loaded.get(&slot.key).copied().unwrap_or_default();
            self.world
                .replace_slot(to, slot.key, slot.value, original, None);
        }
        self.world.set_nonce_at(to, nonce);
    }

    /// `copyStorage(from, to)`, as forge 1.10.1 runs it: `from` is loaded, and each slot the
    /// transaction has loaded of it is stored in `to`, as warm as it is in `from`; `to`'s other
    /// slots stay. Inside an isolated call this copies the slots the whole test loaded, as
    /// forge 1.9.0 did: 1.10.1 copies only those the call itself loaded, a side effect of its
    /// isolation model.
    fn copy_storage(&mut self, from: Address, to: Address) {
        let source = self.load_account(from);
        let slots = source.map_or_else(Vec::new, |source| self.world.loaded_slots(source));
        let target = self.world.id(to, &self.empty);
        self.world.touch_at(target);
        for slot in slots {
            self.world
                .copy_slot(target, slot.key, slot.value, slot.stamp);
        }
    }

    /// Block `number`'s hash as forge's database gives it: what `setBlockhash` set, or the
    /// hash of the number's decimal digits.
    fn block_hash_of(&self, number: U256) -> U256 {
        u64::try_from(number)
            .ok()
            .and_then(|key| self.carried.block_hashes.get(&key).copied())
            .unwrap_or_else(|| U256::from_be_bytes(keccak256(block_hash_preimage(number)).0))
    }

    /// The history contract (EIP-2935), if it holds the system code from Prague on: forge
    /// writes block hashes into it then.
    fn history(&self) -> Option<usize> {
        let id = self.world.find(HISTORY)?;
        let code = self.world.accounts.get_index(id)?.1.code.bytes();
        (self.config.hardfork >= Hardfork::Prague && code == HISTORY_CODE).then_some(id)
    }

    /// The account whose code a call to `address` runs, if `address` holds an EIP-7702
    /// delegation. One step only: a delegate's own delegation isn't followed. From Prague
    /// only, as evm2 (`EvmFeatures::EIP7702`): before it, code only `etch` can write runs as
    /// it is, and halts on its 0xef.
    fn delegation(&self, address: Address) -> Option<Address> {
        if self.config.hardfork < Hardfork::Prague {
            return None;
        }
        cheats::delegated_to(self.world.accounts.get(&address)?.code.bytes())
    }

    fn code_of(&self, address: Address) -> Rc<Code> {
        self.world.accounts.get(&address).map_or_else(
            || Rc::clone(&self.empty),
            |account| Rc::clone(&account.code),
        )
    }

    /// The index and code of the account at `address`, if it has code to run.
    fn runnable(&self, address: Address) -> Option<(usize, Rc<Code>)> {
        self.runnable_at(self.world.find(address)?)
    }

    /// The index and code of the account at index `id`, if it has code to run.
    fn runnable_at_opt(&self, id: Option<usize>) -> Option<(usize, Rc<Code>)> {
        self.runnable_at(id?)
    }

    fn runnable_at(&self, id: usize) -> Option<(usize, Rc<Code>)> {
        let (_, account) = self.world.accounts.get_index(id)?;
        (!account.code.bytes().is_empty()).then(|| (id, Rc::clone(&account.code)))
    }

    fn balance(&self, address: Address) -> U256 {
        self.world.balance(address)
    }

    /// Adds `value` to `address`'s balance, wrapping as evm2's `add_balance` does, which
    /// before EIP-161 makes the account even with no value.
    fn credit(&mut self, address: Address, value: U256) {
        if !is_zero(value) {
            self.world
                .set_balance(address, &self.empty, |b| b.wrapping_add(value));
        } else if !self.gas().empty_is_absent {
            self.world.id(address, &self.empty);
        }
    }

    /// Gives `value`, moved by a transaction, a call or `SELFDESTRUCT`, to `address`,
    /// as evm2's `State::transfer` does: the balance stops at `2^256 - 1`, and what is past it
    /// is burned. Before EIP-161 that makes the account even with no value: an account
    /// reached exists.
    fn receive(&mut self, address: Address, value: U256) {
        if !is_zero(value) {
            self.world
                .set_balance(address, &self.empty, |b| b.saturating_add(value));
        } else if !self.gas().empty_is_absent {
            self.world.id(address, &self.empty);
        }
    }

    /// This fork's gas.
    fn gas(&self) -> &'static Schedule {
        Schedule::of(self.config.hardfork)
    }

    /// Whether `address` holds an account, for a fork before EIP-161, where reaching one
    /// costs more for that.
    fn exists(&self, address: Address) -> bool {
        self.world.exists(address)
    }

    /// Gives `value` to the account at index `id`.
    fn credit_at(&mut self, id: usize, value: U256) {
        if !is_zero(value) {
            self.world.set_balance_at(id, |b| b.wrapping_add(value));
        }
    }

    /// Takes `value` from the account at index `id`.
    fn debit_at(&mut self, id: usize, value: U256) {
        if !is_zero(value) {
            self.world.set_balance_at(id, |b| b.wrapping_sub(value));
        }
    }

    /// Marks `address` warm, returning whether it was cold: precompiles are always warm.
    fn touch(&mut self, address: Address) -> bool {
        !self.config.hardfork.has_precompile(address) && self.world.touch(address)
    }

    /// Moves the block to `number`, as `vm.roll` does: from Prague on, a move forward
    /// writes the hashes of the blocks it passes into the EIP-2935 history contract.
    pub fn roll(&mut self, number: U256) {
        let current = self.block.number;
        if number > current
            && let Some(id) = self.history()
        {
            let window = U256::from(cheats::HISTORY_SERVE_WINDOW);
            for block in cheats::history_filled(current, number) {
                let hash = self.block_hash_of(block);
                self.world.poke_slot(id, block % window, hash);
            }
        }
        self.block.number = number;
    }

    /// Gives block `number` the hash `hash`, as a chain's history does, for `BLOCKHASH` to read
    /// within its window in place of forge's stand-in.
    pub fn set_block_hash(&mut self, number: u64, hash: U256) {
        self.carried.block_hashes.insert(number, hash);
    }

    /// Between transactions, as a test runner does: gives `address` `balance`.
    pub fn set_balance(&mut self, address: Address, balance: U256) {
        let id = self.world.id(address, &self.empty);
        self.world.set_balance_at(id, |_| balance);
    }

    /// Reads every account and slot the world doesn't hold from `fork`, and runs in its
    /// block: its number, timestamp, coinbase, `PREVRANDAO` and chain id. The gas limit and
    /// base fee stay forge's, so a test's transactions, with forge's gas limit and a gas
    /// price of zero, stay valid.
    pub fn set_fork(&mut self, fork: Arc<ouroboros_fork::Fork>) {
        let env = fork.block();
        self.block.number = U256::from(env.number);
        self.block.timestamp = env.timestamp;
        self.block.coinbase = env.coinbase;
        self.block.prevrandao = env.prevrandao.into();
        self.block.chain_id = U256::from(env.chain_id);
        self.world.set_fork(fork, self.config.hardfork);
    }

    /// Between transactions: sets `address`'s nonce, as a replay puts a sender's back after
    /// each call of a sequence, which forge's fuzzer makes without counting them.
    pub fn set_nonce(&mut self, address: Address, nonce: u64) {
        let id = self.world.id(address, &self.empty);
        self.world.set_nonce_at(id, nonce);
    }

    /// [`Interp::transact`], as forge starts each transaction of a test, which offers nothing
    /// for its gas: with a base fee of zero, whatever `vm.fee` set, which `BASEFEE` still reads
    /// and the block has again between transactions.
    pub fn transact_free(&mut self, tx: &Tx) -> Outcome {
        self.block.basefee = U256::ZERO;
        let outcome = self.transact(tx);
        self.block.basefee = self.carried.basefee_override.unwrap_or(U256::ZERO);
        outcome
    }

    /// A transaction, as evm2 runs one: the sender pays for its gas up front and gets back what
    /// it didn't use, and the block's coinbase gets the tip. A halted transaction keeps that
    /// payment and the sender's nonce even when the halt undoes everything else; any other
    /// outcome leaves the world as it was.
    pub fn transact(&mut self, tx: &Tx) -> Outcome {
        let mut frames = std::mem::take(&mut self.frames);
        let pranks =
            (self.config.semantics == Semantics::Engine).then(|| self.carried.pranks.clone());
        self.carried.hooks.forget_hashes();
        self.nested_panics.clear();
        let outcome = self.run_frames(tx, &mut frames);
        // A transaction stopped inside a callback.
        self.resume_from_hook(self.refund);
        self.hook_reverted = None;
        // A campaign's tree can't follow a revert to an earlier transaction's snapshot, which
        // is `unsupported`, so it needn't keep them: each holds a whole world.
        if self.in_campaign() {
            self.carried.snapshots.clear();
        }
        // As the engine's `State::reverted_to`, and unlike forge.
        if let Some(pranks) = pranks
            && !matches!(outcome, Outcome::Halted(Halt::Stop | Halt::Return(_)))
        {
            self.carried.pranks = pranks;
        }
        // An isolated call the transaction stopped in, and frames left by an outcome that
        // isn't a halt, whose changes are already undone.
        if let Some(isolated) = self.isolated.take() {
            self.block.basefee = isolated.basefee;
        }
        frames.clear();
        self.frames = frames;
        // A value the fork couldn't give was read as zero: nothing the run did stands.
        let outcome = match self.world.take_fork_error() {
            Some(error) => {
                self.world.revert(0);
                Outcome::Fork(error)
            }
            None => outcome,
        };
        if self.config.one_test {
            self.world.spare_destroyed();
        }
        let delete = !self.gas().empty_is_absent;
        self.world.commit(&self.empty, delete);
        outcome
    }

    /// Why evm2 would reject `tx`, in its order of checks; if it wouldn't, what its gas
    /// costs up front.
    fn check(
        &self,
        tx: &Tx,
        sender: Option<usize>,
        intrinsic: u64,
        floor: u64,
    ) -> Result<U256, Rejected> {
        let fork = self.config.hardfork;
        if self.config.tx_gas_cap && fork >= Hardfork::Osaka && tx.gas_limit > TX_GAS_CAP {
            return Err(Rejected::GasLimitAboveCap);
        }
        let lists = &tx.lists;
        let (blobs, authorizations) = (
            !lists.blob_hashes.is_empty(),
            !lists.authorizations.is_empty(),
        );
        if tx.to == To::Create && (blobs || authorizations) {
            return Err(Rejected::CreateWithBlobsOrAuthorizations);
        }
        if blobs && fork < Hardfork::Cancun {
            return Err(Rejected::BlobsBeforeCancun);
        }
        if authorizations && fork < Hardfork::Prague {
            return Err(Rejected::AuthorizationsBeforePrague);
        }
        if fork >= Hardfork::London && tx.gas_price < self.block.basefee {
            return Err(Rejected::GasPriceBelowBaseFee);
        }
        if blobs {
            if lists.max_fee_per_blob_gas < self.block.blob_basefee {
                return Err(Rejected::BlobFeeBelowBlobBaseFee);
            }
            if lists
                .blob_hashes
                .iter()
                .any(|hash| hash.first() != Some(&1))
            {
                return Err(Rejected::BlobVersion);
            }
            let most = if fork == Hardfork::Prague { 9 } else { 6 };
            if lists.blob_hashes.len() > most {
                return Err(Rejected::TooManyBlobs);
            }
        }
        if U256::from(tx.gas_limit) > self.block.gas_limit {
            return Err(Rejected::GasLimitAboveBlock);
        }
        if fork >= Hardfork::Shanghai
            && tx.to == To::Create
            && tx.input.len() > self.config.code_size_limit.saturating_mul(2)
        {
            return Err(Rejected::InitCodeSizeLimit);
        }
        if intrinsic > tx.gas_limit {
            return Err(Rejected::IntrinsicGasAboveLimit);
        }
        if floor > tx.gas_limit {
            return Err(Rejected::FloorGasAboveLimit);
        }
        let (nonce, balance) = sender.map_or((0, U256::ZERO), |id| {
            (self.world.nonce_at(id), self.world.balance_at(id))
        });
        if nonce == u64::MAX {
            return Err(Rejected::NonceOverflow);
        }
        let blob_cap = fee(blob_gas(&tx.lists), lists.max_fee_per_blob_gas);
        fee(tx.gas_limit, tx.gas_price)
            .filter(|prepaid| {
                blob_cap
                    .and_then(|cap| prepaid.checked_add(cap))
                    .and_then(|cost| cost.checked_add(tx.value))
                    .is_some_and(|cost| cost <= balance)
            })
            .ok_or(Rejected::InsufficientFunds)
    }

    /// [`Interp::transact`] on the frame stack `frames`, empty when it starts.
    fn run_frames(&mut self, tx: &Tx, frames: &mut Vec<Frame>) -> Outcome {
        self.world.begin();
        self.logs.clear();
        self.origin = tx.origin;
        self.gas_price = tx.gas_price;
        self.jumps = 0;
        self.refund = 0;
        self.authorization_refund = 0;
        self.blob_hashes.clear();
        self.blob_hashes.extend(
            tx.lists
                .blob_hashes
                .iter()
                .map(|hash| U256::from_be_bytes(hash.0)),
        );
        self.gas_used = 0;
        self.gas_refunded = 0;
        self.expects.clear();
        // forge's executor keeps its cheats' state from one transaction to the next, so an
        // `expectEmit` a reverted transaction left unmet is still pending in the next, and a
        // prank `setUp` made applies in the test.
        if tx.to == To::Call(SVM) {
            return Outcome::Unsupported {
                what: Unsupported::svm(&tx.input),
                address: SVM,
                pc: 0,
            };
        }
        if tx.to == To::Call(CHEATCODES) {
            return Outcome::Unsupported {
                what: Unsupported::cheatcode(&tx.input),
                address: CHEATCODES,
                pc: 0,
            };
        }
        let (intrinsic, floor) =
            intrinsic_gas(&tx.input, self.config.hardfork, tx.to == To::Create);
        let intrinsic = intrinsic + list_gas(&tx.lists);
        let sender = self.world.find(tx.caller);
        let prepaid = match self.check(tx, sender, intrinsic, floor) {
            Ok(prepaid) => prepaid,
            Err(why) => return Outcome::Rejected(why),
        };
        let start = self.world.snapshot();
        // Created before any other account this transaction makes, so the index holds.
        let sender = match sender {
            Some(id) => id,
            None => self.world.id(tx.caller, &self.empty),
        };
        self.debit_at(sender, prepaid);
        // Burned, and never refunded.
        if let Some(blob_fee) = fee(blob_gas(&tx.lists), self.block.blob_basefee) {
            self.debit_at(sender, blob_fee);
        }
        let nonce = self.world.nonce_at(sender);
        self.world.bump_nonce_at(sender);
        self.world.touch_at(sender);
        if tx.origin != tx.caller {
            self.world.touch(tx.origin);
        }
        if let To::Call(to) = tx.to {
            match self.world.find(to) {
                Some(id) => self.world.touch_at(id),
                None => self.world.touch(to),
            };
        }
        // EIP-3651.
        if self.config.hardfork >= Hardfork::Shanghai {
            self.world.touch(self.block.coinbase);
        }
        self.apply_lists(&tx.lists);
        let gas = tx.gas_limit - intrinsic;
        let root = match tx.to {
            To::Call(to) => match self.call_tx(tx, to, sender, gas, floor) {
                Ok(root) => root,
                Err(halt) => return Outcome::Halted(halt),
            },
            To::Create => {
                let address = tx.caller.create(nonce);
                self.world.touch(address);
                if self.collides(address) {
                    self.pay(tx, sender, 0, false, floor);
                    return Outcome::Halted(Halt::CreateCollision);
                }
                let before = self.world.snapshot();
                let account = self.begin_create(sender, address, tx.value);
                let code = Rc::new(Code::initcode(&tx.input, self.config.hardfork));
                let mut root = self.frame(
                    code,
                    address,
                    address,
                    account,
                    tx.caller,
                    tx.value,
                    Vec::new(),
                    false,
                    (0, 0),
                    before,
                    gas,
                );
                root.create = true;
                root
            }
        };
        self.record_enter(&root);
        frames.push(root);
        loop {
            let depth = frames.len();
            let Some(frame) = frames.last_mut() else {
                return Outcome::Halted(Halt::Stop);
            };
            let exit = if let Some(data) = self.hook_reverted.take() {
                Exit::Halt(Halt::Revert(data))
            } else if R::STEP && self.rec.steps() || self.carried.hooks.any() {
                // A frame stops only at the start of a section, so either loop can go on.
                self.run::<true>(frame)
            } else {
                self.run::<false>(frame)
            };
            match exit {
                Exit::Halt(halt) => {
                    let Some(frame) = frames.pop() else {
                        return Outcome::Halted(halt);
                    };
                    let success = matches!(halt, Halt::Stop | Halt::Return(_));
                    // An exceptional halt consumes all the frame's gas; the others leave
                    // evm2's remaining gas, which is never below zero there.
                    let left = if success || matches!(halt, Halt::Revert(_)) {
                        u64::try_from(frame.gas).unwrap_or(0)
                    } else {
                        0
                    };
                    // How much code initcode returned, by which forge names a create it can't
                    // deploy.
                    let length = if let Halt::Return(code) = &halt {
                        code.len()
                    } else {
                        0
                    };
                    let returned = (frame.create && success && self.judging()).then_some(length);
                    // What the frame has left when it halts, which forge 1.10.1 gives back
                    // only to a static call that halts at `INVALID` or `RETURNDATACOPY` and
                    // meets an expected revert (#18674).
                    let gives_back = !frame.create
                        && frame.is_static
                        && matches!(
                            halt,
                            Halt::InvalidOpcode(0xfe) | Halt::ReturnDataOutOfBounds
                        );
                    let remaining = u64::try_from(frame.gas).unwrap_or(0);
                    let (halt, success, left) = if frame.create && success {
                        self.deposit(&frame, halt, left)
                    } else {
                        (halt, success, left)
                    };
                    if matches!(halt, Halt::OutOfGas) && self.out_of_gas.is_none() {
                        self.out_of_gas = Some(frame.code_address);
                    }
                    if !frames.is_empty()
                        && let Halt::Revert(data) = &halt
                        && let Some(code) = data.strip_prefix(&PANIC)
                        && code.len() == 32
                    {
                        self.nested_panics.push(U256::from_be_slice(code));
                    }
                    let (out, create, created) = (frame.out, frame.create, frame.address);
                    let (deploy, execute, hook) = (frame.deploy, frame.execute, frame.hook);
                    let (isolated, refund, is_static) =
                        (frame.isolated, frame.refund, frame.is_static);
                    let creator = create.then_some((frame.caller, frame.create2));
                    if R::ON && frame.recorded() {
                        self.rec.exit(success);
                    }
                    self.end(frame, success);
                    // The caller's refund before an isolated call, which its own joins.
                    let outer_refund = self
                        .isolated
                        .as_ref()
                        .map_or(refund, |isolated| isolated.refund);
                    let left = if isolated {
                        let reverted = matches!(halt, Halt::Revert(_));
                        self.leave_isolated(success, reverted, left)
                    } else {
                        left
                    };
                    // The engine judges an expectation pending here as at a call's end, as if
                    // the call succeeded, which this doesn't model.
                    if let Some(caller) = frames.last()
                        && execute
                        && self.judging()
                    {
                        let pc = caller
                            .code
                            .analysis()
                            .pcs
                            .get(caller.index - 1)
                            .copied()
                            .unwrap_or(NONE);
                        let address = caller.code_address;
                        self.world.revert(start);
                        return Outcome::Unsupported {
                            what: Unsupported::Svm(alloy_primitives::hex!("ccc26c38")),
                            address,
                            pc,
                        };
                    }
                    if !frames.is_empty()
                        && let Err(divergence) = self
                            .carried
                            .storage_cheats
                            .frame_ended(frames.len(), success)
                    {
                        self.world.revert(start);
                        return Outcome::Diverged(divergence);
                    }
                    if !frames.is_empty() && !execute && !hook {
                        self.prank_end(frames.len());
                    }
                    let (halt, success, created, left) = if self.judging() {
                        let halted = !success && !matches!(halt, Halt::Revert(_));
                        // forge 1.10.1 judges a `deployCode`'s create at the cheat call's
                        // caller, as a `new` there (#18717).
                        let (halt, now, created) = self.frame_end(
                            frames.len(),
                            halt,
                            returned,
                            (creator, is_static),
                            created,
                        );
                        // The caller takes in the refund of a call that ended a success before
                        // the cheats judged it: forge 1.10.1's evm2 drops a failed frame's
                        // refund first, so one turned into a success brings none, and one turned
                        // into a failure loses its own. An isolated call that failed has no
                        // refund to take in.
                        if now != success {
                            self.refund = match (isolated, now) {
                                (false, _) => refund,
                                (true, true) => self.refund,
                                (true, false) => outer_refund,
                            };
                        }
                        let left = if halted && now && gives_back {
                            remaining
                        } else {
                            left
                        };
                        (halt, now, created, left)
                    } else {
                        (halt, success, word_of(created), left)
                    };
                    let depth = frames.len();
                    let Some(caller) = frames.last_mut() else {
                        self.pay(tx, sender, left, success, floor);
                        return Outcome::Halted(halt);
                    };
                    if hook {
                        self.resume_from_hook(refund);
                        if !success {
                            self.hook_reverted = Some(match halt {
                                Halt::Revert(data) => data,
                                Halt::Stop
                                | Halt::Return(_)
                                | Halt::OutOfGas
                                | Halt::InvalidOpcode(_)
                                | Halt::InvalidJump
                                | Halt::StackUnderflow
                                | Halt::StackOverflow
                                | Halt::MemoryLimit
                                | Halt::StateChangeInStaticCall
                                | Halt::ReturnDataOutOfBounds
                                | Halt::PrecompileFailed
                                | Halt::InitCodeSizeLimit
                                | Halt::CreateCollision
                                | Halt::InvalidDeployedCode => Vec::new(),
                            });
                        }
                        continue;
                    }
                    caller.gas += left.cast_signed();
                    if execute {
                        caller.return_data = Vec::new();
                        caller.push(U256::from(1u8));
                        continue;
                    }
                    if let Some(out) = deploy {
                        let end = if success {
                            End {
                                status: Status::Ok,
                                output: Vec::new(),
                            }
                        } else {
                            End {
                                status: Status::Revert,
                                output: match halt {
                                    Halt::Revert(data) => data,
                                    Halt::Stop
                                    | Halt::Return(_)
                                    | Halt::OutOfGas
                                    | Halt::InvalidOpcode(_)
                                    | Halt::InvalidJump
                                    | Halt::StackUnderflow
                                    | Halt::StackOverflow
                                    | Halt::MemoryLimit
                                    | Halt::StateChangeInStaticCall
                                    | Halt::ReturnDataOutOfBounds
                                    | Halt::PrecompileFailed
                                    | Halt::InitCodeSizeLimit
                                    | Halt::CreateCollision
                                    | Halt::InvalidDeployedCode => Vec::new(),
                                },
                            }
                        };
                        self.deployed(caller, out, (depth, created), end, 0);
                        continue;
                    }
                    if create {
                        // Only a revert's data is kept (evm2's `create_with`).
                        caller.return_data = match halt {
                            Halt::Revert(data) => data,
                            Halt::Stop
                            | Halt::Return(_)
                            | Halt::OutOfGas
                            | Halt::InvalidOpcode(_)
                            | Halt::InvalidJump
                            | Halt::StackUnderflow
                            | Halt::StackOverflow
                            | Halt::MemoryLimit
                            | Halt::StateChangeInStaticCall
                            | Halt::ReturnDataOutOfBounds
                            | Halt::PrecompileFailed
                            | Halt::InitCodeSizeLimit
                            | Halt::CreateCollision
                            | Halt::InvalidDeployedCode => Vec::new(),
                        };
                        caller.push(if success { created } else { U256::ZERO });
                        continue;
                    }
                    let data = match halt {
                        Halt::Return(data) | Halt::Revert(data) => data,
                        Halt::Stop
                        | Halt::OutOfGas
                        | Halt::InvalidOpcode(_)
                        | Halt::InvalidJump
                        | Halt::StackUnderflow
                        | Halt::StackOverflow
                        | Halt::MemoryLimit
                        | Halt::StateChangeInStaticCall
                        | Halt::ReturnDataOutOfBounds
                        | Halt::PrecompileFailed
                        | Halt::InitCodeSizeLimit
                        | Halt::CreateCollision
                        | Halt::InvalidDeployedCode => Vec::new(),
                    };
                    let n = data.len().min(out.1);
                    slice_mut(&mut caller.memory, (out.0, n))
                        .copy_from_slice(data.get(..n).unwrap_or_default());
                    caller.return_data = data;
                    // The call popped more than this pushes back.
                    caller.push(flag(success));
                }
                Exit::Call(call) => match (
                    call.to == SVM || call.to == CHEATCODES || call.to == CONSOLE,
                    self.enter(frame, call, depth),
                ) {
                    (_, Ok(Some(callee))) => {
                        self.record_enter(&callee);
                        frames.push(callee);
                    }
                    // A cheat's or `console.log`'s end leaves pranks as they are, as in forge.
                    (true, Ok(None)) => {}
                    (false, Ok(None)) => self.prank_end(depth),
                    (_, Err(stop)) => {
                        self.world.revert(start);
                        return match stop {
                            Stop::Unsupported(what) => {
                                // At the call, which `run` already stepped past.
                                let pc = frame
                                    .code
                                    .analysis()
                                    .pcs
                                    .get(frame.index - 1)
                                    .copied()
                                    .unwrap_or(NONE);
                                let address = frame.code_address;
                                Outcome::Unsupported { what, address, pc }
                            }
                            Stop::AssertionFailed => Outcome::AssertionFailed,
                            Stop::AssumedAway => Outcome::AssumedAway,
                            Stop::Diverged(divergence) => Outcome::Diverged(divergence),
                        };
                    }
                },
                Exit::Create(create) => {
                    if let Some(init) = self.create(frame, create, depth) {
                        self.record_enter(&init);
                        frames.push(init);
                    } else {
                        self.prank_end(depth);
                    }
                }
                Exit::Diverged(divergence) => {
                    self.world.revert(start);
                    return Outcome::Diverged(divergence);
                }
                Exit::JumpLimit => {
                    self.world.revert(start);
                    return Outcome::JumpLimit;
                }
                Exit::Fast => {}
                Exit::Hook(hook) => {
                    if let Some(callee) = self.start_hook(frame, hook, depth) {
                        self.record_enter(&callee);
                        frames.push(callee);
                    }
                }
            }
        }
    }

    /// The callback of a hooked access by `caller`, one of `depth` frames, as forge starts
    /// it: given the caller's gas, with the cheat state it runs without set aside. `None` if
    /// it ends at once, as with no code, or fails to start, too deep.
    fn start_hook(&mut self, caller: &Frame, hook: Hook, depth: usize) -> Option<Frame> {
        if depth > DEPTH_LIMIT {
            self.hook_reverted = Some(Vec::new());
            return None;
        }
        self.touch(hook.account);
        let id = self.world.id(hook.account, &self.empty);
        let (_, code) = self.runnable_at(id)?;
        self.suspended = Some(Box::new(Suspended {
            expects: std::mem::take(&mut self.expects),
            emits: std::mem::take(&mut self.carried.emits),
            calls: std::mem::take(&mut self.carried.calls),
            mocks: std::mem::take(&mut self.carried.mocks),
            records: std::mem::take(&mut self.carried.records),
        }));
        let snapshot = self.world.snapshot();
        let mut frame = self.frame(
            code,
            hook.account,
            hook.account,
            id,
            CHEATCODES,
            U256::ZERO,
            hook.input,
            false,
            (0, 0),
            snapshot,
            u64::try_from(caller.gas).unwrap_or(0),
        );
        frame.hook = true;
        Some(frame)
    }

    /// After a callback ended: puts back the cheat state it ran without, and the refund
    /// counter as it was before it, as forge gives the frame that accessed storage its gas
    /// back.
    fn resume_from_hook(&mut self, refund: i64) {
        self.refund = refund;
        if let Some(suspended) = self.suspended.take() {
            let suspended = *suspended;
            self.expects = suspended.expects;
            self.carried.emits = suspended.emits;
            self.carried.calls = suspended.calls;
            self.carried.mocks = suspended.mocks;
            self.carried.records = suspended.records;
        }
    }

    /// The start of a transaction that calls `to` with `gas`: the frame that runs its code,
    /// or, for a precompile or an account without code, how the transaction ended, paid
    /// for.
    fn call_tx(
        &mut self,
        tx: &Tx,
        to: Address,
        sender: usize,
        gas: u64,
        floor: u64,
    ) -> Result<Frame, Halt> {
        let target = self.world.find(to);
        let before = self.world.snapshot();
        self.debit_at(sender, tx.value);
        self.receive(to, tx.value);
        if self.config.hardfork.has_precompile(to) {
            let (halt, left) = match self.precompile(to, &tx.input, gas) {
                Called::Returned { gas_used, output } => (Halt::Return(output), gas - gas_used),
                Called::Reverted { gas_used, output } => (Halt::Revert(output), gas - gas_used),
                Called::OutOfGas => (Halt::OutOfGas, 0),
                Called::Failed => (Halt::PrecompileFailed, 0),
            };
            let success = matches!(halt, Halt::Return(_));
            if !success {
                self.world.revert(before);
            }
            self.pay(tx, sender, left, success, floor);
            return Err(halt);
        }
        // A delegation runs its delegate's code in the target's account. Until Amsterdam
        // (EIP-2780) reading the delegate costs nothing here, but it warms it (evm2's
        // `prepare_initial_frame`).
        let designated = self.delegation(to);
        let runnable = match designated {
            Some(delegate) => {
                self.touch(delegate);
                self.runnable(delegate)
            }
            None => target.and_then(|id| self.runnable_at(id)),
        };
        // An account the value created has no code.
        let (Some((callee, code)), Some(target)) = (runnable, target) else {
            self.pay(tx, sender, gas, true, floor);
            return Err(Halt::Stop);
        };
        let account = if designated.is_some() { target } else { callee };
        Ok(self.frame(
            code,
            designated.unwrap_or(to),
            to,
            account,
            tx.caller,
            tx.value,
            tx.input.clone(),
            false,
            (0, 0),
            before,
            gas,
        ))
    }

    /// Whether a create can't put an account at `address`: one is there with code or a
    /// nonce. Storage isn't checked, as evm2's `create_account` doesn't.
    fn collides(&self, address: Address) -> bool {
        self.world
            .accounts
            .get(&address)
            .is_some_and(|account| !account.code.bytes().is_empty() || account.nonce != 0)
    }

    /// Makes the account a create from the account at index `from` puts at `address`, which
    /// doesn't collide, after the create's snapshot: nonce 1 from EIP-161, and `value` from
    /// `from`, which has it. An account already there keeps the wei it holds, which wraps
    /// modulo `2^256` with `value`, as in evm2's `create_account`.
    fn begin_create(&mut self, from: usize, address: Address, value: U256) -> usize {
        let account = self.world.id(address, &self.empty);
        self.world.mark_created(account);
        if self.config.hardfork.created_nonce() == 1 {
            self.world.bump_nonce_at(account);
        }
        self.debit_at(from, value);
        self.credit_at(account, value);
        account
    }

    fn record_enter(&mut self, frame: &Frame) {
        if R::ON && frame.recorded() {
            if frame.create {
                self.rec.enter_init(frame.address);
            } else {
                self.rec.enter(frame.code_address);
            }
        }
    }

    /// Ends a transaction that halted with `left` gas: the refund (the code's only after a
    /// success, the authorizations' always, capped at a half of the gas spent before EIP-3529
    /// and a fifth since), the calldata floor (EIP-7623), then the sender gets back what it
    /// didn't use and the coinbase the tip, as evm2's `default_settle_gas` does.
    fn pay(&mut self, tx: &Tx, sender: usize, left: u64, success: bool, floor: u64) {
        let fork = self.config.hardfork;
        let spent = tx.gas_limit - left;
        let quotient = self.gas().refund_quotient;
        let own = if success {
            u64::try_from(self.refund).unwrap_or(0)
        } else {
            0
        };
        let mut refund = (own + self.authorization_refund).min(spent / quotient);
        let mut used = spent - refund;
        if used < floor {
            used = floor;
            refund = 0;
        }
        self.gas_used = used;
        self.gas_refunded = refund;
        // Both at most the prepaid fee, which fit.
        if let Some(back) = fee(tx.gas_limit - used, tx.gas_price) {
            self.credit_at(sender, back);
        }
        let tip = if fork >= Hardfork::London {
            tx.gas_price - self.block.basefee
        } else {
            tx.gas_price
        };
        if let Some(tip) = fee(used, tip) {
            self.credit(self.block.coinbase, tip);
        }
    }

    /// Warms what the access list names and sets the delegations the authorizations make,
    /// after the sender's nonce went up, as evm2's handler does (`validate_sender_and_bump_nonce`,
    /// `warm_access_list`, `apply_auth_list`). evm2 warms the slots first, in a set of its own;
    /// here warming a slot makes its account, so the slots go last, and an authorization never
    /// sees an account only they would make.
    fn apply_lists(&mut self, lists: &TxLists) {
        for (address, _) in &lists.access_list {
            self.touch(*address);
        }
        let chain_id = self.block.chain_id;
        for authorization in &lists.authorizations {
            if !(authorization.chain_id.is_zero() || authorization.chain_id == chain_id)
                || authorization.nonce == u64::MAX
            {
                continue;
            }
            let Some(authority) = authorization.authority else {
                continue;
            };
            self.touch(authority);
            let found = self.world.find(authority);
            let code = self.code_of(authority);
            if !code.bytes().is_empty() && self.delegation(authority).is_none() {
                continue;
            }
            if authorization.nonce != found.map_or(0, |id| self.world.nonce_at(id)) {
                continue;
            }
            if found.is_some() {
                self.authorization_refund += AUTHORIZATION_REFUND;
            }
            let id = self.world.id(authority, &self.empty);
            let code = cheats::delegation_code(authorization.address);
            self.world
                .set_code_at(id, Rc::new(Code::new(&code, self.config.hardfork)));
            self.world.bump_nonce_at(id);
        }
        for (address, slots) in &lists.access_list {
            if slots.is_empty() {
                continue;
            }
            let id = self.world.id(*address, &self.empty);
            for &key in slots {
                self.world.sload(id, key);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "a frame's context, built in two places"
    )]
    fn frame(
        &mut self,
        code: Rc<Code>,
        code_address: Address,
        address: Address,
        account: usize,
        caller: Address,
        value: U256,
        input: Vec<u8>,
        is_static: bool,
        out: (usize, usize),
        snapshot: usize,
        gas: u64,
    ) -> Frame {
        Frame {
            code,
            index: 0,
            stack: self.stacks.pop().unwrap_or_else(words_buffer),
            height: 0,
            memory: self.memories.pop().unwrap_or_default(),
            return_data: Vec::new(),
            address,
            account,
            code_address,
            caller,
            value,
            input,
            is_static,
            out,
            snapshot,
            logs: self.logs.len(),
            recorded: self.carried.records.mark(),
            gas: gas.cast_signed(),
            refund: self.refund,
            create: false,
            create2: false,
            isolated: false,
            deploy: None,
            execute: false,
            hook: false,
        }
    }

    /// Starts the inner transaction of a call or create [`Config::isolate`] runs, given
    /// `given` gas, with `input` as its calldata or initcode: the gas its first frame gets,
    /// or `None` if evm2 would reject it, which forge turns into a revert that gives all the
    /// gas back. The caller checked the value against the sender's balance, and its nonce.
    /// Warms the coinbase; the caller warms the sender and the callee.
    fn enter_isolated(&mut self, input: &[u8], create: bool, given: u64) -> Option<u64> {
        let fork = self.config.hardfork;
        let (intrinsic, floor) = intrinsic_gas(input, fork, create);
        let block = u64::try_from(self.block.gas_limit).unwrap_or(u64::MAX);
        let uncapped = given.saturating_add(intrinsic);
        let limit = uncapped.min(block);
        // Over the uncapped limit, forge turns the floor check off and charges it afterwards.
        if intrinsic > limit || (floor <= uncapped && floor > limit) {
            return None;
        }
        self.isolated = Some(Isolated {
            given,
            limit,
            floor,
            refund: self.refund,
            basefee: self.block.basefee,
            gas_price: self.gas_price,
        });
        self.refund = 0;
        self.block.basefee = U256::ZERO;
        self.gas_price = U256::ZERO;
        self.world.enter_child();
        if fork >= Hardfork::Shanghai {
            self.world.touch(self.block.coinbase);
        }
        Some(limit - intrinsic)
    }

    /// Ends the inner transaction [`Interp::enter_isolated`] started, whose first frame
    /// ended with `left` gas: the gas the caller gets back. The caller pays what the
    /// transaction used before its refund, at least its calldata floor, all it gave if that
    /// is more, and all of it after a failure other than a revert (evm2's
    /// `InstrStop::is_frame_revert`). After a success the transaction's refund, capped as at a
    /// transaction's end and dropped if the floor applies, joins the caller's.
    fn leave_isolated(&mut self, success: bool, reverted: bool, left: u64) -> u64 {
        let Some(isolated) = self.isolated.take() else {
            return left;
        };
        let spent = isolated.limit - left;
        let used = spent.max(isolated.floor);
        let refund = if success {
            let quotient = self.gas().refund_quotient;
            let refund = u64::try_from(self.refund)
                .unwrap_or(0)
                .min(spent / quotient);
            if spent - refund < isolated.floor {
                0
            } else {
                refund
            }
        } else {
            0
        };
        self.refund = isolated.refund + refund.cast_signed();
        self.block.basefee = isolated.basefee;
        self.gas_price = isolated.gas_price;
        self.world.leave_child();
        if success || reverted {
            isolated.given.saturating_sub(used)
        } else {
            0
        }
    }

    /// Ends `frame`: a failed one restores the world and the refund counter and drops its
    /// logs. Its buffers go back to the pool.
    fn end(&mut self, frame: Frame, success: bool) {
        let Frame {
            stack,
            mut memory,
            snapshot,
            logs,
            recorded,
            refund,
            ..
        } = frame;
        if !success {
            self.world.revert(snapshot);
            self.logs.truncate(logs);
            self.carried.records.fail(recorded);
            self.refund = refund;
        }
        memory.clear();
        self.stacks.push(stack);
        self.memories.push(memory);
    }

    /// The end of initcode that succeeded with `left` gas, as evm2's `validate_create_output`: the
    /// code it returned is deployed, or the create fails, consuming all the gas, if that
    /// code is over the size limit (EIP-170), starts with `0xEF` (EIP-3541, from London), or
    /// costs more to deposit than is left. Gives the halt to report (a deployment returns
    /// its code, even from initcode that stopped, where evm2 reports the stop), whether the create
    /// succeeded, and the gas left.
    fn deposit(&mut self, frame: &Frame, halt: Halt, left: u64) -> (Halt, bool, u64) {
        let fork = self.config.hardfork;
        let code = match halt {
            Halt::Return(data) => data,
            Halt::Stop
            | Halt::Revert(_)
            | Halt::OutOfGas
            | Halt::InvalidOpcode(_)
            | Halt::InvalidJump
            | Halt::StackUnderflow
            | Halt::StackOverflow
            | Halt::MemoryLimit
            | Halt::StateChangeInStaticCall
            | Halt::ReturnDataOutOfBounds
            | Halt::PrecompileFailed
            | Halt::InitCodeSizeLimit
            | Halt::CreateCollision
            | Halt::InvalidDeployedCode => Vec::new(),
        };
        let schedule = self.gas();
        if schedule.code_size_limit && code.len() > self.config.code_size_limit {
            return (Halt::InvalidDeployedCode, false, 0);
        }
        if fork >= Hardfork::London && code.first() == Some(&0xef) {
            return (Halt::InvalidDeployedCode, false, 0);
        }
        let Some(left) = left.checked_sub(CODE_DEPOSIT * code.len() as u64) else {
            if schedule.deposit_fails {
                return (Halt::OutOfGas, false, 0);
            }
            // Frontier: the account stays, with no code.
            return (Halt::Return(Vec::new()), true, left);
        };
        self.world
            .set_code_at(frame.account, Rc::new(Code::new(&code, fork)));
        (Halt::Return(code), true, left)
    }

    /// Starts `create` from `caller`, in evm2's order (`create_preaccess_failure`): the frame
    /// that runs the initcode, or `None` if the create failed before it, with 0 pushed. Too
    /// deep, too little balance or a nonce at its maximum give the gas back; a collision
    /// consumes it. The creator's nonce goes up before the address is known, and stays up whatever
    /// happens next. A prank by `caller` makes its sender the creator, as forge's does.
    fn create(&mut self, caller: &mut Frame, create: Create, depth: usize) -> Option<Frame> {
        let Create {
            value,
            init,
            salt,
            gas,
            deploy,
        } = create;
        caller.return_data.clear();
        let from = self
            .apply_prank(depth, caller.address)
            .unwrap_or(caller.address);
        let isolated = self.config.isolate && depth == 1 && salt.is_none();
        // An isolated create is a transaction of its own, which pays its intrinsic gas
        // before its frame fails for want of value.
        let underfunded = self.world.balance(from) < value;
        if depth > DEPTH_LIMIT || (underfunded && !isolated) {
            let name = if depth > DEPTH_LIMIT {
                "CallTooDeep"
            } else {
                "OutOfFunds"
            };
            self.create_failed(caller, (depth, deploy), Status::Refused(name), gas);
            return None;
        }
        let from_id = if from == caller.address {
            caller.account
        } else {
            self.world.id(from, &self.empty)
        };
        let nonce = self.world.nonce_at(from_id);
        if nonce == u64::MAX {
            // revm 43 reported it as a `Return` that made no account. evm2 reports
            // `NonceOverflow`, a frame revert (`InstrStop::is_frame_revert`): not followed yet.
            self.create_failed(caller, (depth, deploy), Status::Ok, gas);
            return None;
        }
        let gas = if isolated {
            let Some(gas) = self.enter_isolated(&init, true, gas) else {
                // forge turns a transaction evm2 rejects into a revert.
                self.create_failed(caller, (depth, deploy), Status::Revert, gas);
                return None;
            };
            self.world.touch_at(from_id);
            gas
        } else {
            gas
        };
        if underfunded {
            // evm2 counts the frame's `OutOfFunds` as a revert, so its gas goes back. A
            // create transaction's nonce goes up in its frame, after that check.
            let left = self.leave_isolated(false, true, gas);
            self.create_failed(caller, (depth, deploy), Status::Refused("OutOfFunds"), left);
            return None;
        }
        self.world.bump_nonce_at(from_id);
        let address = match salt {
            Some(salt) => from.create2_from_code(salt.to_be_bytes::<32>(), &init),
            None => from.create(nonce),
        };
        self.world.touch(address);
        if self.collides(address) {
            // A collision consumes the gas, the inner transaction's too.
            if isolated {
                self.leave_isolated(false, false, 0);
            }
            self.create_failed(
                caller,
                (depth, deploy),
                Status::Halted("CreateCollision"),
                0,
            );
            return None;
        }
        let snapshot = self.world.snapshot();
        let account = self.begin_create(from_id, address, value);
        let code = Rc::new(Code::initcode(&init, self.config.hardfork));
        let mut frame = self.frame(
            code,
            address,
            address,
            account,
            from,
            value,
            Vec::new(),
            false,
            (0, 0),
            snapshot,
            gas,
        );
        frame.create = true;
        frame.create2 = salt.is_some();
        frame.isolated = isolated;
        frame.deploy = deploy;
        self.expects.deeper(depth + 1);
        Some(frame)
    }

    /// The end of a frame at `address`, `halt`, as forge's `call_end` or `create_end` (if
    /// `create`) judges it back at `depth` (0 for the transaction's own): the halt the
    /// caller sees, whether that is a success, and the address a create returns. A create's
    /// initcode returned code of length `returned` that it couldn't deploy if that is set and
    /// the create failed; a halt has no data in forge 1.10.1, so only the failure's name tells
    /// the code size limit and EIP-3541 apart.
    fn frame_end(
        &mut self,
        depth: usize,
        halt: Halt,
        returned: Option<usize>,
        (creator, is_static): (Option<(Address, bool)>, bool),
        address: Address,
    ) -> (Halt, bool, U256) {
        // evm2 checks the size first (`validate_create_output`).
        let status = if let (Halt::InvalidDeployedCode, Some(length)) = (&halt, returned)
            && length <= self.config.code_size_limit
        {
            Status::Halted("CreateContractStartingWithEF")
        } else {
            Status::of(&halt)
        };
        let output = match &halt {
            Halt::Return(data) | Halt::Revert(data) => data.clone(),
            Halt::Stop
            | Halt::OutOfGas
            | Halt::InvalidOpcode(_)
            | Halt::InvalidJump
            | Halt::StackUnderflow
            | Halt::StackOverflow
            | Halt::MemoryLimit
            | Halt::StateChangeInStaticCall
            | Halt::ReturnDataOutOfBounds
            | Halt::PrecompileFailed
            | Halt::InitCodeSizeLimit
            | Halt::CreateCollision
            | Halt::InvalidDeployedCode => Vec::new(),
        };
        let mut end = End { status, output };
        let (changed, created) = if let Some((deployer, create2)) = creator {
            match self.expects.create_ended(depth, Some(address), &mut end) {
                Some(true) => (true, EXPECTED_REVERT_ADDRESS),
                Some(false) => (true, word_of(address)),
                None => {
                    // forge 1.10.1 counts only creates that deploy (#18155).
                    if let Halt::Return(code) = &halt {
                        self.carried.calls.created(deployer, create2, code);
                    }
                    (false, word_of(address))
                }
            }
        } else {
            let changed = self.judge_call(depth, (false, is_static), address, &mut end);
            (changed, word_of(address))
        };
        if !changed {
            return (halt, status.is_ok(), created);
        }
        let success = end.status.is_ok();
        let halt = if success {
            Halt::Return(end.output)
        } else {
            Halt::Revert(end.output)
        };
        (halt, success, created)
    }

    /// The creation code of the artifact the string at the head of `args` names.
    fn artifact(&self, args: &[u8]) -> Option<Vec<u8>> {
        let name = std::str::from_utf8(dynamic(args, 0)).ok()?;
        (self.artifacts.as_ref()?)(name)
    }

    /// Starts the `create` a `deployCode` call from `caller` with `gas` asked for, as forge
    /// 1.9's `deploy_code`: the cheat call pays what the opcode would, then gives the initcode
    /// all it has left. The create is a transaction of its own where the opcode's would be,
    /// and the call returns the address made, or what the initcode reverted with, to `out`
    /// when it ends.
    fn deploy_code(
        &mut self,
        caller: &mut Frame,
        out: (usize, usize),
        create: Create,
        (gas, depth): (u64, usize),
    ) -> Option<Frame> {
        let n = create.init.len();
        let shanghai = self.config.hardfork >= Hardfork::Shanghai;
        let mut cost = CREATE;
        if create.salt.is_some() {
            cost += KECCAK_WORD * words(n);
        }
        if shanghai {
            cost += INITCODE_WORD * words(n);
        }
        let refusal = if shanghai && n > self.config.code_size_limit.saturating_mul(2) {
            Some("vm.deployCode: initcode size limit exceeded")
        } else if cost > gas {
            Some("vm.deployCode: out of gas")
        } else {
            None
        };
        if let Some(message) = refusal {
            // It spends all the call's gas.
            let end = End {
                status: Status::Revert,
                output: cheats::cheatcode_error(message),
            };
            let end = self.call_end(depth, (true, caller.is_static), CHEATCODES, end);
            write_back(caller, out, end, 0);
            return None;
        }
        let create = Create {
            gas: gas - cost,
            deploy: Some(out),
            ..create
        };
        let frame = self.create(caller, create, depth);
        if frame.is_none() {
            self.prank_end(depth);
        }
        frame
    }

    /// The cheat call's end for a `deployCode` whose create ended `end`, a success that
    /// made `created` or not: the address, or why it failed, returned to `out`.
    fn deployed(
        &mut self,
        caller: &mut Frame,
        out: (usize, usize),
        (depth, created): (usize, U256),
        end: End,
        left: u64,
    ) {
        let end = match end.status {
            Status::Ok => End {
                status: Status::Ok,
                output: created.to_be_bytes::<32>().to_vec(),
            },
            Status::Revert | Status::Halted(_) | Status::Refused(_) => End {
                status: Status::Revert,
                output: end.output,
            },
        };
        let end = self.call_end(depth, (true, caller.is_static), CHEATCODES, end);
        write_back(caller, out, end, left);
    }

    /// Gives `caller` the end of a create that failed before its initcode ran, `status` by
    /// evm2's account, with `left` gas back, as forge's `create_end` judges it: 0, or address
    /// 1 if it met an expected revert.
    fn create_failed(
        &mut self,
        caller: &mut Frame,
        (depth, deploy): (usize, Option<(usize, usize)>),
        status: Status,
        left: u64,
    ) {
        let mut end = End {
            status,
            output: Vec::new(),
        };
        let dummy = self.expects.pending()
            && self.expects.create_ended(depth, None, &mut end) == Some(true);
        if let Some(out) = deploy {
            // revm 43's `Return` that made no account forge reports as a failed create.
            let end = if dummy {
                end
            } else if end.status == Status::Ok {
                End {
                    status: Status::Revert,
                    output: cheats::cheatcode_error("vm.deployCode: contract creation failed"),
                }
            } else {
                End {
                    status: Status::Revert,
                    output: if end.status == Status::Revert {
                        end.output
                    } else {
                        Vec::new()
                    },
                }
            };
            let created = if dummy {
                EXPECTED_REVERT_ADDRESS
            } else {
                U256::ZERO
            };
            self.deployed(caller, out, (depth, created), end, left);
            return;
        }
        caller.return_data = if end.status == Status::Revert {
            end.output
        } else {
            Vec::new()
        };
        caller.push(if dummy {
            EXPECTED_REVERT_ADDRESS
        } else {
            U256::ZERO
        });
        caller.gas += left.cast_signed();
    }

    /// A call with `gas` to the precompile at `to`, which this fork has, as evm2 runs it.
    fn precompile(&self, to: Address, input: &[u8], gas: u64) -> Called {
        precompile::call(self.config.hardfork.precompiles(), to, input, gas)
            .unwrap_or(Called::Failed)
    }

    /// Starts `call` from `caller`: the callee's frame, or `None` if the call ended without
    /// running code (it failed, or the account has none), with its flag pushed and the gas it
    /// was given back with the caller.
    fn enter(
        &mut self,
        caller: &mut Frame,
        call: Call,
        depth: usize,
    ) -> Result<Option<Frame>, Stop> {
        if call.to == SVM || call.to == CHEATCODES {
            if !self.config.cheatcodes {
                return Err(Stop::Unsupported(if call.to == SVM {
                    Unsupported::svm(&call.input)
                } else {
                    Unsupported::cheatcode(&call.input)
                }));
            }
            // The call's pc: the caller resumes after it.
            let at = (!caller.create).then(|| {
                let pc = caller
                    .code
                    .analysis()
                    .pcs
                    .get(caller.index.wrapping_sub(1))
                    .copied();
                (caller.code_address, pc.unwrap_or(NONE))
            });
            // Answered without a frame, all the gas it was given back, as Echidna's hevm
            // and the fuzz-corpus replay do.
            let (success, output) = self.cheat(
                call.to,
                (
                    caller.address,
                    caller.is_static || matches!(call.kind, Kind::StaticCall),
                ),
                (&call.input, at),
                depth,
            )?;
            if let Some(create) = self.deploy.take() {
                return Ok(self.deploy_code(caller, call.out, create, (call.gas, depth)));
            }
            if let Some(input) = self.execute.take() {
                // As the engine runs it: the running code, at its address, called by it with
                // no value, given the gas the cheat call got.
                let snapshot = self.world.snapshot();
                let mut frame = self.frame(
                    Rc::clone(&caller.code),
                    caller.code_address,
                    caller.address,
                    caller.account,
                    caller.address,
                    U256::ZERO,
                    input,
                    caller.is_static,
                    (0, 0),
                    snapshot,
                    call.gas,
                );
                frame.execute = true;
                return Ok(Some(frame));
            }
            let status = if success { Status::Ok } else { Status::Revert };
            let end = self.call_end(
                depth,
                (true, caller.is_static),
                call.to,
                End { status, output },
            );
            write_back(caller, call.out, end, call.gas);
            return Ok(None);
        }
        let console = call.to == CONSOLE;
        if !console {
            self.expects.deeper(depth + 1);
        }
        // A `mockFunction` runs another account's code, which forge sets before its cheats see
        // the call, loading that account. This is forge 1.9.0's warmth: 1.10.1 stopped loading
        // it, by accident, and `Semantics::Forge` keeps 1.9.0's here.
        let code_address = match self.carried.mocks.redirect(call.to, &call.input) {
            Some(target) => {
                self.load_account(target);
                target
            }
            None => call.to,
        };
        if !console && !self.carried.calls.is_empty() {
            // forge counts the call as it starts, before mocks and the depth limit.
            let value = match call.kind {
                Kind::DelegateCall => None,
                Kind::StaticCall => Some(U256::ZERO),
                Kind::Call | Kind::CallCode => Some(call.value),
            };
            self.carried.calls.called(code_address, &call.input, value);
        }
        let isolate = self.config.isolate && depth == 1;
        let (address, from, value, is_static, transfer) = match call.kind {
            Kind::Call => (call.to, caller.address, call.value, caller.is_static, true),
            Kind::CallCode => (
                caller.address,
                caller.address,
                call.value,
                caller.is_static,
                true,
            ),
            Kind::DelegateCall => (
                caller.address,
                caller.caller,
                caller.value,
                caller.is_static,
                false,
            ),
            Kind::StaticCall => (call.to, caller.address, U256::ZERO, true, false),
        };
        // A delegate prank runs a `DELEGATECALL` in its sender's account, from it. forge's
        // cheats leave a call to `console.log` alone, so it neither gets nor uses a prank.
        let delegated = (!console)
            .then(|| self.delegate_prank(depth, call.kind))
            .flatten();
        let (address, from) = delegated.map_or((address, from), |sender| (sender, sender));
        // A prank's sender is the call's caller, so it pays the value, as in forge, which
        // swaps the caller before evm2 checks and moves the balance.
        let pranked = (!console).then(|| self.apply_prank(depth, from)).flatten();
        let (from, payer) = match pranked {
            Some(sender) => (sender, self.world.find(sender)),
            None => (from, Some(caller.account)),
        };
        // A `DELEGATECALL` has no value of its own.
        let mock_value = (!matches!(call.kind, Kind::DelegateCall)).then_some(value);
        if let Some((index, (ok, output))) =
            self.carried
                .mocks
                .find(code_address, &call.input, mock_value)
        {
            // forge answers before the depth limit and before it would run the call as a
            // transaction of its own, giving back all the call's gas. A value its payer can't
            // pay fails the call, the answer kept for the next.
            caller.return_data.clear();
            caller.gas += call.gas.cast_signed();
            let payable = payer.map_or(U256::ZERO, |id| self.world.balance_at(id));
            if transfer && payable < value {
                let end = End {
                    status: Status::Refused("OutOfFunds"),
                    output: Vec::new(),
                };
                let end = self.call_end(depth, (console, is_static), address, end);
                write_back(caller, call.out, end, 0);
                return Ok(None);
            }
            self.carried.mocks.advance(index);
            if ok
                && transfer
                && !is_zero(value)
                && let Some(payer) = payer
            {
                self.debit_at(payer, value);
                self.receive(address, value);
            }
            let status = if ok { Status::Ok } else { Status::Revert };
            let end = self.call_end(depth, (console, is_static), address, End { status, output });
            write_back(caller, call.out, end, 0);
            return Ok(None);
        }
        if isolate && matches!(call.kind, Kind::StaticCall) {
            // The coinbase stays warm, as precompiles do: evm2's `warm_base_accounts` warms it.
            // So do accounts with arbitrary storage.
            self.world
                .mark_cold(self.carried.storage_cheats.marked(), caller.address);
            if self.config.hardfork >= Hardfork::Shanghai {
                self.world.touch(self.block.coinbase);
            }
        }
        caller.return_data.clear();
        let payable = payer.map_or(U256::ZERO, |id| self.world.balance_at(id));
        // `depth` frames run, so the callee's depth is `depth`. Failing here is a revert of a
        // frame that never ran (evm2's `is_frame_revert`): its gas goes back.
        let isolated = isolate && matches!(call.kind, Kind::Call);
        // An isolated call is a transaction of its own, which pays its intrinsic gas and
        // bumps the nonce before its frame fails for want of value.
        let underfunded = transfer && payable < value;
        if depth > DEPTH_LIMIT || (underfunded && !isolated) {
            let name = if depth > DEPTH_LIMIT {
                "CallTooDeep"
            } else {
                "OutOfFunds"
            };
            let end = End {
                status: Status::Refused(name),
                output: Vec::new(),
            };
            let end = self.call_end(depth, (console, is_static), address, end);
            write_back(caller, call.out, end, call.gas);
            return Ok(None);
        }
        let gas = if isolated {
            let sender = match payer {
                Some(id) => id,
                None => self.world.id(from, &self.empty),
            };
            let entered = (self.world.nonce_at(sender) != u64::MAX)
                .then(|| self.enter_isolated(&call.input, false, call.gas))
                .flatten();
            let Some(gas) = entered else {
                // forge turns a transaction evm2 rejects into a revert.
                let end = End {
                    status: Status::Revert,
                    output: Vec::new(),
                };
                let end = self.call_end(depth, (console, is_static), address, end);
                write_back(caller, call.out, end, call.gas);
                return Ok(None);
            };
            // Outside the call's snapshot: a failed call keeps it.
            self.world.bump_nonce_at(sender);
            self.world.touch_at(sender);
            self.world.touch(call.to);
            if underfunded {
                // evm2 counts the frame's `OutOfFunds` as a revert, so its gas goes back.
                let left = self.leave_isolated(false, true, gas);
                let end = End {
                    status: Status::Refused("OutOfFunds"),
                    output: Vec::new(),
                };
                let end = self.call_end(depth, (console, is_static), address, end);
                write_back(caller, call.out, end, left);
                return Ok(None);
            }
            gas
        } else {
            call.gas
        };
        let snapshot = self.world.snapshot();
        if transfer && let Some(payer) = payer {
            if !is_zero(value) {
                self.debit_at(payer, value);
            }
            self.receive(address, value);
        }
        if self.config.hardfork.has_precompile(code_address) {
            let (status, left, output) = match self.precompile(code_address, &call.input, gas) {
                Called::Returned { gas_used, output } => (Status::Ok, gas - gas_used, output),
                Called::Reverted { gas_used, output } => (Status::Revert, gas - gas_used, output),
                Called::OutOfGas => (Status::Halted("PrecompileOOG"), 0, Vec::new()),
                Called::Failed => (Status::Halted("PrecompileError"), 0, Vec::new()),
            };
            let (success, reverted) = (status.is_ok(), status == Status::Revert);
            if !success {
                self.world.revert(snapshot);
            }
            let left = if isolated {
                self.leave_isolated(success, reverted, left)
            } else {
                left
            };
            let end = self.call_end(depth, (console, is_static), address, End { status, output });
            write_back(caller, call.out, end, left);
            return Ok(None);
        }
        // A delegation runs its delegate's code in the target's account; the precompile
        // above is the target's own, as evm2 dispatches on the address called (`call_target`).
        let designated = self.delegation(code_address);
        let ran_at = designated.unwrap_or(code_address);
        let Some((callee, code)) = self.runnable(ran_at) else {
            let left = if isolated {
                self.leave_isolated(true, false, gas)
            } else {
                gas
            };
            let end = End {
                status: Status::Ok,
                output: Vec::new(),
            };
            let end = self.call_end(depth, (console, is_static), address, end);
            write_back(caller, call.out, end, left);
            return Ok(None);
        };
        let account = match (call.kind, delegated) {
            (Kind::DelegateCall, Some(sender)) => self.world.id(sender, &self.empty),
            (Kind::Call | Kind::StaticCall, _) => match designated {
                Some(_) => self.world.id(code_address, &self.empty),
                None => callee,
            },
            (Kind::CallCode | Kind::DelegateCall, _) => caller.account,
        };
        let mut frame = self.frame(
            code, ran_at, address, account, from, value, call.input, is_static, call.out, snapshot,
            gas,
        );
        frame.isolated = isolated;
        Ok(Some(frame))
    }

    // Kept apart from `transact`, whose state would otherwise crowd the loop's out of
    // registers: inlined, the instruction index and the code went to memory.
    /// Runs `frame` until it halts or calls, on the code's `fast` stream, or in the
    /// `CAREFUL` copy while the code has none. In `fast`, stack heights are checked where a
    /// section is entered; when one would under- or overflow somewhere, the frame goes on in
    /// the `CAREFUL` copy, which runs `insts` and checks every instruction, and so halts
    /// where evm2 does. `frame.index` is always an index into `insts`.
    #[expect(clippy::too_many_lines, reason = "the dispatch loop")]
    #[inline(never)]
    fn run<const CAREFUL: bool>(&mut self, frame: &mut Frame) -> Exit {
        let held = Rc::clone(&frame.code);
        let code = held.analysis();
        let tr: &Translation = if CAREFUL {
            &NO_TRANSLATION
        } else {
            match code.translation(self.config.translate_after) {
                Some(tr) => tr,
                None => return self.run::<true>(frame),
            }
        };
        let insts = if CAREFUL {
            code.insts.as_slice()
        } else {
            tr.fast.as_slice()
        };
        // The stream's own instructions, before its padding: every jump target is below this.
        let end = insts.len().saturating_sub(PAD);
        let limit = self.config.memory_limit;
        // The fork can't change while a frame runs.
        let schedule = self.gas();
        // The index into the stream run of a jump target, an index into `insts`.
        macro_rules! fast {
            ($orig:expr) => {{
                let orig: u32 = $orig;
                if CAREFUL {
                    orig
                } else {
                    tr.fast_of.get(orig as usize).copied().unwrap_or(NONE)
                }
            }};
        }
        // The `insts` index of instruction `$i`.
        macro_rules! orig {
            ($i:expr) => {
                if CAREFUL {
                    $i
                } else {
                    tr.fast_orig.get($i).copied().unwrap_or(NONE) as usize
                }
            };
        }
        let mut i = if CAREFUL {
            frame.index
        } else {
            match tr.fast_of.get(frame.index).copied() {
                Some(NONE) | None => return self.run::<true>(frame),
                Some(at) => at as usize,
            }
        };
        // The stack height lives here, not in `frame`, so it stays in a register; every
        // exit writes it back.
        let mut sp = frame.height;
        let mut gas = frame.gas;
        let stack: &mut Words = &mut frame.stack;
        // Declared before the macros that read it.
        let mut inst: &Inst;

        // Every exit leaves the loop, so the jumps a trace folded are settled in one place
        // after it (pasted into each exit, that work slowed the whole loop). Unlabeled, since
        // a macro can't name a label from its call site: no exit is inside an inner `loop`
        // (in a `for` or `while`, `break` with a value doesn't compile).
        macro_rules! exit {
            ($exit:expr) => {{
                break $exit;
            }};
        }
        macro_rules! save {
            () => {
                frame.height = sp;
                frame.gas = gas;
            };
        }
        // The static gas charged ahead of instruction `i` for the rest of its segment: with
        // `gas`, evm2's remaining gas there.
        macro_rules! rest {
            () => {
                if CAREFUL {
                    0
                } else {
                    i64::from(tr.fast_rest.get(i).copied().unwrap_or(0))
                }
            };
        }
        // The segment's gas from `fast` instruction `$p` on.
        macro_rules! segment {
            ($p:expr) => {
                i64::from(tr.fast_gas.get($p).copied().unwrap_or(0))
            };
        }
        // Entering a section whose heights are `$heights`, at instruction `$at` of `insts`
        // (only read if the height isn't admitted), whose segment costs `$cost`. Gas below
        // zero runs out at the careful loop's first instruction.
        macro_rules! enter {
            ($heights:expr, $at:expr, $cost:expr) => {
                if !CAREFUL {
                    let cost: i64 = $cost;
                    if !$heights.admit(sp) || gas < cost {
                        if self.settle_at(tr, i, $at) {
                            frame.index = orig!(i);
                            save!();
                            return Exit::JumpLimit;
                        }
                        frame.index = $at;
                        save!();
                        return self.run::<true>(frame);
                    }
                    gas -= cost;
                }
            };
        }
        // Entering the section that starts at instruction `$at` of `insts`, at `fast`
        // instruction `$p`: a `JUMPDEST` there charges its segment itself.
        macro_rules! block {
            ($at:expr, $p:expr) => {
                if !CAREFUL {
                    let (at, p): (usize, usize) = ($at, $p);
                    let cost = if insts.get(p).is_some_and(|next| next.op == Op::JumpDest) {
                        0
                    } else {
                        segment!(p)
                    };
                    enter!(
                        tr.blocks.get(at).copied().unwrap_or(Heights::NEVER),
                        at,
                        cost
                    );
                }
            };
        }
        // Any halt but running out of gas is one evm2 reaches only with its remaining gas at
        // zero or more: below that, evm2 ran out of gas before it. The careful loop can start
        // below zero too, after a segment that fell back to it.
        macro_rules! halt {
            ($halt:expr) => {{
                let halt = $halt;
                let halt = if gas + rest!() < 0 {
                    Halt::OutOfGas
                } else {
                    halt
                };
                exit!(Exit::Halt(halt))
            }};
        }
        // Spends `$cost` gas, after the static gas: evm2 runs out where its remaining gas, not
        // `gas`, is short of it. When only the part charged ahead covers it, `gas` goes below
        // zero, and the segment runs out of gas by its end.
        macro_rules! charge {
            ($cost:expr) => {{
                let cost = i64::try_from($cost).unwrap_or(i64::MAX);
                if gas < cost && gas.saturating_add(rest!()) < cost {
                    exit!(Exit::Halt(Halt::OutOfGas));
                }
                gas -= cost;
            }};
        }
        // Before recording: a segment can run past where evm2 ran out of gas, on gas its
        // entry charged ahead, and nothing it does there may be seen.
        macro_rules! paid {
            () => {
                if R::ON && gas + rest!() < 0 {
                    exit!(Exit::Halt(Halt::OutOfGas));
                }
            };
        }
        // A size as an index, charging `$per` gas a word: one past `usize` runs out of gas.
        macro_rules! sized {
            ($size:expr, $per:expr) => {{
                let Some(n) = small($size) else {
                    exit!(Exit::Halt(Halt::OutOfGas));
                };
                charge!(words(n).saturating_mul($per));
                n
            }};
        }
        // Unchecked: the height was checked against the instruction's before it began.
        macro_rules! pop {
            () => {{
                sp -= 1;
                peek(stack, sp)
            }};
        }
        macro_rules! push {
            ($v:expr) => {{
                let v = $v;
                poke(stack, sp, v);
                sp += 1;
            }};
        }
        // The instructions `slots` lists: operands from slots `a` and `b`, the result to
        // slot `d`, then the height moves by the instruction's delta.
        macro_rules! at {
            ($slot:expr) => {
                sp.wrapping_add_signed(isize::from($slot))
            };
        }
        macro_rules! in0 {
            () => {
                peek(stack, at!(inst.a))
            };
        }
        macro_rules! in1 {
            () => {
                peek(stack, at!(inst.b))
            };
        }
        macro_rules! done {
            () => {
                sp = sp.wrapping_add_signed(inst.delta())
            };
        }
        macro_rules! out {
            ($v:expr) => {{
                let v = $v;
                poke(stack, at!(inst.d), v);
                done!();
            }};
        }
        // The variants whose first operand is `arg`: the height stays.
        macro_rules! put {
            ($v:expr) => {{
                let v = $v;
                poke(stack, at!(inst.d), v);
            }};
        }
        // Where a comparison at instruction `$i` of the stream runs, for
        // [`Recorder::compare`]: none in initcode, whose pcs aren't its account's code's.
        macro_rules! compared_at {
            ($i:expr) => {
                (!frame.create).then(|| {
                    let pc = code.pcs.get($i).copied().unwrap_or(NONE);
                    (frame.code_address, pc)
                })
            };
        }
        macro_rules! compare_imm {
            ($kind:expr, |$a:ident $(: $t:ty)?, $b:ident| $body:expr) => {{
                let ($a, $b) = (U256::from(inst.arg), in1!());
                if R::COMPARE {
                    self.rec.compare(compared_at!(orig!(i)), $kind, $a, $b);
                }
                put!($body);
            }};
        }
        macro_rules! bin_imm {
            (|$a:ident $(: $t:ty)?, $b:ident| $body:expr) => {{
                let ($a, $b) = (U256::from(inst.arg), in1!());
                put!($body);
            }};
            ($f:path) => {{
                let (a, b) = (U256::from(inst.arg), in1!());
                put!($f(a, b));
            }};
        }
        // Nearly every `MLOAD` and `MSTORE` lands in memory already there, which is within the
        // limit since memory grows only through `region`; only the rest go through it.
        macro_rules! mload {
            ($offset:expr) => {{
                let offset: U256 = $offset;
                let within = small(offset)
                    .and_then(|at| frame.memory.get(at..))
                    .and_then(<[u8]>::first_chunk::<32>);
                match within {
                    Some(word) => U256::from_be_bytes(*word),
                    None => {
                        let r = mem!(offset, U256::from(32u8));
                        let mut word = [0u8; 32];
                        word.copy_from_slice(slice(&frame.memory, r));
                        U256::from_be_bytes(word)
                    }
                }
            }};
        }
        macro_rules! mstore {
            ($offset:expr, $v:expr) => {{
                let (offset, v): (U256, U256) = ($offset, $v);
                let within = small(offset)
                    .and_then(|at| frame.memory.get_mut(at..))
                    .and_then(<[u8]>::first_chunk_mut::<32>);
                match within {
                    Some(word) => *word = v.to_be_bytes::<32>(),
                    None => {
                        let r = mem!(offset, U256::from(32u8));
                        slice_mut(&mut frame.memory, r).copy_from_slice(&v.to_be_bytes::<32>());
                    }
                }
            }};
        }
        macro_rules! calldataload {
            ($at:expr) => {{
                let mut word = [0u8; 32];
                copy_padded(&mut word, &frame.input, $at);
                U256::from_be_bytes(word)
            }};
        }
        // As forge's step hook notes an access for `record`: before the instruction runs, so
        // even one that then fails, its static gas included, but only where evm2 got that far.
        macro_rules! record {
            ($key:expr, $write:expr, $static:expr) => {
                if self.carried.records.recording && gas + rest!() + $static >= 0 {
                    self.carried.records.access(frame.address, $key, $write);
                }
            };
        }
        // Symbolic and arbitrary storage, before an access to slot `key` of the frame's account.
        macro_rules! storage_cheats {
            ($key:expr, $access:expr) => {
                if self.carried.storage_cheats.active()
                    && let Err(divergence) =
                        self.before_storage((frame.address, frame.account), $key, $access)
                {
                    frame.index = orig!(i);
                    exit!(Exit::Diverged(divergence));
                }
            };
        }
        macro_rules! sload {
            ($key:expr) => {{
                let key: U256 = $key;
                record!(key, false, schedule.sload);
                storage_cheats!(key, Access::Sload);
                let (value, cold) = self.world.sload(frame.account, key);
                if cold {
                    charge!(schedule.cold_sload);
                }
                // Once paid for: a read that runs out of gas recorded nothing.
                paid!();
                if R::ON {
                    self.rec.storage(frame.address, key, false);
                }
                value
            }};
        }
        // An account an instruction reads: a cold one costs more.
        macro_rules! account {
            ($word:expr) => {{
                let address = address_of($word);
                if self.touch(address) {
                    charge!(schedule.cold_account);
                }
                address
            }};
        }
        // A fused `JUMPI`, taken if `$taken`, which reads slots before the height moves.
        macro_rules! branch {
            ($taken:expr) => {{
                let taken = $taken;
                paid!();
                sp = at!(inst.d);
                i += 1;
                if R::ON {
                    let pc = code.pcs.get(orig!(i)).copied().unwrap_or(NONE);
                    self.rec.branch(frame.code_address, pc, taken);
                }
                if taken {
                    let (to, jumps) = target!();
                    jump!(to, jumps);
                }
                block!(orig!(i) + 1, i + 1);
            }};
        }
        // The body is pasted in, not called as a closure: closures that don't depend on
        // `R` are shared by both instances of `run`, and LLVM then stops inlining them.
        macro_rules! compare {
            ($kind:expr, |$a:ident $(: $t:ty)?, $b:ident| $body:expr) => {{
                let ($a, $b) = (in0!(), in1!());
                if R::COMPARE {
                    self.rec.compare(compared_at!(orig!(i)), $kind, $a, $b);
                }
                out!($body);
            }};
        }
        macro_rules! bin {
            (|$a:ident $(: $t:ty)?, $b:ident| $body:expr) => {{
                let ($a, $b) = (in0!(), in1!());
                out!($body);
            }};
            ($f:path) => {{
                let (a, b) = (in0!(), in1!());
                out!($f(a, b));
            }};
        }
        // Grows memory to cover `$size` bytes at `$offset`, in whole words, charging for the
        // growth, and gives where they are; an empty region touches nothing. An offset or size
        // past `usize` runs out of gas, as in evm2 (`InvalidOperandOOG`); growing past
        // `Config::memory_limit` halts, as evm2 does past its own (`MemoryLimitOOG`).
        macro_rules! mem {
            ($offset:expr, $size:expr) => {{
                let (offset, size): (U256, U256) = ($offset, $size);
                if is_zero(size) {
                    (0, 0)
                } else {
                    let region = small(offset)
                        .zip(small(size))
                        .and_then(|(offset, size)| Some((offset, offset.checked_add(size)?)));
                    let Some((offset, end)) = region else {
                        exit!(Exit::Halt(Halt::OutOfGas));
                    };
                    if end > frame.memory.len() {
                        let new = words(end);
                        let old = words(frame.memory.len());
                        charge!(memory_gas(new) - memory_gas(old));
                        let Some(len) = usize::try_from(new * 32).ok().filter(|&len| len <= limit)
                        else {
                            halt!(Halt::MemoryLimit);
                        };
                        frame.memory.resize(len, 0);
                    }
                    (offset, end - offset)
                }
            }};
        }
        // A fused jump's target and the jumps it stands for (see `TARGET`).
        macro_rules! target {
            () => {
                if CAREFUL {
                    (inst.arg, 1)
                } else {
                    (inst.arg & TARGET, u64::from(inst.arg >> 24))
                }
            };
        }
        // A jump to `$target`, past the part of initcode analysed first (`Code::past`): the
        // frame goes on at the target in the code analysed whole, after the accounting `jump!`
        // does. Only where `jump!` finds no target, so the loop pays nothing for it otherwise.
        macro_rules! past {
            ($target:expr, $jumps:expr) => {{
                if let Some((whole, to)) = held.past($target) {
                    frame.code = Rc::new(whole);
                    self.jumps += $jumps;
                    save!();
                    if self.jumps > self.config.jump_limit {
                        frame.index = orig!(i);
                        return Exit::JumpLimit;
                    }
                    frame.index = to as usize;
                    return self.run::<true>(frame);
                }
            }};
        }
        // A jump to `$to` that stands for `$jumps` jumps.
        macro_rules! jump {
            ($to:expr, $jumps:expr) => {
                jump!($to, $jumps, ())
            };
            // `$missed` runs where the jump finds no target, before it halts.
            ($to:expr, $jumps:expr, $missed:expr) => {{
                let to: u32 = $to;
                // No target (`NONE`, or `TARGET` in `fast`) is at `end` or above, since `fast`
                // is kept shorter than `TARGET`; the same test keeps the unchecked fetch in
                // bounds.
                if to as usize >= end {
                    $missed;
                    halt!(Halt::InvalidJump);
                }
                self.jumps += $jumps;
                if self.jumps > self.config.jump_limit {
                    frame.index = orig!(i);
                    save!();
                    return Exit::JumpLimit;
                }
                i = to as usize;
                // Code the careful loop has now run enough of to pay for its translation: on
                // at the target in the fast loop, unless every instruction must be stepped.
                if CAREFUL
                    && !(R::STEP && self.rec.steps())
                    && !self.carried.hooks.any()
                    && code.careful_jump(self.config.translate_after)
                {
                    frame.index = i;
                    save!();
                    return Exit::Fast;
                }
                // A target is a `JUMPDEST`, which in `fast` holds its section's heights: the
                // jump checks them, charges its segment and goes on past it.
                if !CAREFUL {
                    let dest = insts
                        .get(i)
                        .map_or(Heights::NEVER, |dest| Heights::of_arg(dest.arg));
                    enter!(dest, orig!(i), segment!(i));
                    i += 1;
                }
                continue;
            }};
        }
        macro_rules! no_writes {
            () => {
                if frame.is_static {
                    halt!(Halt::StateChangeInStaticCall);
                }
            };
        }

        // evm2's order (`call_inner` and `load_acc_and_calc_gas`): memory, then the value, then the
        // account, then 63/64 of what is left (EIP-150) goes to the callee.
        macro_rules! call {
            ($kind:expr) => {{
                let kind = $kind;
                let asked = pop!();
                let to = address_of(pop!());
                let value = if matches!(kind, Kind::Call | Kind::CallCode) {
                    pop!()
                } else {
                    U256::ZERO
                };
                let (in_offset, in_size, out_offset, out_size) = (pop!(), pop!(), pop!(), pop!());
                if frame.is_static && matches!(kind, Kind::Call) && !is_zero(value) {
                    halt!(Halt::StateChangeInStaticCall);
                }
                let input = mem!(in_offset, in_size);
                let out = mem!(out_offset, out_size);
                // A call ends its segment, so from here `gas` is evm2's remaining gas.
                charge!(0);
                let transfers = !is_zero(value);
                if transfers {
                    charge!(CALL_VALUE);
                }
                // Before EIP-161 the account's existence decides, before the touch makes it.
                let new_account = matches!(kind, Kind::Call)
                    && if schedule.empty_is_absent {
                        transfers && self.world.is_empty(to)
                    } else {
                        !self.exists(to)
                    };
                let mut cost = if self.touch(to) {
                    schedule.cold_account
                } else {
                    0
                };
                if new_account {
                    cost += NEW_ACCOUNT;
                }
                // The delegate is read as well (evm2's `load_acc_and_calc_gas`). Warming it
                // before the charge is safe: a halt for want of gas undoes it.
                if let Some(delegate) = self.delegation(to) {
                    cost += WARM_READ;
                    if self.touch(delegate) {
                        cost += schedule.cold_account;
                    }
                }
                charge!(cost);
                let left = u64::try_from(gas).unwrap_or(0);
                let asked = u64::try_from(asked).unwrap_or(u64::MAX);
                // Before EIP-150 what is asked for, which runs out if there isn't as much.
                let given = if schedule.all_but_64th {
                    (left - left / 64).min(asked)
                } else {
                    asked
                };
                charge!(given);
                let input = slice(&frame.memory, input).to_vec();
                frame.index = orig!(i) + 1;
                exit!(Exit::Call(Call {
                    kind,
                    to,
                    value,
                    input,
                    out,
                    gas: given + if transfers { CALL_STIPEND } else { 0 },
                }));
            }};
        }

        // Past the end, the code stops: the last padding `STOP` does that.
        i = i.min(insts.len().saturating_sub(1));
        block!(frame.index, i);
        let exit = loop {
            debug_assert!(
                i < insts.len(),
                "instruction {i} of a stream of {}",
                insts.len()
            );
            // SAFETY: `i < insts.len()`, and `insts` is never empty (`Code` pads it). It holds
            // on entry, clamped above, and each arm keeps it: a jump or `Goto` sets `i` below
            // `end`, both checked against it, and then at most one past that; every other arm
            // steps at most `PAD` past an instruction below `end`, into the `STOP`s at the end
            // of each stream, and a `STOP` halts.
            inst = unsafe { insts.get_unchecked(i) };
            if CAREFUL {
                // As evm2: the static gas, then the stack. A fused push is the push and then its
                // jump, each charged and checked in turn.
                let cost = i64::from(code.gas.get(i).copied().unwrap_or(0));
                let (need, room) = heights(inst.op, inst.arg);
                if let Some(jump) = jump_gas(inst.op) {
                    if gas < cost - jump {
                        halt!(Halt::OutOfGas);
                    }
                    if sp > room {
                        halt!(Halt::StackOverflow);
                    }
                    if gas < cost {
                        halt!(Halt::OutOfGas);
                    }
                    if sp < need {
                        halt!(Halt::StackUnderflow);
                    }
                } else {
                    if gas < cost {
                        // forge notes a `record` access before the static gas. Below zero,
                        // evm2 ran out before this instruction.
                        if self.carried.records.recording
                            && inst.op == Op::SLoad
                            && sp > 0
                            && gas >= 0
                        {
                            self.carried.records.access(frame.address, in0!(), false);
                        }
                        halt!(Halt::OutOfGas);
                    }
                    // `LOG` takes its topics only after paying for its data (evm2's
                    // `log_common`). `CREATE2` needs its salt at once: evm2's `prepare_create`
                    // pops it with the other operands, before the size or any gas.
                    let need = if !frame.is_static && inst.op == Op::Log {
                        need.min(2)
                    } else {
                        need
                    };
                    if sp < need || sp > room {
                        halt!(stack_halt(inst.op, sp, need, frame.is_static));
                    }
                }
                gas -= cost;
                if R::STEP && self.rec.steps() {
                    let pc = code.pcs.get(i).copied().unwrap_or(NONE);
                    let mut at = Executing {
                        address: frame.address,
                        code: held.bytes(),
                        hash: held.hash(),
                        pc,
                        fused: false,
                        stack: stack.get(..sp).unwrap_or_default(),
                        memory: &frame.memory,
                        input: &frame.input,
                    };
                    self.rec.step(&at);
                    if matches!(inst.op, Op::PushJump | Op::PushJumpI) {
                        at.pc = code.pcs.get(i + 1).copied().unwrap_or(NONE);
                        at.fused = true;
                        self.rec.step(&at);
                    }
                }
            }
            match inst.op {
                Op::Stop => halt!(Halt::Stop),
                Op::Add => bin!(word::add),
                Op::Mul => bin!(|a: U256, b| a.wrapping_mul(b)),
                Op::Sub => compare!(Cmp::Sub, |a, b| word::sub(a, b)),
                Op::Div => bin!(|a, b| {
                    if R::COMPARE {
                        self.rec.quotient(a, b);
                    }
                    arith::div(a, b)
                }),
                Op::SDiv => bin!(arith::sdiv),
                Op::Mod => bin!(|a, b| {
                    if R::COMPARE {
                        self.rec.remainder(a, b);
                    }
                    arith::rem(a, b)
                }),
                Op::SMod => bin!(arith::smod),
                Op::AddMod => {
                    let (a, b, n) = (pop!(), pop!(), pop!());
                    push!(if is_zero(n) {
                        U256::ZERO
                    } else {
                        a.add_mod(b, n)
                    });
                }
                Op::MulMod => {
                    let (a, b, n) = (pop!(), pop!(), pop!());
                    push!(if is_zero(n) {
                        U256::ZERO
                    } else {
                        a.mul_mod(b, n)
                    });
                }
                Op::Exp => {
                    let (a, b) = (in0!(), in1!());
                    charge!(exp_gas(b, schedule.exp_byte));
                    out!(a.wrapping_pow(b));
                }
                Op::SignExtend => bin!(word::signextend),
                Op::Lt => compare!(Cmp::Lt, |a: U256, b| flag(a < b)),
                Op::Gt => compare!(Cmp::Gt, |a: U256, b| flag(a > b)),
                Op::Slt => compare!(Cmp::Slt, |a, b| flag(word::slt(a, b))),
                Op::Sgt => compare!(Cmp::Sgt, |a, b| flag(word::slt(b, a))),
                Op::Eq => compare!(Cmp::Eq, |a, b| flag(eq(a, b))),
                Op::IsZero => {
                    let a = in0!();
                    out!(flag(is_zero(a)));
                }
                Op::And => bin!(|a: U256, b| a & b),
                Op::Or => bin!(|a: U256, b| a | b),
                Op::Xor => bin!(|a: U256, b| a ^ b),
                Op::Not => {
                    let a = in0!();
                    out!(!a);
                }
                Op::Byte => bin!(word::byte),
                Op::Shl => bin!(word::shl),
                Op::Shr => bin!(word::shr),
                Op::Sar => bin!(word::sar),
                Op::Clz => {
                    let a = in0!();
                    out!(arith::clz(a));
                }
                Op::Keccak256 => {
                    let (offset, size) = (in0!(), in1!());
                    sized!(size, KECCAK_WORD);
                    let r = mem!(offset, size);
                    let data = slice(&frame.memory, r);
                    let hash = U256::from_be_bytes(keccak256(data).0);
                    if R::ON {
                        self.rec.hash(frame.address, data, hash);
                    }
                    if CAREFUL && self.suspended.is_none() {
                        self.carried.hooks.hashed(frame.address, data, hash);
                    }
                    out!(hash);
                }
                Op::Address => out!(word_of(frame.address)),
                Op::Balance => {
                    let a = account!(in0!());
                    out!(self.balance(a));
                }
                Op::Origin => out!(word_of(self.origin)),
                Op::Caller => out!(word_of(frame.caller)),
                Op::CallValue => out!(frame.value),
                Op::CallDataLoad => {
                    let at = in0!();
                    out!(calldataload!(at));
                }
                Op::CallDataSize => out!(U256::from(frame.input.len())),
                Op::CallDataCopy => {
                    let (dst, src, size) = (pop!(), pop!(), pop!());
                    sized!(size, COPY_WORD);
                    let r = mem!(dst, size);
                    copy_padded(slice_mut(&mut frame.memory, r), &frame.input, src);
                }
                Op::CodeSize => out!(U256::from(held.bytes().len())),
                Op::CodeCopy => {
                    let (dst, src, size) = (pop!(), pop!(), pop!());
                    sized!(size, COPY_WORD);
                    let r = mem!(dst, size);
                    copy_padded(slice_mut(&mut frame.memory, r), held.bytes(), src);
                }
                Op::GasPrice => out!(self.gas_price),
                Op::ExtCodeSize => {
                    let a = account!(in0!());
                    out!(U256::from(self.code_of(a).bytes().len()));
                }
                Op::ExtCodeCopy => {
                    let (a, dst, src, size) = (pop!(), pop!(), pop!(), pop!());
                    let a = account!(a);
                    sized!(size, COPY_WORD);
                    let r = mem!(dst, size);
                    let other = self.code_of(a);
                    copy_padded(slice_mut(&mut frame.memory, r), other.bytes(), src);
                }
                Op::ReturnDataSize => out!(U256::from(frame.return_data.len())),
                Op::ReturnDataCopy => {
                    let (dst, src, size) = (pop!(), pop!(), pop!());
                    // evm2's order (`returndatacopy`): a size past `usize` runs out of gas,
                    // then the bounds are checked, then the copy is charged.
                    let Some(n) = small(size) else {
                        exit!(Exit::Halt(Halt::OutOfGas));
                    };
                    let fits = usize::try_from(src)
                        .ok()
                        .and_then(|s| s.checked_add(n))
                        .is_some_and(|end| end <= frame.return_data.len());
                    if !fits {
                        halt!(Halt::ReturnDataOutOfBounds);
                    }
                    charge!(COPY_WORD * words(n));
                    let r = mem!(dst, size);
                    copy_padded(slice_mut(&mut frame.memory, r), &frame.return_data, src);
                }
                Op::ExtCodeHash => {
                    let a = account!(in0!());
                    // The cheat accounts' hashes don't follow from their code `0x00`.
                    let hash = match self.world.accounts.get(&a) {
                        _ if a == CHEATCODES => U256::from_be_bytes(CHEATCODES_CODE_HASH.0),
                        _ if a == SVM => U256::ZERO,
                        Some(account) if !account.is_empty() => {
                            U256::from_be_bytes(account.code.hash().0)
                        }
                        Some(_) | None => U256::ZERO,
                    };
                    out!(hash);
                }
                Op::BlockHash => {
                    // As the engine and forge without a fork answer it.
                    let number = in0!();
                    let hash = if in_block_hash_window(self.block.number, number) {
                        self.block_hash_of(number)
                    } else {
                        U256::ZERO
                    };
                    out!(hash);
                }
                Op::Coinbase => out!(word_of(self.block.coinbase)),
                Op::Timestamp => out!(self.block.timestamp),
                Op::Number => out!(self.block.number),
                Op::PrevRandao => out!(self.block.prevrandao),
                Op::GasLimit => out!(self.block.gas_limit),
                Op::ChainId => out!(self.block.chain_id),
                Op::SelfBalance => {
                    // evm2 loads the account for the balance, which warms it (`selfbalance`):
                    // that shows after an isolated `STATICCALL` has marked everything cold.
                    self.world.touch(frame.address);
                    out!(self.balance(frame.address));
                }
                Op::BaseFee => out!(self.carried.basefee_override.unwrap_or(self.block.basefee)),
                // What `blobhashes` set, in place of the transaction's own.
                Op::BlobHash => {
                    let index = in0!();
                    let hashes = self
                        .carried
                        .blob_hashes
                        .as_deref()
                        .unwrap_or(self.blob_hashes.as_slice());
                    let at = usize::try_from(index).ok();
                    out!(
                        at.and_then(|at| hashes.get(at))
                            .copied()
                            .unwrap_or_default()
                    );
                }
                Op::BlobBaseFee => out!(self.block.blob_basefee),
                Op::Pop => {
                    pop!();
                }
                Op::MLoad => {
                    let offset = in0!();
                    out!(mload!(offset));
                }
                Op::MStore => {
                    mstore!(in0!(), in1!());
                    done!();
                }
                Op::MStore8 => {
                    let (offset, v) = (in0!(), in1!());
                    let r = mem!(offset, U256::from(1u8));
                    if let Some(byte) = frame.memory.get_mut(r.0) {
                        *byte = v.byte(0);
                    }
                    done!();
                }
                Op::SLoad => {
                    let key = in0!();
                    let value = sload!(key);
                    out!(value);
                    // Only the careful loop runs while a hook is registered.
                    if CAREFUL
                        && self.suspended.is_none()
                        && let Some(hook) = self.carried.hooks.after_load(frame.address, key, value)
                    {
                        frame.index = orig!(i) + 1;
                        exit!(Exit::Hook(hook));
                    }
                }
                Op::SStore => {
                    let (key, value) = (in0!(), in1!());
                    record!(key, true, 0);
                    no_writes!();
                    let priced = &schedule.sstore;
                    if priced.net && gas + rest!() <= SSTORE_SENTRY {
                        exit!(Exit::Halt(Halt::OutOfGas));
                    }
                    charge!(priced.static_gas);
                    storage_cheats!(key, Access::Sstore);
                    let s = self.world.sstore(frame.account, key, value);
                    charge!(sstore_gas(s, value, priced));
                    if R::ON {
                        self.rec.storage(frame.address, key, true);
                        let pc = code.pcs.get(orig!(i)).copied().unwrap_or(NONE);
                        self.rec.sstore(frame.address, pc, key, s.present, value);
                    }
                    self.refund += sstore_refund(s, value, priced);
                    done!();
                    if CAREFUL
                        && self.suspended.is_none()
                        && let Some(hook) =
                            self.carried
                                .hooks
                                .after_store(frame.address, key, (s.present, value))
                    {
                        frame.index = orig!(i) + 1;
                        exit!(Exit::Hook(hook));
                    }
                }
                Op::Jump => {
                    let target = peek(stack, at!(inst.a));
                    sp = at!(inst.d);
                    paid!();
                    if R::ON {
                        let pc = code.pcs.get(orig!(i)).copied().unwrap_or(NONE);
                        self.rec
                            .jump(frame.code_address, pc, target.saturating_to::<u32>());
                    }
                    let jumps = dynamic_jumps(CAREFUL, *inst);
                    jump!(fast!(code.dest(target)), jumps, past!(target, jumps));
                }
                Op::JumpI => {
                    let (target, cond) = (pop!(), pop!());
                    let taken = !is_zero(cond);
                    paid!();
                    if R::ON {
                        let pc = code.pcs.get(orig!(i)).copied().unwrap_or(NONE);
                        self.rec.branch(frame.code_address, pc, taken);
                        if taken {
                            self.rec
                                .jump(frame.code_address, pc, target.saturating_to::<u32>());
                        }
                    }
                    if taken {
                        let jumps = dynamic_jumps(CAREFUL, *inst);
                        jump!(fast!(code.dest(target)), jumps, past!(target, jumps));
                    }
                    block!(orig!(i) + 1, i + 1);
                }
                Op::Pc => out!(U256::from(code.pcs.get(orig!(i)).copied().unwrap_or(NONE))),
                Op::MSize => out!(U256::from(frame.memory.len())),
                // evm2's remaining gas, which charging ahead took less from.
                Op::Gas => out!(U256::from(u64::try_from(gas + rest!()).unwrap_or(0))),
                Op::JumpDest => enter!(Heights::of_arg(inst.arg), orig!(i), segment!(i)),
                Op::TLoad => {
                    let key = in0!();
                    out!(self.world.tload(frame.address, key));
                }
                Op::TStore => {
                    no_writes!();
                    let (key, value) = (in0!(), in1!());
                    self.world.tstore(frame.address, key, value);
                    done!();
                }
                Op::MCopy => {
                    let (dst, src, size) = (pop!(), pop!(), pop!());
                    let n = sized!(size, COPY_WORD);
                    if n > 0 {
                        // Memory grows to the farther of the two once (evm2's `mcopy`).
                        mem!(dst.max(src), size);
                        let (to, from) = (small(dst).unwrap_or(0), small(src).unwrap_or(0));
                        frame.memory.copy_within(from..from + n, to);
                    }
                }
                Op::PushSmall => push!(U256::from(inst.arg)),
                Op::PushWide => {
                    let value = code
                        .consts
                        .get(inst.arg as usize)
                        .copied()
                        .unwrap_or(U256::ZERO);
                    push!(value);
                }
                Op::PushJump => {
                    sp = at!(inst.d);
                    i += 1;
                    let (to, jumps) = target!();
                    jump!(to, jumps);
                }
                Op::PushJumpI => branch!(!is_zero(peek(stack, at!(inst.a)))),
                Op::PushJumpZ => branch!(is_zero(peek(stack, at!(inst.a)))),
                Op::PushJumpEq => {
                    let (a, b) = (peek(stack, at!(inst.a)), peek(stack, at!(inst.b)));
                    // The `EQ` it stands for, reported at the `EQ`'s pc as the careful loop
                    // reports it: a campaign scores a comparison by its pc, and a call may run
                    // in either loop.
                    if R::COMPARE {
                        let fused = tr.fused_eq(i).unwrap_or(NONE as usize);
                        self.rec.compare(compared_at!(fused), Cmp::Eq, a, b);
                    }
                    branch!(eq(a, b));
                }
                Op::Goto => {
                    let (to, jumps) = target!();
                    self.jumps += jumps;
                    if self.jumps > self.config.jump_limit {
                        frame.index = orig!(i);
                        save!();
                        return Exit::JumpLimit;
                    }
                    // No heights to check: a branch before the Goto checked them for the
                    // section it falls through to, and any other section starts with a
                    // `JUMPDEST`, which checks them. The section starts after the Goto's
                    // instruction, though its first instruction in `fast` may come later.
                    if cfg!(debug_assertions) {
                        let next = orig!(i) + 1;
                        let admitted = tr.blocks.get(next).is_some_and(|h| h.admit(sp));
                        let dest = code.insts.get(next).is_some_and(|d| d.op == Op::JumpDest);
                        assert!(admitted || dest, "a Goto into {next} at height {sp}");
                    }
                    debug_assert!(
                        (to as usize) < end,
                        "a Goto to {to} past the stream's end {end}"
                    );
                    // Only a bad translation could; this keeps the unchecked fetch in bounds.
                    if to as usize >= end {
                        halt!(Halt::InvalidJump);
                    }
                    i = to as usize;
                    continue;
                }
                Op::Dup => push!(peek(stack, sp - inst.arg as usize)),
                Op::Swap => {
                    let other = sp - 1 - inst.arg as usize;
                    let (a, b) = (peek(stack, sp - 1), peek(stack, other));
                    poke(stack, sp - 1, b);
                    poke(stack, other, a);
                }
                Op::Log => {
                    no_writes!();
                    let (offset, size) = (pop!(), pop!());
                    let Some(n) = small(size) else {
                        exit!(Exit::Halt(Halt::OutOfGas));
                    };
                    charge!(
                        (n as u64)
                            .saturating_mul(LOG_BYTE)
                            .saturating_add(LOG_TOPIC * u64::from(inst.arg))
                    );
                    let r = mem!(offset, size);
                    let data = slice(&frame.memory, r).to_vec();
                    if CAREFUL && sp < inst.arg as usize {
                        halt!(Halt::StackUnderflow);
                    }
                    let mut topics = Vec::with_capacity(inst.arg as usize);
                    for _ in 0..inst.arg {
                        topics.push(B256::from(pop!().to_be_bytes::<32>()));
                    }
                    let log = Log {
                        address: frame.address,
                        topics,
                        data,
                    };
                    self.carried.records.log(&log);
                    let unmet = if self.carried.emits.is_empty() {
                        None
                    } else {
                        self.carried.emits.observe(&log)
                    };
                    self.logs.push(log);
                    if let Some(reason) = unmet {
                        // forge reverts the frame once the log is in, with evm2's remaining gas.
                        gas += rest!();
                        exit!(Exit::Halt(Halt::Revert(cheats::cheatcode_error(reason))));
                    }
                }
                Op::Call => call!(Kind::Call),
                Op::CallCode => call!(Kind::CallCode),
                Op::DelegateCall => call!(Kind::DelegateCall),
                Op::StaticCall => call!(Kind::StaticCall),
                Op::Return | Op::Revert => {
                    let (offset, size) = (pop!(), pop!());
                    let r = mem!(offset, size);
                    let data = slice(&frame.memory, r).to_vec();
                    halt!(if inst.op == Op::Return {
                        Halt::Return(data)
                    } else {
                        Halt::Revert(data)
                    });
                }
                Op::Invalid => halt!(Halt::InvalidOpcode(u8::try_from(inst.arg).unwrap_or(0xfe))),
                // evm2's order (`prepare_create`): the static check, the operands, the
                // initcode's limit and cost (EIP-3860), memory, the hash, then 63/64 of what is
                // left (EIP-150) goes to the initcode. The stack check above already asked for
                // the salt, so popping it here instead changes nothing.
                Op::Create | Op::Create2 => {
                    no_writes!();
                    let (value, offset, size) = (pop!(), pop!(), pop!());
                    let Some(n) = small(size) else {
                        exit!(Exit::Halt(Halt::OutOfGas));
                    };
                    if n > 0 && self.config.hardfork >= Hardfork::Shanghai {
                        if n > self.config.code_size_limit.saturating_mul(2) {
                            halt!(Halt::InitCodeSizeLimit);
                        }
                        charge!(INITCODE_WORD * words(n));
                    }
                    let init = mem!(offset, size);
                    let salt = if inst.op == Op::Create2 {
                        let salt = pop!();
                        charge!(CREATE + KECCAK_WORD * words(n));
                        Some(salt)
                    } else {
                        charge!(CREATE);
                        None
                    };
                    let left = u64::try_from(gas).unwrap_or(0);
                    // Before EIP-150 all of it.
                    let given = if schedule.all_but_64th {
                        left - left / 64
                    } else {
                        left
                    };
                    charge!(given);
                    let init = slice(&frame.memory, init).to_vec();
                    frame.index = orig!(i) + 1;
                    exit!(Exit::Create(Create {
                        value,
                        init,
                        salt,
                        gas: given,
                        deploy: None,
                    }));
                }
                Op::SelfDestruct => {
                    no_writes!();
                    let target = address_of(pop!());
                    let balance = self.world.balance_at(frame.account);
                    // evm2's `GasParams::selfdestruct_cost`, with a new account for value sent
                    // to an empty one.
                    let new_account = if schedule.empty_is_absent {
                        !is_zero(balance) && self.world.is_empty(target)
                    } else {
                        !self.exists(target)
                    };
                    let mut cost = 0;
                    if self.touch(target) {
                        cost += schedule.selfdestruct_cold;
                    }
                    if new_account {
                        cost += schedule.selfdestruct_new_account;
                    }
                    charge!(cost);
                    if target != frame.address {
                        self.receive(target, balance);
                    }
                    let fork = self.config.hardfork;
                    if self.world.was_created(frame.account) || fork < Hardfork::Cancun {
                        self.world.set_balance_at(frame.account, |_| U256::ZERO);
                        let again = self.world.destroy(frame.account);
                        if !again {
                            self.refund += schedule.selfdestruct_refund;
                        }
                    } else if target != frame.address {
                        self.world.set_balance_at(frame.account, |_| U256::ZERO);
                    }
                    halt!(Halt::Stop);
                }
                Op::Move => poke(stack, at!(inst.d), peek(stack, at!(inst.a))),
                Op::Exchange => {
                    let (a, b) = (peek(stack, at!(inst.a)), peek(stack, at!(inst.b)));
                    poke(stack, at!(inst.a), b);
                    poke(stack, at!(inst.b), a);
                }
                Op::ConstSmall => poke(stack, at!(inst.d), U256::from(inst.arg)),
                Op::ConstWide => {
                    let value = code
                        .consts
                        .get(inst.arg as usize)
                        .copied()
                        .unwrap_or(U256::ZERO);
                    poke(stack, at!(inst.d), value);
                }
                Op::Height => done!(),
                Op::AddI => bin_imm!(word::add),
                Op::SubI => compare_imm!(Cmp::Sub, |a, b| word::sub(a, b)),
                Op::MulI => bin_imm!(|a: U256, b| a.wrapping_mul(b)),
                Op::AndI => bin_imm!(|a: U256, b| a & b),
                Op::OrI => bin_imm!(|a: U256, b| a | b),
                Op::XorI => bin_imm!(|a: U256, b| a ^ b),
                Op::EqI => compare_imm!(Cmp::Eq, |a, b| flag(eq(a, b))),
                Op::LtI => compare_imm!(Cmp::Lt, |a: U256, b| flag(a < b)),
                Op::GtI => compare_imm!(Cmp::Gt, |a: U256, b| flag(a > b)),
                Op::ShlI => bin_imm!(word::shl),
                Op::ShrI => bin_imm!(word::shr),
                Op::MLoadI => put!(mload!(U256::from(inst.arg))),
                Op::MStoreI => mstore!(U256::from(inst.arg), in1!()),
                Op::CallDataLoadI => put!(calldataload!(U256::from(inst.arg))),
                Op::SLoadI => put!(sload!(U256::from(inst.arg))),
            }
            i += 1;
        };
        save!();
        if !CAREFUL && self.settle(tr, i) {
            frame.index = orig!(i);
            return Exit::JumpLimit;
        }
        exit
    }

    /// Leaving a trace other than by a jump, which counts them itself: the jumps it folded
    /// before `fast` instruction `i` count now. Past the limit, the transaction ends there, as
    /// it would have at the folded jump: it is reverted, so what ran since doesn't show.
    #[cold]
    #[inline(never)]
    fn settle(&mut self, tr: &Translation, i: usize) -> bool {
        let folded = tr.fast_folded.get(i).copied().unwrap_or(0);
        self.jumps += u64::from(folded);
        self.jumps > self.config.jump_limit
    }

    /// [`Interp::settle`] where the careful loop takes over at instruction `at` of `insts`.
    /// At the start of `at`'s own trace, the jumps it folds haven't run: the careful loop
    /// runs them, and counts them, itself.
    #[cold]
    #[inline(never)]
    fn settle_at(&mut self, tr: &Translation, i: usize, at: usize) -> bool {
        let start = tr.fast_of.get(at).is_some_and(|&first| first as usize == i);
        !start && self.settle(tr, i)
    }

    /// The addresses `vm.label` named, in address order.
    pub fn labels(&self) -> impl Iterator<Item = Address> + '_ {
        self.carried.labels.iter().copied()
    }

    /// Whether a revert to a state snapshot found ds-test's `failed` flag set, which fails
    /// the test though the revert clears the flag.
    pub fn snapshot_failure(&self) -> bool {
        self.carried.snapshot_failure
    }

    /// Between transactions: as if no revert had found the flag set, for a replay that counts
    /// only its own calls.
    pub fn forget_snapshot_failure(&mut self) {
        self.carried.snapshot_failure = false;
    }

    /// The cheats' state this transaction leaves for the next, to keep with the world.
    pub fn carried(&self) -> Carried {
        self.carried.clone()
    }

    /// Puts back the cheats' state [`Interp::carried`] took, as the next transaction finds it.
    pub fn resume(&mut self, carried: Carried) {
        self.carried = carried;
    }
}

impl Frame {
    /// Pushes a call's result: the call popped more than this, so there is room.
    fn push(&mut self, value: U256) {
        poke(&mut self.stack, self.height, value);
        self.height += 1;
    }

    /// Whether a recorder sees the frame. Empty initcode runs no instruction in evm2, which
    /// deploys the empty contract at once (`run_create_message`), so it opens no frame in
    /// the trace; here it runs the padding `STOP`, which changes nothing else.
    fn recorded(&self) -> bool {
        !(self.create && self.code.bytes().is_empty())
    }
}
