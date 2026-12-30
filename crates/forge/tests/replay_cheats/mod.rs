//! The cheats the counterexample replay on evm2 implements, over the world it runs: forge's cheatcodes as forge 1.9 runs them, and the engine's svm and Kontrol
//! cheats with the values the path created. The replay drives these from its inspector and
//! implements [`World`] over evm2's state.

mod expect;
mod hook;
mod mock;
mod record;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use alloy_primitives::{Address, B256, Bytes, U256, address, keccak256};

use ouroboros_evm::cheats::cheatcode_error;
use ouroboros_evm::forge_env::{CHEATCODES, CREATE2_DEPLOYER};
use ouroboros_evm::{HISTORY, HISTORY_CODE};
use ouroboros_expr::crypto::{self, SECP256K1_ORDER, Signed};
use ouroboros_forge::artifacts::Index;
use ouroboros_forge::env::{self, Vars};
use ouroboros_forge::replay::{Created, Disagreement, failed_slot};
use ouroboros_forge::runner::PANIC;

pub(crate) use expect::{EXPECTED_REVERT_ADDRESS, Ended, Ending, Expectations};
pub(crate) use hook::Hooks;
pub(crate) use mock::{Answer, Mocks};
pub(crate) use record::Records;

/// Where the replay keeps the contract that runs `vm.deployCode`'s create. Calls to it are
/// `DELEGATECALL`s from the contract that called the cheat, so the create comes from there.
pub(crate) const DEPLOYER: Address = address!("0x0000000000000000000000000000000000de9107");

/// Calldata: the value, a salt flag, the salt, then the initcode. It creates (with
/// `CREATE2` if the flag is set) and returns the address, or reverts with what the
/// initcode reverted with.
pub(crate) const DEPLOYER_CODE: &[u8] = &[
    0x36, 0x60, 0x60, 0x90, 0x03, 0x80, 0x60, 0x60, 0x5f, 0x37, 0x60, 0x20, 0x35, 0x60, 0x17, 0x57,
    0x5f, 0x5f, 0x35, 0xf0, 0x60, 0x20, 0x56, 0x5b, 0x60, 0x40, 0x35, 0x90, 0x5f, 0x5f, 0x35, 0xf5,
    0x5b, 0x80, 0x60, 0x2c, 0x57, 0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xfd, 0x5b, 0x5f, 0x52, 0x60,
    0x20, 0x5f, 0xf3,
];

pub(crate) const SLOAD: u8 = 0x54;
pub(crate) const SSTORE: u8 = 0x55;
pub(crate) const KECCAK256: u8 = 0x20;

/// The block fields the cheats read and set, with the chain ID.
#[derive(Clone, Copy)]
pub(crate) struct Block {
    pub(crate) number: U256,
    pub(crate) timestamp: U256,
    pub(crate) coinbase: Address,
    pub(crate) basefee: u64,
    pub(crate) prevrandao: B256,
    pub(crate) chain_id: u64,
}

/// What a backend's [`World`] hands the cheats to keep: types without the lifetimes of the
/// backend's borrows, so the cheats can outlive each hook's view of the world.
pub(crate) trait Backend {
    /// The state `vm.snapshotState` takes: everything a revert to it restores, the block and
    /// the chain ID too.
    type Snapshot: Clone;
    /// What a call `isolate` runs as a transaction of its own gives back to its caller.
    type Isolated;
}

/// What the cheats need of the world a replay runs: its accounts, storage and block, read
/// and changed through the backend's journal, so a revert undoes the change.
pub(crate) trait World {
    type Backend: Backend;

    fn code(&mut self, address: Address) -> Bytes;
    fn code_hash(&mut self, address: Address) -> B256;
    /// `vm.etch`'s write: the backend's message if it can't make bytecode of `code`.
    fn set_code(&mut self, address: Address, code: Bytes) -> Result<(), String>;
    fn set_balance(&mut self, address: Address, balance: U256);
    fn nonce(&mut self, address: Address) -> u64;
    fn set_nonce(&mut self, address: Address, nonce: u64);
    /// `SLOAD`'s read, which warms the slot: its value, and whether it was cold.
    fn sload(&mut self, address: Address, slot: U256) -> (U256, bool);
    fn sstore(&mut self, address: Address, slot: U256, value: U256);
    /// The slot's value, read without warming it.
    fn peek(&mut self, address: Address, slot: U256) -> U256;
    /// The slot's value and whether it is cold, loaded as forge 1.10.1's
    /// `setArbitraryStorage` loads it: warming neither the slot nor its account.
    fn sload_cold(&mut self, address: Address, slot: U256) -> (U256, bool);
    /// A journaled write that warms neither the slot nor its account, as forge 1.10.1's
    /// `setArbitraryStorage` writes the values it generates.
    fn sstore_cold(&mut self, address: Address, slot: U256, value: U256);
    /// Gives the slot `value` as its storage before the run, cold and outside the journal.
    fn set_original(&mut self, address: Address, slot: U256, value: U256);
    /// The slots of `address` loaded in the transaction.
    fn loaded_slots(&mut self, address: Address) -> Vec<U256>;
    /// `cloneAccount`, as forge 1.8.6: the source as the journal holds it, so with only the
    /// slots loaded in the transaction.
    fn clone_account(&mut self, source: Address, target: Address);
    /// `copyStorage`, as forge 1.8.6: `to`'s loaded slots become `from`'s.
    fn copy_storage(&mut self, from: Address, to: Address);
    fn is_precompile(&mut self, address: Address) -> bool;
    fn block(&mut self) -> Block;
    fn set_block(&mut self, block: Block);
    /// The hash `BLOCKHASH` gives a block outside the history contract, from the database.
    fn block_hash(&mut self, number: u64) -> B256;
    fn insert_block_hash(&mut self, number: U256, hash: B256);
    fn snapshot(&mut self) -> <Self::Backend as Backend>::Snapshot;
    /// Restores `snapshot`, but keeps the call depth and the logs, as forge does.
    fn restore(&mut self, snapshot: <Self::Backend as Backend>::Snapshot);
    /// Starts a call as forge's `isolate` does: with no transient storage and every slot
    /// cold.
    fn isolate(&mut self) -> <Self::Backend as Backend>::Isolated;
    /// Gives the caller of an isolated call back its transient storage and its warm slots.
    fn rejoin(&mut self, isolated: <Self::Backend as Backend>::Isolated);
}

#[derive(Clone, Copy)]
pub(crate) struct Prank {
    pub(crate) sender: Address,
    pub(crate) origin: Option<Address>,
    pub(crate) setter: Address,
    pub(crate) depth: usize,
    pub(crate) persistent: bool,
    /// `prank(address,bool)`: a `DELEGATECALL` runs in `sender`'s account, from it.
    pub(crate) delegate: bool,
    /// Whether a call or create got it; a `DELEGATECALL` doesn't count.
    pub(crate) used: bool,
}

/// The prank cheats, each with whether it lasts, takes an origin and takes the delegate
/// flag.
const PRANKS: [(&str, bool, bool, bool); 8] = [
    ("prank(address)", false, false, false),
    ("prank(address,address)", false, true, false),
    ("prank(address,bool)", false, false, true),
    ("prank(address,address,bool)", false, true, true),
    ("startPrank(address)", true, false, false),
    ("startPrank(address,address)", true, true, false),
    ("startPrank(address,bool)", true, false, true),
    ("startPrank(address,address,bool)", true, true, true),
];

pub(crate) struct Cheats<'a, B: Backend> {
    index: &'a Index,
    env: &'a Vars,
    created: VecDeque<Created>,
    /// The pranks in force, by the depth each was set at, as forge keeps them.
    pranks: BTreeMap<usize, Prank>,
    /// A prank `deployCode` spent, for the create its deployer makes one frame deeper, from
    /// `setter`.
    pub(crate) deploy_prank: Option<(usize, Address, Address)>,
    /// Origins to put back when the pranked call at each depth returns.
    pub(crate) origins: Vec<(usize, Address)>,
    /// The depths of the frames whose `executeFromHere` runs a call, innermost last.
    pub(crate) executing: Vec<usize>,
    /// The codes of the panics calls below the transaction's own reverted with.
    pub(crate) nested_panics: Vec<U256>,
    pub(crate) assertion_failed: bool,
    pub(crate) unsupported: Option<Disagreement>,
    /// The accounts `enableSymbolicStorage` made symbolic, with their storage and the slots
    /// that keep their values.
    symbolic: BTreeMap<Address, (ouroboros_expr::ArrayValue, BTreeSet<U256>)>,
    /// The slots of `symbolic` accounts already set to their symbolic value. Setting one
    /// changes the account's storage before the run, so no revert undoes it.
    initialized: BTreeSet<(Address, U256)>,
    /// The depth of the frame each `enableSymbolicStorage` belongs to. The engine can't
    /// undo one in a call that fails (`StuckReason::EnableReverted`), so such a path is
    /// never replayed.
    pub(crate) enabled_at: Vec<usize>,
    /// `vm.snapshotState`'s snapshots by ID, the newest take of each, with how many takes
    /// hold it. The engine gives a take of a state equal to one it holds that one's ID, and
    /// the replay takes the IDs from the path rather than comparing the backend's states.
    snapshots: BTreeMap<u64, (Snapshot<B::Snapshot>, u32)>,
    /// Whether a revert to a snapshot found ds-test's `failed` slot set, which fails the
    /// test though the revert restores the slot.
    pub(crate) snapshot_failure: bool,
    /// The accounts `setArbitraryStorage` marked. As in forge's cheatcode inspector, no
    /// revert undoes them.
    arbitrary: BTreeMap<Address, Arbitrary>,
    /// The accounts `copyStorage` copied a marked account's storage to: the source, and the
    /// slots `vm.store` set at the copy, which keep their values.
    copies: BTreeMap<Address, (Address, BTreeSet<U256>)>,
    /// How many marks the replay has made, which numbers each one's epoch.
    marks: u32,
    /// The path's generated values, by account, slot and epoch. Wherever the backend
    /// generates one, the path did, as its trigger could hold there.
    generated: BTreeMap<(Address, U256, u32), U256>,
    /// `expectRevert`, `expectEmit`, `expectCall`, `expectCreate` and `assumeNoRevert`. As in
    /// forge, no revert undoes them.
    pub(crate) expectations: Expectations,
    pub(crate) mocks: Mocks,
    /// `registerSloadHook`, `registerSstoreHook` and `registerMappingSstoreHook`. As in forge,
    /// no revert undoes them.
    pub(crate) hooks: Hooks,
    /// `recordLogs` and `record`. As in forge, no revert undoes them.
    pub(crate) records: Records,
    pub(crate) isolate: bool,
    /// The calls running as transactions of their own, innermost last, by depth.
    isolated: Vec<(usize, B::Isolated)>,
}

/// An account `setArbitraryStorage` marked: forge's state for it.
struct Arbitrary {
    epoch: u32,
    overwrite: bool,
    cache: BTreeMap<U256, U256>,
    explicit: BTreeSet<U256>,
}

/// A `vm.snapshotState` snapshot: the world's, and the bookkeeping of symbolic storage,
/// whose slots set outside the journal the snapshot holds.
#[derive(Clone)]
struct Snapshot<S> {
    world: S,
    symbolic: BTreeMap<Address, (ouroboros_expr::ArrayValue, BTreeSet<U256>)>,
    initialized: BTreeSet<(Address, U256)>,
    enabled_at: Vec<usize>,
}

/// What a cheat does to the call that made it.
pub(crate) enum Reply {
    Return(Vec<u8>),
    Revert(Vec<u8>),
    /// `deployCode`: the call becomes a `DELEGATECALL` of [`DEPLOYER`] with this calldata.
    Deploy(Vec<u8>),
    /// `executeFromHere`: the call becomes one from the contract that ran it to itself, with
    /// this calldata, whose outcome its end turns into an empty success.
    Execute(Vec<u8>),
}

pub(crate) fn word(args: &[u8], index: usize) -> U256 {
    let start = index * 32;
    let mut bytes = [0u8; 32];
    if let Some(slice) = args.get(start..start + 32) {
        bytes.copy_from_slice(slice);
    }
    U256::from_be_bytes(bytes)
}

pub(crate) fn address_of(value: U256) -> Address {
    Address::from_word(B256::from(value))
}

/// The arguments from the offset at head position `index` on: the dynamic tuple or array
/// it points to, whose offsets count from there.
pub(crate) fn tail(args: &[u8], index: usize) -> &[u8] {
    usize::try_from(word(args, index))
        .ok()
        .and_then(|offset| args.get(offset..))
        .unwrap_or_default()
}

/// The `bytes` or `string` whose offset is at head position `index`.
pub(crate) fn dynamic(args: &[u8], index: usize) -> Vec<u8> {
    sequence(args, index, 1)
}

/// The bytes of the `bytes`, `string` or array whose offset is at head position
/// `index`, for elements `element` bytes long.
fn sequence(args: &[u8], index: usize, element: usize) -> Vec<u8> {
    let offset = usize::try_from(word(args, index)).unwrap_or(usize::MAX);
    let length = usize::try_from(word(args, offset / 32))
        .unwrap_or(usize::MAX)
        .saturating_mul(element);
    let start = offset.saturating_add(32);
    args.get(start..start.saturating_add(length))
        .map_or_default(<[u8]>::to_vec)
}

fn encode_bytes(data: &[u8]) -> Vec<u8> {
    let mut out = U256::from(32u8).to_be_bytes::<32>().to_vec();
    out.extend(U256::from(data.len()).to_be_bytes::<32>());
    out.extend(data);
    out.resize(64 + data.len().next_multiple_of(32), 0);
    out
}

fn selector(signature: &str) -> [u8; 4] {
    let hash = keccak256(signature.as_bytes());
    let mut selector = [0u8; 4];
    selector.copy_from_slice(hash.get(..4).unwrap_or_default());
    selector
}

pub(crate) fn is(sel: [u8; 4], signatures: &[&str]) -> bool {
    signatures
        .iter()
        .any(|signature| selector(signature) == sel)
}

/// The svm cheat that replays Kontrol's `kevm` cheat at `sel`, reading the same first
/// argument, or `symbolicStorage(address)`, which only Kontrol has; `None` for another
/// selector.
fn kevm_as_svm(sel: [u8; 4]) -> Option<&'static str> {
    [
        ("freshUInt(uint8)", "createUint256(string)"),
        ("freshUInt(uint8,string)", "createUint256(string)"),
        ("freshBool()", "createBool(string)"),
        ("freshBool(string)", "createBool(string)"),
        ("freshAddress()", "createAddress(string)"),
        ("freshAddress(string)", "createAddress(string)"),
        ("freshBytes(uint256)", "createBytes(uint256,string)"),
        ("freshBytes(uint256,string)", "createBytes(uint256,string)"),
        ("symbolicStorage(address)", "symbolicStorage(address)"),
        (
            "symbolicStorage(address,string)",
            "symbolicStorage(address)",
        ),
    ]
    .into_iter()
    .find(|(kevm, _)| is(sel, &[kevm]))
    .map(|(_, svm)| svm)
}

fn as_signed(value: U256) -> alloy_primitives::I256 {
    alloy_primitives::I256::from_raw(value)
}

/// Whether the `assert*` cheat `sel` holds for `args`; `None` if `sel` isn't one.
fn assertion(sel: [u8; 4], args: &[u8]) -> Option<bool> {
    let (a, b) = (word(args, 0), word(args, 1));
    let with_message = |names: &[&str], types: &[&str]| {
        names.iter().any(|name| {
            types.iter().any(|ty| {
                is(
                    sel,
                    &[
                        &format!("{name}({ty},{ty})"),
                        &format!("{name}({ty},{ty},string)"),
                    ],
                )
            })
        })
    };
    let eq_types = ["bool", "uint256", "int256", "address", "bytes32"];
    if is(sel, &["assertTrue(bool)", "assertTrue(bool,string)"]) {
        Some(!a.is_zero())
    } else if is(sel, &["assertFalse(bool)", "assertFalse(bool,string)"]) {
        Some(a.is_zero())
    } else if with_message(&["assertEq"], &eq_types) {
        Some(a == b)
    } else if with_message(&["assertNotEq"], &eq_types) {
        Some(a != b)
    } else if let Some((equal, element)) = [
        ("bytes", 1),
        ("string", 1),
        ("bool[]", 32),
        ("uint256[]", 32),
        ("int256[]", 32),
        ("address[]", 32),
        ("bytes32[]", 32),
    ]
    .into_iter()
    .find_map(|(ty, element)| {
        if with_message(&["assertEq"], &[ty]) {
            Some((true, element))
        } else if with_message(&["assertNotEq"], &[ty]) {
            Some((false, element))
        } else {
            None
        }
    }) {
        Some((sequence(args, 0, element) == sequence(args, 1, element)) == equal)
    } else if let Some(signed) =
        [("uint256", false), ("int256", true)]
            .into_iter()
            .find_map(|(ty, signed)| {
                is(
                    sel,
                    &[
                        &format!("assertApproxEqAbs({ty},{ty},uint256)"),
                        &format!("assertApproxEqAbs({ty},{ty},uint256,string)"),
                        &format!("assertApproxEqAbsDecimal({ty},{ty},uint256,uint256)"),
                        &format!("assertApproxEqAbsDecimal({ty},{ty},uint256,uint256,string)"),
                    ],
                )
                .then_some(signed)
            })
    {
        let below = if signed {
            as_signed(a) < as_signed(b)
        } else {
            a < b
        };
        let delta = if below {
            b.wrapping_sub(a)
        } else {
            a.wrapping_sub(b)
        };
        Some(delta <= word(args, 2))
    } else if with_message(&["assertLt"], &["uint256"]) {
        Some(a < b)
    } else if with_message(&["assertGt"], &["uint256"]) {
        Some(a > b)
    } else if with_message(&["assertLe"], &["uint256"]) {
        Some(a <= b)
    } else if with_message(&["assertGe"], &["uint256"]) {
        Some(a >= b)
    } else if with_message(&["assertLt"], &["int256"]) {
        Some(as_signed(a) < as_signed(b))
    } else if with_message(&["assertGt"], &["int256"]) {
        Some(as_signed(a) > as_signed(b))
    } else if with_message(&["assertLe"], &["int256"]) {
        Some(as_signed(a) <= as_signed(b))
    } else if with_message(&["assertGe"], &["int256"]) {
        Some(as_signed(a) >= as_signed(b))
    } else {
        None
    }
}

/// Why the next svm value isn't the kind the cheat creates: `next` is what the path made.
fn diverged(next: Option<&Created>) -> Disagreement {
    Disagreement::Diverged(String::from(match next {
        None => "it calls svm's create cheats more often than the path did",
        Some(_) => "its svm create calls ask for other kinds of values than the path's",
    }))
}

/// How many blocks the EIP-2935 history contract keeps.
const HISTORY_WINDOW: u64 = 8191;

/// Whether the EIP-2935 history contract still holds the system code.
fn history_is_system(world: &mut impl World) -> bool {
    world.code_hash(HISTORY) == keccak256(HISTORY_CODE)
}

/// `roll(number)` as forge runs it from Prague on: before moving to `number`, it writes the
/// hashes of the blocks from the current one up to it, the last 8191 at most, into the
/// EIP-2935 history contract, unless that account no longer holds the system code.
pub(crate) fn roll(world: &mut impl World, number: U256) {
    let current = world.block().number;
    if history_is_system(world) && number > current {
        let window = U256::from(HISTORY_WINDOW);
        let mut block = current.max(number.saturating_sub(window));
        while block < number {
            // As forge, from its database: `setBlockhash`'s hash, or the default one.
            let hash = world.block_hash(block.saturating_to());
            world.sstore(HISTORY, block % window, U256::from_be_bytes(hash.0));
            block += U256::from(1u8);
        }
    }
    let block = world.block();
    world.set_block(Block { number, ..block });
}

/// `setBlockhash(number, hash)` as forge runs it: into its database, which `BLOCKHASH`
/// reads, and from Prague on, within the window, into the history contract's slot through
/// the journal.
fn set_block_hash(world: &mut impl World, number: U256, hash: U256) -> Reply {
    let current = world.block().number;
    let message = if number > U256::from(u64::MAX) {
        "blockNumber must be less than 2^64"
    } else if number > current {
        "block number must be less than or equal to the current block number"
    } else {
        world.insert_block_hash(number, B256::from(hash));
        let window = U256::from(HISTORY_WINDOW);
        if history_is_system(world) && number < current && current - number <= window {
            world.sstore(HISTORY, number % window, hash);
        }
        return Reply::Return(Vec::new());
    };
    Reply::Revert(cheatcode_error(&format!("vm.setBlockhash: {message}")))
}

/// A block cheat besides `warp` and `roll`, as forge runs it at Osaka, if `sel` is one.
fn block_cheat(world: &mut impl World, sel: [u8; 4], args: &[u8]) -> Option<Reply> {
    let value = word(args, 0);
    let limited = |name: &str, message: &str| {
        u64::try_from(value)
            .map_err(|_| Reply::Revert(cheatcode_error(&format!("vm.{name}: {message}"))))
    };
    let returned = |value: U256| Reply::Return(value.to_be_bytes::<32>().to_vec());
    let done = Reply::Return(Vec::new());
    let block = world.block();
    Some(if is(sel, &["coinbase(address)"]) {
        world.set_block(Block {
            coinbase: address_of(value),
            ..block
        });
        done
    } else if is(sel, &["fee(uint256)"]) {
        match limited("fee", "base fee must be less than 2^64") {
            Ok(basefee) => {
                world.set_block(Block { basefee, ..block });
                done
            }
            Err(reply) => reply,
        }
    } else if is(sel, &["chainId(uint256)"]) {
        match limited("chainId", "chain ID must be less than 2^64") {
            Ok(chain_id) => {
                world.set_block(Block { chain_id, ..block });
                done
            }
            Err(reply) => reply,
        }
    } else if is(sel, &["prevrandao(bytes32)", "prevrandao(uint256)"]) {
        world.set_block(Block {
            prevrandao: B256::from(value),
            ..block
        });
        done
    } else if is(sel, &["difficulty(uint256)"]) {
        Reply::Revert(cheatcode_error(
            "vm.difficulty: `difficulty` is not supported after the Paris hard fork, use \
             `prevrandao` instead; see EIP-4399: https://eips.ethereum.org/EIPS/eip-4399",
        ))
    } else if is(sel, &["getBlockNumber()"]) {
        returned(block.number)
    } else if is(sel, &["getBlockTimestamp()"]) {
        returned(block.timestamp)
    } else {
        return None;
    })
}

/// `vm.addr`, `vm.sign` or `vm.signCompact`, as forge runs them, if `sel` is one.
fn signer(sel: [u8; 4], args: &[u8]) -> Option<Reply> {
    let name = [
        ("addr(uint256)", "addr"),
        ("sign(uint256,bytes32)", "sign"),
        ("signCompact(uint256,bytes32)", "signCompact"),
    ]
    .into_iter()
    .find(|(signature, _)| is(sel, &[signature]))
    .map(|(_, name)| name)?;
    let key = word(args, 0);
    let words = if name == "addr" {
        crypto::address(key).map(|address| vec![address])
    } else {
        crypto::sign(key, word(args, 1)).map(|Signed { v, r, s }| {
            if name == "sign" {
                vec![v, r, s]
            } else {
                vec![r, s | ((v - U256::from(27u8)) << 255usize)]
            }
        })
    };
    let Some(words) = words else {
        let message = if key.is_zero() {
            String::from("private key cannot be 0")
        } else {
            format!("private key must be less than the Secp256k1 curve order ({SECP256K1_ORDER})")
        };
        return Some(Reply::Revert(cheatcode_error(&format!(
            "vm.{name}: {message}"
        ))));
    };
    Some(Reply::Return(
        words
            .iter()
            .flat_map(|word| word.to_be_bytes::<32>())
            .collect(),
    ))
}

/// The values a `vm.random*` cheat returns.
enum Fits {
    Any,
    /// Below `2^bits`.
    Unsigned(usize),
    /// A `bits`-bit signed number, sign-extended.
    Signed(usize),
    /// In `[min, max]`.
    Range(U256, U256),
    /// A `bytesN` of `bits` bits, left-aligned in the word.
    Aligned(usize),
}

impl Fits {
    fn holds(&self, value: U256) -> bool {
        match *self {
            Self::Any => true,
            Self::Unsigned(bits) => bits >= 256 || value >> bits == U256::ZERO,
            Self::Signed(bits) => {
                let shift = 256 - bits.min(256);
                as_signed(value << shift).asr(shift).into_raw() == value
            }
            Self::Range(min, max) => min <= value && value <= max,
            Self::Aligned(bits) => value << bits == U256::ZERO,
        }
    }
}

/// The code of the panic a call at `depth` ended in, reverted or not, with `output`, if it
/// is one below the transaction's own, which is at depth 0.
pub(crate) fn nested_panic_code(depth: usize, reverted: bool, output: &[u8]) -> Option<U256> {
    let code = output.strip_prefix(&PANIC)?;
    (depth > 0 && reverted && code.len() == 32).then(|| U256::from_be_slice(code))
}

/// Whether a transaction that reverted with `output` reverted with what a call
/// `assumeNoRevert` assumed away reverts with, which rejects the inputs as in forge.
pub(crate) fn assumed_away(output: &[u8]) -> bool {
    output == ouroboros_evm::expect::ASSUME
}

impl<'a, B: Backend> Cheats<'a, B> {
    /// The cheats of a replay of `created`'s values, for the project `index` with `env`.
    pub(crate) fn new(
        index: &'a Index,
        env: &'a Vars,
        created: Vec<Created>,
        isolate: bool,
    ) -> Self {
        let (generated, created): (Vec<Created>, Vec<Created>) = created
            .into_iter()
            .partition(|created| matches!(created, Created::ArbitraryStorage { .. }));
        let generated = generated
            .into_iter()
            .filter_map(|created| match created {
                Created::ArbitraryStorage {
                    address,
                    slot,
                    epoch,
                    value,
                } => Some(((address, slot, epoch), value)),
                Created::Word(_)
                | Created::Bytes(_)
                | Created::Calldata(_)
                | Created::Reentry(_)
                | Created::Storage { .. } => None,
            })
            .collect();
        Self {
            index,
            env,
            created: created.into(),
            pranks: BTreeMap::new(),
            deploy_prank: None,
            origins: Vec::new(),
            executing: Vec::new(),
            nested_panics: Vec::new(),
            assertion_failed: false,
            unsupported: None,
            symbolic: BTreeMap::new(),
            initialized: BTreeSet::new(),
            enabled_at: Vec::new(),
            snapshots: BTreeMap::new(),
            snapshot_failure: false,
            arbitrary: BTreeMap::new(),
            copies: BTreeMap::new(),
            marks: 0,
            generated,
            expectations: Expectations::default(),
            mocks: Mocks::default(),
            hooks: Hooks::default(),
            records: Records::default(),
            isolate,
            isolated: Vec::new(),
        }
    }

    /// The prank in force at `depth`: as forge's `get_prank`, the one set at the deepest
    /// depth not below it.
    pub(crate) fn prank_at(&self, depth: usize) -> Option<Prank> {
        self.pranks
            .range(..=depth)
            .next_back()
            .map(|(_, &prank)| prank)
    }

    /// `prank`, which a call or create got: a `vm.prank` ends, a `vm.startPrank` is used.
    pub(crate) fn spend_prank(&mut self, prank: Prank) {
        if prank.persistent {
            self.pranks.insert(
                prank.depth,
                Prank {
                    used: true,
                    ..prank
                },
            );
        } else {
            self.pranks.remove(&prank.depth);
        }
    }

    /// Ends a `vm.prank` that a `DELEGATECALL` didn't take; a `vm.startPrank` stays.
    pub(crate) fn drop_prank(&mut self, prank: Prank) {
        if !prank.persistent {
            self.pranks.remove(&prank.depth);
        }
    }

    /// Records the code of a panic a call below the transaction's own ended in.
    pub(crate) fn nested_panic(&mut self, depth: usize, reverted: bool, output: &[u8]) {
        self.nested_panics
            .extend(nested_panic_code(depth, reverted, output));
    }

    /// Starts an isolated call at `depth`.
    pub(crate) fn start_isolated(&mut self, world: &mut impl World<Backend = B>, depth: usize) {
        let isolated = world.isolate();
        self.isolated.push((depth, isolated));
    }

    /// Whether the innermost isolated call runs at `depth`.
    pub(crate) fn isolated_at(&self, depth: usize) -> bool {
        self.isolated.last().is_some_and(|&(at, _)| at == depth)
    }

    /// Ends the isolated call at `depth`, if one runs there.
    pub(crate) fn rejoin(&mut self, world: &mut impl World<Backend = B>, depth: usize) {
        if !self.isolated_at(depth) {
            return;
        }
        if let Some((_, isolated)) = self.isolated.pop() {
            world.rejoin(isolated);
        }
    }

    /// The frame that enabled symbolic storage at `depth` ended, `ok` or not: a failed one
    /// below the transaction's own frame can't be replayed, and a successful one's enables
    /// are now its caller's.
    pub(crate) fn enabled_frame_ended(&mut self, depth: usize, ok: bool) {
        if depth > 0 && !ok {
            if self.enabled_at.iter().any(|&at| at > depth) {
                self.unsupported.get_or_insert_with(|| {
                    Disagreement::Diverged(String::from(
                        "a call that enabled symbolic storage fails",
                    ))
                });
            }
        } else {
            for at in &mut self.enabled_at {
                *at = (*at).min(depth);
            }
        }
    }

    fn next_word(&mut self) -> Result<U256, Disagreement> {
        match self.created.pop_front() {
            Some(Created::Word(value)) => Ok(value),
            other @ (Some(
                Created::Bytes(_)
                | Created::Calldata(_)
                | Created::Storage { .. }
                | Created::Reentry(_)
                | Created::ArbitraryStorage { .. },
            )
            | None) => Err(diverged(other.as_ref())),
        }
    }

    /// A `vm.random*` cheat or `vm.unixTime`, if `sel` is one: forge's error for arguments
    /// it rejects, or the value the path drew, once checked to be one the cheat can return.
    fn random(&mut self, sel: [u8; 4], args: &[u8]) -> Option<Result<Reply, Disagreement>> {
        let revert = |name: &str, message: &str| {
            Reply::Revert(cheatcode_error(&format!("vm.{name}: {message}")))
        };
        let bits = || {
            usize::try_from(word(args, 0))
                .ok()
                .filter(|&bits| bits <= 256)
        };
        let (name, fits) = if is(sel, &["randomUint()"]) {
            ("randomUint", Fits::Any)
        } else if is(sel, &["randomInt()"]) {
            ("randomInt", Fits::Any)
        } else if is(sel, &["randomUint(uint256)", "randomInt(uint256)"]) {
            let name = if is(sel, &["randomUint(uint256)"]) {
                "randomUint"
            } else {
                "randomInt"
            };
            match bits() {
                None => return Some(Ok(revert(name, "number of bits cannot exceed 256"))),
                // Nothing to choose, so the path drew nothing.
                Some(0) => return Some(Ok(Reply::Return(vec![0; 32]))),
                Some(bits) if name == "randomUint" => (name, Fits::Unsigned(bits)),
                Some(bits) => (name, Fits::Signed(bits)),
            }
        } else if is(sel, &["randomUint(uint256,uint256)"]) {
            let (min, max) = (word(args, 0), word(args, 1));
            if min > max {
                let message = "min must be less than or equal to max";
                return Some(Ok(revert("randomUint", message)));
            }
            ("randomUint", Fits::Range(min, max))
        } else if is(sel, &["randomAddress()"]) {
            ("randomAddress", Fits::Unsigned(160))
        } else if is(sel, &["randomBool()"]) {
            ("randomBool", Fits::Unsigned(1))
        } else if is(sel, &["randomBytes4()"]) {
            ("randomBytes4", Fits::Aligned(32))
        } else if is(sel, &["randomBytes8()"]) {
            ("randomBytes8", Fits::Aligned(64))
        } else if is(sel, &["unixTime()"]) {
            ("unixTime", Fits::Unsigned(128))
        } else if is(sel, &["randomBytes(uint256)"]) {
            let array = match self.created.pop_front() {
                Some(Created::Bytes(array)) => array,
                other @ (Some(
                    Created::Word(_)
                    | Created::Calldata(_)
                    | Created::Storage { .. }
                    | Created::Reentry(_)
                    | Created::ArbitraryStorage { .. },
                )
                | None) => return Some(Err(diverged(other.as_ref()))),
            };
            let Ok(len) = usize::try_from(word(args, 0)) else {
                return Some(Err(Disagreement::Unsupported(String::from(
                    "randomBytes length",
                ))));
            };
            let bytes: Vec<u8> = (0..len)
                .map(|index| u8::try_from(array.get(U256::from(index))).unwrap_or(0))
                .collect();
            return Some(Ok(Reply::Return(encode_bytes(&bytes))));
        } else {
            return None;
        };
        Some(self.next_word().and_then(|value| {
            if fits.holds(value) {
                Ok(Reply::Return(value.to_be_bytes::<32>().to_vec()))
            } else {
                Err(Disagreement::Random(name, value))
            }
        }))
    }

    /// Before `address`'s storage at `slot` is read, by `SLOAD` or, unless `sload`,
    /// `vm.load`: what forge's `setArbitraryStorage` does then, with the path's generated
    /// values for its random ones. Only an `SLOAD` overwrites a slot that holds a value.
    /// Before an `SLOAD`, forge 1.10.1 reads and writes the slot without warming it, so the
    /// `SLOAD` pays for a cold slot; `vm.load` warms it.
    pub(crate) fn load_arbitrary(
        &mut self,
        world: &mut impl World<Backend = B>,
        address: Address,
        slot: U256,
        sload: bool,
    ) {
        let Some(marked) = self.arbitrary.get_mut(&address) else {
            self.load_copied(world, address, slot, sload);
            return;
        };
        if marked.explicit.contains(&slot) {
            return;
        }
        let (read, cold) = if sload {
            world.sload_cold(address, slot)
        } else {
            world.sload(address, slot)
        };
        if (cold && read.is_zero())
            || (sload && marked.overwrite && !marked.cache.contains_key(&slot))
        {
            let value = if let Some(&value) = marked.cache.get(&slot) {
                value
            } else {
                let epoch = marked.epoch;
                let Some(&value) = self.generated.get(&(address, slot, epoch)) else {
                    self.unsupported
                        .get_or_insert(Disagreement::ArbitraryNotGenerated {
                            address,
                            slot,
                            epoch,
                        });
                    return;
                };
                marked.cache.insert(slot, value);
                value
            };
            if sload {
                world.sstore_cold(address, slot, value);
            } else {
                world.sstore(address, slot, value);
            }
        }
    }

    /// [`Self::load_arbitrary`] at a copy of a marked account's storage: a slot cold and
    /// zero takes the source's value, which the source gets too if it had none, as forge's
    /// `ArbitraryStorage::copy` does. Before an `SLOAD`, forge 1.10.1 writes both without
    /// warming either; `vm.load` warms the copy's slot.
    fn load_copied(
        &mut self,
        world: &mut impl World<Backend = B>,
        address: Address,
        slot: U256,
        sload: bool,
    ) {
        let Some((source, explicit)) = self.copies.get(&address) else {
            return;
        };
        let source = *source;
        if explicit.contains(&slot) {
            return;
        }
        let (read, cold) = if sload {
            world.sload_cold(address, slot)
        } else {
            world.sload(address, slot)
        };
        if !(cold && read.is_zero()) {
            return;
        }
        let Some(marked) = self.arbitrary.get_mut(&source) else {
            return;
        };
        let value = if let Some(&value) = marked.cache.get(&slot) {
            value
        } else {
            let epoch = marked.epoch;
            let Some(&value) = self.generated.get(&(source, slot, epoch)) else {
                self.unsupported
                    .get_or_insert(Disagreement::ArbitraryNotGenerated {
                        address: source,
                        slot,
                        epoch,
                    });
                return;
            };
            marked.cache.insert(slot, value);
            world.sstore_cold(source, slot, value);
            value
        };
        if sload {
            world.sstore_cold(address, slot, value);
        } else {
            world.sstore(address, slot, value);
        }
    }

    /// Before `address`'s storage at `slot` is read or written: a slot of a symbolic
    /// account that keeps no value of its own becomes its symbolic one, outside the
    /// journal, as the account's storage before the run.
    pub(crate) fn initialize(
        &mut self,
        world: &mut impl World<Backend = B>,
        address: Address,
        slot: U256,
    ) {
        let Some((array, kept)) = self.symbolic.get(&address) else {
            return;
        };
        if kept.contains(&slot) || !self.initialized.insert((address, slot)) {
            return;
        }
        world.set_original(address, slot, array.get(slot));
    }

    /// The cheat call `data` from `caller`, at `depth`, to svm if `to_svm`, else to forge's
    /// cheatcode address.
    pub(crate) fn cheat(
        &mut self,
        world: &mut impl World<Backend = B>,
        caller: Address,
        to_svm: bool,
        data: &[u8],
        depth: usize,
    ) -> Result<Reply, Disagreement> {
        let Some((sel, args)) = data.split_first_chunk::<4>() else {
            return Err(Disagreement::Unsupported(String::from(
                "a cheat call without a selector",
            )));
        };
        let sel = *sel;
        if to_svm {
            if is(sel, &["executeFromHere()"]) {
                return self.execute_from_here(depth);
            }
            return self.svm(world, sel, args, depth);
        }
        if ouroboros_evm::cheat_args_overrun(sel, args) {
            return Ok(Reply::Revert(cheatcode_error(ouroboros_evm::OVERRUN)));
        }
        if let Some(svm) = kevm_as_svm(sel) {
            return self.svm(world, selector(svm), args, depth);
        }
        if let Some(result) = env::host_cheat(self.env, self.index.root(), sel, args) {
            return Ok(match result {
                Ok(data) => Reply::Return(data),
                Err(data) => Reply::Revert(data),
            });
        }
        if let Some(reply) = signer(sel, args) {
            return Ok(reply);
        }
        if let Some(reply) = self.expectations.cheat(sel, args, depth) {
            return Ok(reply);
        }
        if let Some(reply) = self.mocks.cheat(sel, args) {
            if let Some(callee) = self.mocks.needs_code.take()
                && world.code(callee).is_empty()
            {
                world
                    .set_code(callee, Bytes::from_static(&[0x00]))
                    .unwrap_or_default();
            }
            return Ok(reply);
        }
        if let Some(reply) = self.random(sel, args) {
            return reply;
        }
        if let Some(reply) = self.state_snapshot(world, sel, args) {
            return reply;
        }
        if let Some(holds) = assertion(sel, args) {
            if holds {
                return Ok(Reply::Return(Vec::new()));
            }
            self.assertion_failed = true;
            return Ok(Reply::Revert(Vec::new()));
        }
        if is(sel, &["assume(bool)"]) {
            // As in halmos and forge --symbolic, the assumption holds on the whole path, so
            // a model of it never fails one, even inside a call a caller catches.
            if word(args, 0).is_zero() {
                return Err(Disagreement::Assumption);
            }
        } else if let Some(&(_, persistent, origin, delegate)) =
            PRANKS.iter().find(|(signature, ..)| is(sel, &[signature]))
        {
            let name = if persistent { "startPrank" } else { "prank" };
            let refusal =
                |message: &str| Reply::Revert(cheatcode_error(&format!("vm.{name}: {message}")));
            let sender = address_of(word(args, 0));
            let delegate = delegate && !word(args, 1 + usize::from(origin)).is_zero();
            if delegate && world.code_hash(sender) == alloy_primitives::KECCAK256_EMPTY {
                return Ok(refusal("cannot `prank` delegate call from an EOA"));
            }
            // forge keeps a prank for each depth and checks the one in force here.
            if let Some(current) = self.prank_at(depth) {
                if !current.used {
                    return Ok(refusal(
                        "cannot overwrite a prank until it is applied at least once",
                    ));
                }
                if current.persistent != persistent {
                    return Ok(refusal(
                        "cannot override an ongoing prank with a single vm.prank; \
                         use vm.startPrank to override the current prank",
                    ));
                }
            }
            self.pranks.insert(
                depth,
                Prank {
                    sender,
                    origin: origin.then(|| address_of(word(args, 1))),
                    setter: caller,
                    depth,
                    persistent,
                    delegate,
                    used: false,
                },
            );
        } else if is(sel, &["stopPrank()"]) {
            // Only this depth's, as forge: a prank an outer frame set stays.
            self.pranks.remove(&depth);
        } else if is(sel, &["deal(address,uint256)"]) {
            world.set_balance(address_of(word(args, 0)), word(args, 1));
        } else if let Some(reply) = record::SIGNATURES
            .iter()
            .find(|signature| is(sel, &[signature]))
            .and_then(|signature| self.records.cheat(signature, args))
        {
            return Ok(reply);
        } else if is(sel, &["computeCreateAddress(address,uint256)"]) {
            let Ok(nonce) = u64::try_from(word(args, 1)) else {
                let error = cheatcode_error(ouroboros_evm::cheats::CREATE_NONCE_TOO_LARGE);
                return Ok(Reply::Revert(error));
            };
            let address = address_of(word(args, 0)).create(nonce);
            return Ok(Reply::Return(address.into_word().to_vec()));
        } else if let Some(deployer) =
            if is(sel, &["computeCreate2Address(bytes32,bytes32,address)"]) {
                Some(address_of(word(args, 2)))
            } else if is(sel, &["computeCreate2Address(bytes32,bytes32)"]) {
                Some(CREATE2_DEPLOYER)
            } else {
                None
            }
        {
            let (salt, code_hash) = (B256::from(word(args, 0)), B256::from(word(args, 1)));
            let address = deployer.create2(salt, code_hash);
            return Ok(Reply::Return(address.into_word().to_vec()));
        } else if is(sel, &["getNonce(address)"]) {
            let nonce = world.nonce(address_of(word(args, 0)));
            return Ok(Reply::Return(
                U256::from(nonce).to_be_bytes::<32>().to_vec(),
            ));
        } else if is(
            sel,
            &["setNonce(address,uint64)", "setNonceUnsafe(address,uint64)"],
        ) {
            // The engine gets stuck on a nonce past `uint64`, which Solidity never passes.
            let nonce = u64::try_from(word(args, 1)).unwrap_or(u64::MAX);
            let target = address_of(word(args, 0));
            let current = world.nonce(target);
            if is(sel, &["setNonce(address,uint64)"]) && nonce < current {
                return Ok(Reply::Revert(cheatcode_error(&format!(
                    "vm.setNonce: new nonce ({nonce}) must be strictly equal to or higher than \
                     the account's current nonce ({current})"
                ))));
            }
            world.set_nonce(target, nonce);
        } else if is(sel, &["resetNonce(address)"]) {
            let address = address_of(word(args, 0));
            let code = world.code(address);
            world.set_nonce(address, ouroboros_evm::cheats::reset_nonce(&code));
        } else if is(sel, &["warp(uint256)"]) {
            let block = world.block();
            world.set_block(Block {
                timestamp: word(args, 0),
                ..block
            });
        } else if is(sel, &["roll(uint256)"]) {
            roll(world, word(args, 0));
        } else if is(sel, &["setBlockhash(uint256,bytes32)"]) {
            return Ok(set_block_hash(world, word(args, 0), word(args, 1)));
        } else if is(sel, &["registerSloadHook(address,bytes4)"]) {
            self.hooks.register(args, caller, false);
        } else if is(sel, &["registerSstoreHook(address,bytes4)"]) {
            if let Some(message) = self.hooks.register(args, caller, true) {
                return Ok(Reply::Revert(cheatcode_error(message)));
            }
        } else if is(sel, &["registerMappingSstoreHook(address,bytes32,bytes4)"]) {
            if let Some(message) = self.hooks.register_mapping(args, caller) {
                return Ok(Reply::Revert(cheatcode_error(message)));
            }
        } else if is(sel, &["isIsolateMode()"]) {
            let isolate = U256::from(u8::from(self.isolate));
            return Ok(Reply::Return(isolate.to_be_bytes::<32>().to_vec()));
        } else if let Some(reply) = block_cheat(world, sel, args) {
            return Ok(reply);
        } else if is(sel, &["store(address,bytes32,bytes32)"]) {
            let target = address_of(word(args, 0));
            self.initialize(world, target, word(args, 1));
            if let Some(marked) = self.arbitrary.get_mut(&target) {
                marked.explicit.insert(word(args, 1));
            } else if let Some((_, explicit)) = self.copies.get_mut(&target) {
                explicit.insert(word(args, 1));
            }
            world.sstore(target, word(args, 1), word(args, 2));
        } else if is(
            sel,
            &[
                "setArbitraryStorage(address)",
                "setArbitraryStorage(address,bool)",
            ],
        ) {
            let epoch = self.marks;
            self.marks += 1;
            self.arbitrary.insert(
                address_of(word(args, 0)),
                Arbitrary {
                    epoch,
                    overwrite: is(sel, &["setArbitraryStorage(address,bool)"])
                        && !word(args, 1).is_zero(),
                    cache: BTreeMap::new(),
                    explicit: BTreeSet::new(),
                },
            );
        } else if is(sel, &["load(address,bytes32)"]) {
            let target = address_of(word(args, 0));
            self.initialize(world, target, word(args, 1));
            self.load_arbitrary(world, target, word(args, 1), false);
            let (value, _) = world.sload(target, word(args, 1));
            return Ok(Reply::Return(value.to_be_bytes::<32>().to_vec()));
        } else if is(sel, &["etch(address,bytes)"]) {
            let target = address_of(word(args, 0));
            if world.is_precompile(target) {
                return Ok(Reply::Revert(cheatcode_error(&format!(
                    "vm.etch: cannot use precompile {target} as an argument"
                ))));
            }
            if let Err(error) = world.set_code(target, Bytes::from(dynamic(args, 1))) {
                return Ok(Reply::Revert(cheatcode_error(&format!(
                    "vm.etch: failed to create bytecode: {error}"
                ))));
            }
        } else if is(sel, &["cloneAccount(address,address)"]) {
            world.clone_account(address_of(word(args, 0)), address_of(word(args, 1)));
        } else if is(sel, &["copyStorage(address,address)"]) {
            let (from, to) = (address_of(word(args, 0)), address_of(word(args, 1)));
            if self.arbitrary.contains_key(&to) {
                return Ok(Reply::Revert(cheatcode_error(
                    "vm.copyStorage: target address cannot have arbitrary storage",
                )));
            }
            world.copy_storage(from, to);
            if let Some(marked) = self.arbitrary.get(&from) {
                self.copies.insert(to, (from, marked.explicit.clone()));
            }
        } else if is(sel, &["label(address,string)"]) {
        } else if is(sel, &["getCode(string)"]) {
            let code = self.artifact(&String::from_utf8_lossy(&dynamic(args, 0)))?;
            return Ok(Reply::Return(encode_bytes(&code)));
        } else if let Some(reply) = self.deploy_code(caller, sel, args, depth)? {
            return Ok(reply);
        } else {
            return Err(Disagreement::Unsupported(format!(
                "selector {}",
                alloy_primitives::hex::encode(sel)
            )));
        }
        Ok(Reply::Return(Vec::new()))
    }

    /// A `vm.snapshotState` cheat or one that reverts to or deletes snapshots, if `sel` is
    /// one.
    fn state_snapshot(
        &mut self,
        world: &mut impl World<Backend = B>,
        sel: [u8; 4],
        args: &[u8],
    ) -> Option<Result<Reply, Disagreement>> {
        let flag =
            |holds: bool| Reply::Return(U256::from(u8::from(holds)).to_be_bytes::<32>().to_vec());
        let id = u64::try_from(word(args, 0)).ok();
        Some(Ok(if is(sel, &["snapshotState()", "snapshot()"]) {
            let taken = match self.next_word() {
                Ok(taken) => taken,
                Err(disagreement) => return Some(Err(disagreement)),
            };
            let Ok(id) = u64::try_from(taken) else {
                return Some(Err(Disagreement::Unsupported(format!(
                    "a snapshot ID of {taken}"
                ))));
            };
            let snapshot = Snapshot {
                world: world.snapshot(),
                symbolic: self.symbolic.clone(),
                initialized: self.initialized.clone(),
                enabled_at: self.enabled_at.clone(),
            };
            let holds = self.snapshots.get(&id).map_or(0, |&(_, holds)| holds);
            self.snapshots.insert(id, (snapshot, holds + 1));
            Reply::Return(U256::from(id).to_be_bytes::<32>().to_vec())
        } else if is(sel, &["revertToState(uint256)", "revertTo(uint256)"]) {
            let snapshot = id
                .and_then(|id| self.snapshots.get(&id))
                .map(|(snapshot, _)| snapshot.clone());
            flag(snapshot.is_some_and(|snapshot| self.restore(world, snapshot)))
        } else if is(
            sel,
            &[
                "revertToStateAndDelete(uint256)",
                "revertToAndDelete(uint256)",
            ],
        ) {
            let snapshot = id.and_then(|id| self.release(id));
            flag(snapshot.is_some_and(|snapshot| self.restore(world, snapshot)))
        } else if is(
            sel,
            &["deleteStateSnapshot(uint256)", "deleteSnapshot(uint256)"],
        ) {
            flag(id.and_then(|id| self.release(id)).is_some())
        } else if is(sel, &["deleteStateSnapshots()", "deleteSnapshots()"]) {
            self.snapshots.clear();
            Reply::Return(Vec::new())
        } else {
            return None;
        }))
    }

    /// Lets one take of snapshot `id` go, and the snapshot with the last: the snapshot, if
    /// there was one.
    fn release(&mut self, id: u64) -> Option<Snapshot<B::Snapshot>> {
        let (snapshot, holds) = self.snapshots.get_mut(&id)?;
        *holds -= 1;
        let snapshot = snapshot.clone();
        if *holds == 0 {
            self.snapshots.remove(&id);
        }
        Some(snapshot)
    }

    /// Reverts to `snapshot`, first noting whether ds-test's `failed` slot is set; true.
    fn restore(
        &mut self,
        world: &mut impl World<Backend = B>,
        snapshot: Snapshot<B::Snapshot>,
    ) -> bool {
        let (failed, _) = world.sload(CHEATCODES, failed_slot());
        self.snapshot_failure |= !failed.is_zero();
        world.restore(snapshot.world);
        self.symbolic = snapshot.symbolic;
        self.initialized = snapshot.initialized;
        self.enabled_at = snapshot.enabled_at;
        true
    }

    fn artifact(&self, id: &str) -> Result<Vec<u8>, Disagreement> {
        self.index
            .creation_code(id)
            .ok_or_else(|| Disagreement::Unsupported(format!("no artifact {id}")))
    }

    /// A `deployCode` call from `caller` at `depth` as the calldata of [`DEPLOYER`]; `None`
    /// if `sel` isn't one.
    fn deploy_code(
        &mut self,
        caller: Address,
        sel: [u8; 4],
        args: &[u8],
        depth: usize,
    ) -> Result<Option<Reply>, Disagreement> {
        let mut overload = None;
        for (with_args, with_value, with_salt) in [
            (false, false, false),
            (false, false, true),
            (true, false, false),
            (true, false, true),
            (false, true, false),
            (false, true, true),
            (true, true, false),
            (true, true, true),
        ] {
            let mut signature = String::from("deployCode(string");
            for (present, ty) in [
                (with_args, ",bytes"),
                (with_value, ",uint256"),
                (with_salt, ",bytes32"),
            ] {
                if present {
                    signature.push_str(ty);
                }
            }
            signature.push(')');
            if selector(&signature) == sel {
                overload = Some((with_args, with_value, with_salt));
            }
        }
        let Some((with_args, with_value, with_salt)) = overload else {
            return Ok(None);
        };
        let mut initcode = self.artifact(&String::from_utf8_lossy(&dynamic(args, 0)))?;
        let mut index = 1;
        if with_args {
            initcode.extend(dynamic(args, index));
            index += 1;
        }
        let value = if with_value {
            index += 1;
            word(args, index - 1)
        } else {
            U256::ZERO
        };
        let salt = with_salt.then(|| word(args, index));
        if let Some(prank) = self.prank_at(depth)
            && prank.depth == depth
            && prank.setter == caller
        {
            // The create runs in the deployer's frame, one deeper, still from the caller.
            self.deploy_prank = Some((depth + 1, caller, prank.sender));
            self.spend_prank(prank);
        }
        let mut calldata = value.to_be_bytes::<32>().to_vec();
        calldata.extend(U256::from(u8::from(salt.is_some())).to_be_bytes::<32>());
        calldata.extend(salt.unwrap_or_default().to_be_bytes::<32>());
        calldata.extend(initcode);
        Ok(Some(Reply::Deploy(calldata)))
    }

    /// `executeFromHere` at `depth`: the call the path made, or an empty success if it made
    /// none.
    fn execute_from_here(&mut self, depth: usize) -> Result<Reply, Disagreement> {
        let calldata = match self.created.pop_front() {
            Some(Created::Reentry(calldata)) => calldata,
            other @ (Some(
                Created::Word(_)
                | Created::Bytes(_)
                | Created::Calldata(_)
                | Created::Storage { .. }
                | Created::ArbitraryStorage { .. },
            )
            | None) => return Err(diverged(other.as_ref())),
        };
        let Some(calldata) = calldata else {
            return Ok(Reply::Return(Vec::new()));
        };
        self.executing.push(depth);
        Ok(Reply::Execute(calldata))
    }

    fn svm(
        &mut self,
        world: &mut impl World<Backend = B>,
        sel: [u8; 4],
        args: &[u8],
        depth: usize,
    ) -> Result<Reply, Disagreement> {
        let value = if is(sel, &["createUint(uint256,string)"]) {
            self.next_word()?
        } else if is(sel, &["createInt(uint256,string)"]) {
            let bits = usize::try_from(word(args, 0)).unwrap_or(256);
            let value = self.next_word()?;
            if bits < 256 {
                let shift = 256 - bits;
                as_signed(value << shift).asr(shift).into_raw()
            } else {
                value
            }
        } else if is(
            sel,
            &[
                "createUint256(string)",
                "createInt256(string)",
                "createBytes32(string)",
                "createAddress(string)",
                "createBool(string)",
            ],
        ) {
            self.next_word()?
        } else if is(sel, &["createBytes4(string)"]) {
            self.next_word()? << 224
        } else if is(
            sel,
            &[
                "createBytes(uint256,string)",
                "createString(uint256,string)",
            ],
        ) {
            let array = match self.created.pop_front() {
                Some(Created::Bytes(array)) => array,
                other @ (Some(
                    Created::Word(_)
                    | Created::Calldata(_)
                    | Created::Storage { .. }
                    | Created::Reentry(_)
                    | Created::ArbitraryStorage { .. },
                )
                | None) => {
                    return Err(diverged(other.as_ref()));
                }
            };
            let size = usize::try_from(word(args, 0))
                .map_err(|_| Disagreement::Unsupported(String::from("createBytes size")))?;
            let bytes: Vec<u8> = (0..size)
                .map(|index| u8::try_from(array.get(U256::from(index))).unwrap_or(0))
                .collect();
            return Ok(Reply::Return(encode_bytes(&bytes)));
        } else if is(
            sel,
            &[
                "createCalldata(address)",
                "createCalldata(address,bool)",
                "createCalldata(string)",
                "createCalldata(string,bool)",
                "createCalldata(string,string)",
                "createCalldata(string,string,bool)",
            ],
        ) {
            return match self.created.pop_front() {
                Some(Created::Calldata(bytes)) => Ok(Reply::Return(encode_bytes(&bytes))),
                other @ (Some(
                    Created::Word(_)
                    | Created::Bytes(_)
                    | Created::Storage { .. }
                    | Created::Reentry(_)
                    | Created::ArbitraryStorage { .. },
                )
                | None) => Err(diverged(other.as_ref())),
            };
        } else if is(sel, &["snapshotStorage(address)"]) {
            // The engine's hash of the storage, from the model.
            self.next_word()?
        } else if is(sel, &["enableSymbolicStorage(address)"]) {
            let target = address_of(word(args, 0));
            // The engine makes storage symbolic once; enabling it again changes nothing.
            if !self.symbolic.contains_key(&target) {
                let (array, kept) = match self.created.pop_front() {
                    Some(Created::Storage { array, kept }) => (array, kept),
                    other @ (Some(
                        Created::Word(_)
                        | Created::Bytes(_)
                        | Created::Calldata(_)
                        | Created::Reentry(_)
                        | Created::ArbitraryStorage { .. },
                    )
                    | None) => return Err(diverged(other.as_ref())),
                };
                self.symbolic.insert(target, (array, kept));
                self.enabled_at.push(depth);
            }
            return Ok(Reply::Return(Vec::new()));
        } else if is(sel, &["symbolicStorage(address)"]) {
            let target = address_of(word(args, 0));
            let array = match self.created.pop_front() {
                Some(Created::Storage { array, .. }) => array,
                other @ (Some(
                    Created::Word(_)
                    | Created::Bytes(_)
                    | Created::Calldata(_)
                    | Created::Reentry(_)
                    | Created::ArbitraryStorage { .. },
                )
                | None) => return Err(diverged(other.as_ref())),
            };
            // Kontrol's: every slot reads the new array, those this run has touched too,
            // which get its values as writes; the rest are set as `initialize` sets them.
            let touched = world.loaded_slots(target);
            for &slot in &touched {
                world.sstore(target, slot, array.get(slot));
            }
            self.initialized.retain(|&(address, _)| address != target);
            self.initialized
                .extend(touched.into_iter().map(|slot| (target, slot)));
            self.symbolic.insert(target, (array, BTreeSet::new()));
            self.enabled_at.push(depth);
            return Ok(Reply::Return(Vec::new()));
        } else {
            return Err(Disagreement::Unsupported(format!(
                "svm selector {}",
                alloy_primitives::hex::encode(sel)
            )));
        };
        Ok(Reply::Return(value.to_be_bytes::<32>().to_vec()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_panics_below_the_transactions_own_call_are_nested() {
        let mut panic = PANIC.to_vec();
        panic.extend(U256::from(1u8).to_be_bytes::<32>());
        assert_eq!(nested_panic_code(1, true, &panic), Some(U256::from(1u8)));
        assert_eq!(nested_panic_code(0, true, &panic), None);
        assert_eq!(nested_panic_code(1, false, &panic), None);
        assert_eq!(nested_panic_code(1, true, &panic[..35]), None);
        let mut other = panic.clone();
        other[0] ^= 1;
        assert_eq!(nested_panic_code(1, true, &other), None);
    }
}
