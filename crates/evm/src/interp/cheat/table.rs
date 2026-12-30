//! Which cheat a call to the cheat address or to svm's makes: one table, which the engine
//! and the concrete interpreter both decode calls with, so a cheat added here must be
//! handled, or refused by name, in each of them.

use std::sync::LazyLock;

use alloy_primitives::{Address, U256, hex, keccak256};
use rustc_hash::FxHashMap;

use crate::forge_env::{CHEATCODES, SVM};
use crate::layout::{self, Param, Stop, params};
use crate::program::NonceUses;

pub use super::super::block::{BlockCheat, HISTORY_SERVE_WINDOW, history_filled};
pub use super::super::crypto::{Signer, key_error};
pub use super::super::random::{Draw, Fits, Random};
pub use super::super::record::RecordCheat;
pub use super::super::snapshot::StateSnapshot;

/// Where a call to the cheat address or svm's goes, by its selector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Route {
    /// A cheat the table holds.
    Cheat(Cheat),
    /// A cheat in forge's `Vm` that the table doesn't hold: the host's to run, if it does.
    Host,
    /// forge reverts with `CheatcodeError(message)`: the call has no whole selector, or a
    /// selector that is no cheat in forge's `Vm`.
    Revert(String),
    /// An svm selector its table doesn't hold. halmos stops the run on one.
    UnknownSvm,
}

/// Where a call to `to`, the cheat address or svm's, with `len` bytes of input starting
/// with `selector` (zero-padded if shorter) goes.
pub fn route(to: Address, selector: [u8; 4], len: usize) -> Route {
    let cheats = to == CHEATCODES;
    // forge decodes a call with no whole selector as no cheat at all.
    if cheats && len < 4 {
        let mut message = String::from("type check failed for \"VmCalls\"");
        if len > 0 {
            message.push_str(" with data: ");
            message.push_str(&hex::encode(selector.get(..len).unwrap_or_default()));
        }
        return Route::Revert(message);
    }
    let table = if cheats { &*HEVM } else { &*SVM_CHEATS };
    if let Some(&cheat) = table.get(&selector) {
        return Route::Cheat(cheat);
    }
    if to == SVM {
        return Route::UnknownSvm;
    }
    // A selector that is no cheat comes here when a symbolic address may be the cheat
    // account: `EXTCODESIZE` sees its one byte of code, as in forge, so a callback such
    // as `onERC721Received` follows, which forge reverts.
    if !FORGE_CHEATS.contains_key(&selector) {
        let hex = hex::encode(selector);
        return Route::Revert(format!(
            "unknown cheatcode with selector 0x{hex}; you may have a mismatch between the \
             `Vm` interface (likely in `forge-std`) and the `forge` version"
        ));
    }
    Route::Host
}

/// `CheatcodeError(message)`, as forge reverts a failed cheat.
pub fn cheatcode_error(message: &str) -> Vec<u8> {
    let mut data = keccak256("CheatcodeError(string)")
        .get(..4)
        .unwrap_or_default()
        .to_vec();
    data.extend(U256::from(32u8).to_be_bytes::<32>());
    data.extend(U256::from(message.len()).to_be_bytes::<32>());
    data.extend(message.as_bytes());
    data.resize(4 + 64 + message.len().div_ceil(32) * 32, 0);
    data
}

/// Why forge's `etch` refuses `code` as evm2's `Bytecode::new_raw_checked` does: code that
/// starts as an EIP-7702 delegation but isn't one.
pub fn malformed_delegation(code: &[u8]) -> Option<&'static str> {
    match code {
        [0xef, 0x01, ..] if code.len() != 23 => Some("Eip7702 is not 23 bytes long"),
        [0xef, 0x01, version, ..] if *version != 0 => Some("Unsupported Eip7702 version."),
        _ => None,
    }
}

/// The account `code` delegates to, if it is an EIP-7702 delegation: `0xef0100` and an
/// address, 23 bytes in all.
pub fn delegated_to(code: &[u8]) -> Option<Address> {
    let [0xef, 0x01, 0x00, rest @ ..] = code else {
        return None;
    };
    (rest.len() == 20).then(|| Address::from_slice(rest))
}

/// What forge 1.9's `blobhashes` (`name`) and `getBlobhashes` refuse with before Cancun,
/// prefixed with the cheat's name.
pub fn blob_hashes_before_cancun(name: &str) -> String {
    format!(
        "vm.{name}: `{name}` is not supported before the Cancun hard fork; see EIP-4844: \
         https://eips.ethereum.org/EIPS/eip-4844"
    )
}

/// What forge's cheats that write a delegation refuse with before Prague.
pub const DELEGATION_BEFORE_PRAGUE: &str = "delegations are not supported before the Prague \
    hard fork; see EIP-7702: https://eips.ethereum.org/EIPS/eip-7702";

/// The nonce forge 1.9 expects of an authority's next delegation: one past the last it
/// attached in the test, else the account's nonce, which attaching never moves.
pub fn next_delegation_nonce(last: Option<u64>, account_nonce: u64) -> u64 {
    last.map_or(account_nonce, |nonce| nonce.wrapping_add(1))
}

/// A `bool` argument: 0 or 1, the only words Solidity passes for one.
pub fn bool_arg(word: U256) -> Option<bool> {
    (word <= U256::from(1u8)).then(|| !word.is_zero())
}

/// The code a delegation to `implementation` writes: none for the zero address, which
/// clears a delegation.
pub fn delegation_code(implementation: Address) -> Vec<u8> {
    if implementation.is_zero() {
        return Vec::new();
    }
    let mut code = vec![0xef, 0x01, 0x00];
    code.extend_from_slice(implementation.as_slice());
    code
}

/// forge's refusal, as cheat `name`, of a delegation by `authority` with nonce `got`.
pub fn delegation_nonce_refusal(name: &str, authority: Address, expected: u64, got: u64) -> String {
    format!("vm.{name}: invalid nonce for {authority:?}: expected {expected}, got {got}")
}

/// Whether `assertion` holds of the words `a` and `b`, as forge's `assert*` cheats compare
/// them (`b` unused by `assertTrue` and `assertFalse`).
pub fn assertion_holds(assertion: Assertion, a: U256, b: U256) -> bool {
    // Flipping the sign bit orders two's complement words as unsigned ones.
    let order = |signed: bool| {
        if signed {
            (a ^ (U256::from(1u8) << 255), b ^ (U256::from(1u8) << 255))
        } else {
            (a, b)
        }
    };
    match assertion {
        Assertion::True => !a.is_zero(),
        Assertion::False => a.is_zero(),
        Assertion::Eq => a == b,
        Assertion::NotEq => a != b,
        Assertion::Lt { signed } => {
            let (a, b) = order(signed);
            a < b
        }
        Assertion::Gt { signed } => {
            let (a, b) = order(signed);
            a > b
        }
        Assertion::Le { signed } => {
            let (a, b) = order(signed);
            a <= b
        }
        Assertion::Ge { signed } => {
            let (a, b) = order(signed);
            a >= b
        }
    }
}

/// Why forge refuses block cheat `cheat` with argument `value`: a fee or chain ID past 64
/// bits, or `difficulty`, which forge rejects from Paris on.
pub fn block_cheat_refusal(cheat: BlockCheat, value: U256) -> Option<String> {
    if cheat == BlockCheat::Difficulty {
        return Some(String::from(DIFFICULTY_AFTER_PARIS));
    }
    let (name, message) = cheat.limited()?;
    (value > U256::from(u64::MAX)).then(|| format!("vm.{name}: {message}"))
}

/// forge's refusal of `vm.difficulty` at Osaka.
pub const DIFFICULTY_AFTER_PARIS: &str = "vm.difficulty: `difficulty` is not supported after the \
     Paris hard fork, use `prevrandao` instead; see EIP-4399: https://eips.ethereum.org/EIPS/eip-4399";

/// The block `setBlockhash(number, ..)` sets in block `current`, or why forge refuses it.
pub fn set_blockhash_block(number: U256, current: U256) -> Result<u64, &'static str> {
    let key = u64::try_from(number).map_err(|_| "blockNumber must be less than 2^64")?;
    if number > current {
        return Err("block number must be less than or equal to the current block number");
    }
    Ok(key)
}

/// forge's refusal of `computeCreateAddress` for a nonce past 64 bits.
pub const CREATE_NONCE_TOO_LARGE: &str = "vm.computeCreateAddress: nonce must be less than 2^64";

/// The name forge 1.9 gives a prank cheat in its refusals: `startPrank` if `persistent`.
pub const fn prank_name(persistent: bool) -> &'static str {
    if persistent { "startPrank" } else { "prank" }
}

/// forge 1.9's refusal of a prank of delegate calls from an account without code.
pub const PRANK_DELEGATE_FROM_EOA: &str = "cannot `prank` delegate call from an EOA";

/// Why forge 1.9 refuses a new prank, `persistent` for `startPrank`, while `current` is in
/// force at the depth that makes it: `(used, persistent)` of the one set there or shallower.
pub const fn prank_refusal(
    current: Option<(bool, bool)>,
    persistent: bool,
) -> Option<&'static str> {
    match current {
        Some((false, _)) => Some("cannot overwrite a prank until it is applied at least once"),
        Some((true, current)) if current != persistent => Some(
            "cannot override an ongoing prank with a single vm.prank; \
             use vm.startPrank to override the current prank",
        ),
        Some((true, _)) | None => None,
    }
}

/// `readCallers()`'s `CallerMode` for a prank, `persistent` for `startPrank`; `None` is 0.
pub const fn caller_mode(persistent: bool) -> u8 {
    if persistent { 4 } else { 3 }
}

/// Why `setNonce` (`checked`) refuses `nonce` for an account at nonce `current`.
pub fn set_nonce_refusal(nonce: u64, current: u64, checked: bool) -> Option<String> {
    (checked && nonce < current).then(|| {
        format!(
            "vm.setNonce: new nonce ({nonce}) must be strictly equal to or higher than the \
             account's current nonce ({current})"
        )
    })
}

/// The nonce `resetNonce` gives an account with `code`: 1 for a contract (EIP-161), 0 for an
/// EOA, as forge 1.9 counts one that delegates its code (EIP-7702).
pub fn reset_nonce(code: &[u8]) -> u64 {
    u64::from(!code.is_empty() && delegated_to(code).is_none())
}

/// Whether `a` and `b`, as numbers (`signed` or not), are at most `max_delta` apart, as
/// `assertApproxEqAbs` checks.
pub fn approx_abs_holds(signed: bool, a: U256, b: U256, max_delta: U256) -> bool {
    approx_abs_delta(signed, a, b) <= max_delta
}

/// How far apart `a` and `b` are, as numbers (`signed` or not).
pub fn approx_abs_delta(signed: bool, a: U256, b: U256) -> U256 {
    let below = if signed {
        let flip = U256::from(1u8) << 255;
        (a ^ flip) < (b ^ flip)
    } else {
        a < b
    };
    // The difference of the larger and the smaller fits in a word, as the numbers'
    // distance, signed or not.
    if below {
        b.wrapping_sub(a)
    } else {
        a.wrapping_sub(b)
    }
}

/// forge's message for the failing `assert*` cheat at `selector` with `args`, which the
/// call reverts with as `CheatcodeError(message)`: the test's own message if it gives one,
/// else "assertion failed", then the values as their types show them.
pub fn assertion_failure(selector: [u8; 4], args: &[u8]) -> String {
    let Some(signature) = ASSERT_SIGNATURES.get(&selector) else {
        return String::from(ASSERTION_FAILED);
    };
    let (name, types) = signature
        .trim_end_matches(')')
        .split_once('(')
        .unwrap_or((signature, ""));
    let types: Vec<&str> = types.split(',').collect();
    let word = |i: usize| U256::from_be_slice(args.get(32 * i..32 * i + 32).unwrap_or_default());
    // What a dynamic argument's offset at head word `i` points to.
    let tail = |i: usize| {
        usize::try_from(word(i))
            .ok()
            .and_then(|at| args.get(at..))
            .unwrap_or_default()
    };
    let values = match name {
        "assertTrue" | "assertFalse" => 1,
        "assertApproxEqAbs" => 3,
        "assertApproxEqAbsDecimal" => 4,
        _ => 2,
    };
    let prefix = if types.len() > values {
        let message = layout_bytes(tail(values));
        String::from_utf8_lossy(message).into_owned()
    } else {
        String::from(ASSERTION_FAILED)
    };
    let ty = types.first().copied().unwrap_or_default();
    let shown = |i: usize| show(ty, word(i), tail(i));
    let details = match name {
        "assertTrue" | "assertFalse" => return prefix,
        "assertApproxEqAbs" | "assertApproxEqAbsDecimal" => {
            let signed = ty == "int256";
            let delta = approx_abs_delta(signed, word(0), word(1));
            let decimals = (name == "assertApproxEqAbsDecimal").then(|| word(3));
            let units = |value: U256, signed: bool| match decimals {
                Some(decimals) => format_units(value, decimals, signed),
                None if signed => alloy_primitives::I256::from_raw(value).to_string(),
                None => value.to_string(),
            };
            format!(
                "{} !~= {} (max delta: {}, real delta: {})",
                units(word(0), signed),
                units(word(1), signed),
                units(word(2), false),
                units(delta, false)
            )
        }
        _ => {
            // forge shows the comparison that holds instead.
            let inverse = match name {
                "assertEq" => "!=",
                "assertNotEq" => "==",
                "assertLt" => ">=",
                "assertGt" => "<=",
                "assertLe" => ">",
                _ => "<",
            };
            format!("{} {inverse} {}", shown(0), shown(1))
        }
    };
    format!("{prefix}: {details}")
}

/// forge's prefix for a failing assertion that gives no message of its own.
const ASSERTION_FAILED: &str = "assertion failed";

/// The bytes of an ABI-encoded `bytes` or `string` that starts `data`: its length, then
/// them.
fn layout_bytes(data: &[u8]) -> &[u8] {
    let length = usize::try_from(U256::from_be_slice(data.get(..32).unwrap_or_default()))
        .unwrap_or(usize::MAX);
    data.get(32..)
        .map_or(&[], |rest| rest.get(..length).unwrap_or(rest))
}

/// A value of Solidity type `ty` as forge shows it: `word` if it is one word wide, else
/// what its offset points to, `tail`.
fn show(ty: &str, word: U256, tail: &[u8]) -> String {
    match ty {
        "bool" => (!word.is_zero()).to_string(),
        "int256" => alloy_primitives::I256::from_raw(word).to_string(),
        "address" => Address::from_word(word.into()).to_string(),
        "bytes32" => alloy_primitives::B256::from(word).to_string(),
        "bytes" => hex::encode_prefixed(layout_bytes(tail)),
        "string" => String::from_utf8_lossy(layout_bytes(tail)).into_owned(),
        _ => match ty.strip_suffix("[]") {
            Some(element) => {
                let length =
                    usize::try_from(U256::from_be_slice(tail.get(..32).unwrap_or_default()))
                        .unwrap_or(usize::MAX);
                let items: Vec<String> = tail
                    .get(32..)
                    .unwrap_or_default()
                    .as_chunks::<32>()
                    .0
                    .iter()
                    .take(length)
                    .map(|item| show(element, U256::from_be_bytes(*item), &[]))
                    .collect();
                format!("[{}]", items.join(", "))
            }
            None => word.to_string(),
        },
    }
}

/// foundry's `format_units_uint` and `format_units_int`: `value` with `decimals` places, as
/// alloy formats units, or as a plain number for more than 77.
fn format_units(value: U256, decimals: U256, signed: bool) -> String {
    let (negative, magnitude) = if signed {
        let value = alloy_primitives::I256::from_raw(value);
        (value.is_negative(), value.unsigned_abs())
    } else {
        (false, value)
    };
    let sign = if negative { "-" } else { "" };
    let shown = u8::try_from(decimals)
        .ok()
        .and_then(|decimals| alloy_primitives::utils::format_units(magnitude, decimals).ok())
        .unwrap_or_else(|| magnitude.to_string());
    format!("{sign}{shown}")
}

/// `signCompact`'s words from `sign`'s `v`, `r` and `s`: EIP-2098 puts the parity in the
/// top bit of `s`.
pub fn compact_signature(v: U256, r: U256, s: U256) -> [U256; 2] {
    let parity = v.wrapping_sub(U256::from(27u8));
    [r, s | (parity << 255)]
}

/// The parameter types forge decodes the arguments of the table's cheat `selector` as.
pub(in crate::interp) fn params_of(selector: [u8; 4]) -> Option<&'static [Param]> {
    HEVM_PARAMS.get(&selector).map(Vec::as_slice)
}

/// A cheat, by what it does; overloads that differ only in a message or a name share one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cheat {
    Assume,
    Prank {
        origin: bool,
        persistent: bool,
        delegate: bool,
    },
    StopPrank,
    /// `readCallers()`: the caller mode, `msg.sender` and `tx.origin` the next call gets.
    ReadCallers,
    Deal,
    Warp,
    Roll,
    SetBlockhash,
    /// `isIsolateMode()`: the test's `isolate` setting, inline config included.
    IsIsolateMode,
    /// `registerSloadHook` or, with `store`, `registerSstoreHook`.
    RegisterHook {
        store: bool,
    },
    /// `registerMappingSstoreHook`.
    RegisterMappingHook,
    Record(RecordCheat),
    /// `computeCreateAddress(address,uint256)`.
    ComputeCreateAddress,
    /// `computeCreate2Address(bytes32,bytes32,address)` or, without `deployer`, from
    /// [`CREATE2_DEPLOYER`](crate::forge_env::CREATE2_DEPLOYER).
    ComputeCreate2Address {
        deployer: bool,
    },
    Store,
    Load,
    CloneAccount,
    CopyStorage,
    GetNonce,
    /// `setNonce`, which refuses a nonce below the account's, or `setNonceUnsafe`
    /// (`checked: false`), which doesn't.
    SetNonce {
        checked: bool,
    },
    ResetNonce,
    Etch,
    Label,
    GetCode,
    /// `deployCode` with the arguments its overload takes after the artifact name.
    DeployCode {
        args: bool,
        value: bool,
        salt: bool,
    },
    Assert(Assertion),
    /// `assertApproxEqAbs` and `assertApproxEqAbsDecimal`: the absolute difference of the
    /// first two, as numbers, is at most the third.
    AssertApproxAbs {
        signed: bool,
    },
    /// `assertEq` (`equal`) or `assertNotEq` of two `bytes`, `string`s or word arrays,
    /// whose elements are `element` bytes long.
    AssertSame {
        equal: bool,
        element: usize,
    },
    /// `createUint(bits, name)` or `createInt(bits, name)`.
    CreateSized {
        signed: bool,
    },
    /// A `create*(name)` returning one value, of the kind [`Fresh`] says.
    Create(Fresh),
    /// `createBytes(size, name)` or `createString(size, name)`.
    CreateBytes,
    /// `createCalldata` of the contract its arguments name, the last of them whether to
    /// include view and pure functions if `include_view_arg`.
    CreateCalldata {
        by: CalldataBy,
        include_view_arg: bool,
    },
    EnableSymbolicStorage,
    /// Kontrol's `symbolicStorage`: unlike `enableSymbolicStorage`, it forgets the
    /// account's writes, and each call starts the storage afresh.
    SymbolicStorage,
    /// One of Kontrol's `kevm.fresh*` cheats, with a name for the value as its last
    /// argument if `named`.
    Kevm {
        fresh: Kevm,
        named: bool,
    },
    /// svm's `executeFromHere()`, which this engine adds.
    ExecuteFromHere,
    /// `setArbitraryStorage`, with the overwrite flag as an argument if `overwrite_arg`.
    SetArbitraryStorage {
        overwrite_arg: bool,
    },
    /// `addr`, `sign` or `signCompact`, with a private key.
    Signer(Signer),
    /// `signDelegation`, or `signAndAttachDelegation` (`attach`), whose third argument is
    /// `third`.
    SignDelegation {
        attach: bool,
        third: DelegationArg,
    },
    /// `attachDelegation`, with a `crossChain` argument (`cross_chain_arg`) or without.
    AttachDelegation {
        cross_chain_arg: bool,
    },
    /// `accessList`: an EIP-2930 list for the transactions forge sends, which no call a test
    /// makes sees.
    AccessList,
    /// `noAccessList`: an empty list in place of one `accessList` set.
    NoAccessList,
    /// `blobhashes`: what `BLOBHASH` reads from here on.
    Blobhashes,
    /// `getBlobhashes`: what `blobhashes` set, else none.
    GetBlobhashes,
    /// A `random*` overload.
    Random(Random),
    /// A cheat on forge's state snapshots.
    StateSnapshot(StateSnapshot),
    /// svm's `snapshotStorage(address)`.
    SnapshotStorage,
    /// A block cheat without a variant of its own.
    Block(BlockCheat),
    /// `expectRevert` or `expectPartialRevert`, with a reverter argument if the flag is set.
    ExpectRevert(Reason, bool),
    /// `expectEmit`, with `flags` for which topics and data to check, and `emitter` for
    /// whose log it must be.
    ExpectEmit {
        flags: bool,
        emitter: bool,
    },
    /// `mockCall` (`returns`) or `mockCallRevert`: with a value argument if `value`, the
    /// data as a `bytes4` if `selector`, the answers as a `bytes[]` (`mockCalls`) if
    /// `many`, and whether to give an account without code some as an argument if
    /// `inject_arg`.
    Mock {
        returns: bool,
        value: bool,
        selector: bool,
        many: bool,
        inject_arg: bool,
    },
    ClearMockedCalls,
    /// `mockFunction(callee, target, data)`.
    MockFunction,
    /// `expectCall`, with a value argument if `value` and a count if `count`, or
    /// `expectDelegateCall` (`delegate`).
    ExpectCall {
        value: bool,
        count: bool,
        delegate: bool,
    },
    AssumeNoRevert(Filters),
    /// `expectCreate`, or `expectCreate2` (`create2`).
    ExpectCreate {
        create2: bool,
    },
}

/// The `PotentialRevert`s an `assumeNoRevert` takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Filters {
    None,
    One,
    Many,
}

/// What an `expectRevert` takes the revert to be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Any,
    Bytes,
    Selector,
    /// `expectPartialRevert`: the selector, whatever the arguments.
    PartialSelector,
}

/// How `createCalldata` names its contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalldataBy {
    /// By the address it is deployed at.
    Address,
    /// By its name, or an interface's.
    Name,
    /// By the file it is in and its name.
    FileAndName,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assertion {
    True,
    False,
    Eq,
    NotEq,
    Lt { signed: bool },
    Gt { signed: bool },
    Le { signed: bool },
    Ge { signed: bool },
}

/// A value Kontrol's `kevm` cheats create.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kevm {
    /// `freshUInt(n)`: a word below 2^(8n), where `0 < n <= 32`.
    UInt,
    /// `freshBool()`: 0 or 1.
    Bool,
    /// `freshBytes(size)`.
    Bytes,
    /// `freshAddress()`: neither the test contract's address nor the cheatcode address.
    Address,
}

/// The third argument of `signDelegation` and `signAndAttachDelegation`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DelegationArg {
    Absent,
    /// The nonce to sign, in place of the authority's next one.
    Nonce,
    /// Whether to sign for every chain (chain ID 0).
    CrossChain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fresh {
    Word,
    Address,
    Bool,
    Bytes4,
}

fn selector(signature: &str) -> [u8; 4] {
    let hash = keccak256(signature.as_bytes());
    let mut selector = [0u8; 4];
    selector.copy_from_slice(hash.get(..4).unwrap_or_default());
    selector
}

/// Whether the cheat `selector` calls creates, pranks or reads a nonce, for
/// [`Program::nonce_uses`](crate::program::Program::nonce_uses). `setNonce` reads the nonce it
/// refuses to lower, and the delegation cheats the authority's. `etch` and `mockFunction` read
/// none, but have an account run code that may create.
pub(in crate::interp) fn nonce_use(selector: [u8; 4]) -> NonceUses {
    let cheat = HEVM.get(&selector);
    NonceUses {
        creates: matches!(cheat, Some(Cheat::DeployCode { .. })),
        pranks: matches!(cheat, Some(Cheat::Prank { .. })),
        delegates: false,
        hashes: false,
        reads: matches!(
            cheat,
            Some(
                Cheat::GetNonce
                    | Cheat::SetNonce { checked: true }
                    | Cheat::SignDelegation { .. }
                    | Cheat::AttachDelegation { .. }
                    | Cheat::Etch
                    | Cheat::MockFunction
            )
        ),
    }
}

fn table(entries: Vec<(String, Cheat)>) -> FxHashMap<[u8; 4], Cheat> {
    entries
        .into_iter()
        .map(|(signature, cheat)| (selector(&signature), cheat))
        .collect()
}

static HEVM: LazyLock<FxHashMap<[u8; 4], Cheat>> = LazyLock::new(|| table(hevm_entries()));

/// The signatures of the `assert*` cheats, by selector, whose types their messages show.
static ASSERT_SIGNATURES: LazyLock<FxHashMap<[u8; 4], String>> = LazyLock::new(|| {
    hevm_entries()
        .into_iter()
        .filter(|(_, cheat)| {
            matches!(
                cheat,
                Cheat::Assert(_) | Cheat::AssertApproxAbs { .. } | Cheat::AssertSame { .. }
            )
        })
        .map(|(signature, _)| (selector(&signature), signature))
        .collect()
});

/// The signature of every cheat in forge's `Vm` interface, by selector (1.9.0's
/// `crates/cheatcodes/assets/cheatcodes.json`, regenerated with `jq -r
/// '.cheatcodes[].func.signature' cheatcodes.json | sort`). A call to the cheat address
/// with any other selector reverts in forge, so it is a revert here too, not a cheat the
/// engine can't run, unless it is one of Kontrol's that [`HEVM`] holds.
static FORGE_CHEATS: LazyLock<FxHashMap<[u8; 4], &str>> = LazyLock::new(|| {
    include_str!("../forge_cheats.txt")
        .lines()
        .map(|signature| (selector(signature), signature))
        .collect()
});

/// The signature of the cheat at `selector` in forge's `Vm` interface, if it has one.
pub fn cheat_signature(selector: [u8; 4]) -> Option<&'static str> {
    FORGE_CHEATS.get(&selector).copied()
}

/// The parameter types of each cheat in [`HEVM`], by selector, which forge decodes its
/// arguments as before it runs the cheat.
static HEVM_PARAMS: LazyLock<FxHashMap<[u8; 4], Vec<Param>>> = LazyLock::new(|| {
    hevm_entries()
        .into_iter()
        .filter_map(|(signature, _)| Some((selector(&signature), params(&signature)?)))
        .collect()
});

/// Whether the arguments of the cheat at `selector` overrun, as forge decodes them, which
/// reverts the call with [`OVERRUN`](crate::layout::OVERRUN). False for a selector the engine
/// doesn't run.
pub fn cheat_args_overrun(selector: [u8; 4], args: &[u8]) -> bool {
    let Some(params) = HEVM_PARAMS.get(&selector) else {
        return false;
    };
    let word = |at: usize| {
        let bytes = args.get(at..at.checked_add(32)?)?;
        Some(U256::from_be_slice(bytes))
    };
    layout::decode(params, args.len(), &word) == Err(Stop::Overrun)
}

/// The cheats at the cheat address the engine runs, forge's and Kontrol's, by signature.
fn hevm_entries() -> Vec<(String, Cheat)> {
    let mut entries: Vec<(String, Cheat)> = [
        ("assume(bool)", Cheat::Assume),
        ("stopPrank()", Cheat::StopPrank),
        ("readCallers()", Cheat::ReadCallers),
        ("deal(address,uint256)", Cheat::Deal),
        ("getNonce(address)", Cheat::GetNonce),
        (
            "setNonce(address,uint64)",
            Cheat::SetNonce { checked: true },
        ),
        (
            "setNonceUnsafe(address,uint64)",
            Cheat::SetNonce { checked: false },
        ),
        ("resetNonce(address)", Cheat::ResetNonce),
        ("warp(uint256)", Cheat::Warp),
        ("roll(uint256)", Cheat::Roll),
        ("setBlockhash(uint256,bytes32)", Cheat::SetBlockhash),
        ("isIsolateMode()", Cheat::IsIsolateMode),
        (
            "registerSloadHook(address,bytes4)",
            Cheat::RegisterHook { store: false },
        ),
        (
            "registerSstoreHook(address,bytes4)",
            Cheat::RegisterHook { store: true },
        ),
        (
            "registerMappingSstoreHook(address,bytes32,bytes4)",
            Cheat::RegisterMappingHook,
        ),
        (
            "computeCreateAddress(address,uint256)",
            Cheat::ComputeCreateAddress,
        ),
        ("recordLogs()", Cheat::Record(RecordCheat::RecordLogs)),
        (
            "getRecordedLogs()",
            Cheat::Record(RecordCheat::GetRecordedLogs),
        ),
        (
            "getRecordedLogsJson()",
            Cheat::Record(RecordCheat::GetRecordedLogsJson),
        ),
        ("record()", Cheat::Record(RecordCheat::Record)),
        ("stopRecord()", Cheat::Record(RecordCheat::StopRecord)),
        ("accesses(address)", Cheat::Record(RecordCheat::Accesses)),
        (
            "computeCreate2Address(bytes32,bytes32,address)",
            Cheat::ComputeCreate2Address { deployer: true },
        ),
        (
            "computeCreate2Address(bytes32,bytes32)",
            Cheat::ComputeCreate2Address { deployer: false },
        ),
        ("coinbase(address)", Cheat::Block(BlockCheat::Coinbase)),
        ("fee(uint256)", Cheat::Block(BlockCheat::Fee)),
        ("chainId(uint256)", Cheat::Block(BlockCheat::ChainId)),
        ("prevrandao(bytes32)", Cheat::Block(BlockCheat::Prevrandao)),
        ("prevrandao(uint256)", Cheat::Block(BlockCheat::Prevrandao)),
        ("difficulty(uint256)", Cheat::Block(BlockCheat::Difficulty)),
        ("getBlockNumber()", Cheat::Block(BlockCheat::GetBlockNumber)),
        (
            "getBlockTimestamp()",
            Cheat::Block(BlockCheat::GetBlockTimestamp),
        ),
        ("store(address,bytes32,bytes32)", Cheat::Store),
        ("cloneAccount(address,address)", Cheat::CloneAccount),
        ("copyStorage(address,address)", Cheat::CopyStorage),
        ("load(address,bytes32)", Cheat::Load),
        (
            "setArbitraryStorage(address)",
            Cheat::SetArbitraryStorage {
                overwrite_arg: false,
            },
        ),
        (
            "setArbitraryStorage(address,bool)",
            Cheat::SetArbitraryStorage {
                overwrite_arg: true,
            },
        ),
        ("etch(address,bytes)", Cheat::Etch),
        ("label(address,string)", Cheat::Label),
        ("expectRevert()", Cheat::ExpectRevert(Reason::Any, false)),
        (
            "expectRevert(bytes)",
            Cheat::ExpectRevert(Reason::Bytes, false),
        ),
        (
            "expectRevert(bytes4)",
            Cheat::ExpectRevert(Reason::Selector, false),
        ),
        (
            "expectPartialRevert(bytes4)",
            Cheat::ExpectRevert(Reason::PartialSelector, false),
        ),
        (
            "expectRevert(address)",
            Cheat::ExpectRevert(Reason::Any, true),
        ),
        (
            "expectRevert(bytes,address)",
            Cheat::ExpectRevert(Reason::Bytes, true),
        ),
        (
            "expectRevert(bytes4,address)",
            Cheat::ExpectRevert(Reason::Selector, true),
        ),
        (
            "expectPartialRevert(bytes4,address)",
            Cheat::ExpectRevert(Reason::PartialSelector, true),
        ),
        (
            "expectEmit()",
            Cheat::ExpectEmit {
                flags: false,
                emitter: false,
            },
        ),
        (
            "expectEmit(address)",
            Cheat::ExpectEmit {
                flags: false,
                emitter: true,
            },
        ),
        (
            "expectEmit(bool,bool,bool,bool)",
            Cheat::ExpectEmit {
                flags: true,
                emitter: false,
            },
        ),
        (
            "expectEmit(bool,bool,bool,bool,address)",
            Cheat::ExpectEmit {
                flags: true,
                emitter: true,
            },
        ),
        (
            "mockCall(address,bytes,bytes)",
            Cheat::Mock {
                returns: true,
                value: false,
                selector: false,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCall(address,uint256,bytes,bytes)",
            Cheat::Mock {
                returns: true,
                value: true,
                selector: false,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCall(address,bytes4,bytes)",
            Cheat::Mock {
                returns: true,
                value: false,
                selector: true,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCall(address,uint256,bytes4,bytes)",
            Cheat::Mock {
                returns: true,
                value: true,
                selector: true,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCall(address,bytes,bytes,bool)",
            Cheat::Mock {
                returns: true,
                value: false,
                selector: false,
                many: false,
                inject_arg: true,
            },
        ),
        (
            "mockCalls(address,bytes,bytes[])",
            Cheat::Mock {
                returns: true,
                value: false,
                selector: false,
                many: true,
                inject_arg: false,
            },
        ),
        (
            "mockCalls(address,uint256,bytes,bytes[])",
            Cheat::Mock {
                returns: true,
                value: true,
                selector: false,
                many: true,
                inject_arg: false,
            },
        ),
        (
            "mockCallRevert(address,bytes,bytes)",
            Cheat::Mock {
                returns: false,
                value: false,
                selector: false,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCallRevert(address,uint256,bytes,bytes)",
            Cheat::Mock {
                returns: false,
                value: true,
                selector: false,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCallRevert(address,bytes4,bytes)",
            Cheat::Mock {
                returns: false,
                value: false,
                selector: true,
                many: false,
                inject_arg: false,
            },
        ),
        (
            "mockCallRevert(address,uint256,bytes4,bytes)",
            Cheat::Mock {
                returns: false,
                value: true,
                selector: true,
                many: false,
                inject_arg: false,
            },
        ),
        ("clearMockedCalls()", Cheat::ClearMockedCalls),
        ("mockFunction(address,address,bytes)", Cheat::MockFunction),
        (
            "expectCreate(bytes,address)",
            Cheat::ExpectCreate { create2: false },
        ),
        (
            "expectCreate2(bytes,address)",
            Cheat::ExpectCreate { create2: true },
        ),
        (
            "expectCall(address,bytes)",
            Cheat::ExpectCall {
                value: false,
                count: false,
                delegate: false,
            },
        ),
        (
            "expectCall(address,bytes,uint64)",
            Cheat::ExpectCall {
                value: false,
                count: true,
                delegate: false,
            },
        ),
        (
            "expectCall(address,uint256,bytes)",
            Cheat::ExpectCall {
                value: true,
                count: false,
                delegate: false,
            },
        ),
        (
            "expectCall(address,uint256,bytes,uint64)",
            Cheat::ExpectCall {
                value: true,
                count: true,
                delegate: false,
            },
        ),
        (
            "expectDelegateCall(address,bytes)",
            Cheat::ExpectCall {
                value: false,
                count: false,
                delegate: true,
            },
        ),
        ("assumeNoRevert()", Cheat::AssumeNoRevert(Filters::None)),
        (
            "assumeNoRevert((address,bool,bytes))",
            Cheat::AssumeNoRevert(Filters::One),
        ),
        (
            "assumeNoRevert((address,bool,bytes)[])",
            Cheat::AssumeNoRevert(Filters::Many),
        ),
        ("snapshotState()", Cheat::StateSnapshot(StateSnapshot::Take)),
        ("snapshot()", Cheat::StateSnapshot(StateSnapshot::Take)),
        (
            "revertToState(uint256)",
            Cheat::StateSnapshot(StateSnapshot::Revert { delete: false }),
        ),
        (
            "revertTo(uint256)",
            Cheat::StateSnapshot(StateSnapshot::Revert { delete: false }),
        ),
        (
            "revertToStateAndDelete(uint256)",
            Cheat::StateSnapshot(StateSnapshot::Revert { delete: true }),
        ),
        (
            "revertToAndDelete(uint256)",
            Cheat::StateSnapshot(StateSnapshot::Revert { delete: true }),
        ),
        (
            "deleteStateSnapshot(uint256)",
            Cheat::StateSnapshot(StateSnapshot::Delete),
        ),
        (
            "deleteSnapshot(uint256)",
            Cheat::StateSnapshot(StateSnapshot::Delete),
        ),
        (
            "deleteStateSnapshots()",
            Cheat::StateSnapshot(StateSnapshot::DeleteAll),
        ),
        (
            "deleteSnapshots()",
            Cheat::StateSnapshot(StateSnapshot::DeleteAll),
        ),
        ("randomUint()", Cheat::Random(Random::Uint)),
        (
            "randomUint(uint256,uint256)",
            Cheat::Random(Random::UintRange),
        ),
        ("randomUint(uint256)", Cheat::Random(Random::UintBits)),
        ("randomInt()", Cheat::Random(Random::Int)),
        ("randomInt(uint256)", Cheat::Random(Random::IntBits)),
        ("randomAddress()", Cheat::Random(Random::Address)),
        ("randomBool()", Cheat::Random(Random::Bool)),
        ("randomBytes(uint256)", Cheat::Random(Random::Bytes)),
        ("randomBytes4()", Cheat::Random(Random::Bytes4)),
        ("randomBytes8()", Cheat::Random(Random::Bytes8)),
        ("unixTime()", Cheat::Random(Random::UnixTime)),
        ("getCode(string)", Cheat::GetCode),
        ("addr(uint256)", Cheat::Signer(Signer::Addr)),
        ("sign(uint256,bytes32)", Cheat::Signer(Signer::Sign)),
        (
            "signCompact(uint256,bytes32)",
            Cheat::Signer(Signer::SignCompact),
        ),
        (
            "attachDelegation((uint8,bytes32,bytes32,uint64,address))",
            Cheat::AttachDelegation {
                cross_chain_arg: false,
            },
        ),
        (
            "attachDelegation((uint8,bytes32,bytes32,uint64,address),bool)",
            Cheat::AttachDelegation {
                cross_chain_arg: true,
            },
        ),
        ("accessList((address,bytes32[])[])", Cheat::AccessList),
        ("noAccessList()", Cheat::NoAccessList),
        ("blobhashes(bytes32[])", Cheat::Blobhashes),
        ("getBlobhashes()", Cheat::GetBlobhashes),
    ]
    .into_iter()
    .map(|(signature, cheat)| (signature.to_owned(), cheat))
    .collect();
    for (name, attach) in [("signDelegation", false), ("signAndAttachDelegation", true)] {
        for (third_ty, third) in [
            ("", DelegationArg::Absent),
            (",uint64", DelegationArg::Nonce),
            (",bool", DelegationArg::CrossChain),
        ] {
            entries.push((
                format!("{name}(address,uint256{third_ty})"),
                Cheat::SignDelegation { attach, third },
            ));
        }
    }
    for persistent in [false, true] {
        for (origin, delegate) in [(false, false), (true, false), (false, true), (true, true)] {
            let name = if persistent { "startPrank" } else { "prank" };
            let origin_ty = if origin { ",address" } else { "" };
            let delegate_ty = if delegate { ",bool" } else { "" };
            entries.push((
                format!("{name}(address{origin_ty}{delegate_ty})"),
                Cheat::Prank {
                    origin,
                    persistent,
                    delegate,
                },
            ));
        }
    }
    for (args, value, salt) in [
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
        for (present, ty) in [(args, ",bytes"), (value, ",uint256"), (salt, ",bytes32")] {
            if present {
                signature.push_str(ty);
            }
        }
        signature.push(')');
        entries.push((signature, Cheat::DeployCode { args, value, salt }));
    }
    for (name, assertion) in [
        ("assertTrue", Assertion::True),
        ("assertFalse", Assertion::False),
    ] {
        entries.push((format!("{name}(bool)"), Cheat::Assert(assertion)));
        entries.push((format!("{name}(bool,string)"), Cheat::Assert(assertion)));
    }
    for ty in ["bool", "uint256", "int256", "address", "bytes32"] {
        for (name, assertion) in [
            ("assertEq", Assertion::Eq),
            ("assertNotEq", Assertion::NotEq),
        ] {
            entries.push((format!("{name}({ty},{ty})"), Cheat::Assert(assertion)));
            entries.push((
                format!("{name}({ty},{ty},string)"),
                Cheat::Assert(assertion),
            ));
        }
    }
    for (ty, element) in [
        ("bytes", 1),
        ("string", 1),
        ("bool[]", 32),
        ("uint256[]", 32),
        ("int256[]", 32),
        ("address[]", 32),
        ("bytes32[]", 32),
    ] {
        for (name, equal) in [("assertEq", true), ("assertNotEq", false)] {
            let cheat = Cheat::AssertSame { equal, element };
            entries.push((format!("{name}({ty},{ty})"), cheat));
            entries.push((format!("{name}({ty},{ty},string)"), cheat));
        }
    }
    for (ty, signed) in [("uint256", false), ("int256", true)] {
        let cheat = Cheat::AssertApproxAbs { signed };
        for params in [
            format!("assertApproxEqAbs({ty},{ty},uint256)"),
            format!("assertApproxEqAbs({ty},{ty},uint256,string)"),
            format!("assertApproxEqAbsDecimal({ty},{ty},uint256,uint256)"),
            format!("assertApproxEqAbsDecimal({ty},{ty},uint256,uint256,string)"),
        ] {
            entries.push((params, cheat));
        }
        for (name, assertion) in [
            ("assertLt", Assertion::Lt { signed }),
            ("assertGt", Assertion::Gt { signed }),
            ("assertLe", Assertion::Le { signed }),
            ("assertGe", Assertion::Ge { signed }),
        ] {
            entries.push((format!("{name}({ty},{ty})"), Cheat::Assert(assertion)));
            entries.push((
                format!("{name}({ty},{ty},string)"),
                Cheat::Assert(assertion),
            ));
        }
    }
    for (name, params, fresh) in [
        ("freshUInt", "uint8", Kevm::UInt),
        ("freshBool", "", Kevm::Bool),
        ("freshBytes", "uint256", Kevm::Bytes),
        ("freshAddress", "", Kevm::Address),
    ] {
        let named = if params.is_empty() {
            "string"
        } else {
            &format!("{params},string")
        };
        entries.push((
            format!("{name}({params})"),
            Cheat::Kevm {
                fresh,
                named: false,
            },
        ));
        entries.push((
            format!("{name}({named})"),
            Cheat::Kevm { fresh, named: true },
        ));
    }
    entries.push((
        "symbolicStorage(address)".to_owned(),
        Cheat::SymbolicStorage,
    ));
    entries.push((
        "symbolicStorage(address,string)".to_owned(),
        Cheat::SymbolicStorage,
    ));
    entries
}

static SVM_CHEATS: LazyLock<FxHashMap<[u8; 4], Cheat>> = LazyLock::new(|| {
    table(
        [
            (
                "createUint(uint256,string)",
                Cheat::CreateSized { signed: false },
            ),
            (
                "createInt(uint256,string)",
                Cheat::CreateSized { signed: true },
            ),
            ("createUint256(string)", Cheat::Create(Fresh::Word)),
            ("createInt256(string)", Cheat::Create(Fresh::Word)),
            ("createBytes32(string)", Cheat::Create(Fresh::Word)),
            ("createAddress(string)", Cheat::Create(Fresh::Address)),
            ("createBool(string)", Cheat::Create(Fresh::Bool)),
            ("createBytes4(string)", Cheat::Create(Fresh::Bytes4)),
            ("createBytes(uint256,string)", Cheat::CreateBytes),
            ("createString(uint256,string)", Cheat::CreateBytes),
            (
                "enableSymbolicStorage(address)",
                Cheat::EnableSymbolicStorage,
            ),
            ("snapshotStorage(address)", Cheat::SnapshotStorage),
            ("executeFromHere()", Cheat::ExecuteFromHere),
        ]
        .into_iter()
        .map(|(signature, cheat)| (signature.to_owned(), cheat))
        .chain(
            [
                ("address", CalldataBy::Address),
                ("string", CalldataBy::Name),
                ("string,string", CalldataBy::FileAndName),
            ]
            .into_iter()
            .flat_map(|(params, by)| {
                [false, true].map(|include_view_arg| {
                    let bool_param = if include_view_arg { ",bool" } else { "" };
                    (
                        format!("createCalldata({params}{bool_param})"),
                        Cheat::CreateCalldata {
                            by,
                            include_view_arg,
                        },
                    )
                })
            }),
        )
        .collect(),
    )
});

#[cfg(test)]
mod tests {
    use super::*;

    /// forge reverts a call too short for a selector as a failed decode, with the bytes it
    /// got, whatever cheat they would start.
    #[test]
    fn a_call_shorter_than_a_selector_is_no_cheat() {
        for (selector, len, message) in [
            ([0u8; 4], 0, "type check failed for \"VmCalls\""),
            (
                [0xe5, 0xd6, 0, 0],
                2,
                "type check failed for \"VmCalls\" with data: e5d6",
            ),
            (
                [0xe5, 0xd6, 0xbf, 0],
                3,
                "type check failed for \"VmCalls\" with data: e5d6bf",
            ),
        ] {
            assert_eq!(
                route(CHEATCODES, selector, len),
                Route::Revert(message.to_owned()),
                "{len}"
            );
        }
    }
}
