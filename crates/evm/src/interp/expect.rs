//! forge's `expectRevert`, `expectEmit`, `expectCall`, `expectCreate` and `assumeNoRevert`, as
//! forge 1.8 runs them (read from its source, `crates/cheatcodes/src/test/expect.rs`,
//! `assume.rs`, `revert_handlers.rs` and `expected_emit.rs`), except where a comment names a
//! later forge.
//!
//! `expectRevert` judges the next call or create the frame that set it makes, cheats aside:
//! one that reverts as expected returns to its caller as a success, and one that doesn't
//! reverts with forge's message. `expectEmit` takes the next log as the one expected, and
//! the next call from its frame then fails unless the expected logs were emitted, in order,
//! in between. A revert or a log whose data the path doesn't decide splits the path first,
//! so each side judges it with the outcome known.
//!
//! `expectCall` counts the calls made to its callee whose input starts with its data, cheats
//! aside, from the cheat on; the test fails when it ends without the count met. A call
//! that reverts counts too. `assumeNoRevert` judges the next call the frame that set it
//! makes: if that reverts, as one of its filters says if it has any, the call returns
//! [`ASSUME`] instead, which rejects the inputs if the test reverts with it in turn.
//!
//! `expectCreate` and `expectCreate2` are met by a create of that kind whose deployer and
//! runtime code match, checked when its frame ends; the test fails when it ends with one
//! unmet. As in forge, a create that fails deploys no code, and one inside a frame that
//! reverts later still counts.

use std::fmt::Write as _;

use alloy_primitives::{Address, B256, U256, hex};
use ouroboros_expr::{ExprId, ExprPool};

use super::cheat::{Ret, cheatcode_error, same_bytes};
use super::{Config, Halt, Log, Machine, Resume, deployable, deployed_code};
use crate::alias::NoFacts;
use crate::memory::{Byte, ReturnData};
use crate::word::{Word, well_sorted};

/// What a call that reverts as expected returns, as forge gives it: room for whatever the
/// caller decodes.
const EXPECTED_REVERT_OUTPUT: usize = 8192;

/// The address a create that reverts as expected returns, as forge gives it.
const EXPECTED_REVERT_ADDRESS: U256 = U256::from_limbs([1, 0, 0, 0]);

/// A pending `expectCreate` (`create2` false) or `expectCreate2`: `deployer` deploys
/// `bytecode` as runtime code.
#[derive(Clone, Debug)]
pub(super) struct ExpectedCreate {
    pub(super) deployer: Word,
    pub(super) bytecode: Vec<Byte>,
    pub(super) create2: bool,
}

/// A pending `expectRevert`.
#[derive(Clone, Debug)]
pub(super) struct ExpectedRevert {
    /// The revert data expected, maybe symbolic; `None` for any revert.
    pub(super) reason: Option<Vec<Byte>>,
    /// `expectPartialRevert`: only the selector must match.
    pub(super) partial: bool,
    /// The depth of the frame that set it.
    pub(super) depth: usize,
    /// The account that must be the first to fail from the cheat on, if one is named.
    pub(super) reverter: Option<Word>,
    /// With a reverter named: the first account to fail since, as [`Ended::failed_by`].
    pub(super) reverted_by: Option<Word>,
}

/// A pending `expectEmit`.
#[derive(Clone, Debug)]
pub(super) struct ExpectedEmit {
    /// The depth of the frame that set it.
    pub(super) depth: usize,
    /// Which of topics 0 to 3, then the data, must match.
    pub(super) checks: [bool; 5],
    /// The emitter, if it must match.
    pub(super) emitter: Option<Word>,
    /// The next log after the cheat, which says what is expected.
    pub(super) log: Option<Log>,
    pub(super) found: bool,
    /// Why the last log checked against it didn't meet it.
    pub(super) mismatch: Option<Mismatch>,
}

/// Why a log didn't meet an expected emit, for forge's message.
#[derive(Clone, Debug)]
pub(super) enum Mismatch {
    Log(Log),
    Emitter { expected: Word, actual: Word },
}

impl ExpectedEmit {
    /// forge's message for this unmet, with what the path leaves symbolic shown as zeros.
    fn message(&self) -> String {
        let (Some(mismatch), Some(expected)) = (&self.mismatch, &self.log) else {
            return String::from(LOG_MISMATCH);
        };
        let shown = |log: &Log| -> (Vec<B256>, Vec<u8>) {
            (
                log.topics
                    .iter()
                    .map(|&topic| shown_word(topic).into())
                    .collect(),
                shown_bytes(&log.data),
            )
        };
        match mismatch {
            Mismatch::Emitter { expected, actual } => {
                let address = |word| Address::from_word(shown_word(word).into());
                emitter_mismatch(address(*expected), address(*actual))
            }
            Mismatch::Log(actual) => {
                let (expected, actual) = (shown(expected), shown(actual));
                log_mismatch(
                    self.checks,
                    (&expected.0, &expected.1),
                    (&actual.0, &actual.1),
                )
            }
        }
    }
}

/// A pending `expectCall`.
#[derive(Clone, Debug)]
pub(super) struct ExpectedCall {
    pub(super) callee: Word,
    /// What the call's input starts with.
    pub(super) data: Vec<Byte>,
    pub(super) value: Option<Word>,
    /// `expectDelegateCall`: only a `DELEGATECALL` counts.
    pub(super) delegate: bool,
    pub(super) count: u64,
    /// With a count given: exactly `count` calls, not at least.
    pub(super) exact: bool,
    pub(super) seen: u64,
}

/// A pending `assumeNoRevert`.
#[derive(Clone, Debug)]
pub(super) struct AssumedNoRevert {
    /// The depth of the frame that set it.
    pub(super) depth: usize,
    /// The reverts it assumes away; with none, any revert.
    pub(super) filters: Vec<RevertFilter>,
    /// The account the first call to revert since ran as, which a filter's reverter must
    /// be.
    pub(super) reverted_by: Option<Word>,
}

/// One of `assumeNoRevert`'s `PotentialRevert`s.
#[derive(Clone, Debug)]
pub(super) struct RevertFilter {
    /// The reverter, which the zero address leaves open.
    pub(super) reverter: Word,
    /// Only the selector must match, or else all the data.
    pub(super) partial: bool,
    pub(super) data: Vec<Byte>,
}

/// How a call or create ended, for its caller to see.
pub(super) struct Ended {
    /// What the caller's stack gets: 0 for a failure.
    pub(super) pushed: Word,
    /// Where a call, or `deployCode`, copies what it returns; a create has nowhere.
    pub(super) ret: Option<Ret>,
    pub(super) create: bool,
    pub(super) is_static: bool,
    /// For a `CALL`, `CALLCODE`, `DELEGATECALL` or `STATICCALL`: how it ended, as forge's
    /// `call_end` sees it.
    pub(super) call: Option<CallEnd>,
    /// The account forge takes as the reverter if it failed: a call's (the caller's for a
    /// `DELEGATECALL` or `CALLCODE`) after any failure, a create's after a revert.
    pub(super) failed_by: Option<Word>,
}

/// How a call ended, as forge's `call_end` sees it.
#[derive(Clone, Copy)]
pub(super) enum CallEnd {
    /// It didn't revert, as evm2 counts a revert.
    Kept,
    /// It reverted, as evm2 counts a revert (a `REVERT`, or a failure for depth or
    /// funds), running as this account.
    Reverted(Word),
}

/// What a call `assumeNoRevert` assumes away returns, as it reverts: forge's marker for an
/// assumption that failed.
pub const ASSUME: &[u8] = b"FOUNDRY::ASSUME";

/// forge's message when the frame that expected a revert ends first.
pub const LOWER_DEPTH: &str = "call didn't revert at a lower depth than cheatcode call depth";
/// forge's message when the call expected to revert succeeds.
pub const NOT_REVERTED: &str = "next call did not revert as expected";
/// forge's message when the test ends with an expected emit unmet.
pub const NOT_EMITTED: &str = "expected an emit, but no logs were emitted afterwards. \
                               you might have mismatched events or not enough events were emitted";
/// forge's message when the call expected to revert reverts with no data, and some was
/// expected.
const WITHOUT_DATA: &str = "call reverted as expected, but without data";
/// forge's refusal of a count for an expected call that has one: its typo kept.
pub const COUNTED_AGAIN: &str = "vm.expectCall: counted expected calls can only bet set once";
/// forge's refusal of an expected call without a count for one that has a count.
pub const COUNTED_OVERWRITTEN: &str =
    "vm.expectCall: cannot overwrite a counted expectCall with a non-counted expectCall";
/// How forge's message starts when the test ends with an expected call unmet.
const CALL_UNMET: &str = "expected call to ";

/// How forge's message for an expected revert by another account starts.
pub const OTHER_REVERTER: &str = "Reverter != expected reverter: ";

/// How forge's message for an expected create left unmet starts and ends.
const CREATE_UNMET: (&str, &str) = ("expected CREATE", " but not found");
/// forge's message for `assumeNoRevert` set again before a call used the last.
pub const ASSUME_AGAIN: &str =
    "vm.assumeNoRevert: you must make another external call prior to calling assumeNoRevert again";

/// forge's message for `expectRevert`, or `expectPartialRevert` if `partial`, set again
/// before a call met the last.
pub fn expect_again(partial: bool) -> String {
    let name = if partial {
        "expectPartialRevert"
    } else {
        "expectRevert"
    };
    format!("vm.{name}: you must call another function prior to expecting a second revert")
}

/// How forge's message starts when the call expected to revert reverts with other data.
const WRONG_DATA: &str = "Error != expected error: ";
/// What a call with an expected emit unmet reverts with when forge can't say more, and
/// where forge would name the event from signatures this doesn't have.
pub const LOG_MISMATCH: &str = "log != expected log";
/// How forge's messages for an unmet emit start when they describe the log that didn't match.
const LOG_DESCRIBED: [&str; 3] = [
    "log emitter mismatch: ",
    "log indexed topic count mismatch: ",
    "log mismatch at ",
];
/// forge's reason for a log with no topics where one says what an `expectEmit` expects: the
/// frame that emitted it reverts with it.
pub const ANONYMOUS: &str = "use vm.expectEmitAnonymous to match anonymous events";
/// forge's message when a call or the test failed while logs were expected.
pub const EMIT_FAILED: &str = "expected an emit, but the call reverted instead. \
                               ensure you're testing the happy path when using `expectEmit`";

/// forge's message for an expected log that another account emitted.
pub fn emitter_mismatch(expected: Address, actual: Address) -> String {
    format!("log emitter mismatch: expected={expected:#x}, got={actual:#x}")
}

/// forge's message for a log, its topics and data, that doesn't match the one `expected`
/// in the parts `checks` names (topics 0 to 3, then the data): forge's wording for events it
/// can't name.
pub fn log_mismatch(
    checks: [bool; 5],
    expected: (&[B256], &[u8]),
    actual: (&[B256], &[u8]),
) -> String {
    let ((topics, data), (actual_topics, actual_data)) = (expected, actual);
    if actual_topics.len() != topics.len() {
        return format!(
            "log indexed topic count mismatch: expected {}, got {}",
            topics.len().saturating_sub(1),
            actual_topics.len().saturating_sub(1)
        );
    }
    if checks[0] && topics.first() != actual_topics.first() {
        return String::from(LOG_MISMATCH);
    }
    let data_differs = checks[4] && data != actual_data;
    if data_differs
        && (data.len() != actual_data.len() || !data.len().is_multiple_of(32) || data.is_empty())
    {
        return String::from(LOG_MISMATCH);
    }
    let mut mismatches = Vec::new();
    for (i, ((topic, actual), check)) in topics
        .iter()
        .zip(actual_topics)
        .zip(checks)
        .enumerate()
        .skip(1)
    {
        if check && topic != actual {
            mismatches.push(format!("param {}: expected={topic}, got={actual}", i - 1));
        }
    }
    if data_differs {
        let indexed = topics.len().saturating_sub(1);
        for (i, (word, actual)) in data.chunks(32).zip(actual_data.chunks(32)).enumerate() {
            if word != actual {
                mismatches.push(format!(
                    "param {}: expected={}, got={}",
                    indexed + i,
                    hex::encode_prefixed(word),
                    hex::encode_prefixed(actual)
                ));
            }
        }
    }
    if mismatches.is_empty() {
        String::from(LOG_MISMATCH)
    } else {
        format!("log mismatch at {}", mismatches.join(", "))
    }
}

/// The bytes of `data` as an ABI-encoded `bytes` or `string`, if it is exactly one.
fn abi_bytes(data: &[u8]) -> Option<&[u8]> {
    let offset = U256::from_be_slice(data.get(..32)?);
    let length = usize::try_from(U256::from_be_slice(data.get(32..64)?)).ok()?;
    let bytes = data.get(64..64usize.checked_add(length)?)?;
    (offset == U256::from(32u8) && data.len() == 64 + length.div_ceil(32) * 32).then_some(bytes)
}

/// `Error(string)`'s selector.
pub const ERROR: [u8; 4] = [0x08, 0xc3, 0x79, 0xa0];
/// `CheatcodeError(string)`'s selector.
pub const CHEATCODE_ERROR: [u8; 4] = [0xee, 0xaa, 0x9e, 0x6f];

/// The message of an `Error(string)` or `CheatcodeError(string)`, as forge unwraps a revert
/// before it compares it with the expected reason.
pub fn unwrapped(data: &[u8]) -> &[u8] {
    match data.split_first_chunk::<4>() {
        Some((selector, rest)) if *selector == ERROR || *selector == CHEATCODE_ERROR => {
            abi_bytes(rest).unwrap_or(data)
        }
        _ => data,
    }
}

/// Revert data as forge shows it in a message: a string if it is one, else hex.
fn shown(data: &[u8]) -> String {
    let text = abi_bytes(data).unwrap_or(data);
    if text.is_ascii() {
        String::from_utf8_lossy(text).into_owned()
    } else {
        format!("0x{}", hex::encode(data))
    }
}

/// forge's message for a revert with `actual` data when `expected` was expected. forge
/// names custom errors from the project's ABIs, which this shows as hex instead.
pub fn mismatch(expected: &[u8], actual: &[u8]) -> String {
    if actual.is_empty() && !expected.is_empty() {
        return String::from(WITHOUT_DATA);
    }
    let (actual_shown, expected_shown) = (shown(unwrapped(actual)), shown(expected));
    if actual_shown == expected_shown {
        return format!(
            "{WRONG_DATA}{actual_shown} (raw 0x{}) != {expected_shown} (raw 0x{})",
            hex::encode(actual),
            hex::encode(expected)
        );
    }
    format!("{WRONG_DATA}{actual_shown} != {expected_shown}")
}

/// Whether `data` is what a call reverts with when an expectation it was judged against
/// is unmet: forge's `CheatcodeError` for a revert that didn't come, came from the wrong
/// depth or account or had the wrong data, for a call or create, or an emit, missing when the test
/// ended, or its message for a log that didn't match.
pub fn unmet(data: &[u8]) -> bool {
    if let Some(message) = abi_bytes(data)
        && (message == LOG_MISMATCH.as_bytes()
            || LOG_DESCRIBED
                .iter()
                .any(|start| message.starts_with(start.as_bytes())))
    {
        return true;
    }
    let Some((&CHEATCODE_ERROR, rest)) = data.split_first_chunk::<4>() else {
        return false;
    };
    let Some(message) = abi_bytes(rest) else {
        return false;
    };
    [
        LOWER_DEPTH,
        NOT_REVERTED,
        NOT_EMITTED,
        WITHOUT_DATA,
        ANONYMOUS,
        EMIT_FAILED,
    ]
    .iter()
    .any(|unmet| message == unmet.as_bytes())
        || message.starts_with(WRONG_DATA.as_bytes())
        || message.starts_with(CALL_UNMET.as_bytes())
        || message.starts_with(OTHER_REVERTER.as_bytes())
        || (message.starts_with(CREATE_UNMET.0.as_bytes())
            && message.ends_with(CREATE_UNMET.1.as_bytes()))
}

/// `message` ABI-encoded as a `string`, with no selector: how forge reverts a call whose
/// expected emit is unmet.
pub fn abi_string(message: &str) -> Vec<u8> {
    let mut data = U256::from(32u8).to_be_bytes::<32>().to_vec();
    data.extend(U256::from(message.len()).to_be_bytes::<32>());
    data.extend(message.as_bytes());
    data.resize(64 + message.len().div_ceil(32) * 32, 0);
    data
}

fn concrete(bytes: &[u8]) -> Vec<Byte> {
    bytes.iter().copied().map(Byte::Concrete).collect()
}

/// Whether `data` is what `expected` expects: exactly the reason, or `Error(reason)` or
/// `CheatcodeError(reason)`, which forge unwraps before it compares.
fn matches(pool: &mut ExprPool, expected: &ExpectedRevert, data: &[Byte]) -> ExprId {
    let Some(reason) = &expected.reason else {
        return pool.bool_const(true);
    };
    if expected.partial {
        return match (data.get(..4), reason.get(..4)) {
            (Some(selector), Some(expected)) => same_bytes(pool, selector, expected),
            _ => pool.bool_const(false),
        };
    }
    let exact = same_bytes(pool, data, reason);
    let padded = reason.len().div_ceil(32) * 32;
    let Some(string) = data
        .get(4 + 64..)
        .filter(|string| string.len() == padded)
        .and_then(|string| string.get(..reason.len()))
    else {
        return exact;
    };
    let mut header = U256::from(32u8).to_be_bytes::<32>().to_vec();
    header.extend(U256::from(reason.len()).to_be_bytes::<32>());
    let header = same_bytes(
        pool,
        data.get(4..4 + 64).unwrap_or_default(),
        &concrete(&header),
    );
    let selector = data.get(..4).unwrap_or_default();
    let error = same_bytes(pool, selector, &concrete(&ERROR));
    let cheatcode_error = same_bytes(pool, selector, &concrete(&CHEATCODE_ERROR));
    let wrapper = well_sorted(pool.or(error, cheatcode_error));
    let string = same_bytes(pool, string, reason);
    let decoded = well_sorted(pool.and(wrapper, header));
    let decoded = well_sorted(pool.and(decoded, string));
    well_sorted(pool.or(exact, decoded))
}

/// [`matches`] for data whose size may be symbolic.
fn data_matches(pool: &mut ExprPool, expected: &ExpectedRevert, data: &ReturnData) -> ExprId {
    let Some(reason) = &expected.reason else {
        return pool.bool_const(true);
    };
    let lengths = if expected.partial {
        vec![Length::AtLeast(4)]
    } else {
        reason_lengths(reason.len())
    };
    of_lengths(pool, data, &lengths, |pool, bytes| {
        matches(pool, expected, bytes)
    })
}

/// A length return data of symbolic size is judged at.
#[derive(Clone, Copy)]
enum Length {
    Exactly(usize),
    /// Only the first this many bytes are judged.
    AtLeast(usize),
}

/// The lengths of data [`matches`] can match a reason of `len` bytes at: the reason itself,
/// or wrapped as an `Error(string)` or a `CheatcodeError(string)`.
fn reason_lengths(len: usize) -> Vec<Length> {
    vec![
        Length::Exactly(len),
        Length::Exactly(4 + 64 + len.div_ceil(32) * 32),
    ]
}

/// `judged` of `data`'s bytes. For data of symbolic size, of its first bytes at each of the
/// `lengths` that `judged` can hold at, each where the data has that length: a reason has
/// a fixed length, so these are the only ones it matches at.
fn of_lengths(
    pool: &mut ExprPool,
    data: &ReturnData,
    lengths: &[Length],
    judged: impl Fn(&mut ExprPool, &[Byte]) -> ExprId,
) -> ExprId {
    let returned = match data {
        ReturnData::Bytes(bytes) => return judged(pool, bytes),
        ReturnData::Returned(returned) => returned,
    };
    let size = returned.size();
    let mut any = pool.bool_const(false);
    for &length in lengths {
        let (n, has) = match length {
            Length::Exactly(n) => {
                let len = pool.word(U256::from(n));
                (n, well_sorted(pool.eq(size, len)))
            }
            Length::AtLeast(n) => {
                let len = pool.word(U256::from(n));
                let short = well_sorted(pool.ult(size, len));
                (n, well_sorted(pool.not(short)))
            }
        };
        let bytes = returned.bytes(pool, U256::ZERO, n, &mut NoFacts);
        let holds = judged(pool, &bytes);
        let here = well_sorted(pool.and(has, holds));
        any = well_sorted(pool.or(any, here));
    }
    any
}

/// Whether `log` is what `expected` expects, for the checks it makes.
fn emitted(
    pool: &mut ExprPool,
    checks: [bool; 5],
    emitter: Option<Word>,
    wanted: &Log,
    log: &Log,
) -> ExprId {
    if log.topics.len() != wanted.topics.len() {
        return pool.bool_const(false);
    }
    let mut cond = pool.bool_const(true);
    let mut pairs: Vec<(Word, Word)> = wanted
        .topics
        .iter()
        .zip(&log.topics)
        .zip(checks)
        .filter(|&(_, check)| check)
        .map(|((&a, &b), _)| (a, b))
        .collect();
    pairs.extend(emitter.map(|emitter| (emitter, log.address)));
    for (a, b) in pairs {
        let (a, b) = (a.expr(pool), b.expr(pool));
        let equal = well_sorted(pool.eq(a, b));
        cond = well_sorted(pool.and(cond, equal));
    }
    if checks[4] {
        let same = same_bytes(pool, &wanted.data, &log.data);
        cond = well_sorted(pool.and(cond, same));
    }
    cond
}

/// Whether a revert with `data` by `reverted_by` is one `assumed` assumes away: as forge's
/// `handle_revert`, a partial filter's selector, the data itself, or the data that an
/// `Error(string)` or `CheatcodeError(string)` wraps. A failure for depth or funds reverts
/// with no data, which forge describes in words before it compares; this leaves those
/// words out.
fn assumed_away(
    pool: &mut ExprPool,
    assumed: &AssumedNoRevert,
    reverted_by: Option<Word>,
    data: &ReturnData,
) -> ExprId {
    if assumed.filters.is_empty() {
        return pool.bool_const(true);
    }
    let mut any = pool.bool_const(false);
    for filter in &assumed.filters {
        let reverter = match reverted_by {
            Some(actual) => {
                let expected = filter.reverter.expr(pool);
                let zero = pool.word(U256::ZERO);
                let open = well_sorted(pool.eq(expected, zero));
                let actual = actual.expr(pool);
                let same = well_sorted(pool.eq(expected, actual));
                well_sorted(pool.or(open, same))
            }
            None => pool.bool_const(true),
        };
        let expected = ExpectedRevert {
            reason: Some(filter.data.clone()),
            partial: false,
            depth: assumed.depth,
            reverter: None,
            reverted_by: None,
        };
        let whole = of_lengths(
            pool,
            data,
            &reason_lengths(filter.data.len()),
            |pool, bytes| matches(pool, &expected, bytes),
        );
        let reason =
            match (filter.partial, filter.data.get(..4)) {
                (true, Some(selector)) => {
                    let selector =
                        of_lengths(pool, data, &[Length::AtLeast(4)], |pool, bytes| match bytes
                            .get(..4)
                        {
                            Some(actual) => same_bytes(pool, actual, selector),
                            None => pool.bool_const(false),
                        });
                    well_sorted(pool.or(selector, whole))
                }
                (true | false, _) => whole,
            };
        let matched = well_sorted(pool.and(reverter, reason));
        any = well_sorted(pool.or(any, matched));
    }
    any
}

/// A path's bytes as forge would show them, with what the path leaves symbolic as zeros.
fn shown_bytes(bytes: &[Byte]) -> Vec<u8> {
    bytes
        .iter()
        .map(|byte| byte.concrete().unwrap_or(0))
        .collect()
}

fn shown_word(word: Word) -> U256 {
    word.concrete().unwrap_or(U256::ZERO)
}

/// forge's message for the first unmet expected call, ordered by callee, data and whether
/// it is for `DELEGATECALL`s, when the test ends having `succeeded` or not.
fn call_unmet(expected: &[ExpectedCall], succeeded: bool) -> Option<String> {
    let unmet = expected
        .iter()
        .filter(|call| {
            if call.exact {
                call.seen != call.count
            } else {
                call.seen < call.count
            }
        })
        .min_by_key(|call| {
            (
                shown_word(call.callee),
                shown_bytes(&call.data),
                call.delegate,
            )
        })?;
    let callee = Address::from_word(shown_word(unmet.callee).into());
    Some(call_unmet_message(
        callee,
        &shown_bytes(&unmet.data),
        unmet.value.map(shown_word),
        unmet.delegate,
        (unmet.count, unmet.seen),
        succeeded,
    ))
}

/// forge's message for an expected call to `callee` with `data`, and `value` if it names
/// one, wanted `count` times and made `seen` times when the test ended, having `succeeded`
/// or not. `delegate` for `expectDelegateCall`.
pub fn call_unmet_message(
    callee: Address,
    data: &[u8],
    value: Option<U256>,
    delegate: bool,
    (count, seen): (u64, u64),
    succeeded: bool,
) -> String {
    let mut wanted = format!("data 0x{}", hex::encode(data));
    if let Some(value) = value {
        let _ = write!(wanted, ", value {value}");
    }
    if delegate {
        wanted.push_str(", call type DelegateCall");
    }
    let but = if succeeded {
        let s = if seen == 1 { "" } else { "s" };
        format!("was called {seen} time{s}")
    } else {
        String::from(
            "the call reverted instead; ensure you're testing the happy path when using \
             `expectCall`",
        )
    };
    let s = if count == 1 { "" } else { "s" };
    format!("{CALL_UNMET}{callee} with {wanted} to be called {count} time{s}, but {but}")
}

/// forge's message for an expected create by `deployer` of `bytecode` left unmet when the
/// test ended.
pub fn create_unmet_message(deployer: Address, bytecode: &[u8], create2: bool) -> String {
    let (start, end) = CREATE_UNMET;
    let two = if create2 { "2" } else { "" };
    let (deployer, bytecode) = (hex::encode(deployer), hex::encode(bytecode));
    format!("{start}{two} call by address 0x{deployer} for bytecode 0x{bytecode}{end}")
}

impl Machine {
    /// Before the frame running ends with `halt`: the expected create it meets if it is a
    /// create's frame that deploys, or a condition the path must decide first.
    pub(super) fn create_met(
        &self,
        pool: &mut ExprPool,
        config: &Config,
        halt: &Halt,
    ) -> Result<Option<usize>, ExprId> {
        if self.expected_creates.is_empty() {
            return Ok(None);
        }
        let create2 = match self.callers.back().map(|caller| caller.resume) {
            Some(Resume::Create { create2, .. } | Resume::DeployCode { create2, .. }) => create2,
            Some(Resume::Call { .. } | Resume::Execute | Resume::StorageHook) | None => {
                return Ok(None);
            }
        };
        // forge 1.10.1 counts only creates that deploy (#18155).
        let Halt::Return(data) = halt else {
            return Ok(None);
        };
        let code = match data.bytes().and_then(deployed_code) {
            Some(program) if deployable(config, program.code()) => concrete(program.code()),
            // Code it can't deploy fails the create; code of symbolic size leaves the path
            // stuck at its end.
            Some(_) | None => return Ok(None),
        };
        let deployer = self.frame.call.caller.expr(pool);
        for (index, expected) in self.expected_creates.iter().enumerate() {
            if expected.create2 != create2 {
                continue;
            }
            let wanted = expected.deployer.expr(pool);
            let same_deployer = well_sorted(pool.eq(wanted, deployer));
            let same_code = same_bytes(pool, &expected.bytecode, &code);
            let cond = well_sorted(pool.and(same_deployer, same_code));
            match self.decided(pool, cond) {
                Some(true) => return Ok(Some(index)),
                Some(false) => {}
                None => return Err(cond),
            }
        }
        Ok(None)
    }

    /// Before the frame running ends with `halt`: a condition that whether it reverted as
    /// expected depends on, if the path doesn't decide it.
    #[expect(
        clippy::needless_pass_by_ref_mut,
        reason = "false positive: assumed_away and Word::expr take the pool mutably"
    )]
    pub(super) fn revert_split(&mut self, pool: &mut ExprPool, halt: &Halt) -> Option<ExprId> {
        // The depth of the frame the call returns to.
        let depth = self.callers.len().checked_sub(1)?;
        let resume = self.callers.back()?.resume;
        let call = matches!(resume, Resume::Call { .. });
        if let Halt::Revert(data) = halt
            && let Some(assumed) = &self.assumed_no_revert
            && call
            && depth <= assumed.depth
        {
            // forge judges such a call by the assumption alone.
            let reverted_by = assumed.reverted_by.or(Some(self.frame.call.address));
            let cond = assumed_away(pool, assumed, reverted_by, data);
            return self.decided(pool, cond).is_none().then_some(cond);
        }
        let expected = self.expected_revert.as_ref()?;
        if depth != expected.depth {
            return None;
        }
        // forge checks the reverter first.
        let failed_by = expected
            .reverted_by
            .or_else(|| self.failed_by(halt, resume));
        if let Some(cond) = expected.reverter.zip(failed_by).map(|(wanted, by)| {
            let (wanted, by) = (wanted.expr(pool), by.expr(pool));
            well_sorted(pool.eq(wanted, by))
        }) {
            match self.decided(pool, cond) {
                Some(true) => {}
                Some(false) => return None,
                None => return Some(cond),
            }
        }
        let Halt::Revert(data) = halt else {
            return None;
        };
        let cond = data_matches(pool, expected, data);
        self.decided(pool, cond).is_none().then_some(cond)
    }

    /// The account forge takes as the reverter of the frame running, which ends with
    /// `halt` and resumes its caller as `resume`, if it fails: see [`Ended::failed_by`].
    pub(super) fn failed_by(&self, halt: &Halt, resume: Resume) -> Option<Word> {
        let failed = match resume {
            Resume::Call { .. } | Resume::Execute => !matches!(halt, Halt::Stop | Halt::Return(_)),
            Resume::Create { .. } | Resume::DeployCode { .. } => matches!(halt, Halt::Revert(_)),
            // forge sets `expectRevert` aside while a callback runs.
            Resume::StorageHook => false,
        };
        failed.then_some(self.frame.call.address)
    }

    /// The pending `assumeNoRevert` that a call which just ended, back in the running
    /// frame, uses up, as `ended` says it ended: the call returns [`ASSUME`] if its revert
    /// is assumed away, and keeps what it had otherwise. `None` if no assumption judges
    /// it; then the expectations do.
    fn assumption_ended(
        &mut self,
        pool: &mut ExprPool,
        ended: &Ended,
    ) -> Option<Result<Word, ExprId>> {
        let reverter = match ended.call? {
            CallEnd::Kept => None,
            CallEnd::Reverted(by) => Some(by),
        };
        let assumed = self.assumed_no_revert.as_mut()?;
        if let Some(reverter) = reverter
            && assumed.reverted_by.is_none()
        {
            assumed.reverted_by = Some(reverter);
        }
        if self.callers.len() > assumed.depth {
            return None;
        }
        if reverter.is_none() {
            self.assumed_no_revert = None;
            return None;
        }
        let cond = assumed_away(pool, assumed, assumed.reverted_by, &self.frame.returndata);
        let Some(away) = self.decided(pool, cond) else {
            return Some(Err(cond));
        };
        self.assumed_no_revert = None;
        if away {
            self.returned(pool, ended.ret, concrete(ASSUME));
        }
        Some(Ok(ended.pushed))
    }

    /// Judges a call or create that just ended, its caller running again, against what the
    /// frames expect. Returns what the caller's stack gets, or a condition the path must
    /// decide first, which [`Machine::revert_split`] already split on for a frame's end.
    pub(super) fn call_ended(
        &mut self,
        pool: &mut ExprPool,
        ended: &Ended,
    ) -> Result<Word, ExprId> {
        if let Some(expected) = &mut self.expected_revert
            && expected.reverter.is_some()
            && expected.reverted_by.is_none()
        {
            expected.reverted_by = ended.failed_by;
        }
        if let Some(judged) = self.assumption_ended(pool, ended) {
            return judged;
        }
        let depth = self.callers.len();
        let failed = ended.pushed == Word::Concrete(U256::ZERO);
        // forge 1.10.1 judges a `deployCode`'s create as a `new` by the cheat call's caller
        // (#18717).
        let deploy_code = ended.create && ended.ret.is_some();
        if let Some(expected) = self
            .expected_revert
            .take_if(|expected| depth <= expected.depth)
        {
            // A halt has no data in forge 1.10.1, a create's whose code can't be deployed too.
            let data = self.frame.returndata.clone();
            let lower = depth < expected.depth;
            let judged = match self.judge(pool, &expected, lower, failed, &data) {
                Ok(judged) => judged,
                Err(cond) => {
                    self.expected_revert = Some(expected);
                    return Err(cond);
                }
            };
            let (pushed, data) = match judged {
                Ok(()) if deploy_code => (
                    Word::Concrete(U256::from(1u8)),
                    concrete(&EXPECTED_REVERT_ADDRESS.to_be_bytes::<32>()),
                ),
                Ok(()) if ended.create => (Word::Concrete(EXPECTED_REVERT_ADDRESS), Vec::new()),
                Ok(()) => (
                    Word::Concrete(U256::from(1u8)),
                    vec![Byte::Concrete(0); EXPECTED_REVERT_OUTPUT],
                ),
                Err(message) => (Word::Concrete(U256::ZERO), cheatcode_error(&message)),
            };
            self.returned(pool, ended.ret, data);
            return Ok(pushed);
        }
        if failed
            || ended.is_static
            || !self
                .expected_emits
                .iter()
                .any(|expected| expected.depth == depth)
        {
            return Ok(ended.pushed);
        }
        if let Some(expected) = self.expected_emits.iter().find(|expected| !expected.found) {
            let message = expected.message();
            self.returned(pool, ended.ret, concrete(&abi_string(&message)));
            return Ok(Word::Concrete(U256::ZERO));
        }
        // Later calls need their own expectations.
        self.expected_emits.clear();
        Ok(ended.pushed)
    }

    /// What the call that ended returns instead.
    fn returned(&mut self, pool: &mut ExprPool, ret: Option<Ret>, data: Vec<Byte>) {
        let data = ReturnData::Bytes(data);
        if let Some(ret) = ret {
            self.copy_out(pool, ret.offset, ret.size, &data);
        }
        self.frame.returndata = data;
    }

    /// Whether a frame that ended, `failed` or not, with `data` meets `expected`, as forge's
    /// `handle_expect_revert` says: `Ok`, or forge's message, or the condition the path must
    /// decide first. A frame `lower` than the one that set the expectation, the
    /// transaction's own included, never meets it: nothing ran deeper since, which forge
    /// requires of every frame.
    fn judge(
        &self,
        pool: &mut ExprPool,
        expected: &ExpectedRevert,
        lower: bool,
        failed: bool,
        data: &ReturnData,
    ) -> Result<Result<(), String>, ExprId> {
        if lower {
            return Ok(Err(String::from(LOWER_DEPTH)));
        }
        if !failed {
            return Ok(Err(String::from(NOT_REVERTED)));
        }
        if let (Some(wanted), Some(by)) = (expected.reverter, expected.reverted_by) {
            let (a, b) = (wanted.expr(pool), by.expr(pool));
            let cond = well_sorted(pool.eq(a, b));
            match self.decided(pool, cond) {
                Some(true) => {}
                Some(false) => {
                    let shown = |word| Address::from_word(shown_word(word).into());
                    return Ok(Err(format!(
                        "{OTHER_REVERTER}{} != {}",
                        shown(by),
                        shown(wanted)
                    )));
                }
                None => return Err(cond),
            }
        }
        let cond = data_matches(pool, expected, data);
        match self.decided(pool, cond) {
            Some(true) => Ok(Ok(())),
            Some(false) => {
                // Data the path leaves symbolic shows as zeros.
                let shown = |bytes: &[Byte]| -> Vec<u8> {
                    bytes
                        .iter()
                        .map(|byte| byte.concrete().unwrap_or(0))
                        .collect()
                };
                let reason = shown(expected.reason.as_deref().unwrap_or_default());
                // Data of symbolic size shows as none.
                Ok(Err(mismatch(
                    &reason,
                    &shown(data.bytes().unwrap_or_default()),
                )))
            }
            None => Err(cond),
        }
    }

    /// The transaction's own frame ends with `halt`: a revert instead, if an expectation is
    /// still pending and isn't met, or a return if it is. `None` if whether it is met
    /// depends on what the path leaves undecided.
    pub(super) fn tx_ended(&mut self, pool: &mut ExprPool, halt: Halt) -> Option<Halt> {
        let succeeded = matches!(halt, Halt::Stop | Halt::Return(_));
        if let Some(expected) = self.expected_revert.take() {
            let none = ReturnData::empty();
            let data = if let Halt::Revert(data) = &halt {
                data
            } else {
                &none
            };
            return match self.judge(pool, &expected, true, !succeeded, data) {
                Ok(Ok(())) => Some(Halt::Return(ReturnData::Bytes(vec![
                    Byte::Concrete(0);
                    EXPECTED_REVERT_OUTPUT
                ]))),
                Ok(Err(message)) => Some(Halt::Revert(cheatcode_error(&message).into())),
                Err(_) => None,
            };
        }
        if matches!(halt, Halt::Revert(_)) {
            // forge reports the revert, not what it left unmet.
            return Some(halt);
        }
        if let Some(message) = call_unmet(&self.expected_calls, succeeded) {
            return Some(Halt::Revert(cheatcode_error(&message).into()));
        }
        if succeeded && self.expected_emits.iter().any(|expected| !expected.found) {
            return Some(Halt::Revert(cheatcode_error(NOT_EMITTED).into()));
        }
        if let Some(expected) = self.expected_creates.first() {
            let deployer = Address::from_word(shown_word(expected.deployer).into());
            let message =
                create_unmet_message(deployer, &shown_bytes(&expected.bytecode), expected.create2);
            return Some(Halt::Revert(cheatcode_error(&message).into()));
        }
        Some(halt)
    }

    /// A `LOG` emits `log`: it fills in or meets the expected emits, in forge's order. The
    /// reason the frame that emitted it reverts, if it does. A condition the path doesn't
    /// decide is returned instead, and nothing changes.
    pub(super) fn observe_log(
        &mut self,
        pool: &mut ExprPool,
        log: &Log,
    ) -> Result<Option<&'static str>, ExprId> {
        let emits = &mut self.expected_emits;
        if emits.iter().all(|expected| expected.found) {
            return Ok(None);
        }
        // Unmet expectations come first; those met move to the back.
        let unmet = emits
            .iter()
            .position(|expected| expected.found)
            .unwrap_or(emits.len());
        let index = if emits.iter().any(|expected| expected.log.is_none()) {
            unmet.saturating_sub(1)
        } else {
            0
        };
        let Some(expected) = emits.get_mut(index) else {
            return Ok(None);
        };
        let Some(wanted) = expected.log.clone() else {
            // The expected log is an event's, with its signature as topic 0; forge drops an
            // expectation a log with none would fill.
            if log.topics.is_empty() {
                emits.remove(index);
                return Ok(Some(ANONYMOUS));
            }
            expected.log = Some(log.clone());
            return Ok(None);
        };
        let (checks, emitter) = (expected.checks, expected.emitter);
        let cond = emitted(pool, checks, emitter, &wanted, log);
        let Some(found) = self.decided(pool, cond) else {
            return Err(cond);
        };
        let mismatch = if found {
            None
        } else if let Some(emitter) = emitter {
            // forge describes the log if it fails the checks, else the emitter.
            let cond = emitted(pool, checks, None, &wanted, log);
            match self.decided(pool, cond) {
                Some(true) => Some(Mismatch::Emitter {
                    expected: emitter,
                    actual: log.address,
                }),
                Some(false) => Some(Mismatch::Log(log.clone())),
                None => return Err(cond),
            }
        } else {
            Some(Mismatch::Log(log.clone()))
        };
        let emits = &mut self.expected_emits;
        let mut expected = emits.remove(index);
        expected.found = found;
        expected.mismatch = mismatch;
        if found {
            emits.push(expected);
        } else {
            emits.insert(0, expected);
        }
        Ok(None)
    }

    /// `expectCall`, or `expectDelegateCall` with `delegate`: a call expected `count`
    /// times, exactly with `exact`. forge keeps one expectation per callee, data and call
    /// kind: a count may be given only once, and each expectation without one adds a call
    /// to the count. Returns the cheat's error, or a condition the path must decide first.
    pub(super) fn expect_call(
        &mut self,
        pool: &mut ExprPool,
        call: ExpectedCall,
    ) -> Result<Result<(), &'static str>, ExprId> {
        for (index, expected) in self.expected_calls.iter().enumerate() {
            if expected.delegate != call.delegate {
                continue;
            }
            let (a, b) = (expected.callee.expr(pool), call.callee.expr(pool));
            let same_callee = well_sorted(pool.eq(a, b));
            let same_data = same_bytes(pool, &expected.data, &call.data);
            let same = well_sorted(pool.and(same_callee, same_data));
            match self.decided(pool, same) {
                None => return Err(same),
                Some(false) => {}
                Some(true) if call.exact => return Ok(Err(COUNTED_AGAIN)),
                Some(true) if expected.exact => return Ok(Err(COUNTED_OVERWRITTEN)),
                Some(true) => {
                    if let Some(expected) = self.expected_calls.get_mut(index) {
                        expected.count += 1;
                    }
                    return Ok(Ok(()));
                }
            }
        }
        self.expected_calls.push(call);
        Ok(Ok(()))
    }

    /// Which expected calls a call to code at `callee` with `input` and `value` (`None`
    /// for a `DELEGATECALL`'s) counts toward, or a condition the path must decide first.
    pub(super) fn expected_calls_met(
        &self,
        pool: &mut ExprPool,
        callee: Word,
        input: &[Byte],
        value: Option<Word>,
        delegate: bool,
    ) -> Result<Vec<usize>, ExprId> {
        let mut met = Vec::new();
        for (index, expected) in self.expected_calls.iter().enumerate() {
            if expected.delegate && !delegate {
                continue;
            }
            let Some(prefix) = input.get(..expected.data.len()) else {
                continue;
            };
            let same_value = match (expected.value, value) {
                (None, _) => pool.bool_const(true),
                (Some(a), Some(b)) => {
                    let (a, b) = (a.expr(pool), b.expr(pool));
                    well_sorted(pool.eq(a, b))
                }
                (Some(_), None) => continue,
            };
            let (a, b) = (expected.callee.expr(pool), callee.expr(pool));
            let same_callee = well_sorted(pool.eq(a, b));
            let same_data = same_bytes(pool, prefix, &expected.data);
            let cond = well_sorted(pool.and(same_callee, same_data));
            let cond = well_sorted(pool.and(cond, same_value));
            match self.decided(pool, cond) {
                Some(true) => met.push(index),
                Some(false) => {}
                None => return Err(cond),
            }
        }
        Ok(met)
    }

    /// Counts a call toward the expected calls at `met`.
    pub(super) fn count_calls(&mut self, met: &[usize]) {
        for &index in met {
            if let Some(expected) = self.expected_calls.get_mut(index) {
                expected.seen += 1;
            }
        }
    }

    /// Before a call that a mock answers with a revert of `data`, as `reverter`: a
    /// condition whether `assumeNoRevert` assumes it away depends on, if the path doesn't
    /// decide it.
    pub(super) fn mocked_revert_split(
        &self,
        pool: &mut ExprPool,
        reverter: Word,
        data: &[Byte],
    ) -> Option<ExprId> {
        let assumed = self.assumed_no_revert.as_ref()?;
        if self.callers.len() > assumed.depth {
            return None;
        }
        let reverted_by = assumed.reverted_by.or(Some(reverter));
        let data = ReturnData::Bytes(data.to_vec());
        let cond = assumed_away(pool, assumed, reverted_by, &data);
        self.decided(pool, cond).is_none().then_some(cond)
    }

    /// `expectEmit`: a new expectation, before those already met.
    pub(super) fn expect_emit(&mut self, checks: [bool; 5], emitter: Option<Word>) {
        let at = self
            .expected_emits
            .iter()
            .position(|expected| expected.found)
            .unwrap_or(self.expected_emits.len());
        self.expected_emits.insert(
            at,
            ExpectedEmit {
                depth: self.callers.len(),
                checks,
                emitter,
                log: None,
                found: false,
                mismatch: None,
            },
        );
    }
}
