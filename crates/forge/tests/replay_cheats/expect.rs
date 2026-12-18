//! The replay's `expectRevert`, `expectEmit`, `expectCall`, `expectCreate` and
//! `assumeNoRevert`, judged as
//! the engine and forge judge them (`ouroboros_evm`'s `interp/expect.rs`), on the ending
//! calls and creates of either replay's backend.

use alloy_dyn_abi::DynSolValue;
use alloy_primitives::{Address, Bytes, LogData, U256};

use ouroboros_evm::expect;

use super::{Reply, address_of, dynamic, is, tail, word};
use ouroboros_evm::cheats::cheatcode_error;

/// What a call that reverts as expected returns, as forge gives it.
const EXPECTED_REVERT_OUTPUT: usize = 8192;

/// The address a create that reverts as expected returns, as forge gives it.
pub(crate) const EXPECTED_REVERT_ADDRESS: Address = Address::with_last_byte(1);

/// How a call or create ended, as a backend holds it, which the expectations can change.
pub(crate) trait Ending {
    fn succeeded(&self) -> bool;
    fn reverted(&self) -> bool;
    fn output(&self) -> &[u8];
    /// Makes it end in a return, or unless `success` a revert, with `output`, or with the
    /// output it has if `None`.
    fn end(&mut self, success: bool, output: Option<Bytes>);
}

struct ExpectedRevert {
    reason: Option<Vec<u8>>,
    partial: bool,
    depth: usize,
    reverter: Option<Address>,
    reverted_by: Option<Address>,
}

struct ExpectedEmit {
    depth: usize,
    checks: [bool; 5],
    emitter: Option<Address>,
    log: Option<(Address, LogData)>,
    found: bool,
}

/// What a call or create that ended was, for judging it.
#[derive(Clone, Copy)]
pub(crate) enum Ended {
    Call {
        is_static: bool,
    },
    /// A `deployCode`'s call to the deployer, which returns the address.
    DeployCode,
    Create,
}

struct ExpectedCall {
    callee: Address,
    data: Vec<u8>,
    value: Option<U256>,
    delegate: bool,
    count: u64,
    exact: bool,
    seen: u64,
}

struct ExpectedCreate {
    deployer: Address,
    bytecode: Vec<u8>,
    create2: bool,
}

struct AssumedNoRevert {
    depth: usize,
    /// Each `PotentialRevert`: its reverter unless the zero address, whether only the
    /// selector must match, and the data.
    filters: Vec<(Option<Address>, bool, Vec<u8>)>,
    reverted_by: Option<Address>,
}

/// What each `expectCall` overload takes: a value, a count, and whether it is
/// `expectDelegateCall`.
const EXPECT_CALLS: [(&str, [bool; 3]); 5] = [
    ("expectCall(address,bytes)", [false, false, false]),
    ("expectCall(address,bytes,uint64)", [false, true, false]),
    ("expectCall(address,uint256,bytes)", [true, false, false]),
    (
        "expectCall(address,uint256,bytes,uint64)",
        [true, true, false],
    ),
    ("expectDelegateCall(address,bytes)", [false, false, true]),
];

#[derive(Default)]
pub(crate) struct Expectations {
    revert: Option<ExpectedRevert>,
    emits: Vec<ExpectedEmit>,
    calls: Vec<ExpectedCall>,
    creates: Vec<ExpectedCreate>,
    assumed: Option<AssumedNoRevert>,
}

impl AssumedNoRevert {
    /// Whether a revert with `data` is one this assumes away, as the engine judges it.
    fn away(&self, data: &[u8]) -> bool {
        self.filters.is_empty()
            || self.filters.iter().any(|(reverter, partial, reason)| {
                if let (Some(expected), Some(actual)) = (reverter, self.reverted_by)
                    && *expected != actual
                {
                    return false;
                }
                let selector = *partial
                    && matches!((data.get(..4), reason.get(..4)), (Some(a), Some(b)) if a == b);
                let whole = ExpectedRevert {
                    reason: Some(reason.clone()),
                    partial: false,
                    depth: self.depth,
                    reverter: None,
                    reverted_by: None,
                };
                selector || whole.matches(data)
            })
    }
}

/// One `PotentialRevert`, the tuple `(address,bool,bytes)` in `tuple`.
fn revert_filter(tuple: &[u8]) -> (Option<Address>, bool, Vec<u8>) {
    let reverter = address_of(word(tuple, 0));
    let reverter = (reverter != Address::ZERO).then_some(reverter);
    (reverter, !word(tuple, 1).is_zero(), dynamic(tuple, 2))
}

impl ExpectedRevert {
    fn matches(&self, data: &[u8]) -> bool {
        let Some(reason) = &self.reason else {
            return true;
        };
        if self.partial {
            return data
                .get(..4)
                .is_some_and(|selector| reason.get(..4) == Some(selector));
        }
        data == reason.as_slice()
            || data == wrapped(expect::ERROR, reason).as_slice()
            || data == wrapped(expect::CHEATCODE_ERROR, reason).as_slice()
    }
}

/// `selector` wrapping `reason` as a `string`.
fn wrapped(selector: [u8; 4], reason: &[u8]) -> Vec<u8> {
    let mut data = selector.to_vec();
    data.extend(DynSolValue::Tuple(vec![DynSolValue::Bytes(reason.to_vec())]).abi_encode_params());
    data
}

fn emitted(expected: &ExpectedEmit, wanted: &LogData, emitter: Address, log: &LogData) -> bool {
    log.topics().len() == wanted.topics().len()
        && wanted
            .topics()
            .iter()
            .zip(log.topics())
            .zip(expected.checks)
            .all(|((a, b), check)| !check || a == b)
        && (!expected.checks[4] || wanted.data == log.data)
        && expected.emitter.is_none_or(|expected| expected == emitter)
}

impl Expectations {
    /// The expect cheats, for a call from the frame at `depth`.
    pub(crate) fn cheat(&mut self, sel: [u8; 4], args: &[u8], depth: usize) -> Option<Reply> {
        if let Some(reply) = self.call_cheat(sel, args, depth) {
            return Some(reply);
        }
        let create2 = if is(sel, &["expectCreate(bytes,address)"]) {
            Some(false)
        } else if is(sel, &["expectCreate2(bytes,address)"]) {
            Some(true)
        } else {
            None
        };
        if let Some(create2) = create2 {
            self.creates.push(ExpectedCreate {
                deployer: address_of(word(args, 1)),
                bytecode: dynamic(args, 0),
                create2,
            });
            return Some(Reply::Return(Vec::new()));
        }
        let reason = if is(sel, &["expectRevert()", "expectRevert(address)"]) {
            Some((None, false))
        } else if is(sel, &["expectRevert(bytes)", "expectRevert(bytes,address)"]) {
            Some((Some(dynamic(args, 0)), false))
        } else if is(
            sel,
            &[
                "expectRevert(bytes4)",
                "expectPartialRevert(bytes4)",
                "expectRevert(bytes4,address)",
                "expectPartialRevert(bytes4,address)",
            ],
        ) {
            let selector = args.get(..4).map_or_default(<[u8]>::to_vec);
            let partial = is(
                sel,
                &[
                    "expectPartialRevert(bytes4)",
                    "expectPartialRevert(bytes4,address)",
                ],
            );
            Some((Some(selector), partial))
        } else {
            None
        };
        if let Some((reason, partial)) = reason {
            // The reverter comes after the reason, if there is one.
            let reverter = is(
                sel,
                &[
                    "expectRevert(address)",
                    "expectRevert(bytes,address)",
                    "expectRevert(bytes4,address)",
                    "expectPartialRevert(bytes4,address)",
                ],
            )
            .then(|| address_of(word(args, usize::from(reason.is_some()))));
            if self.revert.is_some() {
                return Some(Reply::Revert(cheatcode_error(&expect::expect_again(
                    partial,
                ))));
            }
            self.revert = Some(ExpectedRevert {
                reason,
                partial,
                depth,
                reverter,
                reverted_by: None,
            });
            return Some(Reply::Return(Vec::new()));
        }
        let (flags, emitter) = if is(sel, &["expectEmit()"]) {
            (false, false)
        } else if is(sel, &["expectEmit(address)"]) {
            (false, true)
        } else if is(sel, &["expectEmit(bool,bool,bool,bool)"]) {
            (true, false)
        } else if is(sel, &["expectEmit(bool,bool,bool,bool,address)"]) {
            (true, true)
        } else {
            return None;
        };
        let mut checks = [true; 5];
        if flags {
            for (index, check) in checks.iter_mut().skip(1).enumerate() {
                *check = !word(args, index).is_zero();
            }
        }
        let emitter = emitter.then(|| address_of(word(args, if flags { 4 } else { 0 })));
        let at = self
            .emits
            .iter()
            .position(|expected| expected.found)
            .unwrap_or(self.emits.len());
        self.emits.insert(
            at,
            ExpectedEmit {
                depth,
                checks,
                emitter,
                log: None,
                found: false,
            },
        );
        Some(Reply::Return(Vec::new()))
    }

    /// `expectCall` and `assumeNoRevert`.
    fn call_cheat(&mut self, sel: [u8; 4], args: &[u8], depth: usize) -> Option<Reply> {
        let filters = if is(sel, &["assumeNoRevert()"]) {
            Some(Vec::new())
        } else if is(sel, &["assumeNoRevert((address,bool,bytes))"]) {
            Some(vec![revert_filter(tail(args, 0))])
        } else if is(sel, &["assumeNoRevert((address,bool,bytes)[])"]) {
            let array = tail(args, 0);
            let length = usize::try_from(word(array, 0)).unwrap_or(usize::MAX);
            let items = array.get(32..).unwrap_or_default();
            Some(
                (0..length.min(items.len() / 32))
                    .map(|index| revert_filter(tail(items, index)))
                    .collect(),
            )
        } else {
            None
        };
        if let Some(filters) = filters {
            if self.assumed.is_some() {
                return Some(Reply::Revert(cheatcode_error(expect::ASSUME_AGAIN)));
            }
            self.assumed = Some(AssumedNoRevert {
                depth,
                filters,
                reverted_by: None,
            });
            return Some(Reply::Return(Vec::new()));
        }
        let &(_, [value, count, delegate]) = EXPECT_CALLS
            .iter()
            .find(|(signature, _)| is(sel, &[signature]))?;
        let callee = address_of(word(args, 0));
        let at = 1 + usize::from(value);
        let value = value.then(|| word(args, 1));
        let data = dynamic(args, at);
        let (count, exact) = if count {
            (u64::try_from(word(args, at + 1)).unwrap_or(u64::MAX), true)
        } else {
            (1, false)
        };
        let existing = self.calls.iter_mut().find(|expected| {
            expected.delegate == delegate && expected.callee == callee && expected.data == data
        });
        match existing {
            Some(_) if exact => Some(Reply::Revert(cheatcode_error(
                "counted expected calls can only bet set once",
            ))),
            Some(expected) if expected.exact => Some(Reply::Revert(cheatcode_error(
                "cannot overwrite a counted expectCall with a non-counted expectCall",
            ))),
            Some(expected) => {
                expected.count += 1;
                Some(Reply::Return(Vec::new()))
            }
            None => {
                self.calls.push(ExpectedCall {
                    callee,
                    data,
                    value,
                    delegate,
                    count,
                    exact,
                    seen: 0,
                });
                Some(Reply::Return(Vec::new()))
            }
        }
    }

    /// A call to code at `callee` with `input` and `value` (none for a `DELEGATECALL`'s)
    /// is about to run: it counts toward the expected calls it matches.
    pub(crate) fn observe_call(
        &mut self,
        callee: Address,
        input: &[u8],
        value: Option<U256>,
        delegate: bool,
    ) {
        for expected in &mut self.calls {
            if (!expected.delegate || delegate)
                && expected.callee == callee
                && input.starts_with(&expected.data)
                && expected.value.is_none_or(|wanted| Some(wanted) == value)
            {
                expected.seen += 1;
            }
        }
    }

    /// A call that ran as `target` ended, back in the frame at `depth`: the pending
    /// `assumeNoRevert` notes the first reverter, and judges the call if it comes from the
    /// frame that set it or one below. Returns whether it judged the call, which the other
    /// expectations then leave alone.
    pub(crate) fn assumption_ended(
        &mut self,
        depth: usize,
        target: Address,
        result: &mut impl Ending,
    ) -> bool {
        let Some(assumed) = &mut self.assumed else {
            return false;
        };
        let reverted = result.reverted();
        if reverted && assumed.reverted_by.is_none() {
            assumed.reverted_by = Some(target);
        }
        if depth > assumed.depth {
            return false;
        }
        let away = reverted && assumed.away(result.output());
        self.assumed = None;
        if !reverted {
            return false;
        }
        if away {
            result.end(false, Some(Bytes::from_static(expect::ASSUME)));
        } else {
            result.end(false, None);
        }
        true
    }

    /// A log `emitter` emitted.
    pub(crate) fn log(&mut self, emitter: Address, log: &LogData) {
        if self.emits.iter().all(|expected| expected.found) {
            return;
        }
        let unmet = self
            .emits
            .iter()
            .position(|expected| expected.found)
            .unwrap_or(self.emits.len());
        let index = if self.emits.iter().any(|expected| expected.log.is_none()) {
            unmet.saturating_sub(1)
        } else {
            0
        };
        let Some(expected) = self.emits.get_mut(index) else {
            return;
        };
        let Some((_, wanted)) = &expected.log else {
            if !log.topics().is_empty() {
                expected.log = Some((emitter, log.clone()));
            }
            return;
        };
        let found = emitted(expected, wanted, emitter, log);
        let mut expected = self.emits.remove(index);
        expected.found = found;
        if found {
            self.emits.push(expected);
        } else {
            self.emits.insert(0, expected);
        }
    }

    /// A create by `deployer` (a `CREATE2` if `create2`) ended with `code` at its address:
    /// it meets an expected create that matches.
    pub(crate) fn created(&mut self, deployer: Address, create2: bool, code: &[u8]) {
        let met = self.creates.iter().position(|expected| {
            expected.deployer == deployer
                && expected.create2 == create2
                && expected.bytecode == code
        });
        if let Some(index) = met {
            self.creates.swap_remove(index);
        }
    }

    /// Judges a call or create that ended, back in the frame at `depth`, changing its
    /// result as the expectations say. `failed_by` is the account forge takes as its
    /// reverter if it failed. Returns whether a create now returns
    /// [`EXPECTED_REVERT_ADDRESS`].
    pub(crate) fn ended<R: Ending>(
        &mut self,
        depth: usize,
        ended: Ended,
        failed_by: Option<Address>,
        result: &mut R,
    ) -> bool {
        let succeeded = result.succeeded();
        if let Some(expected) = &mut self.revert
            && expected.reverter.is_some()
            && expected.reverted_by.is_none()
        {
            expected.reverted_by = failed_by;
        }
        // The transaction's own frame ended: the next starts with no expected calls.
        let (calls, creates) = if depth == 0 {
            self.assumed = None;
            (
                std::mem::take(&mut self.calls),
                std::mem::take(&mut self.creates),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        let fail = |result: &mut R, data: Vec<u8>| result.end(false, Some(Bytes::from(data)));
        // forge 1.10.1 judges a `deployCode`'s create as a `new` by the cheat call's caller,
        // which the deployer's end stands for (#18717).
        if let Some(expected) = self.revert.take_if(|expected| depth <= expected.depth) {
            if depth < expected.depth {
                fail(result, cheatcode_error(expect::LOWER_DEPTH));
            } else if succeeded {
                fail(result, cheatcode_error(expect::NOT_REVERTED));
            } else if let (Some(wanted), Some(by)) = (expected.reverter, expected.reverted_by)
                && wanted != by
            {
                let message = format!("Reverter != expected reverter: {by} != {wanted}");
                fail(result, cheatcode_error(&message));
            } else if expected.matches(result.output()) {
                let output = match ended {
                    Ended::Call { .. } => Bytes::from(vec![0; EXPECTED_REVERT_OUTPUT]),
                    Ended::DeployCode => {
                        Bytes::copy_from_slice(EXPECTED_REVERT_ADDRESS.into_word().as_slice())
                    }
                    Ended::Create => Bytes::new(),
                };
                result.end(true, Some(output));
                return matches!(ended, Ended::Create);
            } else {
                let reason = expected.reason.as_deref().unwrap_or_default();
                let message = expect::mismatch(reason, result.output());
                fail(result, cheatcode_error(&message));
            }
            return false;
        }
        if depth == 0 {
            // The transaction's own frame ended; the next starts with no expectations.
            if result.reverted() {
                // forge reports the revert, not what it left unmet.
                self.emits.clear();
                return false;
            }
            let unmet = calls
                .iter()
                .filter(|call| {
                    if call.exact {
                        call.seen != call.count
                    } else {
                        call.seen < call.count
                    }
                })
                .min_by_key(|call| (call.callee, call.data.clone(), call.delegate));
            if let Some(call) = unmet {
                let message = expect::call_unmet_message(
                    call.callee,
                    &call.data,
                    call.value,
                    call.delegate,
                    (call.count, call.seen),
                    succeeded,
                );
                fail(result, cheatcode_error(&message));
            } else if succeeded && self.emits.iter().any(|expected| !expected.found) {
                fail(result, cheatcode_error(expect::NOT_EMITTED));
            } else if let Some(create) = creates.first() {
                let message =
                    expect::create_unmet_message(create.deployer, &create.bytecode, create.create2);
                fail(result, cheatcode_error(&message));
            }
            self.emits.clear();
            return false;
        }
        let is_static = matches!(ended, Ended::Call { is_static: true });
        if !succeeded || is_static || !self.emits.iter().any(|expected| expected.depth == depth) {
            return false;
        }
        if self.emits.iter().any(|expected| !expected.found) {
            fail(result, expect::abi_string(expect::LOG_MISMATCH));
            return false;
        }
        self.emits.clear();
        false
    }
}
