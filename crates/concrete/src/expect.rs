//! forge 1.10.1's `expectRevert`, `expectPartialRevert` and `assumeNoRevert` (read from its
//! `test/expect.rs`, `test/assume.rs`, `test/revert_handlers.rs` and the `call_end` and
//! `create_end` of `inspector.rs`).
//!
//! Both judge the next call or create that ends back in the frame that set them, or above
//! it, cheats and `console.log` aside. An expected revert that comes makes the call a
//! success that returns 8192 zero bytes, or a create one that returns address 1, and one
//! that doesn't makes it fail with forge's message; the world the call left is kept either
//! way, as forge judges the call after the EVM has committed or reverted it. An assumed-away
//! revert returns [`ASSUME`] instead of its data, which rejects the inputs if the test
//! reverts with it in turn. `assumeNoRevert` doesn't judge creates, as in forge.

use crate::Halt;
use alloy_primitives::Address;
use ouroboros_evm::cheats::cheatcode_error;
use ouroboros_evm::expect::{
    ASSUME, ASSUME_AGAIN, LOWER_DEPTH, NOT_REVERTED, OTHER_REVERTER, expect_again, mismatch,
    unwrapped,
};

/// What a call that reverts as expected returns, as forge gives it: room for whatever the
/// caller decodes.
const EXPECTED_REVERT_OUTPUT: usize = 8192;

/// The pending `expectRevert` and `assumeNoRevert`.
#[derive(Clone, Debug, Default)]
pub(crate) struct Expects {
    revert: Option<ExpectedRevert>,
    assumed: Option<AssumedNoRevert>,
}

#[derive(Clone, Debug)]
struct ExpectedRevert {
    /// The revert data expected; `None` for any revert.
    reason: Option<Vec<u8>>,
    /// `expectPartialRevert`: only the selector must match.
    partial: bool,
    /// The depth of the frame that set it.
    depth: usize,
    /// The deepest frame started since; one deeper than `depth` lets a frame at `depth` or
    /// above meet it.
    max_depth: usize,
    reverter: Option<Address>,
    /// With a reverter named: the first account to fail since.
    reverted_by: Option<Address>,
}

#[derive(Clone, Debug)]
struct AssumedNoRevert {
    depth: usize,
    /// The reverts assumed away; with none, any revert.
    filters: Vec<Filter>,
    /// The account the first call to revert since ran as.
    reverted_by: Option<Address>,
}

/// One of `assumeNoRevert`'s `PotentialRevert`s.
#[derive(Clone, Debug)]
pub(crate) struct Filter {
    /// `None` for any account, which the zero address names.
    pub(crate) reverter: Option<Address>,
    pub(crate) partial: bool,
    pub(crate) data: Vec<u8>,
}

/// How a call or create ended, as evm2's `InstrStop` tells forge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Status {
    Ok,
    /// A `REVERT`.
    Revert,
    /// A failure before the callee ran, which evm2 counts as a revert
    /// (`InstrStop::is_frame_revert`): `CallTooDeep` or `OutOfFunds`.
    Refused(&'static str),
    /// Any other failure, by evm2's name for it.
    Halted(&'static str),
}

impl Status {
    /// How a frame that halted with `halt` ended.
    pub(crate) const fn of(halt: &Halt) -> Self {
        match halt {
            Halt::Stop | Halt::Return(_) => Self::Ok,
            Halt::Revert(_) => Self::Revert,
            Halt::OutOfGas => Self::Halted("OutOfGas"),
            Halt::InvalidOpcode(0xfe) => Self::Halted("InvalidFEOpcode"),
            Halt::InvalidOpcode(_) => Self::Halted("OpcodeNotFound"),
            Halt::InvalidJump => Self::Halted("InvalidJump"),
            Halt::StackUnderflow => Self::Halted("StackUnderflow"),
            Halt::StackOverflow => Self::Halted("StackOverflow"),
            Halt::MemoryLimit => Self::Halted("MemoryLimitOOG"),
            Halt::StateChangeInStaticCall => Self::Halted("StateChangeDuringStaticCall"),
            Halt::ReturnDataOutOfBounds => Self::Halted("OutOfOffset"),
            Halt::PrecompileFailed => Self::Halted("PrecompileError"),
            Halt::InitCodeSizeLimit => Self::Halted("CreateInitCodeSizeLimit"),
            Halt::CreateCollision => Self::Halted("CreateCollision"),
            Halt::InvalidDeployedCode => Self::Halted("CreateContractSizeLimit"),
        }
    }

    pub(crate) const fn is_ok(self) -> bool {
        matches!(self, Self::Ok)
    }

    pub(crate) const fn is_revert(self) -> bool {
        matches!(self, Self::Revert | Self::Refused(_))
    }
}

/// A call or create that ended: how, and with what data, which [`Expects`] may change.
#[derive(Debug)]
pub(crate) struct End {
    pub(crate) status: Status,
    pub(crate) output: Vec<u8>,
}

impl Expects {
    /// Whether either is pending, so that the ends of calls must be judged.
    pub(crate) const fn pending(&self) -> bool {
        self.revert.is_some() || self.assumed.is_some()
    }

    /// Forgets both: forge judges them at the latest when the transaction ends.
    pub(crate) fn clear(&mut self) {
        *self = Self::default();
    }

    /// `expectRevert` from a frame at `depth`, or forge's refusal.
    pub(crate) fn expect_revert(
        &mut self,
        reason: Option<Vec<u8>>,
        partial: bool,
        reverter: Option<Address>,
        depth: usize,
    ) -> Result<(), String> {
        if self.revert.is_some() {
            return Err(expect_again(partial));
        }
        self.revert = Some(ExpectedRevert {
            reason,
            partial,
            depth,
            max_depth: depth,
            reverter,
            reverted_by: None,
        });
        Ok(())
    }

    /// `assumeNoRevert` from a frame at `depth`, or forge's refusal.
    pub(crate) fn assume_no_revert(
        &mut self,
        filters: Vec<Filter>,
        depth: usize,
    ) -> Result<(), &'static str> {
        if self.assumed.is_some() {
            return Err(ASSUME_AGAIN);
        }
        self.assumed = Some(AssumedNoRevert {
            depth,
            filters,
            reverted_by: None,
        });
        Ok(())
    }

    /// A frame starts at `depth`, or a call that would run one there is made.
    pub(crate) fn deeper(&mut self, depth: usize) {
        if let Some(expected) = &mut self.revert {
            expected.max_depth = expected.max_depth.max(depth);
        }
    }

    /// forge's `call_end` for a call that ended back in a frame at `depth` (0 when it was
    /// the transaction's own), running as `reverter`; `cheat` for a call to the cheats or to
    /// `console.log`. Whether `end` changed.
    pub(crate) fn call_ended(
        &mut self,
        depth: usize,
        cheat: bool,
        reverter: Address,
        end: &mut End,
    ) -> bool {
        if let Some(assumed) = &mut self.assumed {
            if end.status.is_revert() && assumed.reverted_by.is_none() {
                assumed.reverted_by = Some(reverter);
            }
            if depth <= assumed.depth && !cheat {
                let assumed = self.assumed.take();
                if end.status.is_revert() {
                    if assumed.is_some_and(|assumed| assumed.holds(end)) {
                        end.output = ASSUME.to_vec();
                    } else {
                        end.status = Status::Revert;
                    }
                    return true;
                }
            }
        }
        let Some(expected) = &mut self.revert else {
            return false;
        };
        if !end.status.is_ok() && expected.reverter.is_some() && expected.reverted_by.is_none() {
            expected.reverted_by = Some(reverter);
        }
        if depth > expected.depth || cheat {
            return false;
        }
        let Some(expected) = self.revert.take() else {
            return false;
        };
        match expected.judge(end) {
            Ok(()) => {
                end.status = Status::Ok;
                end.output = vec![0; EXPECTED_REVERT_OUTPUT];
            }
            Err(message) => {
                end.status = Status::Revert;
                end.output = cheatcode_error(&message);
            }
        }
        true
    }

    /// forge's `create_end` for a create that ended back in a frame at `depth`, whose
    /// initcode ran at `address` if it ran. `None` if `end` didn't change, else whether the
    /// create now returns address 1, as one that reverted as expected does.
    pub(crate) fn create_ended(
        &mut self,
        depth: usize,
        address: Option<Address>,
        end: &mut End,
    ) -> Option<bool> {
        let expected = self.revert.as_mut()?;
        if end.status.is_revert()
            && expected.reverter.is_some()
            && expected.reverted_by.is_none()
            && let Some(address) = address
        {
            expected.reverted_by = Some(address);
        }
        if depth > expected.depth {
            return None;
        }
        let expected = self.revert.take()?;
        Some(match expected.judge(end) {
            Ok(()) => {
                end.status = Status::Ok;
                end.output = Vec::new();
                true
            }
            Err(message) => {
                end.status = Status::Revert;
                end.output = cheatcode_error(&message);
                false
            }
        })
    }
}

impl ExpectedRevert {
    /// forge's `handle_expect_revert`: whether `end` meets this, or forge's message.
    fn judge(&self, end: &End) -> Result<(), String> {
        if self.max_depth <= self.depth {
            return Err(String::from(LOWER_DEPTH));
        }
        if end.status.is_ok() {
            return Err(String::from(NOT_REVERTED));
        }
        handle_revert(
            self.reverter,
            self.reverted_by,
            self.reason.as_deref(),
            self.partial,
            end,
        )
    }
}

impl AssumedNoRevert {
    /// forge's `handle_assume_no_revert`: whether the revert `end` is one assumed away.
    fn holds(&self, end: &End) -> bool {
        self.filters.is_empty()
            || self.filters.iter().any(|filter| {
                handle_revert(
                    filter.reverter,
                    self.reverted_by,
                    Some(&filter.data),
                    filter.partial,
                    end,
                )
                .is_ok()
            })
    }
}

/// forge's `handle_revert`: whether a failure `end`, by `reverted_by` if known, is the one
/// `reverter` and `reason` describe, or forge's message. forge names custom errors from the
/// project's ABIs, which this shows as hex instead.
fn handle_revert(
    reverter: Option<Address>,
    reverted_by: Option<Address>,
    reason: Option<&[u8]>,
    partial: bool,
    end: &End,
) -> Result<(), String> {
    if let (Some(reverter), Some(reverted_by)) = (reverter, reverted_by)
        && reverter != reverted_by
    {
        return Err(format!("{OTHER_REVERTER}{reverted_by} != {reverter}"));
    }
    let Some(reason) = reason else {
        return Ok(());
    };
    let actual = if end.output.is_empty() && !reason.is_empty() {
        match end.status {
            // forge's `RevertDecoder` shows a failure with no data by its name; a revert with
            // none is `mismatch`'s message for no data.
            Status::Refused(name) | Status::Halted(name) => {
                format!("EvmError: {name}").into_bytes()
            }
            Status::Revert | Status::Ok => Vec::new(),
        }
    } else {
        end.output.clone()
    };
    if partial
        && let (Some(actual), Some(expected)) = (actual.get(..4), reason.get(..4))
        && actual == expected
    {
        return Ok(());
    }
    if actual == reason || unwrapped(&actual) == reason {
        return Ok(());
    }
    Err(mismatch(reason, &actual))
}
