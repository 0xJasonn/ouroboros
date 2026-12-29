//! forge 1.9's `expectEmit` (read from its `expected_emit.rs`, and the `log_full` and
//! `call_end` of `inspector.rs`), for the overloads the cheat table routes: each expects one
//! log, which may not be anonymous.
//!
//! The next log after an `expectEmit` says what is expected, and later logs are checked
//! against the expectations in the order they were made. When a call that didn't revert ends
//! back in a frame that set one, or the transaction ends, an expectation still unmet fails
//! it. forge's messages name events from their signatures, which this doesn't have: it words
//! them as forge does for events it can't name.
//!
//! forge also counts the logs that pass each expectation's checks, by emitter. With one log
//! expected, as here, that count can't change an outcome: the log that meets an expectation
//! is the first from its emitter to pass the checks, so it is counted exactly once.

use std::collections::VecDeque;

use alloy_primitives::{Address, B256};
use ouroboros_evm::cheats::cheatcode_error;
use ouroboros_evm::expect::{
    ANONYMOUS, EMIT_FAILED, LOG_MISMATCH, NOT_EMITTED, abi_string, emitter_mismatch, log_mismatch,
};

use crate::Log;

/// The pending `expectEmit`s, in forge's queue order: those unmet first.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Emits {
    tracker: VecDeque<ExpectedEmit>,
}

#[derive(Clone, Debug, PartialEq)]
struct ExpectedEmit {
    /// The depth of the frame that set it.
    depth: usize,
    /// The log expected: the next one after the cheat.
    log: Option<LogData>,
    /// Which of topics 0 to 3, then the data, must match.
    checks: [bool; 5],
    emitter: Option<Address>,
    found: bool,
    /// Why the last log checked against it didn't meet it.
    mismatch: Option<Mismatch>,
}

#[derive(Clone, Debug, PartialEq)]
struct LogData {
    topics: Vec<B256>,
    data: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq)]
enum Mismatch {
    Log(LogData),
    Emitter { expected: Address, actual: Address },
}

impl Emits {
    pub(crate) fn is_empty(&self) -> bool {
        self.tracker.is_empty()
    }

    /// `expectEmit` from a frame at `depth`: before the expectations already met, whose
    /// order stays.
    pub(crate) fn expect(&mut self, depth: usize, checks: [bool; 5], emitter: Option<Address>) {
        let expected = ExpectedEmit {
            depth,
            log: None,
            checks,
            emitter,
            found: false,
            mismatch: None,
        };
        match self.tracker.iter().position(|expected| expected.found) {
            Some(found) => self.tracker.insert(found, expected),
            None => self.tracker.push_back(expected),
        }
    }

    /// forge's `observe_log`: `log` fills in or is checked against an expectation. The
    /// reason the frame that emitted it reverts, if it does.
    pub(crate) fn observe(&mut self, log: &Log) -> Option<&'static str> {
        if self.tracker.iter().all(|expected| expected.found) {
            return None;
        }
        let fill = self.tracker.iter().any(|expected| expected.log.is_none());
        let index = if fill {
            // The last expectation not met yet is filled first.
            self.tracker
                .iter()
                .position(|expected| expected.found)
                .unwrap_or(self.tracker.len())
                .saturating_sub(1)
        } else {
            self.tracker
                .iter()
                .position(|expected| !expected.found)
                .unwrap_or(0)
        };
        let mut expected = self.tracker.remove(index)?;
        let data = LogData {
            topics: log.topics.clone(),
            data: log.data.clone(),
        };
        let Some(wanted) = &expected.log else {
            if log.topics.is_empty() {
                // forge drops the expectation too.
                return Some(ANONYMOUS);
            }
            expected.log = Some(data);
            self.tracker.insert(index, expected);
            return None;
        };
        expected.mismatch = if !checks_topics_and_data(expected.checks, wanted, &data) {
            Some(Mismatch::Log(data))
        } else if let Some(emitter) = expected.emitter
            && emitter != log.address
        {
            Some(Mismatch::Emitter {
                expected: emitter,
                actual: log.address,
            })
        } else {
            None
        };
        expected.found = expected.mismatch.is_none();
        if expected.found {
            self.tracker.push_back(expected);
        } else {
            self.tracker.push_front(expected);
        }
        None
    }

    /// forge's `check_call_emits` for a call that ended back in a frame at `depth` without
    /// reverting, `static` or not: what it reverts with instead, if an expectation set at
    /// that depth is unmet. Otherwise the expectations are all met, and cleared.
    pub(crate) fn call_ended(&mut self, depth: usize, is_static: bool) -> Option<Vec<u8>> {
        if is_static || !self.tracker.iter().any(|expected| expected.depth == depth) {
            return None;
        }
        if let Some(expected) = self.tracker.iter().find(|expected| !expected.found) {
            return Some(abi_string(&expected.message()));
        }
        // Later calls need their own expectations.
        self.tracker.clear();
        None
    }

    /// forge's `first_unmet_root_emit`, when the transaction ended without reverting, a
    /// success or not: forge's message if an expectation is still unmet.
    pub(crate) fn tx_ended(&mut self, succeeded: bool) -> Option<Vec<u8>> {
        self.tracker.retain(|expected| !expected.found);
        if self.tracker.is_empty() {
            return None;
        }
        Some(cheatcode_error(if succeeded {
            NOT_EMITTED
        } else {
            EMIT_FAILED
        }))
    }
}

fn checks_topics_and_data(checks: [bool; 5], expected: &LogData, log: &LogData) -> bool {
    log.topics.len() == expected.topics.len()
        && log
            .topics
            .iter()
            .zip(&expected.topics)
            .zip(checks)
            .all(|((topic, expected), check)| !check || topic == expected)
        && (!checks[4] || log.data == expected.data)
}

impl ExpectedEmit {
    /// forge's message for this unmet, without event names.
    fn message(&self) -> String {
        let (Some(mismatch), Some(expected)) = (&self.mismatch, &self.log) else {
            return String::from(LOG_MISMATCH);
        };
        match mismatch {
            Mismatch::Emitter { expected, actual } => emitter_mismatch(*expected, *actual),
            Mismatch::Log(actual) => log_mismatch(
                self.checks,
                (&expected.topics, &expected.data),
                (&actual.topics, &actual.data),
            ),
        }
    }
}
