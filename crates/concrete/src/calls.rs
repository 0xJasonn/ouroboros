//! forge 1.10.1's `expectCall`, `expectDelegateCall`, `expectCreate` and `expectCreate2` (read
//! from its `test/expect.rs` and the `call`, `call_end` and `create_end` of `inspector.rs`),
//! for the overloads the cheat table routes.
//!
//! A call counts toward every expectation for the account whose code it runs whose data its
//! input starts with, whose value it sends if one is named, and whose kind it is for
//! `expectDelegateCall`; forge counts it as it starts, so calls that fail and mocked calls
//! count too. A create meets the first expectation with its deployer, kind and deployed code.
//! When the transaction ends without reverting, one still unmet fails it. forge never forgets
//! them: a later transaction sees the counts so far.

use alloy_primitives::{Address, U256};
use ouroboros_evm::expect::{
    COUNTED_AGAIN, COUNTED_OVERWRITTEN, call_unmet_message, create_unmet_message,
};

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct ExpectedCalls {
    calls: Vec<ExpectedCall>,
    creates: Vec<ExpectedCreate>,
}

#[derive(Clone, Debug, PartialEq)]
struct ExpectedCall {
    callee: Address,
    /// What the call's input starts with.
    data: Vec<u8>,
    value: Option<U256>,
    /// `expectDelegateCall`: only a `DELEGATECALL` counts.
    delegate: bool,
    count: u64,
    /// With a count given: exactly `count` calls, not at least.
    exact: bool,
    seen: u64,
}

#[derive(Clone, Debug, PartialEq)]
struct ExpectedCreate {
    deployer: Address,
    code: Vec<u8>,
    create2: bool,
}

impl ExpectedCalls {
    pub(crate) fn is_empty(&self) -> bool {
        self.calls.is_empty() && self.creates.is_empty()
    }

    /// `expectCall` or `expectDelegateCall`, `count` times exactly if given, else once more,
    /// or forge's refusal. forge keeps one expectation per callee, data and kind.
    pub(crate) fn expect_call(
        &mut self,
        callee: Address,
        data: Vec<u8>,
        value: Option<U256>,
        delegate: bool,
        count: Option<u64>,
    ) -> Result<(), &'static str> {
        if let Some(expected) = self
            .calls
            .iter_mut()
            .find(|call| call.callee == callee && call.data == data && call.delegate == delegate)
        {
            if count.is_some() {
                return Err(COUNTED_AGAIN);
            }
            if expected.exact {
                return Err(COUNTED_OVERWRITTEN);
            }
            expected.count += 1;
            return Ok(());
        }
        self.calls.push(ExpectedCall {
            callee,
            data,
            value,
            delegate,
            count: count.unwrap_or(1),
            exact: count.is_some(),
            seen: 0,
        });
        Ok(())
    }

    pub(crate) fn expect_create(&mut self, code: Vec<u8>, deployer: Address, create2: bool) {
        self.creates.push(ExpectedCreate {
            deployer,
            code,
            create2,
        });
    }

    /// A call starts that runs `code_address`'s code with `input` and `value`, `None` for
    /// a `DELEGATECALL`'s, the only kind with no value of its own.
    pub(crate) fn called(&mut self, code_address: Address, input: &[u8], value: Option<U256>) {
        for call in &mut self.calls {
            if call.callee == code_address
                && input.starts_with(&call.data)
                && call.value.is_none_or(|expected| Some(expected) == value)
                && (!call.delegate || value.is_none())
            {
                call.seen += 1;
            }
        }
    }

    /// A create by `deployer` deployed `code`.
    pub(crate) fn created(&mut self, deployer: Address, create2: bool, code: &[u8]) {
        if let Some(index) = self.creates.iter().position(|expected| {
            expected.deployer == deployer && expected.create2 == create2 && expected.code == code
        }) {
            // forge's order, which picks the unmet one it reports.
            self.creates.swap_remove(index);
        }
    }

    /// forge's message for the first expected call unmet when the transaction ended without
    /// reverting, a success or not, by callee, data and kind.
    pub(crate) fn unmet_call(&self, succeeded: bool) -> Option<String> {
        let call = self
            .calls
            .iter()
            .filter(|call| {
                if call.exact {
                    call.seen != call.count
                } else {
                    call.seen < call.count
                }
            })
            .min_by(|a, b| (a.callee, &a.data, a.delegate).cmp(&(b.callee, &b.data, b.delegate)))?;
        Some(call_unmet_message(
            call.callee,
            &call.data,
            call.value,
            call.delegate,
            (call.count, call.seen),
            succeeded,
        ))
    }

    /// forge's message for the first expected create unmet when the transaction ended
    /// without reverting.
    pub(crate) fn unmet_create(&self) -> Option<String> {
        let create = self.creates.first()?;
        Some(create_unmet_message(
            create.deployer,
            &create.code,
            create.create2,
        ))
    }
}
