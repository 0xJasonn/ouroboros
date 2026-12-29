//! forge's `mockCall`, `mockCalls`, `mockCallRevert` and `mockFunction`, with 1.9.0's warmth:
//! a `mockFunction` redirect warms the account whose code it runs, which 1.10.1 stopped doing
//! by accident. A mock answers calls to its callee whose input starts with its data, and whose
//! value is its value if it names one, in place of running the callee's code; of the mocks
//! that match, the one with the longest data answers, one naming a value before one that
//! doesn't. A `mockFunction` runs another account's code for calls to its callee whose input,
//! or selector, is its data. Both live outside the world, as forge's do, so a revert doesn't
//! undo them and the next transaction still has them.

use alloy_primitives::{Address, U256};

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Mocks {
    /// `mockCall` and its kin, which `clearMockedCalls` clears, in the order they match in.
    calls: Vec<Mock>,
    /// `mockFunction`s, which nothing clears: callee, data, and the account whose code runs.
    functions: Vec<(Address, Vec<u8>, Address)>,
}

#[derive(Clone, Debug, PartialEq)]
struct Mock {
    callee: Address,
    data: Vec<u8>,
    value: Option<U256>,
    /// What the next calls get, the next first: whether the call returns, and its data. The
    /// last answer stays for every call after it.
    answers: Vec<(bool, Vec<u8>)>,
}

impl Mocks {
    /// Answers calls to `callee` from now on, replacing the answers of a mock with the same
    /// callee, data and value, as forge keys its mocks.
    pub(crate) fn add(
        &mut self,
        callee: Address,
        data: Vec<u8>,
        value: Option<U256>,
        answers: Vec<(bool, Vec<u8>)>,
    ) {
        if let Some(mock) = self
            .calls
            .iter_mut()
            .find(|mock| mock.callee == callee && mock.data == data && mock.value == value)
        {
            mock.answers = answers;
            return;
        }
        self.calls.push(Mock {
            callee,
            data,
            value,
            answers,
        });
        self.calls
            .sort_by_key(|mock| std::cmp::Reverse((mock.data.len(), mock.value.is_some())));
    }

    pub(crate) fn clear(&mut self) {
        self.calls.clear();
    }

    pub(crate) fn add_function(&mut self, callee: Address, target: Address, data: Vec<u8>) {
        match self
            .functions
            .iter_mut()
            .find(|(other, other_data, _)| *other == callee && *other_data == data)
        {
            Some(function) => function.2 = target,
            None => self.functions.push((callee, data, target)),
        }
    }

    /// The account whose code a call to code at `callee` with `input` runs instead: a
    /// `mockFunction` whose data is the whole input first, as forge looks it up, then one
    /// whose data is the selector.
    pub(crate) fn redirect(&self, callee: Address, input: &[u8]) -> Option<Address> {
        let find = |data: &[u8]| {
            self.functions
                .iter()
                .find(|(other, other_data, _)| *other == callee && other_data == data)
                .map(|&(_, _, target)| target)
        };
        find(input).or_else(|| input.get(..4).and_then(find))
    }

    /// The mock that answers a call to code at `callee` with `input` and `value`, `None` for
    /// a `DELEGATECALL`, which has no value of its own, and its next answer. A `mockCalls`
    /// with no answers matches but doesn't answer, so the call runs, as in forge.
    pub(crate) fn find(
        &self,
        callee: Address,
        input: &[u8],
        value: Option<U256>,
    ) -> Option<(usize, (bool, Vec<u8>))> {
        let index = self.calls.iter().position(|mock| {
            mock.callee == callee
                && input.starts_with(&mock.data)
                && mock
                    .value
                    .is_none_or(|mock_value| Some(mock_value) == value)
        })?;
        let answer = self.calls.get(index)?.answers.first()?.clone();
        Some((index, answer))
    }

    /// Uses up the next answer of the mock at `index`, unless it is the last.
    pub(crate) fn advance(&mut self, index: usize) {
        if let Some(mock) = self.calls.get_mut(index)
            && mock.answers.len() > 1
        {
            mock.answers.remove(0);
        }
    }
}
