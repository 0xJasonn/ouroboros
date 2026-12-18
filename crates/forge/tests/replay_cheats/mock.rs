//! The replay's `mockCall`s, answered as the engine and forge answer them
//! (`ouroboros_evm`'s `interp/mock.rs`), on either replay's backend, which moves the value
//! and gives a callee code.

use alloy_primitives::{Address, U256};

use super::{Reply, address_of, dynamic, is, tail, word};

struct Mock {
    callee: Address,
    data: Vec<u8>,
    value: Option<U256>,
    /// The answers left, the next first; the last stays.
    answers: Vec<(bool, Vec<u8>)>,
}

/// The mocks made so far. As in forge, no revert undoes them.
#[derive(Default)]
pub(crate) struct Mocks {
    calls: Vec<Mock>,
    /// `mockFunction`s: the callee, the data, and the account whose code runs instead.
    functions: Vec<(Address, Vec<u8>, Address)>,
    /// The callee the last `mockCall` gives code if it has none, which the cheat's caller
    /// does.
    pub(crate) needs_code: Option<Address>,
}

/// What a mock answers a call.
pub(crate) enum Answer<F> {
    /// The value didn't move: the backend's failure.
    Failed(F),
    /// It returns, or reverts unless `returns`, with `data`.
    Ended { returns: bool, data: Vec<u8> },
}

/// What each `mockCall` overload takes: whether the call returns, a value, the data as a
/// `bytes4`, the answers as a `bytes[]`, and an argument saying whether to give an account
/// without code some.
const OVERLOADS: [(&str, [bool; 5]); 11] = [
    (
        "mockCall(address,bytes,bytes)",
        [true, false, false, false, false],
    ),
    (
        "mockCall(address,uint256,bytes,bytes)",
        [true, true, false, false, false],
    ),
    (
        "mockCall(address,bytes4,bytes)",
        [true, false, true, false, false],
    ),
    (
        "mockCall(address,uint256,bytes4,bytes)",
        [true, true, true, false, false],
    ),
    (
        "mockCall(address,bytes,bytes,bool)",
        [true, false, false, false, true],
    ),
    (
        "mockCalls(address,bytes,bytes[])",
        [true, false, false, true, false],
    ),
    (
        "mockCalls(address,uint256,bytes,bytes[])",
        [true, true, false, true, false],
    ),
    (
        "mockCallRevert(address,bytes,bytes)",
        [false, false, false, false, false],
    ),
    (
        "mockCallRevert(address,uint256,bytes,bytes)",
        [false, true, false, false, false],
    ),
    (
        "mockCallRevert(address,bytes4,bytes)",
        [false, false, true, false, false],
    ),
    (
        "mockCallRevert(address,uint256,bytes4,bytes)",
        [false, true, true, false, false],
    ),
];

impl Mocks {
    /// The mock cheats.
    pub(crate) fn cheat(&mut self, sel: [u8; 4], args: &[u8]) -> Option<Reply> {
        if is(sel, &["clearMockedCalls()"]) {
            self.calls.clear();
            return Some(Reply::Return(Vec::new()));
        }
        if is(sel, &["mockFunction(address,address,bytes)"]) {
            let (callee, target) = (address_of(word(args, 0)), address_of(word(args, 1)));
            let data = dynamic(args, 2);
            match (self.functions.iter_mut())
                .find(|(other, other_data, _)| *other == callee && *other_data == data)
            {
                Some((_, _, other)) => *other = target,
                None => self.functions.push((callee, data, target)),
            }
            return Some(Reply::Return(Vec::new()));
        }
        let &(_, [returns, value, selector, many, inject_arg]) = OVERLOADS
            .iter()
            .find(|(signature, _)| is(sel, &[signature]))?;
        let callee = address_of(word(args, 0));
        let at = 1 + usize::from(value);
        let value = value.then(|| word(args, 1));
        let data = if selector {
            args.get(at * 32..at * 32 + 4)
                .map_or_default(<[u8]>::to_vec)
        } else {
            dynamic(args, at)
        };
        let answers = if many {
            let array = tail(args, at + 1);
            let length = usize::try_from(word(array, 0)).unwrap_or(usize::MAX);
            let items = array.get(32..).unwrap_or_default();
            (0..length.min(items.len() / 32))
                .map(|index| (returns, dynamic(items, index)))
                .collect()
        } else {
            vec![(returns, dynamic(args, at + 1))]
        };
        match self
            .calls
            .iter_mut()
            .find(|mock| mock.callee == callee && mock.data == data && mock.value == value)
        {
            Some(mock) => mock.answers = answers,
            None => self.calls.push(Mock {
                callee,
                data,
                value,
                answers,
            }),
        }
        if !inject_arg || !word(args, 3).is_zero() {
            self.needs_code = Some(callee);
        }
        Some(Reply::Return(Vec::new()))
    }

    /// The account whose code runs for a call of `callee` with `input`, if a `mockFunction`
    /// says so, as forge's inspector stack does before its cheatcode inspector sees the
    /// call: the one whose data is the whole input, else the one whose data is the selector.
    pub(crate) fn redirect(&self, callee: Address, input: &[u8]) -> Option<Address> {
        [input, input.get(..4).unwrap_or_default()]
            .into_iter()
            .find_map(|wanted| {
                self.functions
                    .iter()
                    .find(|(other, data, _)| *other == callee && data.as_slice() == wanted)
            })
            .map(|&(_, _, target)| target)
    }

    /// What the mock for a call of `callee` with `input` and `value` answers, if one does:
    /// the longest data first, then one naming a value. `transfer` moves the value, kept
    /// only if the mock returns, or gives the backend's failure if its payer can't pay or
    /// its receiver would overflow, which fails the call as the backend would.
    pub(crate) fn answer<F>(
        &mut self,
        callee: Address,
        input: &[u8],
        value: Option<U256>,
        transfer: impl FnOnce(U256, bool) -> Option<F>,
    ) -> Option<Answer<F>> {
        let mock = self
            .calls
            .iter_mut()
            .filter(|mock| {
                mock.callee == callee
                    && input.starts_with(&mock.data)
                    && mock.value.is_none_or(|wanted| Some(wanted) == value)
            })
            .max_by_key(|mock| (mock.data.len(), mock.value.is_some()))?;
        let (returns, data) = mock.answers.first()?.clone();
        if let Some(value) = value
            && let Some(failure) = transfer(value, returns)
        {
            return Some(Answer::Failed(failure));
        }
        if mock.answers.len() > 1 {
            mock.answers.remove(0);
        }
        Some(Answer::Ended { returns, data })
    }
}
