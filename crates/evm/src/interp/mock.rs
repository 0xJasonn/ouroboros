//! forge's `mockCall`, `mockCalls` and `mockCallRevert`, as forge 1.9 runs them (read from
//! its source, `crates/cheatcodes/src/evm/mock.rs` and the mock lookup in `inspector.rs`).
//!
//! A mock answers calls to its callee whose input starts with its data, and whose value is
//! its value if it names one, in place of running the callee's code. Of the mocks that
//! match, the one with the longest data answers, one naming a value before one that
//! doesn't. Mocks live outside the world, as forge's do, so a revert doesn't undo them and
//! the next transaction still has them.
//!
//! `mockFunction` is kept with them: a call to its callee whose input is its data, or
//! whose selector is, runs another account's code instead, as the callee. forge redirects
//! it before its cheatcode inspector sees the call (`InspectorStack::call`), so expected
//! calls and mocks see the other account.

use ouroboros_expr::{ExprId, ExprPool};

use super::cheat::same_bytes;
use super::{Exit, Machine, StuckReason};
use crate::memory::Byte;
use crate::word::{Word, well_sorted};

/// The mocks a path has made, which forge keeps from one transaction to the next.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Mocks {
    /// `mockCall` and its kin, which `clearMockedCalls` clears.
    pub(super) calls: Vec<Mock>,
    /// `mockFunction`, which nothing clears.
    functions: Vec<Redirect>,
}

impl Mocks {
    /// Whether a call may be answered by a mock, or run another account's code.
    pub(super) fn any(&self) -> bool {
        !self.calls.is_empty() || !self.functions.is_empty()
    }

    pub(super) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            calls: self.calls.iter().map(|mock| mock.map_exprs(f)).collect(),
            functions: (self.functions.iter())
                .map(|redirect| redirect.map_exprs(f))
                .collect(),
        }
    }
}

/// A `mockFunction`: calls to `callee` with `data` as their input, or as their selector if
/// it is four bytes long, run `target`'s code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Redirect {
    callee: Word,
    data: Vec<Byte>,
    target: Word,
}

impl Redirect {
    pub(super) fn new(callee: Word, target: Word, data: Vec<Byte>) -> Self {
        Self {
            callee,
            data,
            target,
        }
    }

    fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            callee: self.callee.map_expr(f),
            data: map_bytes(&self.data, f),
            target: self.target.map_expr(f),
        }
    }
}

pub(super) fn map_bytes(bytes: &[Byte], f: &mut impl FnMut(ExprId) -> ExprId) -> Vec<Byte> {
    bytes
        .iter()
        .map(|&byte| match byte {
            Byte::Concrete(byte) => Byte::Concrete(byte),
            Byte::Symbolic(id) => Byte::Symbolic(f(id)),
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Mock {
    pub(super) callee: Word,
    pub(super) data: Vec<Byte>,
    pub(super) value: Option<Word>,
    /// What the next calls get, the next first: whether the call returns, and its data. The
    /// last answer stays for every call after it.
    answers: Vec<(bool, Vec<Byte>)>,
}

impl Mock {
    pub(super) fn new(
        callee: Word,
        data: Vec<Byte>,
        value: Option<Word>,
        answers: Vec<(bool, Vec<Byte>)>,
    ) -> Self {
        Self {
            callee,
            data,
            value,
            answers,
        }
    }

    /// Whether `other` has this mock's callee, data and value, which forge keys its mocks
    /// by: registering it replaces this one's answers.
    pub(super) fn same_key(&self, pool: &mut ExprPool, other: &Self) -> ExprId {
        let same_value = match (self.value, other.value) {
            (None, None) => pool.bool_const(true),
            (Some(a), Some(b)) => {
                let (a, b) = (a.expr(pool), b.expr(pool));
                well_sorted(pool.eq(a, b))
            }
            (Some(_), None) | (None, Some(_)) => return pool.bool_const(false),
        };
        let (a, b) = (self.callee.expr(pool), other.callee.expr(pool));
        let same_callee = well_sorted(pool.eq(a, b));
        let same_data = same_bytes(pool, &self.data, &other.data);
        let cond = well_sorted(pool.and(same_callee, same_data));
        well_sorted(pool.and(cond, same_value))
    }

    pub(super) fn replace_answers(&mut self, other: Self) {
        self.answers = other.answers;
    }

    /// Whether a call to code at `callee` with `input` and `value` gets this mock's answer,
    /// if no longer mock does. A `DELEGATECALL` has no value of its own: `None`.
    pub(super) fn matches(
        &self,
        pool: &mut ExprPool,
        callee: Word,
        input: &[Byte],
        value: Option<Word>,
    ) -> ExprId {
        let Some(prefix) = input.get(..self.data.len()) else {
            return pool.bool_const(false);
        };
        let same_value = match (self.value, value) {
            (None, _) => pool.bool_const(true),
            (Some(a), Some(b)) => {
                let (a, b) = (a.expr(pool), b.expr(pool));
                well_sorted(pool.eq(a, b))
            }
            (Some(_), None) => return pool.bool_const(false),
        };
        let (a, b) = (self.callee.expr(pool), callee.expr(pool));
        let same_callee = well_sorted(pool.eq(a, b));
        let same_data = same_bytes(pool, prefix, &self.data);
        let cond = well_sorted(pool.and(same_callee, same_data));
        well_sorted(pool.and(cond, same_value))
    }

    /// The answer the next call gets, without using it up.
    fn next_answer(&self) -> Option<&(bool, Vec<Byte>)> {
        self.answers.first()
    }

    /// The answer the next call gets, which it uses up unless it is the last.
    fn answer(&mut self) -> (bool, Vec<Byte>) {
        if self.answers.len() > 1 {
            self.answers.remove(0)
        } else {
            self.answers.first().cloned().unwrap_or((true, Vec::new()))
        }
    }

    fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        let data = map_bytes(&self.data, f);
        let answers = self
            .answers
            .iter()
            .map(|(ok, data)| (*ok, map_bytes(data, f)))
            .collect();
        Self {
            callee: self.callee.map_expr(f),
            data,
            value: self.value.map(|value| value.map_expr(f)),
            answers,
        }
    }
}

/// The expected calls a call counts toward, and the mock that answers it.
pub(super) type CallCheats = (Vec<usize>, Option<usize>);

/// The order forge tries matching mocks in: the longest data first, then one naming a
/// value. Two that match the same call and tie are the same key, which registering
/// merged.
pub(super) fn order(mocks: &[Mock]) -> Vec<usize> {
    let mut order: Vec<(std::cmp::Reverse<(usize, bool)>, usize)> = mocks
        .iter()
        .enumerate()
        .map(|(index, mock)| {
            (
                std::cmp::Reverse((mock.data.len(), mock.value.is_some())),
                index,
            )
        })
        .collect();
    order.sort();
    order.into_iter().map(|(_, index)| index).collect()
}

impl Machine {
    /// What forge's cheatcode inspector makes of a call to code at `callee` with `input`
    /// and `value` before it runs: the expected calls it counts toward, and the mock that
    /// answers it. Or a condition the path must decide first. An input of symbolic size
    /// (`sized`) leaves the path stuck if a cheat may be for this callee.
    pub(super) fn call_cheats(
        &self,
        pool: &mut ExprPool,
        callee: Word,
        input: &[Byte],
        sized: bool,
        value: Option<Word>,
        delegate: bool,
    ) -> Result<Result<CallCheats, ExprId>, Exit> {
        if sized {
            let callees = (self.expected_calls.iter().map(|expected| expected.callee))
                .chain(self.mocks.calls.iter().map(|mock| mock.callee))
                .chain(self.mocks.functions.iter().map(|redirect| redirect.callee));
            for other in callees {
                let (a, b) = (other.expr(pool), callee.expr(pool));
                let same = well_sorted(pool.eq(a, b));
                if self.decided(pool, same) != Some(false) {
                    return Err(Exit::Stuck(StuckReason::SymbolicCallSize));
                }
            }
            return Ok(Ok((Vec::new(), None)));
        }
        let met = match self.expected_calls_met(pool, callee, input, value, delegate) {
            Ok(met) => met,
            Err(cond) => return Ok(Err(cond)),
        };
        for index in order(&self.mocks.calls) {
            let Some(mock) = self.mocks.calls.get(index) else {
                continue;
            };
            let cond = mock.matches(pool, callee, input, value);
            match self.decided(pool, cond) {
                // A `mockCalls` with no answers matches but doesn't answer: the call runs.
                Some(true) => return Ok(Ok((met, (!mock.answers.is_empty()).then_some(index)))),
                Some(false) => {}
                None => return Ok(Err(cond)),
            }
        }
        Ok(Ok((met, None)))
    }

    /// Before the mock at `index` answers a call made as `reverter`: a condition whether
    /// `assumeNoRevert` assumes the answer away depends on, if the path doesn't decide it.
    /// A call whose value its payer can't pay reverts with no data instead.
    pub(super) fn mocked_answer_split(
        &self,
        pool: &mut ExprPool,
        index: usize,
        reverter: Word,
        out_of_funds: bool,
    ) -> Option<ExprId> {
        if out_of_funds {
            return self.mocked_revert_split(pool, reverter, &[]);
        }
        match self.mocks.calls.get(index)?.next_answer()? {
            (true, _) => None,
            (false, data) => self.mocked_revert_split(pool, reverter, data),
        }
    }

    /// The answer of the mock at `index` to the call it answers now.
    pub(super) fn answer(&mut self, index: usize) -> (bool, Vec<Byte>) {
        self.mocks
            .calls
            .get_mut(index)
            .map_or((true, Vec::new()), Mock::answer)
    }

    /// `mockCall` and its kin: `mock` answers from now on, replacing the answers of one
    /// with the same callee, data and value. Or a condition the path must decide first.
    pub(super) fn add_mock(&mut self, pool: &mut ExprPool, mock: Mock) -> Result<(), ExprId> {
        for index in 0..self.mocks.calls.len() {
            let Some(other) = self.mocks.calls.get(index) else {
                continue;
            };
            let same = other.same_key(pool, &mock);
            match self.decided(pool, same) {
                Some(true) => {
                    if let Some(other) = self.mocks.calls.get_mut(index) {
                        other.replace_answers(mock);
                    }
                    return Ok(());
                }
                Some(false) => {}
                None => return Err(same),
            }
        }
        self.mocks.calls.push(mock);
        Ok(())
    }

    /// `mockFunction`: `redirect` from now on, replacing the target of one with the same
    /// callee and data. Or a condition the path must decide first.
    pub(super) fn add_redirect(
        &mut self,
        pool: &mut ExprPool,
        redirect: Redirect,
    ) -> Result<(), ExprId> {
        for index in 0..self.mocks.functions.len() {
            let Some(other) = self.mocks.functions.get(index) else {
                continue;
            };
            let (a, b) = (other.callee.expr(pool), redirect.callee.expr(pool));
            let same_callee = well_sorted(pool.eq(a, b));
            let same_data = same_bytes(pool, &other.data, &redirect.data);
            let same = well_sorted(pool.and(same_callee, same_data));
            match self.decided(pool, same) {
                Some(true) => {
                    if let Some(other) = self.mocks.functions.get_mut(index) {
                        other.target = redirect.target;
                    }
                    return Ok(());
                }
                Some(false) => {}
                None => return Err(same),
            }
        }
        self.mocks.functions.push(redirect);
        Ok(())
    }

    /// The account whose code a call to code at `callee` with `input` runs instead, if a
    /// `mockFunction` redirects it: one whose data is the whole input first, as forge looks
    /// it up, then one whose data is the selector. Or a condition the path must decide
    /// first.
    pub(super) fn redirected(
        &self,
        pool: &mut ExprPool,
        callee: Word,
        input: &[Byte],
    ) -> Result<Option<Word>, ExprId> {
        for whole in [true, false] {
            for redirect in &self.mocks.functions {
                let compared = if whole {
                    (redirect.data.len() == input.len()).then_some(input)
                } else {
                    (redirect.data.len() == 4).then(|| input.get(..4)).flatten()
                };
                let Some(compared) = compared else {
                    continue;
                };
                let (a, b) = (redirect.callee.expr(pool), callee.expr(pool));
                let same_callee = well_sorted(pool.eq(a, b));
                let same_data = same_bytes(pool, compared, &redirect.data);
                let cond = well_sorted(pool.and(same_callee, same_data));
                match self.decided(pool, cond) {
                    Some(true) => return Ok(Some(redirect.target)),
                    Some(false) => {}
                    None => return Err(cond),
                }
            }
        }
        Ok(None)
    }
}
