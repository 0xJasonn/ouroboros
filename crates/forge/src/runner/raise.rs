//! Raises an objective by solving: what the fuzzers' climbs can't reach by moving amounts, a
//! value behind an equation or a condition over several inputs, asked of the engine instead.
//!
//! [`raise`] asks one path whether it can return more than the best value found, by bisection.
//! `optimize…` tests ask it of every path of their one call, for a proof; [`raise_call`] asks
//! it of the paths of a whole sequence with one call's inputs unknown, for a better sequence.

use std::time::{Duration, Instant};

use alloy_json_abi::Function;
use alloy_primitives::{I256, U256};
use ouroboros_evm::abi::{ArgValue, Scalar};
use ouroboros_evm::forge_env::TEST_CONTRACT;
use ouroboros_evm::{
    Byte, Calldata, Env, Halt, Input, Outcome, Path, Program, State, To, TxInput, explore_tx_until,
};
use ouroboros_expr::{ExprId, ExprPool, Model, Node, Sort, Value, VarId, Width};
use ouroboros_smt::SolverError;

use super::domain::{bv, fix};
use super::{Artifacts, Asker, Decision, Options, byte_expr, decide, seed_preimages, sorted};
use crate::abi;
use crate::artifacts::{Artifact, Index};
use crate::replay::Call;

/// The most paths of one call a sequence goes on from. The first runs as the sequence does
/// now, as its inputs are the paths' first witness.
const PATHS: usize = 8;

/// The most machines (fork sides followed) one call of the sequence is explored with.
const MACHINES: usize = 256;

/// The sign bit: flipping it maps `int256`'s order onto `uint256`'s, for the bisection.
const SIGN: U256 = U256::from_limbs([0, 0, 0, 1 << 63]);

/// Raises `best` to the most `path` can return, asking "it returns at least m": first for m
/// just above `best`, whose `unsat` bounds the path at once, as it does when the draws
/// found the largest value; after each raise, for m halfway to the most not yet ruled out,
/// so a value far above `best` takes a bisection, not a query for each step. A model raises
/// `best` to what `replayed` says its inputs return; `unsat` lowers the bound. `Some` with why
/// when the path's bound is left open: return data that isn't 32 bytes, a query the solvers
/// couldn't decide, a replay that didn't return as much as its model, or the reason `stopped`
/// gives before a query.
pub(super) fn raise(
    pool: &mut ExprPool,
    path: &Path,
    best: &mut Option<I256>,
    (asker, stopped): (Asker<'_>, &dyn Fn() -> Option<String>),
    replayed: &mut dyn FnMut(&ExprPool, &Model) -> Option<I256>,
) -> Result<Option<String>, SolverError> {
    let Outcome::Halted(Halt::Return(data)) = &path.outcome else {
        return Ok(None);
    };
    let (has, bytes) = data.with_len(pool, 32);
    if pool.bool_value(has) == Some(false) {
        return Ok(Some(String::from(
            "a path returns other than 32 bytes, not one int256",
        )));
    }
    let returns = word(pool, &bytes);
    // The most the path may still return, in the order-preserving unsigned form.
    let mut high = U256::MAX;
    // Whether the next query is the halfway one, after a raise.
    let mut halfway = false;
    loop {
        if let Some(reason) = stopped() {
            return Ok(Some(reason));
        }
        let low = best.map(|found| found.into_raw() ^ SIGN);
        let at_least = match low {
            None => U256::ZERO,
            Some(low) if low >= high => return Ok(None),
            Some(low) if halfway => {
                low + (high - low) / U256::from(2u8) + ((high - low) & U256::from(1u8))
            }
            Some(low) => low + U256::from(1u8),
        };
        halfway = false;
        let bound = pool.word(at_least ^ SIGN);
        let below = sorted(pool.slt(returns, bound));
        let reaches = sorted(pool.not(below));
        let condition = sorted(pool.and(has, reaches));
        match decide(pool, path, condition, None, asker)? {
            Decision::Fails { model, .. } => match replayed(pool, &model) {
                Some(value) if (value.into_raw() ^ SIGN) >= at_least => {
                    halfway = true;
                    *best = Some(value);
                }
                Some(value) => {
                    return Ok(Some(format!(
                        "a model's replay returns {value}, below the {} it was to reach",
                        I256::from_raw(at_least ^ SIGN)
                    )));
                }
                None => {
                    return Ok(Some(String::from(
                        "a model's replay doesn't return as its path does",
                    )));
                }
            },
            Decision::Holds => {
                if at_least == U256::ZERO {
                    return Ok(None);
                }
                high = at_least - U256::from(1u8);
            }
            Decision::Unknown { reason, .. } => return Ok(Some(reason)),
        }
    }
}

/// The word that 32 return bytes `bytes` make.
fn word(pool: &mut ExprPool, bytes: &[Byte]) -> ExprId {
    let mut word = byte_expr(pool, bytes.first().copied().unwrap_or(Byte::Concrete(0)));
    for &byte in bytes.iter().skip(1) {
        let next = byte_expr(pool, byte);
        word = sorted(pool.concat(word, next));
    }
    word
}

/// A sequence with the inputs of one call unknown, from the state before that call.
pub(crate) struct Ask<'a> {
    pub(crate) env: &'a Env,
    pub(crate) code: &'a [u8],
    pub(crate) preimages: &'a [Vec<u8>],
    /// The call as the sequence makes it now, its function and arguments.
    pub(crate) call: &'a Call,
    pub(crate) function: &'a Function,
    pub(crate) args: &'a [ArgValue<U256>],
    /// The most value it may be sent, zero if its function takes none.
    pub(crate) max_value: U256,
    /// The calls after it, the objective's last.
    pub(crate) rest: &'a [Call],
    /// What it must end above.
    pub(crate) above: I256,
    /// The time it may take in all, and a query of it.
    pub(crate) time: Duration,
    pub(crate) query_time: Duration,
}

/// The inputs of the unknown call that a model gives.
pub(crate) struct Inputs {
    pub(crate) args: Vec<ArgValue<U256>>,
    pub(crate) value: U256,
}

/// Searches the paths of `ask`'s sequence for inputs of its unknown call that end above
/// [`Ask::above`], each tried on `replayed`, which says what they end at. Its integer, tuple
/// and fixed-length array arguments and the value sent are unknown; the others stay as they
/// are, as an address picks whose state the calls touch. The paths are followed depth first, the
/// one the sequence runs now first, and one that reverts is dropped.
///
/// Nothing is proven: the calls stay the ones they are, and paths past [`PATHS`],
/// [`MACHINES`] and the time are left out.
pub(crate) fn raise_call(
    (index, artifact, options): (&Index, &Artifact, &Options),
    ask: &Ask<'_>,
    replayed: &mut dyn FnMut(&Inputs) -> Option<I256>,
) -> Result<(), SolverError> {
    let mut best = Some(ask.above);
    let deadline = Instant::now() + ask.time;
    let query_ms = u64::try_from(ask.query_time.as_millis()).unwrap_or(u64::MAX);
    let solver = options.solver.clone().with_time_limit_ms(query_ms);
    let host = Artifacts::new(index, &solver, &options.lengths, &options.env);
    let mut pool = ExprPool::new();
    seed_preimages(&mut pool, index, artifact);
    for preimage in ask.preimages {
        pool.keccak_bytes(preimage);
    }
    let Some((mut start, first, unknown)) = started(&mut pool, options, ask) else {
        return Ok(());
    };
    if !moved_on(&mut pool, &mut start, ask.call) {
        return Ok(());
    }
    let config = ouroboros_evm::Config {
        merge_diamonds: false,
        ..options.config
    };
    let late =
        || (Instant::now() >= deadline).then(|| format!("the search stopped after {:?}", ask.time));
    let mut pending = vec![(start, first, ask.rest)];
    while let Some((state, tx, rest)) = pending.pop() {
        if late().is_some() {
            break;
        }
        let mut followed = 0;
        let exploration =
            explore_tx_until(&mut pool, &state, &tx, &config, &host, &mut |_, paths| {
                followed += 1;
                paths.len() >= PATHS || followed > MACHINES || (followed > 1 && late().is_some())
            });
        let Some((next, rest)) = rest.split_first() else {
            for path in &exploration.paths {
                let asker = Asker {
                    solver: &solver,
                    ..options.asker()
                };
                raise(
                    &mut pool,
                    path,
                    &mut best,
                    (asker, &late),
                    &mut |pool, model| replayed(&unknown.under(pool, model)),
                )?;
            }
            continue;
        };
        // The last pushed is followed first.
        for path in exploration.paths.into_iter().rev() {
            if !matches!(path.outcome, Outcome::Halted(Halt::Stop | Halt::Return(_))) {
                continue;
            }
            let mut state = path.state;
            if !moved_on(&mut pool, &mut state, next) {
                continue;
            }
            let value = pool.word(next.value);
            if let Some(tx) = transaction(
                &mut pool,
                &mut state,
                next,
                value,
                Calldata::Concrete(next.calldata.clone()),
            ) {
                pending.push((state, tx, rest));
            }
        }
    }
    Ok(())
}

/// The unknown call's inputs as the engine names them.
struct Unknown {
    args: Vec<ArgValue<ExprId>>,
    value: ExprId,
}

impl Unknown {
    fn under(&self, pool: &ExprPool, model: &Model) -> Inputs {
        Inputs {
            args: self
                .args
                .iter()
                .map(|arg| arg.map(&mut |leaf| bv(pool, model, leaf)))
                .collect(),
            value: bv(pool, model, self.value),
        }
    }
}

/// The state before `ask`'s unknown call, the call, and its inputs, whose values now are the
/// state's witness. `None` for arguments with a length, which the engine would have to fix.
fn started(
    pool: &mut ExprPool,
    options: &Options,
    ask: &Ask<'_>,
) -> Option<(State, TxInput, Unknown)> {
    let mut calls = abi::calldata_named(pool, ask.function, &options.lengths, "raise_").ok()?;
    if !calls.lengths.is_empty() {
        return None;
    }
    let call = calls.calls.pop()?;
    let fixed: Vec<usize> = ask
        .args
        .iter()
        .enumerate()
        .filter(|(_, arg)| match arg {
            ArgValue::Scalar(Scalar::Address | Scalar::Bool | Scalar::FixedBytes(_), _) => true,
            // A nested one is left unknown whole.
            ArgValue::Scalar(Scalar::Uint(_) | Scalar::Int(_), _)
            | ArgValue::Bytes { .. }
            | ArgValue::Array { .. }
            | ArgValue::Tuple(_) => false,
        })
        .map(|(at, _)| at)
        .collect();
    let call = fix(pool, call, &fixed, ask.args);
    // A harness clamps its arguments in the test contract's own frame, where the engine reads
    // a clamp of one marked as an assumption that it is in range.
    if ask.call.to.unwrap_or(TEST_CONTRACT) == TEST_CONTRACT {
        abi::mark_numbers(pool, &call.args);
    }
    let mut now = Model::new();
    let mut guesses = Vec::new();
    for (arg, value) in call.args.iter().zip(ask.args) {
        let mut leaves = Vec::new();
        arg.value.map(&mut |leaf| leaves.push(leaf));
        let mut values = Vec::new();
        value.map(&mut |word| values.push(word));
        for (leaf, value) in leaves.into_iter().zip(values) {
            guesses.extend(guess(pool, leaf, value));
        }
    }
    let value = if ask.max_value.is_zero() {
        pool.word(U256::ZERO)
    } else {
        let value = pool.fresh_var("raise_value", Sort::BitVec(Width::WORD));
        guesses.extend(guess(pool, value, ask.call.value));
        value
    };
    for (var, value) in guesses {
        now.assign(pool, var, value).ok()?;
    }
    let mut state = State::new(pool, &Program::decode(ask.code), ask.env);
    state.set_witness(now);
    if !ask.max_value.is_zero() {
        let most = pool.word(ask.max_value);
        let over = sorted(pool.ult(most, value));
        let within = sorted(pool.not(over));
        state.assume(pool, within, &[]);
    }
    let calldata = Calldata::Bytes(call.calldata);
    let tx = transaction(pool, &mut state, ask.call, value, calldata)?;
    let args = call.args.into_iter().map(|arg| arg.value).collect();
    Some((state, tx, Unknown { args, value }))
}

/// The variable `leaf` is, if it is one, with `value` for it.
fn guess(pool: &ExprPool, leaf: ExprId, value: U256) -> Option<(VarId, Value)> {
    let (&Node::Var(var), Sort::BitVec(width)) = (pool.node(leaf), pool.sort(leaf)) else {
        return None;
    };
    Some((var, Value::Bv { value, width }))
}

/// Moves `state`'s block on by what `call` waits; false if the block can't hold that.
fn moved_on(pool: &mut ExprPool, state: &mut State, call: &Call) -> bool {
    if call.delay == (U256::ZERO, U256::ZERO) {
        return true;
    }
    let wait = (pool.word(call.delay.0), pool.word(call.delay.1));
    let fits = state.delay(pool, wait);
    if pool.bool_value(fits) == Some(false) {
        return false;
    }
    state.assume(pool, fits, &[]);
    true
}

/// `call` as the engine runs it, sent `value`, which `state` has moved from its sender, with
/// `calldata`. `None` if the engine can't follow the balances.
fn transaction(
    pool: &mut ExprPool,
    state: &mut State,
    call: &Call,
    value: ExprId,
    calldata: Calldata,
) -> Option<TxInput> {
    let address = call.to.unwrap_or(TEST_CONTRACT);
    let sent = pool.const_value(value);
    if sent != Some(U256::ZERO) {
        let sender = pool.word(U256::from_be_bytes(call.sender.into_word().0));
        state.send_value(pool, (sender, address), value, &[]).ok()?;
    }
    Some(TxInput {
        caller: Input::Concrete(call.sender),
        origin: Input::Concrete(call.sender),
        callvalue: sent.map_or(Input::Given(value), Input::Concrete),
        gasprice: U256::ZERO,
        to: To::Call { address, calldata },
    })
}
