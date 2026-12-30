//! `optimize…` tests (experimental), Echidna's optimization mode with a proof: a stateless
//! test named `optimize…` returns an `int256`, and the run searches for the inputs that make
//! it largest. Written as an implementation's result minus an exact specification's, it is
//! the largest error the implementation makes: rounding that favours a caller, a bound that
//! drifts.
//!
//! The search runs in three stages, each starting from the best value the one before found.
//! Draws as `--sample` makes them run on the concrete interpreter, then the fuzzer's
//! mutations and climbs of the best draw while they raise it. Then each path of the symbolic run that
//! returns is asked, by bisection, whether it can return more than the best value: a model
//! raises it, once a replay returns that much; `unsat` bounds the path. When every path is
//! bounded and no limit cut the exploration, the value is the test's largest, which no
//! fuzzer can say.

use std::slice;
use std::time::{Duration, Instant};

use alloy_primitives::{I256, U256};
use ouroboros_evm::{Calldata, Halt, Outcome, Path, State, Stuck, StuckReason, To};
use ouroboros_expr::{ExprPool, Model};
use ouroboros_smt::SolverError;

use super::sample::{Draws, shown};
use super::{
    Artifacts, Limit, Options, Test, Verdict, assumed, configure_replay, counterexample,
    explore_tx_until, from_sender, limits_text, ordered, raise, reentry_bounded, replay_inputs,
};
use crate::abi::{self, Arg};
use crate::progress;
use crate::replay::{self, Call, Replayer};

/// Draws, and then mutations, when `--sample` doesn't set how many.
const DRAWS: usize = 10_000;

/// Whether `function` is an `optimize…` test: it returns one `int256`, as a helper that only
/// shares the name seldom does, or is named `optimize_…`, so one of another type is an error
/// rather than passed over.
pub(super) fn is_optimize(function: &alloy_json_abi::Function) -> bool {
    function.name.starts_with("optimize_")
        || function.name.starts_with("optimize") && returns_value(function)
}

fn returns_value(function: &alloy_json_abi::Function) -> bool {
    matches!(&function.outputs[..], [output] if output.ty == "int256")
}

/// When the search started, its draws included, and how long it may run.
#[derive(Clone, Copy)]
struct Clock {
    started: Instant,
    limit: Duration,
}

impl Clock {
    fn over(self) -> bool {
        self.started.elapsed() >= self.limit
    }

    /// Why a search it ended proves nothing.
    fn reason(self) -> String {
        format!(
            "the search stopped at --optimize-time, {} s",
            self.limit.as_secs()
        )
    }
}

/// The largest value found so far, and the inputs that return it.
struct Best {
    value: I256,
    inputs: Vec<(String, String)>,
}

/// `optimize` test `test`'s verdict: the largest value it returns that the search found,
/// proven the largest when every path is bounded by it.
pub(super) fn optimize(
    pool: &mut ExprPool,
    test: &Test<'_>,
    starts: &[State],
    set_up_limits: &[Limit],
    options: &Options,
) -> Result<Verdict, SolverError> {
    if !returns_value(test.function) {
        return Ok(Verdict::Error(String::from(
            "an optimize test returns one int256, the value to make largest",
        )));
    }
    let started = Instant::now();
    let report = |what: &str| {
        if options.verbosity >= 1 {
            progress::event(&format!(
                "optimize: {what} at {:.2} s",
                started.elapsed().as_secs_f64()
            ));
        }
    };
    let mut best = concretely(test, options);
    if let Some(found) = &best {
        report(&format!("draws and mutations reach {}", found.value));
    }
    let host = &Artifacts::new(test.index, &options.solver, &options.lengths, &options.env)
        .with_fork(options.fork.as_ref())
        .with_harness(test.address, test.artifact);
    let calls = match abi::calldata(pool, test.function, &options.lengths) {
        Ok(calls) => calls,
        Err(error) => return Ok(Verdict::Error(error.to_string())),
    };
    // Why the value found isn't proven the largest, the first reason seen. One without
    // arguments is worth what calls before it make it, which only the fuzzer searches.
    let mut open = test.function.inputs.is_empty().then(|| {
        String::from("no calls were made after setUp(): `ouroboros fuzz` searches for them")
    });
    let mut error: Option<SolverError> = None;
    let clock = Clock {
        started,
        limit: options.optimize_time,
    };
    let mut limits = Vec::new();
    let mut stuck = Vec::new();
    let (mut returned, mut reverted) = (false, false);
    for (call, state) in calls
        .calls
        .iter()
        .flat_map(|call| starts.iter().map(move |state| (call, state)))
    {
        let tx = from_sender(To::Call {
            address: test.address,
            calldata: Calldata::Bytes(call.calldata.clone()),
        });
        let mut seen = 0;
        // Judges the paths ended since the last look, unless a query failed or time ran out,
        // which leaves the rest open.
        let mut judge = |pool: &mut ExprPool, paths: &[Path], open: &mut Option<String>| {
            while error.is_none()
                && let Some(path) = paths.get(seen)
            {
                if clock.over() {
                    open.get_or_insert_with(|| clock.reason());
                    break;
                }
                seen += 1;
                let Outcome::Halted(Halt::Return(_)) = &path.outcome else {
                    continue;
                };
                returned = true;
                let before = best.as_ref().map(|found| found.value);
                match raise(pool, test, path, &call.args, (options, clock), &mut best) {
                    Ok(None) => {}
                    Ok(Some(reason)) => {
                        open.get_or_insert(reason);
                    }
                    Err(failed) => error = Some(failed),
                }
                let after = best.as_ref().map(|found| found.value);
                if after != before
                    && let Some(value) = after
                {
                    report(&format!("path {seen} returns {value}"));
                }
            }
            error.is_some()
        };
        let exploration = explore_tx_until(
            pool,
            state,
            &tx,
            &options.config,
            host,
            // Asked with a path still to follow, so stopping here always cuts the exploration.
            &mut |pool, paths| {
                let failed = judge(pool, paths, &mut open);
                if clock.over() {
                    open.get_or_insert_with(|| clock.reason());
                }
                failed || clock.over()
            },
        );
        // The exploration asks only before each path it follows, so the last to end, the only
        // one of a test that never branches, is judged here.
        judge(pool, &exploration.paths, &mut open);
        if let Some(failed) = error {
            return Err(failed);
        }
        for path in &exploration.paths {
            reverted |= !matches!(path.outcome, Outcome::Stuck(_) | Outcome::AssumedAway);
            if let Outcome::Stuck(at @ Stuck { pc, reason }) = &path.outcome {
                if *reason == StuckReason::LoopBound {
                    limits.push(Limit::Loop(*pc));
                } else if *reason == StuckReason::HarnessReentry {
                    limits.push(Limit::HarnessReentry(*pc));
                } else {
                    stuck.push(at.clone());
                    open.get_or_insert_with(|| {
                        format!("a path is stuck at pc {}: {reason:?}", pc.get())
                    });
                }
            }
            if reentry_bounded(path, 0) {
                limits.push(Limit::Reentry(options.config.reentry_depth));
            }
            limits.extend(assumed(path, 0));
        }
    }
    limits.extend(set_up_limits.iter().cloned());
    limits.extend(
        calls
            .lengths
            .into_iter()
            .map(|(name, candidates)| Limit::Lengths(name, candidates)),
    );
    limits.extend(host.offered());
    let limits = ordered(limits);
    let cut = limits
        .iter()
        .any(|limit| matches!(limit, Limit::Loop(_) | Limit::HarnessReentry(_)));
    // Why finding no value doesn't show that none is returned. The other limits a verdict
    // names instead.
    let searched = open.is_none() && !cut;
    if !limits.is_empty() {
        open.get_or_insert_with(|| format!("the exploration was cut: {}", limits_text(&limits)));
    }
    Ok(match best {
        Some(Best { value, inputs }) => Verdict::Max {
            value,
            inputs,
            open,
        },
        None if returned => Verdict::Unknown {
            reason: open.unwrap_or_else(|| String::from("no returning path's value was found")),
            query: String::new(),
        },
        None if !stuck.is_empty() => Verdict::Stuck(stuck),
        None if !searched => Verdict::Unknown {
            reason: format!("no value was found; {}", open.unwrap_or_default()),
            query: String::new(),
        },
        None if reverted => Verdict::RevertAll { limits },
        None => Verdict::Vacuous { limits },
    })
}

/// The best value draws find, then changes of the best draw while they raise it, by turns the
/// fuzzer's mutations and a climb along one of its integers, each run on the concrete
/// interpreter; `None` if no draw returns or the test can't be drawn.
fn concretely(test: &Test<'_>, options: &Options) -> Option<Best> {
    let mut draws = Draws::new(test, options, "optimize")?;
    let budget = if options.sample > 0 {
        options.sample
    } else {
        DRAWS
    };
    let mut value = |replayer: &mut Replayer<'_>, call: &Call| {
        value_of(replayer.returned(slice::from_ref(call)).ok().flatten())
    };
    let mut best: Option<(I256, Vec<_>)> = None;
    for _ in 0..budget {
        let args = draws.draw();
        let call = draws.call(&args);
        if let Some(value) = value(&mut draws.replayer, &call)
            && best.as_ref().is_none_or(|(most, _)| value > *most)
        {
            best = Some((value, args));
        }
    }
    let (mut most, mut args) = best?;
    let mut calls = 0;
    while calls < budget {
        let mut next = args.clone();
        draws.mutate(&mut next);
        let call = draws.call(&next);
        if let Some(value) = value(&mut draws.replayer, &call)
            && value > most
        {
            (most, args) = (value, next);
        }
        calls += 1 + draws.climb(&mut args, &mut most, &mut value);
    }
    // As every value reported, confirmed by a replay of its own.
    let mut confirmed = draws.inputs.clone();
    confirmed.calls = vec![draws.call(&args)];
    let value = value_of(replay::returned(&confirmed).ok().flatten())?;
    Some(Best {
        value,
        inputs: shown(test.function, &args),
    })
}

/// The `int256` that return data `data` starts with, if it has one.
fn value_of(data: Option<Vec<u8>>) -> Option<I256> {
    let word = data?.get(..32).map(U256::from_be_slice)?;
    Some(I256::from_raw(word))
}

/// Raises `best` to the most `path` can return ([`raise::raise`]), with the inputs that do.
fn raise(
    pool: &mut ExprPool,
    test: &Test<'_>,
    path: &Path,
    args: &[Arg],
    (options, clock): (&Options, Clock),
    best: &mut Option<Best>,
) -> Result<Option<String>, SolverError> {
    let mut most = best.as_ref().map(|found| found.value);
    let stopped = || clock.over().then(|| clock.reason());
    raise::raise(
        pool,
        path,
        &mut most,
        (options.asker(), &stopped),
        &mut |pool, model| {
            let value = returns_under(pool, test, path, args, model, options)?;
            if best.as_ref().is_none_or(|found| value > found.value) {
                *best = Some(Best {
                    value,
                    inputs: counterexample(pool, model, args, path),
                });
            }
            Some(value)
        },
    )
}

/// What the test returns when replayed with `model`'s inputs for `path`.
fn returns_under(
    pool: &ExprPool,
    test: &Test<'_>,
    path: &Path,
    args: &[Arg],
    model: &Model,
    options: &Options,
) -> Option<I256> {
    let calls = vec![Call::test(abi::concrete_calldata(
        pool,
        model,
        test.function,
        args,
    ))];
    let mut inputs = replay_inputs(
        pool,
        model,
        path,
        test.artifact,
        test.index,
        &options.env,
        calls,
    );
    configure_replay(&mut inputs, test.artifact, test.index, options).ok()?;
    value_of(replay::returned(&inputs).ok().flatten())
}
