//! `rounding…` tests (experimental): a stateless test named `rounding…` returns a number the
//! code computed, and the run measures how far it is from the exact value the same
//! arithmetic gives without its rounding ([`crate::shadow`]). No specification is written:
//! the code's own formula is the specification, and its rounding the error. The verdict is
//! the largest error found each way, the returned value above the exact one and below it,
//! with the inputs: which way a pool rounds, and by how much, is what a rounding bug is.
//!
//! The search runs on the concrete interpreter: draws as `--sample` makes them, then the
//! fuzzer's mutations of each way's most extreme draw while they make it more extreme.

use std::slice;
use std::time::Instant;

use alloy_primitives::{I256, U256};
use ouroboros_arith::Rat;
use ouroboros_evm::abi::ArgValue;

use super::sample::{Draws, shown};
use super::{Options, Rounded, Test, Verdict};
use crate::progress;
use crate::shadow::ShadowRecorder;

/// Draws, and then mutations each way, when `--sample` doesn't set how many.
const DRAWS: usize = 10_000;

/// The digits after the point an error shows.
const DIGITS: usize = 18;

/// Whether `function` is a `rounding…` test: it returns one integer, or is named `rounding_…`,
/// so one of another type is an error rather than passed over.
pub(super) fn is_rounding(function: &alloy_json_abi::Function) -> bool {
    function.name.starts_with("rounding_")
        || function.name.starts_with("rounding") && returns_signed(function).is_some()
}

/// Whether the one integer `function` returns is signed; `None` if it returns anything else.
fn returns_signed(function: &alloy_json_abi::Function) -> Option<bool> {
    match &function.outputs[..] {
        [output] if output.ty.contains('[') => None,
        [output] if output.ty.starts_with("uint") => Some(false),
        [output] if output.ty.starts_with("int") => Some(true),
        _ => None,
    }
}

/// One way's most extreme error so far: the returned value minus the exact one, the
/// returned value, and the arguments.
struct Extreme {
    error: Rat,
    returned: U256,
    args: Vec<ArgValue<U256>>,
}

/// `rounding` test `test`'s verdict: the largest error found each way, or `UNKNOWN` if no draw
/// returns.
pub(super) fn rounding(test: &Test<'_>, options: &Options) -> Verdict {
    let Some(signed) = returns_signed(test.function) else {
        return Verdict::Error(String::from(
            "a rounding test returns one number, the value to measure",
        ));
    };
    let Some(mut draws) = Draws::with(test, options, "rounding", ShadowRecorder::default()) else {
        return Verdict::Error(String::from(
            "the concrete interpreter can't run the test: its arguments have no ABI form, \
             or setUp() doesn't run (-v says why)",
        ));
    };
    let started = Instant::now();
    let budget = if options.sample > 0 {
        options.sample
    } else {
        DRAWS
    };
    let (mut above, mut below): (Option<Extreme>, Option<Extreme>) = (None, None);
    let mut returned = false;
    for _ in 0..budget {
        let args = draws.draw();
        if let Some(measured) = measure(&mut draws, args) {
            returned = true;
            keep(&mut above, &mut below, measured);
        }
    }
    if !returned {
        return Verdict::Unknown {
            reason: format!("no value was found; none of {budget} draws of the arguments returned"),
            query: String::new(),
        };
    }
    for upward in [true, false] {
        for _ in 0..budget {
            let side = if upward { &above } else { &below };
            let Some(from) = side else {
                break;
            };
            let mut args = from.args.clone();
            draws.mutate(&mut args);
            if let Some(measured) = measure(&mut draws, args) {
                keep(&mut above, &mut below, measured);
            }
        }
    }
    if options.verbosity >= 1 {
        progress::event(&format!(
            "rounding: {} draws and mutations each way in {:.2} s; the shadow lost step with \
             the stack {} times",
            budget,
            started.elapsed().as_secs_f64(),
            draws.replayer.recorder_mut().lost
        ));
    }
    let rounded = |extreme: Extreme| Rounded {
        error: decimal(&extreme.error),
        returned: if signed {
            I256::from_raw(extreme.returned).to_string()
        } else {
            extreme.returned.to_string()
        },
        exact: decimal(&(&number(extreme.returned, signed) - &extreme.error)),
        inputs: shown(test.function, &extreme.args),
    };
    Verdict::Rounding {
        above: above.map(rounded),
        below: below.map(rounded),
    }
}

/// The test's error with `args`: what it returns minus the exact value, as the shadow
/// measures it; `None` if it doesn't return a word.
fn measure(draws: &mut Draws<'_, ShadowRecorder>, args: Vec<ArgValue<U256>>) -> Option<Extreme> {
    let call = draws.call(&args);
    draws.replayer.recorder_mut().reset();
    let data = draws
        .replayer
        .returned(slice::from_ref(&call))
        .ok()
        .flatten()?;
    let returned = U256::from_be_slice(data.get(..32)?);
    let error = draws
        .replayer
        .recorder_mut()
        .returned_error(0)
        .map_or_else(Rat::default, |error| -error);
    Some(Extreme {
        error,
        returned,
        args,
    })
}

/// Keeps `measured` as the most extreme error above or below if it is.
fn keep(above: &mut Option<Extreme>, below: &mut Option<Extreme>, measured: Extreme) {
    if measured.error.is_positive() {
        if above
            .as_ref()
            .is_none_or(|most| measured.error > most.error)
        {
            *above = Some(measured);
        }
    } else if measured.error.is_negative()
        && below
            .as_ref()
            .is_none_or(|most| measured.error < most.error)
    {
        *below = Some(measured);
    }
}

/// `word` as the number its type makes it.
fn number(word: U256, signed: bool) -> Rat {
    let unsigned = Rat::from_u256(&word);
    if signed && word.bit(255) {
        &unsigned - &Rat::pow2(256)
    } else {
        unsigned
    }
}

/// `value` in decimal, to [`DIGITS`] places without trailing zeros, and `…` if it goes
/// on past them.
fn decimal(value: &Rat) -> String {
    let sign = if value.is_negative() { "-" } else { "" };
    let magnitude = value.abs();
    let whole = magnitude.floor();
    let scale = Rat::from_u256(&U256::from(10u8).pow(U256::from(DIGITS)));
    let scaled = &(&magnitude - &whole) * &scale;
    let fraction = scaled.floor();
    let more = if scaled == fraction { "" } else { "…" };
    let digits = format!("{:0>DIGITS$}", fraction.to_string());
    let digits = digits.trim_end_matches('0');
    if digits.is_empty() {
        format!("{sign}{whole}{more}")
    } else {
        format!("{sign}{whole}.{digits}{more}")
    }
}
