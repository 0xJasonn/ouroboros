//! `--sample N` (experimental): before a check test's symbolic run, the test runs on the
//! concrete interpreter with N argument draws, as the fuzzer draws a call's arguments from
//! its dictionary (the constants the deployed code can reach and what `setUp()` left in
//! storage, with their neighbours). A draw that fails the test is the verdict, confirmed
//! as any counterexample is, and no symbolic run follows; otherwise the symbolic run goes
//! on as without the flag.
//!
//! Draws are cheap where paths are not: a bug whose inputs fill a wide region, such as
//! yETH's first deposit, where any deposit far enough off the pool's weights mints
//! unbacked supply, takes the engine minutes of branch checks on each path through the
//! pool's logarithms, while a draw takes microseconds. It proves nothing, so a test it
//! doesn't fail is judged by the symbolic run alone.

use std::time::Instant;

use alloy_json_abi::Function;
use alloy_primitives::U256;
use ouroboros_concrete::input::{self, Domain, Rng};
use ouroboros_evm::abi::{self, ArgValue, Type};

use super::{Options, Test, Verdict, bare_inputs, configure_replay, replay, traced};
use crate::fuzz::dictionary;
use crate::progress;
use crate::replay::{Call, Inputs, Replayer};

/// The largest power of ten a call's magnitudes may reach: `10^77` is the largest below
/// `2^256`.
const MAX_POWER: usize = 77;

/// The draws' seed: the same draws every run, so the verdict is too.
const SEED: u64 = 0x5a3b_1e00;

/// A test's arguments drawn, and run on the concrete interpreter from the state `setUp()`
/// left.
struct Draws<'a> {
    /// The deployment the replayer ran, for a fresh replay to confirm a draw with.
    inputs: Inputs<'a>,
    replayer: Replayer<'a>,
    domain: Domain,
    types: Vec<Type>,
    selector: [u8; 4],
    rng: Rng,
}

impl<'a> Draws<'a> {
    /// `None` if `test` can't be drawn for or run concretely: an argument type with no ABI
    /// form, or a `setUp()` the interpreter can't run, which `-v` reports.
    fn new(test: &Test<'a>, options: &'a Options) -> Option<Self> {
        let types = types(test.function)?;
        let mut inputs = bare_inputs(test.artifact, test.index, &options.env);
        configure_replay(&mut inputs, test.artifact, test.index, options);
        let replayer = match Replayer::new(&inputs) {
            Ok(replayer) => replayer,
            Err(disagreement) => {
                if options.verbosity >= 1 {
                    progress::event(&format!(
                        "sample: the concrete interpreter can't set the test up: {disagreement}"
                    ));
                }
                return None;
            }
        };
        let world = replayer.world();
        let constants = dictionary::constants(world, test.index).unwrap_or_default();
        let domain = Domain {
            array_lengths: options.lengths.arrays.clone(),
            bytes_lengths: options.lengths.bytes.clone(),
            named: options.lengths.named.clone(),
            positional: options.lengths.positional.clone(),
            words: constants.words,
            strings: constants.strings,
            magnitudes: None,
            ..Domain::new(world.accounts.keys().copied().collect())
        };
        Some(Self {
            inputs,
            replayer,
            domain,
            types,
            selector: crate::abi::real_selector(test.function),
            rng: Rng::new(SEED),
        })
    }

    /// Arguments for one call: number arguments share a scale, a power of ten picked for
    /// the call.
    fn draw(&mut self) -> Vec<ArgValue<U256>> {
        self.domain.magnitudes = Some(self.rng.below(MAX_POWER + 1));
        self.types
            .iter()
            .map(|ty| input::draw(ty, &self.domain, &mut self.rng))
            .collect()
    }

    /// The call of the test with `args`.
    fn call(&self, args: &[ArgValue<U256>]) -> Call {
        Call::test(input::calldata(self.selector, args))
    }
}

/// A FAIL for a draw that fails `test` and replays failing the same way, in at most
/// `options.sample` draws, or `None`: none failed, or the test can't be drawn for or run
/// concretely.
pub(super) fn sample(test: &Test<'_>, options: &Options) -> Option<Verdict> {
    let mut draws = Draws::new(test, options)?;
    let started = Instant::now();
    let report = |what: &str| {
        if options.verbosity >= 1 {
            progress::event(&format!(
                "sample: {what} in {:.2} s",
                started.elapsed().as_secs_f64()
            ));
        }
    };
    for draw in 1..=options.sample {
        let args = draws.draw();
        let call = draws.call(&args);
        let Ok(Some(failure)) = draws.replayer.check(&call, &options.panic_codes) else {
            continue;
        };
        // The same confirmation a model's counterexample gets: a fresh replay, which also
        // runs the replay hook and gives the traces.
        let mut confirmed = draws.inputs.clone();
        confirmed.calls = vec![call];
        let Ok(traced_calls) = replay(options, confirmed, failure) else {
            continue;
        };
        report(&format!("draw {draw} of {} fails", options.sample));
        return Some(Verdict::Fail {
            counterexample: traced(shown(test.function, &args), traced_calls),
        });
    }
    report(&format!("none of {} draws fails", options.sample));
    None
}

/// `args`, `function`'s arguments, by name and as Solidity would write them.
fn shown(function: &Function, args: &[ArgValue<U256>]) -> Vec<(String, String)> {
    function
        .inputs
        .iter()
        .enumerate()
        .zip(args)
        .map(|((index, param), value)| {
            let name = if param.name.is_empty() {
                format!("arg{index}")
            } else {
                param.name.clone()
            };
            (name, abi::show(value))
        })
        .collect()
}

/// The ABI types of `function`'s arguments, if each has one.
fn types(function: &Function) -> Option<Vec<Type>> {
    function
        .inputs
        .iter()
        .map(|param| Type::of(param).ok())
        .collect()
}
