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

use std::ops::ControlFlow;
use std::time::Instant;

use alloy_json_abi::Function;
use alloy_primitives::{I256, U256};
use ouroboros_concrete::Recorder;
use ouroboros_concrete::input::{self, Domain, Rng};
use ouroboros_evm::abi::{self, ArgValue, Scalar, Type};

use super::{Options, Test, Verdict, bare_inputs, configure_replay, replay, traced};
use crate::fuzz::{climb, dictionary};
use crate::progress;
use crate::replay::{Call, Disagreement, Inputs, Replayer};

/// The largest power of ten a call's magnitudes may reach: `10^77` is the largest below
/// `2^256`.
const MAX_POWER: usize = 77;

/// The draws' seed: the same draws every run, so the verdict is too.
const SEED: u64 = 0x5a3b_1e00;

/// A test's arguments drawn, and run on the concrete interpreter from the state `setUp()`
/// left.
pub(super) struct Draws<'a, R: Recorder = ()> {
    /// The deployment the replayer ran, for a fresh replay to confirm a draw with.
    pub(super) inputs: Inputs<'a>,
    pub(super) replayer: Replayer<'a, R>,
    domain: Domain,
    types: Vec<Type>,
    selector: [u8; 4],
    rng: Rng,
}

impl<'a> Draws<'a> {
    /// `None` if `test` can't be drawn for or run concretely: an argument type with no ABI
    /// form, or a `setUp()` the interpreter can't run, which `-v` reports under `mode`.
    pub(super) fn new(test: &Test<'a>, options: &'a Options, mode: &str) -> Option<Self> {
        Self::with(test, options, mode, ())
    }
}

impl<'a, R: Recorder> Draws<'a, R> {
    /// [`Draws::new`], with `rec` recording the runs.
    pub(super) fn with(test: &Test<'a>, options: &'a Options, mode: &str, rec: R) -> Option<Self> {
        let types = types(test.function)?;
        let mut inputs = bare_inputs(test.artifact, test.index, &options.env);
        inputs.created = Some(Vec::new());
        let configured = configure_replay(&mut inputs, test.artifact, test.index, options)
            .map_err(Disagreement::Setup);
        let replayer = match configured.and_then(|()| Replayer::with(&inputs, rec)) {
            Ok(replayer) => replayer,
            Err(disagreement) => {
                if options.verbosity >= 1 {
                    progress::event(&format!(
                        "{mode}: the concrete interpreter can't set the test up: {disagreement}"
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
    pub(super) fn draw(&mut self) -> Vec<ArgValue<U256>> {
        self.domain.magnitudes = Some(self.rng.below(MAX_POWER + 1));
        self.types
            .iter()
            .map(|ty| input::draw(ty, &self.domain, &mut self.rng))
            .collect()
    }

    /// `args` with one small change, as the fuzzer mutates a call.
    pub(super) fn mutate(&mut self, args: &mut [ArgValue<U256>]) {
        input::mutate_call(args, &self.types, &self.domain, &mut self.rng);
    }

    /// `args` with one of its integers moved by steps while that raises what the test
    /// returns, by `value`, from `most` on, as the fuzzer's climbs move an amount
    /// ([`climb::ascend`]): the arguments and what they return, and how many calls it took.
    pub(super) fn climb(
        &mut self,
        args: &mut Vec<ArgValue<U256>>,
        most: &mut I256,
        value: &mut dyn FnMut(&mut Replayer<'a, R>, &Call) -> Option<I256>,
    ) -> usize {
        let integers: Vec<(usize, Scalar, U256)> = input::leaves(args)
            .into_iter()
            .enumerate()
            .filter_map(|(at, (scalar, word))| match scalar? {
                scalar @ (Scalar::Uint(_) | Scalar::Int(_)) => Some((at, scalar, word)),
                Scalar::Bool | Scalar::Address | Scalar::FixedBytes(_) => None,
            })
            .collect();
        let Some(&(leaf, scalar, mut word)) = integers.get(self.rng.below(integers.len())) else {
            return 0;
        };
        let start = (
            climb::first_size(&mut self.rng, word, word.bit_len().max(1)),
            self.rng.one_in(2),
        );
        let mut calls = 0;
        climb::ascend(start, *most, &mut |size, up, at| {
            let next = climb::moved(word, scalar, size, up);
            let trial = input::set_leaf(args, leaf, next);
            calls += 1;
            let call = Call::test(input::calldata(self.selector, &trial));
            let found = value(&mut self.replayer, &call).filter(|&found| found > at);
            if let Some(found) = found {
                (*args, *most, word) = (trial, found, next);
            }
            ControlFlow::Continue(found)
        });
        calls
    }

    /// The call of the test with `args`.
    pub(super) fn call(&self, args: &[ArgValue<U256>]) -> Call {
        Call::test(input::calldata(self.selector, args))
    }
}

/// A FAIL for a draw that fails `test` and replays failing the same way, in at most
/// `options.sample` draws, or `None`: none failed, or the test can't be drawn for or run
/// concretely.
pub(super) fn sample(test: &Test<'_>, options: &Options) -> Option<Verdict> {
    let mut draws = Draws::new(test, options, "sample")?;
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
pub(super) fn shown(function: &Function, args: &[ArgValue<U256>]) -> Vec<(String, String)> {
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
