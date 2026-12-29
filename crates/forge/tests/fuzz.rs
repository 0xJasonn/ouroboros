//! The snapshot fuzzer (`ouroboros_forge::fuzz::run`) on the forge fixtures: the verdicts the
//! fixtures' comments give, and on every invariant fixture, no failure the replay disagrees
//! with.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use alloy_primitives::{Address, B256, I256, U256, address};
use ouroboros_concrete::input;
use ouroboros_evm::abi::{ArgValue, Scalar};
use ouroboros_evm::forge_env::{LIBRARY_DEPLOYER, SENDER, TEST_CONTRACT};
use ouroboros_expr::Width;
use ouroboros_forge::chimera;
use ouroboros_forge::fuzz::domains::{Footprint, Probe, with_probe};
use ouroboros_forge::fuzz::{self, Settings};
use ouroboros_forge::repro::Ending;
use ouroboros_forge::runner::domain::{Budget, Keyed, Label};
use ouroboros_forge::runner::{self, Options, Verdict};
use ouroboros_fork::{BlockEnv, Fork, Remote};

use common::build_fixture;

mod common;

/// Domains whose answers the campaign waits for at the next chain, so a run repeats.
fn answered_at_once() -> fuzz::Domains {
    fuzz::Domains {
        wait: true,
        ..fuzz::Domains::default()
    }
}

const SETTINGS: Settings = Settings {
    calls: 500,
    seed: 1,
    max_states: 1000,
    shrink_limit: 5000,
    max_chain: fuzz::MAX_CHAIN,
    timeout: None,
    max_tree_bytes: usize::MAX,
    unblock: 20,
    symbolic_worker: false,
    domains: None,
    jobs: 1,
};

/// Settings for a test of what becomes of many chains: in few calls on a small contract, long
/// ones leave a handful.
const SHORT_CHAINS: Settings = Settings {
    max_chain: 5,
    ..SETTINGS
};

/// Each invariant's verdict in the fixture's contract `contract`, by name.
fn verdicts(
    index: &ouroboros_forge::artifacts::Index,
    options: &Options,
    contract: &str,
) -> BTreeMap<String, Verdict> {
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    fuzz::run(artifact, index, options, SETTINGS)
        .results
        .into_iter()
        .map(|result| (result.signature, result.verdict))
        .collect()
}

/// A FAIL's calls, as counterexample lines: those before the invariant, or up to the target
/// call that failed. It panics on any other verdict, or on a counterexample that ends with
/// neither.
fn calls(verdict: &Verdict) -> Vec<&str> {
    let Verdict::Fail { counterexample } = verdict else {
        panic!("{verdict:?}");
    };
    let Some(((end, _), before)) = counterexample.split_last() else {
        panic!("{verdict:?}");
    };
    assert!(end == "then" || end == "failed", "{verdict:?}");
    before
        .iter()
        .enumerate()
        .map(|(index, (name, line))| {
            assert_eq!(*name, format!("call {index}"));
            line.as_str()
        })
        .collect()
}

#[test]
fn the_fuzzer_breaks_invariants_from_setup_and_after_calls_and_keeps_the_rest() {
    let (root, index) = build_fixture("basic", "fuzz_basic");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let deep = verdicts(&index, &options, "InvDeepTest");
    let steps = calls(&deep["invariant_below_two()"]);
    assert_eq!(steps.len(), 2, "{steps:?}");
    assert!(
        steps
            .iter()
            .all(|call| call.starts_with("InvStages.step()")),
        "{steps:?}"
    );
    let set_up = verdicts(&index, &options, "InvSetUpTest");
    assert_eq!(
        set_up["invariant_x_is_zero()"],
        Verdict::Fail {
            counterexample: vec![(String::from("then"), String::from("invariant_x_is_zero()"))]
        }
    );
    // A Panic(0x11) fails only the invariant whose panic codes count it.
    let overflowing = verdicts(&index, &options, "InvOverflowingInvariantTest");
    assert!(
        matches!(
            overflowing["invariant_overflows()"],
            Verdict::NoFailure { states: 1..=3, .. }
        ),
        "{overflowing:?}"
    );
    assert_eq!(
        calls(&overflowing["invariant_overflow_is_a_failure()"]).len(),
        2
    );
    // The ds-test flag an invariant sets fails it; the writes a check makes are undone.
    let flagging = verdicts(&index, &options, "InvFlaggingInvariantTest");
    assert_eq!(calls(&flagging["invariant_flagged()"]).len(), 1);
    let undone = verdicts(&index, &options, "InvUndoneCheckTest");
    assert!(
        matches!(
            undone["invariant_checks_are_undone()"],
            Verdict::NoFailure { states: 1..=3, .. }
        ),
        "{undone:?}"
    );
    // A counter: step() runs the same path from every state after the first, so no state
    // past one step adds coverage; the four steps come from chains.
    let counter = verdicts(&index, &options, "InvConcreteFirstTest");
    let steps = calls(&counter["invariant_countBelowFour()"])
        .into_iter()
        .filter(|line| line.contains(".step()"))
        .count();
    assert_eq!(steps, 4, "{counter:?}");
    // A harness the getters rule out gives each invariant its reason.
    let interfaces = verdicts(&index, &options, "InvInterfacesTest");
    assert_eq!(
        interfaces["invariant_true()"],
        Verdict::Error(String::from("targetInterfaces() isn't supported"))
    );
    // An invariant that reverts holds. Every step() runs the same path and changes the
    // slot the first one changed, so beside setUp's state only the first step()'s and the
    // last of its chain are kept, not one per call.
    let reverting = verdicts(&index, &options, "InvRevertingInvariantTest");
    assert!(
        matches!(
            reverting["invariant_reverts_after_a_step()"],
            Verdict::NoFailure {
                states: 1..=3,
                seed: 1,
                ..
            }
        ),
        "{reverting:?}"
    );
}

/// Every fixture contract with invariants fuzzes to verdicts the replay agrees with: no
/// REPLAY MISMATCH, and an error only where the setup or a cheat stops the concrete side.
#[test]
fn every_fixture_failure_the_fuzzer_finds_replays() {
    let (mut fails, mut held, mut raised) = (0, 0, 0);
    let (mut errors, mut mismatches) = (Vec::new(), Vec::new());
    for fixture in ["basic", "cancun", "chimera"] {
        let (root, index) = build_fixture(fixture, &format!("fuzz_all_{fixture}"));
        let mut options = Options::default();
        ouroboros_forge::settings::load(&root, &mut options).unwrap();
        for artifact in index.artifacts() {
            for result in fuzz::run(artifact, &index, &options, SETTINGS).results {
                let (invariant, verdict) = (result.signature, result.verdict);
                match verdict {
                    Verdict::Fail { .. } => {
                        fails += 1;
                        eprintln!(
                            "FAIL {}.{invariant} after {}",
                            artifact.name,
                            calls(&verdict).len()
                        );
                    }
                    Verdict::NoFailure { .. } => held += 1,
                    // An objective's value, which a fresh deployment returned again, or that it
                    // returned none.
                    Verdict::Max { .. } => raised += 1,
                    Verdict::Unknown { reason, .. } if reason.starts_with("no value was found") => {
                        raised += 1;
                    }
                    Verdict::Error(error) => {
                        errors.push(format!("{}.{invariant}: {error}", artifact.name));
                    }
                    Verdict::ReplayMismatch {
                        counterexample,
                        reason,
                    } => {
                        mismatches.push(format!(
                            "{}.{invariant}: {reason}, {counterexample:?}",
                            artifact.name
                        ));
                    }
                    other @ (Verdict::Pass { .. }
                    | Verdict::Unknown { .. }
                    | Verdict::Stuck(_)
                    | Verdict::Bounded { .. }
                    | Verdict::RevertAll { .. }
                    | Verdict::Vacuous { .. }
                    | Verdict::NotFound { .. }
                    | Verdict::Rounding { .. }) => panic!("{invariant}: the fuzzer gave {other:?}"),
                }
            }
        }
    }
    eprintln!("{fails} fail, {held} hold, {raised} raised, errors {errors:#?}");
    assert!(mismatches.is_empty(), "{mismatches:#?}");
    assert!(fails > 0 && held > 0 && raised > 0);
}

/// Calls in a chain that isn't kept leave the tree: the tree a chain starts on holds what the
/// one before started on, plus that chain's states if it was kept, less the states evicted
/// after it.
#[test]
fn a_chain_not_kept_leaves_no_states_behind() {
    let settings = Settings {
        max_states: 12,
        calls: 3000,
        ..SHORT_CHAINS
    };
    let (verdict, events) = diagnosed("fuzz_few_states", settings);
    assert!(
        matches!(
            verdict,
            Verdict::NoFailure { calls: 3000, .. } | Verdict::Fail { .. }
        ),
        "{verdict:?}"
    );
    let mut before: Option<(usize, bool, usize)> = None;
    let mut evicted = 0;
    let mut not_kept = 0;
    for event in &events {
        match event[0].as_str() {
            "tree-chain" => {
                let (kept, made, len) = (event[1] == "true", field(event, 3), field(event, 4));
                let start = len - made;
                if let Some((was, was_kept, was_made)) = before {
                    let after = if was_kept { was + was_made } else { was };
                    assert_eq!(start, after - evicted, "{event:?}");
                }
                not_kept += usize::from(!kept && made > 0);
                before = Some((start, kept, made));
                evicted = 0;
            }
            "tree-evict" => evicted += field(event, 2),
            _ => {}
        }
    }
    assert!(not_kept > 0, "no chain with states was dropped");
}

/// The test's lengths, named, in order or as the `bytes` default, are the ones the fuzzer
/// favours: `InvDynamicHandlerTest` fails only on `put` data of length 7, found in 12 to 21
/// of 100 seeds with the defaults (2026-11-13) and on every seed here.
#[test]
fn the_tests_own_lengths_are_favoured() {
    let (root, index) = build_fixture("basic", "fuzz_lengths");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvDynamicHandlerTest")
        .unwrap();
    let found = |options: &Options| {
        (1..=10)
            .filter(|&seed| {
                let settings = Settings { seed, ..SETTINGS };
                matches!(
                    fuzz::run(artifact, &index, options, settings).results[0].verdict,
                    Verdict::Fail { .. }
                )
            })
            .count()
    };
    let mut named = options.clone();
    named.lengths.named.insert(String::from("data"), vec![7]);
    let mut in_order = options.clone();
    in_order.lengths.positional = vec![7];
    let mut default = options.clone();
    default.lengths.bytes = vec![7];
    assert_eq!(
        (found(&named), found(&in_order), found(&default)),
        (10, 10, 10)
    );
}

/// A seed and budget give the same results, counterexamples and state counts included, run
/// after run; another seed gives others somewhere.
#[test]
fn the_same_seed_gives_the_same_results() {
    let (root, index) = build_fixture("basic", "fuzz_seeds");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let all = |seed| {
        let settings = Settings { seed, ..SETTINGS };
        index
            .artifacts()
            .iter()
            .flat_map(|artifact| fuzz::run(artifact, &index, &options, settings).results)
            .collect::<Vec<_>>()
    };
    let first = all(3);
    assert!(first.len() > 100, "{}", first.len());
    assert_eq!(first, all(3));
    assert_ne!(first, all(4));
}

/// The `value=` a counterexample line sends, 0 if none.
fn sent_value(step: &str) -> U256 {
    step.split(' ')
        .find_map(|field| field.strip_prefix("value="))
        .map_or(U256::ZERO, |value| value.parse().unwrap())
}

/// A payable target is sent from 0 to what its sender holds (2^96 - 1 wei for each default
/// sender), so two senders' values fill the jar past one balance; `plain` is sent none.
#[test]
fn payable_targets_are_sent_what_their_senders_hold_at_most() {
    let (root, index) = build_fixture("basic", "fuzz_payable");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    // Seed 4 sends one sender's whole balance; shrinking halves the other call's value, since
    // the two still overfill one balance. (Some seeds' shrinking stops at three calls, two of
    // which sum to exactly one balance.)
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PayableTwiceTest")
        .unwrap();
    let results = fuzz::run(
        artifact,
        &index,
        &options,
        Settings {
            seed: 4,
            ..SETTINGS
        },
    )
    .results;
    let steps = calls(&results[0].verdict);
    let held = U256::from(u128::MAX >> 32);
    let sent: Vec<U256> = steps
        .iter()
        .map(|step| {
            let value = sent_value(step);
            assert!(
                !(step.starts_with("Jar.plain(") && value > U256::ZERO),
                "{step}"
            );
            value
        })
        .collect();
    assert!(sent.iter().all(|&value| value <= held), "{steps:?}");
    assert!(sent.iter().sum::<U256>() > held, "{steps:?}");
    // Shrunk to the two calls it needs.
    assert_eq!(steps.len(), 2, "{steps:?}");
    let whole = sent.iter().filter(|&&value| value == held).count();
    assert_eq!(whole, 1, "{steps:?}");
}

/// A payable call's value is sometimes a dictionary word: pay() needs exactly a constant of
/// its code, which neither an edge nor a random amount hits.
#[test]
fn a_payable_call_is_sent_a_constant_of_the_code() {
    let (root, index) = build_fixture("basic", "fuzz_payable");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let verdicts = verdicts(&index, &options, "ValueConstantTest");
    let steps = calls(&verdicts["invariant_never_paid()"]);
    assert_eq!(steps.len(), 1, "{steps:?}");
    assert!(steps[0].starts_with("Till.pay()"), "{steps:?}");
    assert_eq!(
        sent_value(steps[0]),
        U256::from(31_337_000_123u64),
        "{steps:?}"
    );
}

/// A payable call's value is sometimes one of its arguments: deposit(amount) needs
/// `msg.value == amount` with amount at least 1024.
#[test]
fn a_payable_call_is_sent_one_of_its_arguments() {
    let (root, index) = build_fixture("basic", "fuzz_payable");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let verdicts = verdicts(&index, &options, "ValueArgumentTest");
    let steps = calls(&verdicts["invariant_never_matched()"]);
    assert_eq!(steps.len(), 1, "{steps:?}");
    let amount: U256 = steps[0]
        .strip_prefix("Escrow.deposit(")
        .and_then(|rest| rest.split(')').next())
        .unwrap_or_else(|| panic!("{steps:?}"))
        .parse()
        .unwrap();
    assert!(amount >= U256::from(1024u16), "{steps:?}");
    assert_eq!(sent_value(steps[0]), amount, "{steps:?}");
}

/// A counterexample is shrunk: calls dropped, arguments made smaller, no value sent and no
/// wait unless the failure needs them, each step replayed. raise(x) fails for any x above
/// 1000, so halving stops between 1001 and 2001; sent value and waits are dropped.
#[test]
fn a_counterexample_is_shrunk_to_what_its_failure_needs() {
    let (root, index) = build_fixture("basic", "fuzz_shrink");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    options.delays = Some(chimera::Delays {
        time: 604_800,
        blocks: 60_480,
        link: chimera::DelayLink::Independent,
    });
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ShrinkTest")
        .unwrap();
    for seed in 1..=4 {
        let results = fuzz::run(artifact, &index, &options, Settings { seed, ..SETTINGS }).results;
        let [result] = results.as_slice() else {
            panic!("{results:?}");
        };
        let [only] = calls(&result.verdict)[..] else {
            panic!("seed {seed}: {:?}", result.verdict);
        };
        let (shown, rest) = only
            .strip_prefix("Flag.raise(")
            .and_then(|rest| rest.split_once(") sender="))
            .unwrap_or_else(|| panic!("seed {seed}: {only}"));
        let x: u64 = shown.parse().unwrap();
        assert!((1001..=2001).contains(&x), "seed {seed}: {only}");
        assert!(
            !rest.contains("time=") && !rest.contains("block="),
            "seed {seed}: {only}"
        );
    }
    // Without shrinking, the same seeds show what they ran into first.
    let unshrunk = (1..=4).any(|seed| {
        let settings = Settings {
            seed,
            shrink_limit: 0,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let steps = calls(&results[0].verdict);
        steps.len() > 1
            || steps.iter().any(|step| {
                ["time=", "block=", "value="]
                    .iter()
                    .any(|field| step.contains(field))
            })
    });
    assert!(unshrunk);
}

/// The value and calls of each objective of the fixture's `contract` with `settings`, by
/// name. It panics on a check that isn't an objective's largest value.
fn largest(
    index: &ouroboros_forge::artifacts::Index,
    options: &Options,
    contract: &str,
    settings: Settings,
) -> BTreeMap<String, (I256, Vec<String>)> {
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    fuzz::run(artifact, index, options, settings)
        .results
        .into_iter()
        .map(|result| {
            let Verdict::Max {
                value,
                inputs,
                open: Some(open),
            } = result.verdict
            else {
                panic!("{}: {:?}", result.signature, result.verdict);
            };
            assert!(open.starts_with("a search of "), "{open}");
            let ((end, _), before) = inputs.split_last().unwrap();
            assert_eq!(end, "then");
            // The repro makes the calls shown and ends on the value.
            let repro = result.repro.unwrap();
            assert_eq!(repro.calls.len(), before.len());
            assert!(
                matches!(repro.ending, Ending::Objective { value: ends, .. } if ends == value),
                "{:?}",
                repro.ending
            );
            let calls = before.iter().map(|(_, call)| call.clone()).collect();
            (result.signature, (value, calls))
        })
        .collect()
}

fn ether(amount: u64) -> I256 {
    I256::try_from(amount).unwrap() * I256::try_from(1_000_000_000_000_000_000_u64).unwrap()
}

/// A call that moves only the clock, or sets only a mock or the base fee, leaves the next call something new,
/// so its state is kept: no other call gets here, as the fuzzer waits before none.
#[test]
fn a_call_that_changes_only_the_cheats_state_is_kept() {
    let (_, index) = build_fixture("basic", "handler_cheats");
    let options = Options::default();
    for contract in ["HandlerWarpTest", "HandlerMockTest", "HandlerFeeTest"] {
        let artifact = (index.artifacts().iter())
            .find(|artifact| artifact.name == contract)
            .unwrap();
        let results = fuzz::run(artifact, &index, &options, SETTINGS).results;
        assert!(
            matches!(&results[..], [result] if matches!(result.verdict, Verdict::Fail { .. })),
            "{contract}: {results:?}"
        );
    }
    let found = largest(&index, &options, "HandlerWarpObjectiveTest", SETTINGS);
    let (time, _) = &found["optimize_time()"];
    assert!(*time >= I256::try_from(5 * 86_400).unwrap(), "{found:?}");
}

/// `afterInvariant()` is checked as the invariants are, with a result of its own.
#[test]
fn an_after_invariant_is_fuzzed_beside_the_invariants() {
    let (_, index) = build_fixture("basic", "after_invariant");
    let artifact = (index.artifacts().iter())
        .find(|artifact| artifact.name == "InvAfterInvariantTest")
        .unwrap();
    let ran = fuzz::run(artifact, &index, &Options::default(), SETTINGS);
    let [invariant, after] = &ran.results[..] else {
        panic!("{:?}", ran.results);
    };
    assert_eq!(after.signature, "afterInvariant()");
    assert!(
        matches!(invariant.verdict, Verdict::NoFailure { .. }),
        "{invariant:?}"
    );
    assert_eq!(calls(&after.verdict).len(), 2, "{after:?}");
    assert!(after.repro.is_some());
}

/// `afterInvariant()` isn't checked before a call, nor its failure shrunk to none, where one
/// that needs a call would fail though no run of forge's gets there.
#[test]
fn an_after_invariant_fails_only_after_a_call() {
    let (_, index) = build_fixture("basic", "after_invariant_called");
    let run = |contract| {
        let artifact = (index.artifacts().iter())
            .find(|artifact| artifact.name == contract)
            .unwrap();
        let ran = fuzz::run(artifact, &index, &Options::default(), SETTINGS);
        let after = ran.results.into_iter().next_back().unwrap();
        assert_eq!(after.signature, "afterInvariant()");
        after
    };
    let called = run("InvAfterInvariantCalledTest");
    assert!(
        matches!(called.verdict, Verdict::NoFailure { .. }),
        "{called:?}"
    );
    let never = run("InvAfterInvariantNeverTest");
    assert_eq!(calls(&never.verdict).len(), 1, "{never:?}");
}

/// A handler that reverts to a snapshot it took, or draws at random, runs, and its failure
/// replays with the same draws. One that reverts to an earlier call's snapshot doesn't, and a
/// warning names it.
#[test]
fn a_handler_takes_snapshots_and_draws_at_random() {
    let (_, index) = build_fixture("basic", "handler_snapshots");
    let options = Options::default();
    let run = |contract: &str| {
        let artifact = (index.artifacts().iter())
            .find(|artifact| artifact.name == contract)
            .unwrap();
        fuzz::run(artifact, &index, &options, SETTINGS)
    };
    let ran = run("HandlerSnapshotTest");
    let [few, undone] = &ran.results[..] else {
        panic!("{:?}", ran.results);
    };
    assert_eq!(calls(&few.verdict).len(), 3, "{few:?}");
    assert!(
        matches!(undone.verdict, Verdict::NoFailure { .. }),
        "{undone:?}"
    );
    let [warning] = &ran.warnings[..] else {
        panic!("{:?}", ran.warnings);
    };
    assert!(
        warning.contains(" of Simulator.back's ") && warning.contains("vm.revertToState(uint256)"),
        "{warning}"
    );
    let ran = run("HandlerRandomTest");
    let [sixes, range] = &ran.results[..] else {
        panic!("{:?}", ran.results);
    };
    assert!(matches!(sixes.verdict, Verdict::Fail { .. }), "{sixes:?}");
    assert!(
        matches!(range.verdict, Verdict::NoFailure { .. }),
        "{range:?}"
    );
    assert!(ran.warnings.is_empty(), "{:?}", ran.warnings);
    // Deleting a snapshot an earlier transaction took would be `false` here and isn't in forge.
    let ran = run("HandlerDeletesSnapshotTest");
    let [there] = &ran.results[..] else {
        panic!("{:?}", ran.results);
    };
    assert!(
        matches!(there.verdict, Verdict::NoFailure { .. }),
        "{there:?}"
    );
    let [warning] = &ran.warnings[..] else {
        panic!("{:?}", ran.warnings);
    };
    assert!(
        warning.contains("vm.deleteStateSnapshot(uint256)"),
        "{warning}"
    );
}

/// An objective's campaign climbs from a sequence it finds to its best amounts and repeats:
/// the bug of Alkemi Earn, whose attack loses until its last call, to nearly all the lender
/// holds, reading a value the objective itself unwinds.
#[test]
fn an_objective_is_climbed_to_the_attacks_best_amounts_and_repeats() {
    let (root, index) = build_fixture("basic", "fuzz_objective_lender");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let mut values = Vec::new();
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 20_000,
            ..SETTINGS
        };
        let found = largest(&index, &options, "LenderTest", settings);
        let (value, calls) = &found["optimize_profit()"];
        assert!(!calls.is_empty(), "seed {seed}: {value}");
        assert!(*value <= ether(80), "seed {seed}: {value}");
        values.push(*value);
    }
    // About one seed in fourteen ends at a sequence it can't improve.
    let good = values.iter().filter(|&&value| value > ether(30)).count();
    assert!(good >= 3, "{values:?}");
    assert!(values.iter().any(|&value| value > ether(79)), "{values:?}");
}

/// A value that dips before it rises is found and its round repeated; one that grows with
/// every call stops at the longest sequence, which the verdict says.
#[test]
fn an_objective_dips_before_it_rises_and_grows_by_repeats() {
    let (root, index) = build_fixture("basic", "fuzz_objective_repeats");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let settings = Settings {
        calls: 20_000,
        ..SETTINGS
    };
    let found = largest(&index, &options, "LadderTest", settings);
    let (worth, calls) = &found["invariant_worth()"];
    let rounds = calls.len() / 3;
    assert!(rounds > 10, "{worth} after {} calls", calls.len());
    assert_eq!(calls.len() % 3, 0);
    assert_eq!(*worth, I256::try_from(5000 + 27 * rounds).unwrap());
    let found = largest(&index, &options, "DripperTest", settings);
    let (taken, calls) = &found["optimize_taken()"];
    assert_eq!(*taken, I256::try_from(calls.len()).unwrap());
    assert!((50..=200).contains(&calls.len()), "{taken}");
}

/// A block of calls whose amounts and gains grow each round is found, though it first costs three
/// ether and then gains single wei, and what it needs posted is posted in full.
#[test]
fn a_block_whose_gains_compound_is_repeated_with_its_amounts_worked_out_again() {
    let (root, index) = build_fixture("basic", "fuzz_objective_ledger");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let values: Vec<I256> = (1..=3)
        .map(|seed| {
            let settings = Settings {
                seed,
                calls: 150_000,
                // Most of the time otherwise goes to a sequence of 350 calls.
                shrink_limit: 100,
                ..SETTINGS
            };
            let found = largest(&index, &options, "LedgerTest", settings);
            let (value, calls) = &found["optimize_worth()"];
            assert!(calls.len() <= 512, "seed {seed}: {}", calls.len());
            *value
        })
        .collect();
    let good = values.iter().filter(|&&value| value > ether(100)).count();
    assert!(good >= 2, "{values:?}");
}

/// With the symbolic worker, a climb that has stopped asks the engine for a call's inputs,
/// through the calls after it: a payment behind two equations over two arguments, which
/// the search alone doesn't find.
#[test]
fn a_climb_that_has_stopped_is_solved_further() {
    let (root, index) = build_fixture("basic", "fuzz_objective_lock");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let delays = Options {
        delays: Some(chimera::Delays {
            time: 604_800,
            blocks: 100,
            link: chimera::DelayLink::Independent,
        }),
        ..options.clone()
    };
    let paid = |test, options: &Options, symbolic_worker| {
        let settings = Settings {
            calls: 5000,
            symbolic_worker,
            ..SETTINGS
        };
        largest(&index, options, test, settings)["optimize_paid()"].clone()
    };
    // The second's pair is an argument and the value sent, and its next call waits.
    for (test, options) in [("LockTest", &options), ("TimedLockTest", &delays)] {
        assert_eq!(paid(test, options, false).0, I256::ONE, "{test}");
        let (value, calls) = paid(test, options, true);
        assert_eq!(value, I256::try_from(1000).unwrap(), "{test}");
        assert_eq!(calls.len(), 2, "{calls:?}");
    }
}

/// Two tied amounts, each clamped by `bound`, rise together to within a thousandth of the
/// best. About one seed in six stops on a lower slope, so most seeds must get there, not
/// each.
#[test]
fn tied_and_clamped_amounts_are_climbed_together() {
    let (root, index) = build_fixture("basic", "fuzz_objective_ridge");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let most: I256 = "700000000000000000000000".parse().unwrap();
    let gains: Vec<I256> = (1..=9)
        .map(|seed| {
            let settings = Settings {
                seed,
                calls: 5000,
                ..SETTINGS
            };
            largest(&index, &options, "RidgeTest", settings)["optimize_gain()"].0
        })
        .collect();
    assert!(gains.iter().all(|&gain| gain <= most), "{gains:?}");
    let near = most - most / I256::try_from(1000).unwrap();
    let reached = gains.iter().filter(|&&gain| gain > near).count();
    assert!(reached >= 5, "{gains:?}");
}

/// Each objective has a campaign of its own beside the invariants': one that a handler's
/// failed assertion doesn't end, one that `setUp()` leaves largest, one that never returns.
#[test]
fn objectives_run_beside_invariants_and_never_fail() {
    let (root, index) = build_fixture("basic", "fuzz_objectives");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let found = verdicts(&index, &options, "ObjectivesTest");
    assert!(
        matches!(found["invariant_holds()"], Verdict::Fail { .. }),
        "{found:?}"
    );
    assert!(
        matches!(&found["optimize_reverts()"], Verdict::Unknown { reason, .. }
            if reason.starts_with("no value was found; it returned none in a search of ")),
        "{found:?}"
    );
    let Verdict::Max { value, inputs, .. } = &found["optimize_count()"] else {
        panic!("{found:?}");
    };
    assert_eq!((value.to_string().as_str(), inputs.len()), ("5", 1));
    let Verdict::Max { value, inputs, .. } = &found["optimize_lowest()"] else {
        panic!("{found:?}");
    };
    // The third `lower` asserts, and is undone.
    assert_eq!((value.to_string().as_str(), inputs.len()), ("-3", 3));
}

/// A run repeats from its seed, and with several workers one reports the best of them all.
#[test]
fn an_objectives_campaign_repeats_from_its_seed_and_runs_on_several_workers() {
    let (root, index) = build_fixture("basic", "fuzz_objective_workers");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let settings = Settings {
        calls: 3000,
        ..SETTINGS
    };
    let one = largest(&index, &options, "RidgeTest", settings);
    assert_eq!(one, largest(&index, &options, "RidgeTest", settings));
    let parallel = Settings {
        jobs: 3,
        ..settings
    };
    let found = largest(&index, &options, "LadderTest", parallel);
    assert!(found["invariant_worth()"].0 > I256::try_from(5000).unwrap());
}

/// A counterexample whose calls any sender can make sends them all from one.
#[test]
fn a_counterexamples_calls_come_from_one_sender_where_they_can() {
    let (root, index) = build_fixture("basic", "fuzz_shrink_senders");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ShrinkSendersTest")
        .unwrap();
    for seed in 1..=8 {
        let results = fuzz::run(artifact, &index, &options, Settings { seed, ..SETTINGS }).results;
        let [result] = results.as_slice() else {
            panic!("{results:?}");
        };
        let steps = calls(&result.verdict);
        let senders: BTreeSet<&str> = steps
            .iter()
            .filter_map(|step| step.split_once(" sender=").map(|(_, rest)| rest))
            .map(|rest| rest.split(' ').next().unwrap_or(rest))
            .collect();
        assert_eq!(steps.len(), 2, "seed {seed}: {steps:?}");
        assert_eq!(senders.len(), 1, "seed {seed}: {steps:?}");
    }
}

/// A counterexample's argument, value and wait are each lowered to the least that still
/// fails, not to the first half that no longer does: `pass(1001, -1001)`, 5000 wei, an hour.
#[test]
fn a_counterexamples_numbers_are_lowered_to_their_thresholds() {
    let (root, index) = build_fixture("basic", "fuzz_shrink_thresholds");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    options.delays = Some(chimera::Delays {
        time: 604_800,
        blocks: 60_480,
        link: chimera::DelayLink::Independent,
    });
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ShrinkThresholdsTest")
        .unwrap();
    let mut found = 0;
    for seed in 1..=4 {
        let results = fuzz::run(artifact, &index, &options, Settings { seed, ..SETTINGS }).results;
        let [result] = results.as_slice() else {
            panic!("{results:?}");
        };
        if !matches!(result.verdict, Verdict::Fail { .. }) {
            continue;
        }
        found += 1;
        let [only] = calls(&result.verdict)[..] else {
            panic!("seed {seed}: {:?}", result.verdict);
        };
        assert!(
            only.starts_with("Gate.pass(1001, -1001) sender=")
                && only.ends_with(" value=5000 time=+3600"),
            "seed {seed}: {only}"
        );
    }
    assert!(found > 0);
}

/// A target call that fails an `assert` or a `vm.assert*`, its own or one it catches in a
/// call below, fails every invariant, as in forge: the counterexample ends at that call, `poke(x)` with `x % 4 == 3`, worded as the symbolic
/// engine words it. A `require` there is a revert, which holds.
#[test]
fn a_failing_target_call_fails_the_run() {
    let (root, index) = build_fixture("basic", "fuzz_target_fails");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    for (contract, target) in [
        ("InvHandlerAssertTest", "InvAsserting"),
        ("InvHandlerCheatAssertTest", "InvCheatAsserting"),
        ("InvHandlerCaughtAssertTest", "InvCatching"),
    ] {
        let verdict = &verdicts(&index, &options, contract)["invariant_true()"];
        let steps = calls(verdict);
        let Verdict::Fail { counterexample } = verdict else {
            panic!("{verdict:?}");
        };
        assert_eq!(
            counterexample.last().unwrap(),
            &(
                String::from("failed"),
                format!(
                    "in target call {target}.poke(uint256) at depth {}, not in an invariant",
                    steps.len()
                )
            )
        );
        let x: U256 = steps
            .last()
            .and_then(|call| call.strip_prefix(&format!("{target}.poke(")))
            .and_then(|rest| rest.split_once(')'))
            .map(|(x, _)| x.parse().unwrap())
            .unwrap();
        assert_eq!(x % U256::from(4u8), U256::from(3u8), "{contract}");
    }
    // boom() fails after step(), and fails both invariants with one counterexample: the
    // fuzzer has no depth, so the one at depth one as well.
    let both = verdicts(&index, &options, "InvDeepHandlerTest");
    let failed: Vec<&Verdict> = both.values().collect();
    assert!(
        matches!(failed[..], [first @ Verdict::Fail { .. }, second] if first == second),
        "{both:?}"
    );
    let held = &verdicts(&index, &options, "InvHandlerRequireTest")["invariant_true()"];
    assert!(matches!(held, Verdict::NoFailure { .. }), "{held:?}");
}

/// A target whose ABI was recovered from its bytecode is called with the selectors its
/// dispatcher checks, not the hashes of the placeholder names.
#[test]
fn a_recovered_target_is_called_by_its_real_selectors() {
    let (root, index) = build_fixture("basic", "fuzz_recovered_target");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let verdict = &verdicts(&index, &options, "InvRecoveredTargetTest")["invariant_never_poked()"];
    assert!(
        calls(verdict)
            .iter()
            .any(|call| call.contains(".fn@18178358()")),
        "{verdict:?}"
    );
}

/// Each call waits first under the project's delays, here the fuzzers' default: at most a
/// week and 60480 blocks, neither or both, no more blocks than seconds. What those allow
/// fails, confirmed by the replay; what they rule out holds.
#[test]
fn calls_wait_as_the_delays_allow() {
    let (root, index) = build_fixture("basic", "fuzz_delays");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let verdicts = verdicts(&index, &options, "InvariantDelaysTest");
    let (failed, held): (Vec<_>, Vec<_>) = verdicts
        .iter()
        .partition(|(_, verdict)| matches!(verdict, Verdict::Fail { .. }));
    let names = |list: &[(&String, &Verdict)]| -> Vec<String> {
        list.iter().map(|(name, _)| (*name).clone()).collect()
    };
    assert_eq!(
        names(&failed),
        [
            "invariant_a_call_moves_time()",
            "invariant_a_week_is_reached()",
            "invariant_blocks_stay()",
            "invariant_each_delay_is_below_its_maximum()",
            "invariant_the_history_fills_with_the_blocks()",
            "invariant_the_longest_delay_is_reached()",
            "invariant_time_stays()",
        ],
        "{verdicts:?}"
    );
    assert!(
        held.iter()
            .all(|(_, verdict)| matches!(verdict, Verdict::NoFailure { .. })),
        "{held:?}"
    );
    let steps = calls(&verdicts["invariant_time_stays()"]);
    assert!(
        steps.iter().any(|step| step.contains(" time=+")),
        "{steps:?}"
    );
}

/// A Chimera tester runs as Echidna and Medusa run it in assertion mode: each target
/// function is a check of its own, which only its own calls fail, Recon's `property_`
/// functions among them.
#[test]
fn a_chimera_testers_functions_fail_on_their_own_calls() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    chimera::fuzzed(None).clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        config: ouroboros_evm::Config {
            isolate: false,
            ..options.config
        },
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "CryticTester")
        .unwrap();
    let expected = [
        "fails_on_42(uint256)",
        "a_week_later()",
        "two_weeks_later()",
        "holds_its_balance()",
        "sender_funded()",
        "calls_reach_the_tester(address)",
        "property_counter_below_two()",
    ];
    // Seed after seed until each failure is found, each hold on none. fails_on_42 is the
    // rarest: 10 of seeds 1 to 20 find it in 5000 calls, 1 in 500.
    let mut found: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut held = BTreeSet::new();
    for seed in 1..=20 {
        let settings = Settings {
            seed,
            calls: 5000,
            ..SETTINGS
        };
        for result in fuzz::run(artifact, &index, &options, settings).results {
            let signature = result.signature;
            match (result.verdict, result.repro) {
                (Verdict::Fail { counterexample }, repro) => {
                    // Its repro makes the calls shown and ends on the failing target call.
                    let repro = repro.unwrap();
                    assert_eq!(repro.ending, Ending::Target, "{signature}");
                    assert_eq!(repro.calls.len(), counterexample.len() - 1, "{signature}");
                    assert!(expected.contains(&signature.as_str()), "{signature} failed");
                    found.entry(signature).or_insert(counterexample);
                }
                (Verdict::NoFailure { .. }, repro) => {
                    assert!(repro.is_none(), "{signature}");
                    held.insert(signature);
                }
                (
                    other @ (Verdict::Pass { .. }
                    | Verdict::ReplayMismatch { .. }
                    | Verdict::Unknown { .. }
                    | Verdict::Stuck(_)
                    | Verdict::Bounded { .. }
                    | Verdict::RevertAll { .. }
                    | Verdict::Vacuous { .. }
                    | Verdict::NotFound { .. }
                    | Verdict::Max { .. }
                    | Verdict::Rounding { .. }
                    | Verdict::Error(_)),
                    _,
                ) => panic!("{signature}: {other:?}"),
            }
        }
        if expected
            .iter()
            .all(|signature| found.contains_key(*signature))
        {
            break;
        }
    }
    let failed = |signature: &str| -> Vec<(String, String)> {
        found
            .get(signature)
            .cloned()
            .unwrap_or_else(|| panic!("{signature} never failed"))
    };
    // fails_on_42 takes 42 from the dictionary: the tester's source writes it.
    for signature in expected {
        let counterexample = failed(signature);
        let (end, why) = counterexample.last().unwrap();
        assert_eq!(end, "failed", "{signature}: {counterexample:?}");
        // At the depth of its last call: the calls shown, the ending not counted.
        let depth = counterexample.len() - 1;
        let expected = format!(
            "in target call CryticTester.{signature} at depth {depth}, not in an invariant"
        );
        assert_eq!(why, &expected);
    }
    // A property is called as a target, here after never_fails made the counter 2, and not
    // checked after the other calls. Shrunk: two calls of never_fails(1), the least odd
    // argument, then its own.
    let property = failed("property_counter_below_two()");
    let lines: Vec<&str> = property.iter().map(|(_, line)| line.as_str()).collect();
    let [first, second, last, _] = lines.as_slice() else {
        panic!("{property:?}");
    };
    for line in [first, second] {
        assert!(
            line.starts_with("CryticTester.never_fails(1) sender="),
            "{line}"
        );
    }
    assert!(
        last.starts_with("CryticTester.property_counter_below_two() sender="),
        "{last}"
    );
    // Another target's failure isn't its own: each of them ran and held.
    for signature in [
        "never_fails(uint256)",
        "time_moves_with_the_block()",
        "from_a_sender()",
        "no_create2_deployer()",
        "counter()",
    ] {
        assert!(held.contains(signature), "{signature}: {held:?}");
    }
    assert!(!held.contains("optimize_counter()"), "{held:?}");
    assert!(!found.contains_key("optimize_counter()"), "{found:?}");
}

/// The test's source writes 30 for its invariant, so set(30) is drawn from the dictionary:
/// 4 of these 8 seeds of 500 calls reach it, and none without the dictionary.
#[test]
fn a_number_literal_is_drawn_as_an_argument() {
    let (root, index) = build_fixture("basic", "fuzz_dictionary");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvConstraintsTest")
        .unwrap();
    let found = (1..=8)
        .filter(|&seed| {
            let settings = Settings { seed, ..SETTINGS };
            let results = fuzz::run(artifact, &index, &options, settings).results;
            let result = results
                .iter()
                .find(|result| result.signature == "invariant_not_thirty()")
                .unwrap();
            match &result.verdict {
                Verdict::Fail { .. } => {
                    // Shrunk to that one call.
                    let [only] = calls(&result.verdict)[..] else {
                        panic!("{:?}", result.verdict);
                    };
                    assert!(only.starts_with("InvBranching.set(30) "), "{only}");
                    true
                }
                Verdict::NoFailure { .. } => false,
                other @ (Verdict::Pass { .. }
                | Verdict::ReplayMismatch { .. }
                | Verdict::Unknown { .. }
                | Verdict::Stuck(_)
                | Verdict::Bounded { .. }
                | Verdict::RevertAll { .. }
                | Verdict::Vacuous { .. }
                | Verdict::NotFound { .. }
                | Verdict::Max { .. }
                | Verdict::Rounding { .. }
                | Verdict::Error(_)) => panic!("seed {seed}: {other:?}"),
            }
        })
        .count();
    assert!(found >= 4, "{found}");
}

/// A lock's code is worked out at run time, in no literal or storage slot: a call that
/// returns it, or emits it in an event, adds it to the dictionary, and open draws it. Each
/// lock opens on all 4 seeds; without those words it can't, the code being a hash.
#[test]
fn a_returned_or_emitted_integer_is_drawn_as_an_argument() {
    let (root, index) = build_fixture("basic", "fuzz_seen_words");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    for (contract, lock) in [
        ("ReturnedCodeTest", "ToldLock"),
        ("EmittedCodeTest", "EmittingLock"),
    ] {
        let artifact = index
            .artifacts()
            .iter()
            .find(|artifact| artifact.name == contract)
            .unwrap();
        let found = (1..=4)
            .filter(|&seed| {
                let settings = Settings { seed, ..SETTINGS };
                let results = fuzz::run(artifact, &index, &options, settings).results;
                let [result] = &results[..] else {
                    panic!("{results:?}");
                };
                match &result.verdict {
                    Verdict::Fail { .. } => {
                        // Shrunk to the one call that opens it: the code stays the same.
                        let [only] = calls(&result.verdict)[..] else {
                            panic!("{:?}", result.verdict);
                        };
                        assert!(only.starts_with(&format!("{lock}.open(")), "{only}");
                        true
                    }
                    Verdict::NoFailure { .. } => false,
                    other @ (Verdict::Pass { .. }
                    | Verdict::ReplayMismatch { .. }
                    | Verdict::Unknown { .. }
                    | Verdict::Stuck(_)
                    | Verdict::Bounded { .. }
                    | Verdict::RevertAll { .. }
                    | Verdict::Vacuous { .. }
                    | Verdict::NotFound { .. }
                    | Verdict::Max { .. }
                    | Verdict::Rounding { .. }
                    | Verdict::Error(_)) => panic!("{contract} seed {seed}: {other:?}"),
                }
            })
            .count();
        assert_eq!(found, 4, "{contract}");
    }
}

/// The seeds of 1 to 4 on which the fuzzer breaks `contract`'s one invariant, each with its
/// shrunk counterexample's calls.
fn seeds_breaking(
    index: &ouroboros_forge::artifacts::Index,
    options: &Options,
    contract: &str,
) -> Vec<(u64, Vec<String>)> {
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    (1..=4)
        .filter_map(|seed| {
            let settings = Settings { seed, ..SETTINGS };
            let results = fuzz::run(artifact, index, options, settings).results;
            let [result] = &results[..] else {
                panic!("{results:?}");
            };
            match &result.verdict {
                Verdict::Fail { .. } => Some((
                    seed,
                    calls(&result.verdict)
                        .into_iter()
                        .map(String::from)
                        .collect(),
                )),
                Verdict::NoFailure { .. } => None,
                other @ (Verdict::Pass { .. }
                | Verdict::ReplayMismatch { .. }
                | Verdict::Unknown { .. }
                | Verdict::Stuck(_)
                | Verdict::Bounded { .. }
                | Verdict::RevertAll { .. }
                | Verdict::Vacuous { .. }
                | Verdict::NotFound { .. }
                | Verdict::Max { .. }
                | Verdict::Rounding { .. }
                | Verdict::Error(_)) => panic!("{contract} seed {seed}: {other:?}"),
            }
        })
        .collect()
}

/// That each of `found` (seed and calls) is calls to `setter`, then one to `last`.
fn assert_ends_with(found: &[(u64, Vec<String>)], setter: &str, last: &str) {
    for (seed, steps) in found {
        let Some((end, before)) = steps.split_last() else {
            panic!("seed {seed}: no calls");
        };
        assert!(end.starts_with(last), "seed {seed}: {steps:?}");
        assert!(
            !before.is_empty() && before.iter().all(|step| step.starts_with(setter)),
            "seed {seed}: {steps:?}"
        );
    }
}

/// A handler deploys a contract whose address no slot, literal, return value or event
/// holds, and the property needs that address as an argument (it compares code hashes, so
/// no comparison gives it either): the contracts a kept call creates join the addresses
/// drawn, and every seed pokes it. Without them none can. Shrinking keeps the spawns
/// before the one poked: its address depends on the deployer's nonce.
#[test]
fn a_contract_a_call_deployed_is_drawn_as_an_address() {
    let (root, index) = build_fixture("basic", "fuzz_deployed_addresses");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let found = seeds_breaking(&index, &options, "DeployedAddressTest");
    let seeds: Vec<u64> = found.iter().map(|(seed, _)| *seed).collect();
    assert_eq!(seeds, [1, 2, 3, 4]);
    assert_ends_with(&found, "Spawner.spawn(", "Spawner.poke(");
}

/// An address worked out at run time, in no slot or literal and compared only by hash, is
/// shown by a call's return value in one fixture and by an indexed event topic in the
/// other: both join the addresses drawn, and every seed guesses it. Without them none can.
/// The counterexample shrinks to the guess alone, which needs nothing the call showed.
#[test]
fn an_address_a_call_returned_or_emitted_indexed_is_drawn_as_an_address() {
    let (root, index) = build_fixture("basic", "fuzz_revealed_addresses");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    for (contract, key) in [
        ("ReturnedAddressTest", "ReturnedKey"),
        ("EmittedAddressTest", "EmittedKey"),
    ] {
        let found = seeds_breaking(&index, &options, contract);
        let seeds: Vec<u64> = found.iter().map(|(seed, _)| *seed).collect();
        assert_eq!(seeds, [1, 2, 3, 4], "{contract}");
        for (seed, steps) in &found {
            let [only] = &steps[..] else {
                panic!("{contract} seed {seed}: {steps:?}");
            };
            assert!(only.starts_with(&format!("{key}.guess(")), "{only}");
        }
    }
}

/// A lock's code is worked out at run time and only stored, so neither the dictionary nor a
/// call's results hold it: open takes it from the lock's storage in the state it is called
/// from. All 8 seeds of 500 calls find it, and none without those words.
#[test]
fn a_word_of_the_targets_storage_is_drawn_as_an_argument() {
    let (root, index) = build_fixture("basic", "fuzz_state_words");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "StoredCodeTest")
        .unwrap();
    let found = (1..=8)
        .filter(|&seed| {
            let settings = Settings { seed, ..SETTINGS };
            let results = fuzz::run(artifact, &index, &options, settings).results;
            let [result] = &results[..] else {
                panic!("{results:?}");
            };
            match &result.verdict {
                Verdict::Fail { .. } => {
                    // Shrunk to the two calls that store the code and open with it.
                    let [set, open] = calls(&result.verdict)[..] else {
                        panic!("{:?}", result.verdict);
                    };
                    assert!(set.starts_with("StoredLock.set() "), "{set}");
                    assert!(open.starts_with("StoredLock.open("), "{open}");
                    true
                }
                Verdict::NoFailure { .. } => false,
                other @ (Verdict::Pass { .. }
                | Verdict::ReplayMismatch { .. }
                | Verdict::Unknown { .. }
                | Verdict::Stuck(_)
                | Verdict::Bounded { .. }
                | Verdict::RevertAll { .. }
                | Verdict::Vacuous { .. }
                | Verdict::NotFound { .. }
                | Verdict::Max { .. }
                | Verdict::Rounding { .. }
                | Verdict::Error(_)) => panic!("seed {seed}: {other:?}"),
            }
        })
        .count();
    assert_eq!(found, 8);
}

/// A lock's code is worked out at run time and only compared with the guess: open takes it
/// from the comparison an earlier wrong guess made (a `SUB` and a `JUMPI`, as solc compiles
/// it). All 8 seeds of 500 calls find it, and none without those words.
#[test]
fn a_word_an_argument_was_compared_with_is_drawn_for_it() {
    let (root, index) = build_fixture("basic", "fuzz_compared_words");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ComparedCodeTest")
        .unwrap();
    let found = (1..=8)
        .filter(|&seed| {
            let settings = Settings { seed, ..SETTINGS };
            let results = fuzz::run(artifact, &index, &options, settings).results;
            let [result] = &results[..] else {
                panic!("{results:?}");
            };
            match &result.verdict {
                Verdict::Fail { .. } => {
                    let [open] = calls(&result.verdict)[..] else {
                        panic!("{:?}", result.verdict);
                    };
                    assert!(open.starts_with("ComparedLock.open("), "{open}");
                    true
                }
                Verdict::NoFailure { .. } => false,
                other @ (Verdict::Pass { .. }
                | Verdict::ReplayMismatch { .. }
                | Verdict::Unknown { .. }
                | Verdict::Stuck(_)
                | Verdict::Bounded { .. }
                | Verdict::RevertAll { .. }
                | Verdict::Vacuous { .. }
                | Verdict::NotFound { .. }
                | Verdict::Max { .. }
                | Verdict::Rounding { .. }
                | Verdict::Error(_)) => panic!("seed {seed}: {other:?}"),
            }
        })
        .count();
    assert_eq!(found, 8);
}

/// A lock opens for one `uint64` whose image under `x * 7 + 3` the code compares: no constant
/// or compared word is the guess, so only states kept for guesses that came closer to the
/// image carry the search there, a power of two or a small step at a time. Seeds 1 to 4 at
/// 500,000 calls all open it; with `came_closer`, which scored only the invariant's own
/// comparisons, none did.
#[test]
fn guesses_that_come_closer_to_an_equality_climb_to_it() {
    let (root, index) = build_fixture("basic", "fuzz_branch_distance");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvDistanceLockTest")
        .unwrap();
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 500_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let [result] = &results[..] else {
            panic!("{results:?}");
        };
        let [guess] = calls(&result.verdict)[..] else {
            panic!("seed {seed}: {:?}", result.verdict);
        };
        assert!(
            guess.starts_with("DistanceLock.guess(20015998343868)"),
            "{guess}"
        );
    }
}

/// `InvDistanceLockTest`'s equality moved into the invariant: the fuzzer doesn't score an
/// invariant's comparisons, so no guess is kept for coming closer and no seed opens it in
/// 500,000 calls. Scoring them, seed 1 opened it in under 3 s.
#[test]
fn an_invariants_own_comparisons_keep_no_state() {
    let (root, index) = build_fixture("basic", "fuzz_assert_distance");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvAssertDistanceTest")
        .unwrap();
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 500_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let [result] = &results[..] else {
            panic!("{results:?}");
        };
        assert!(
            matches!(result.verdict, Verdict::NoFailure { .. }),
            "seed {seed}: {:?}",
            result.verdict
        );
    }
}

/// An amount a tenth of what its sender holds, compared only through a hash: a `uintN`
/// argument draws the cuts of its sender's balance, so every seed takes it within 20,000
/// calls.
#[test]
fn an_amount_is_drawn_as_a_cut_of_what_its_sender_holds() {
    let (root, index) = build_fixture("basic", "fuzz_holdings");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvHoldingsTest")
        .unwrap();
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 20_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let [result] = &results[..] else {
            panic!("{results:?}");
        };
        let [take] = calls(&result.verdict)[..] else {
            panic!("seed {seed}: {:?}", result.verdict);
        };
        assert!(
            take.starts_with("Allowance.take(12345678912345678912)"),
            "{take}"
        );
    }
}

/// An amount a tenth of what its sender held at the start, once it holds nothing: the cuts of
/// a sender's capital stay drawn after a call spends all of it, so every seed takes it.
#[test]
fn an_amount_is_drawn_as_a_cut_of_what_its_sender_held_at_the_start() {
    let (root, index) = build_fixture("basic", "fuzz_capital");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvCapitalTest")
        .unwrap();
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 50_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let [result] = &results[..] else {
            panic!("{results:?}");
        };
        let steps = calls(&result.verdict);
        assert!(
            steps
                .last()
                .is_some_and(|take| take.starts_with("Pledge.take(12345678912345678912)")),
            "seed {seed}: {steps:?}"
        );
    }
}

/// foundry#10233's example: `keccak256(v) != keccak256("hello")`, whose preimage solc folds
/// out of the bytecode. The dictionary's strings come from the source, so a `bytes` or
/// `string` argument draws it, on every seed.
#[test]
fn a_hashed_string_literal_is_drawn_as_an_argument() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_hash");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    "HashTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        config: ouroboros_evm::Config {
            isolate: false,
            ..options.config
        },
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "HashTester")
        .unwrap();
    for seed in 1..=4 {
        let results = fuzz::run(artifact, &index, &options, Settings { seed, ..SETTINGS }).results;
        for (signature, call) in [
            ("checkHash(bytes)", "HashTester.checkHash(0x68656c6c6f) "),
            (
                "names_differ(string)",
                "HashTester.names_differ(\"ouroboros\") ",
            ),
        ] {
            let result = results
                .iter()
                .find(|result| result.signature == signature)
                .unwrap();
            let shown = calls(&result.verdict);
            assert!(
                matches!(shown[..], [only] if only.starts_with(call)),
                "seed {seed}, {signature}: {:?}",
                result.verdict
            );
        }
    }
}

/// Echidna's optimization mode on the `chimera` fixture's `OptimizeTester`: the functions
/// with its prefix that take nothing and return an `int256` are maximized, and nothing else
/// is checked.
#[test]
fn echidnas_optimization_mode_maximizes_its_prefixs_functions() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_optimization");
    let mut chimera = chimera::echidna_config("testMode: optimization\n").unwrap();
    "OptimizeTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        config: ouroboros_evm::Config {
            isolate: false,
            ..options.config
        },
        ..options
    };
    let settings = Settings {
        calls: 3000,
        ..SETTINGS
    };
    let found = largest(&index, &options, "OptimizeTester", settings);
    assert_eq!(found.keys().collect::<Vec<_>>(), ["echidna_gain()"]);
    let (gain, calls) = &found["echidna_gain()"];
    assert_eq!(gain.to_string(), "5000");
    let [only] = &calls[..] else {
        panic!("{calls:?}");
    };
    assert!(only.starts_with("OptimizeTester.trade(5000) "), "{only}");
}

/// Echidna's property mode on the `chimera` fixture's `PropertyTester`: a property fails
/// when it returns `false` or reverts, a `revert_` one when it returns, each after the one
/// call that sets the value its source names; the rest hold, the one that checks its caller
/// among them, and a target's failed `assert` fails nothing.
#[test]
fn echidnas_properties_fail_unless_true_or_for_revert_unless_reverted() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_properties");
    let mut chimera = chimera::echidna_config("testMode: property\n").unwrap();
    "PropertyTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        config: ouroboros_evm::Config {
            isolate: false,
            ..options.config
        },
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PropertyTester")
        .unwrap();
    // `set` is one target of three and a dictionary word one draw in about 150, and half the
    // calls make kept ones again, more in a long chain: 4 of seeds 1 to 40 miss set(1234) in
    // 20000 calls, so 50000.
    for seed in 1..=2 {
        let settings = Settings {
            seed,
            calls: 50_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let signatures: Vec<&str> = results
            .iter()
            .map(|result| result.signature.as_str())
            .collect();
        assert_eq!(
            signatures,
            [
                "echidna_called_from_psender()",
                "echidna_holds()",
                "echidna_never_reverts()",
                "echidna_not_1234()",
                "echidna_revert_always()",
                "echidna_revert_unless_5()",
            ],
            "seed {seed}"
        );
        for result in &results {
            let failing = match result.signature.as_str() {
                "echidna_never_reverts()" => Some("PropertyTester.set(99) "),
                "echidna_not_1234()" => Some("PropertyTester.set(1234) "),
                "echidna_revert_unless_5()" => Some("PropertyTester.set(5) "),
                _ => None,
            };
            match failing {
                Some(call) => {
                    let shown = calls(&result.verdict);
                    assert!(
                        matches!(shown[..], [only] if only.starts_with(call)),
                        "seed {seed}, {}: {:?}",
                        result.signature,
                        result.verdict
                    );
                }
                None => assert!(
                    matches!(result.verdict, Verdict::NoFailure { .. }),
                    "seed {seed}, {}: {:?}",
                    result.signature,
                    result.verdict
                ),
            }
        }
    }
}

/// Echidna's settings make a property prefix that names no function an error, and so is a
/// function it names that takes arguments or doesn't return a bool; under Medusa's rule
/// such a function is no property. With no check left to fail, the tester's line says why.
#[test]
fn a_property_prefix_naming_nothing_or_a_malformed_property_is_an_error() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_property_errors");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PropertyTester")
        .unwrap();
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let run = |text: &str, strict: bool, match_test: Option<&str>| {
        let mut chimera = chimera::echidna_config(text).unwrap();
        "PropertyTester".clone_into(&mut chimera.fuzzed);
        chimera.strict_properties = strict;
        let options = Options {
            chimera: Some(chimera),
            match_test: match_test.map(|pattern| regex::Regex::new(pattern).unwrap()),
            ..options.clone()
        };
        fuzz::run(artifact, &index, &options, SETTINGS)
            .results
            .into_iter()
            .map(|result| (result.signature, result.verdict))
            .collect::<Vec<_>>()
    };
    // In assertion mode `property_not_77()` would be a target; left out, no check is left.
    let echidna = Some("^echidna_");
    let error = |reason: &str| {
        vec![(
            String::from("PropertyTester"),
            Verdict::Error(reason.to_owned()),
        )]
    };
    assert_eq!(
        run("prefix: nothing_\n", true, echidna),
        error("property mode, but `PropertyTester` has no function named `nothing_…`")
    );
    // `set(uint256)` takes a uint256 and `x()` returns one.
    for (prefix, function) in [("s", "set(uint256)"), ("x", "x()")] {
        let text = format!("prefix: {prefix}\n");
        assert_eq!(
            run(&text, true, echidna),
            error(&format!(
                "property `{function}` must take no arguments and return a bool"
            ))
        );
        assert_eq!(run(&text, false, echidna), []);
    }
    // In property mode `property_not_77()` is no forge invariant, so none is left either.
    assert_eq!(
        run("prefix: s\n", true, None),
        error("property `set(uint256)` must take no arguments and return a bool")
    );
    let held = run("prefix: echidna_h\n", false, echidna);
    assert!(
        matches!(&held[..], [(name, Verdict::NoFailure { .. })] if name == "echidna_holds()"),
        "{held:?}"
    );
    // A Recon-style name is a property only by the prefix.
    let both = run("prefix: property_\n", false, None);
    assert!(
        matches!(&both[..], [(name, _)] if name == "property_not_77()"),
        "{both:?}"
    );
}

/// Each call deploys a contract holding its argument in an immutable: coverage takes every
/// deployment as one program, as Echidna and Medusa do, so the campaign keeps few states
/// rather than one per call.
#[test]
fn deployments_differing_only_in_immutables_are_one_program() {
    let (root, index) = build_fixture("basic", "fuzz_immutables");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvImmutableDeploysTest")
        .unwrap();
    let results = fuzz::run(artifact, &index, &options, SETTINGS).results;
    let [result] = &results[..] else {
        panic!("{results:?}");
    };
    let Verdict::NoFailure { states, .. } = result.verdict else {
        panic!("{:?}", result.verdict);
    };
    assert!(states < 20, "{states} states kept");
}

/// With coverage on, the campaign's report counts the lines setUp and the calls ran, reverted
/// calls included, and scores the code under test without its external view
/// functions.
#[test]
fn the_coverage_report_counts_what_calls_ran_and_scores_the_code_under_test() {
    let (root, index) = build_fixture("coverage", "fuzz_coverage");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "FuzzCoverageTest")
        .unwrap();
    runner::coverage::enable();
    let results = fuzz::run(artifact, &index, &options, SETTINGS).results;
    assert!(
        matches!(&results[..], [result] if matches!(result.verdict, Verdict::NoFailure { .. })),
        "{results:?}"
    );
    let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let report = tmp.join("fuzz_coverage/report");
    let out = tmp.join("fixture_builds/fuzz_coverage/out");
    let summary = runner::coverage::write(&report, &index, &root, &out)
        .unwrap()
        .unwrap();
    assert!(summary.contains("standardized"), "{summary}");
    let source = std::fs::read_to_string(root.join("src/Ledger.sol")).unwrap();
    let line = |marker: &str| {
        source
            .lines()
            .position(|line| line.contains(marker))
            .unwrap()
            + 1
    };
    let lcov = std::fs::read_to_string(report.join("lcov.info")).unwrap();
    let record = lcov
        .split("end_of_record")
        .find(|record| record.contains("SF:src/Ledger.sol"))
        .unwrap_or_else(|| panic!("{lcov}"));
    // `credited` runs in `Book`'s own code, which its deployment changed.
    let markers = [
        "// deposited",
        "// fee",
        "// reverts",
        "// credited",
        "// registered",
    ];
    for marker in markers {
        let entry = format!("DA:{},1", line(marker));
        assert!(record.contains(&entry), "{marker}: {record}");
    }
    let scope: BTreeMap<String, Vec<usize>> =
        serde_json::from_str(&std::fs::read_to_string(report.join("scope.json")).unwrap()).unwrap();
    assert!(
        scope.keys().all(|path| path.starts_with("src/")),
        "{scope:?}"
    );
    let ledger = &scope["src/Ledger.sol"];
    assert!(ledger.contains(&line("// deposited")), "{ledger:?}");
    assert!(ledger.contains(&line("// fee")), "{ledger:?}");
    assert!(ledger.contains(&line("// credited")), "{ledger:?}");
    assert!(!ledger.contains(&line("// read only")), "{ledger:?}");
    let html = std::fs::read_to_string(report.join("index.html")).unwrap();
    let row = |marker: &str| {
        html.lines()
            .find(|row| row.contains(&format!("<td class=\"ln\">{}</td>", line(marker))))
            .unwrap_or_else(|| panic!("no row for {marker}"))
            .to_owned()
    };
    assert!(
        row("// deposited").starts_with("<tr class=\"e s\">"),
        "{}",
        row("// deposited")
    );
    // Only calls that revert run `drain`'s check.
    assert!(
        row("// reverts").starts_with("<tr class=\"r s\">"),
        "{}",
        row("// reverts")
    );
    let missed = std::fs::read_to_string(report.join("missed.txt")).unwrap();
    assert!(missed.contains("Fuzzed frames walked: "), "{missed}");
}

/// With coverage on, a campaign writes each function's path funnel: `Funnel.set`'s reverting
/// ids leave the denominator, the exit its `require` rules out stays unreached with the
/// branch a call came nearest it at, `if (x == 0)`, and its lines, and the same seed writes
/// the same file.
#[test]
fn the_path_funnel_leaves_out_reverts_and_repeats_with_its_seed() {
    let (root, index) = build_fixture("basic", "fuzz_path_funnel");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PathFunnelTest")
        .unwrap();
    runner::coverage::enable();
    let dir = std::env::temp_dir().join(format!("ouroboros-path-funnel-{}", std::process::id()));
    let written = |name: &str| {
        let run = fuzz::run(artifact, &index, &options, SETTINGS);
        let out = dir.join(name);
        let built =
            Path::new(env!("CARGO_TARGET_TMPDIR")).join("fixture_builds/fuzz_path_funnel/out");
        let mut lines = runner::coverage::SourceLines::new(&root, &built).unwrap();
        let line = run.paths.write(&out, Some((&mut lines, &index)));
        let text = std::fs::read_to_string(out.join("paths.json"));
        let page = std::fs::read_to_string(out.join("paths.html"));
        (run.results, line, text, page)
    };
    let (results, line, first, first_page) = written("first");
    let (_, _, second, second_page) = written("second");
    let _ = std::fs::remove_dir_all(&dir);
    let (line, first, second) = (line.unwrap(), first.unwrap(), second.unwrap());
    let page = first_page.unwrap();
    assert_eq!(page, second_page.unwrap());
    // The page carries the file the unreached id's lines are in.
    assert!(
        page.contains(r#""test/PathFunnel.t.sol":"#)
            && page.contains(r#"require(x != 0, \"zero\")"#),
        "{page}"
    );
    assert!(line.starts_with("paths: 2 of 3 non-reverting"), "{line}");
    assert!(
        matches!(&results[..], [result] if matches!(result.verdict, Verdict::NoFailure { .. })),
        "{results:?}"
    );
    assert_eq!(first, second);
    let report: serde_json::Value = serde_json::from_str(&first).unwrap();
    let stage = |of: &serde_json::Value, name: &str| of[name].as_u64().unwrap();
    let stages = [
        "enumerated",
        "relevant",
        "non_reverting",
        "reached_non_reverting",
    ];
    for of in report["functions"]
        .as_array()
        .unwrap()
        .iter()
        .chain([&report])
    {
        let counts = stages.map(|name| stage(of, name));
        assert!(counts.is_sorted_by(|a, b| a >= b), "{of}");
        assert!(stage(of, "reached") <= stage(of, "relevant"), "{of}");
    }
    let functions = report["functions"].as_array().unwrap();
    let [set] = &functions
        .iter()
        .filter(|function| function["signature"] == "set(uint256)")
        .collect::<Vec<_>>()[..]
    else {
        panic!("{first}");
    };
    assert_eq!(
        (&set["campaign"], &set["contract"], &set["entry"]),
        (
            &serde_json::json!("PathFunnelTest"),
            &serde_json::json!("Funnel"),
            &serde_json::json!("60fe47b1")
        ),
        "{set}"
    );
    // Value sent, calldata too short and `x == 0` revert; the exit `require` rules out and
    // the exits either side of 10 are left. Calls reach both of those and `x == 0`'s revert.
    let counts = [
        "relevant",
        "non_reverting",
        "reached",
        "reached_non_reverting",
    ]
    .map(|name| stage(set, name));
    assert_eq!(counts, [6, 3, 3, 2], "{set}");
    let [unreached] = &set["unreached"].as_array().unwrap()[..] else {
        panic!("{set}");
    };
    assert_eq!(unreached["end"], "exit", "{set}");
    assert!(unreached["flip"]["pc"].is_u64(), "{set}");
    assert_eq!(
        unreached["flip"]["line"], "test/PathFunnel.t.sol:11",
        "{set}"
    );
    assert_eq!(
        unreached["lines"],
        serde_json::json!(["test/PathFunnel.t.sol:9-13"]),
        "{set}"
    );
}

#[test]
fn a_campaign_past_its_timeout_makes_no_more_calls() {
    let (root, index) = build_fixture("coverage", "fuzz_timeout");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "FuzzCoverageTest")
        .unwrap();
    let settings = Settings {
        timeout: Some(Duration::ZERO),
        ..SETTINGS
    };
    let results = fuzz::run(artifact, &index, &options, settings).results;
    assert!(
        matches!(
            &results[..],
            [result] if matches!(result.verdict, Verdict::NoFailure { calls: 0, .. })
        ),
        "{results:?}"
    );
}

/// Under `--diagnose`, the campaign records its tree of states: the root once, one load and
/// one chain line per chain, and every kept state after its parent with a delta shape.
#[test]
fn a_diagnosed_campaign_records_its_tree_of_states() {
    let (root, index) = build_fixture("coverage", "fuzz_tree_record");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "FuzzCoverageTest")
        .unwrap();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fuzz_tree_record/diagnose");
    ouroboros_forge::diagnose::enable(&dir).unwrap();
    fuzz::run(artifact, &index, &options, SETTINGS);
    ouroboros_forge::diagnose::finish().unwrap();
    let events = std::fs::read_to_string(dir.join("events.tsv")).unwrap();
    let lines = |kind: &str| -> Vec<Vec<String>> {
        events
            .lines()
            .map(|line| {
                line.split('\t')
                    .skip(1)
                    .map(String::from)
                    .collect::<Vec<_>>()
            })
            .filter(|fields| fields[0] == kind)
            .collect()
    };
    assert_eq!(lines("tree-root").len(), 1, "{events}");
    let (loads, chains) = (lines("tree-load"), lines("tree-chain"));
    assert!(!loads.is_empty(), "{events}");
    assert_eq!(loads.len(), chains.len(), "{events}");
    let keeps = lines("tree-keep");
    assert!(keeps.iter().any(|keep| keep[1] == "call"), "{events}");
    for keep in &keeps {
        assert_eq!(keep.len(), 12, "{keep:?}");
        let (state, parent): (usize, usize) = (keep[2].parse().unwrap(), keep[3].parse().unwrap());
        assert_ne!(parent, state, "{keep:?}");
    }
}

/// Past `max_states`, the weakest state chains started from leaves them, and chains that add
/// coverage are still kept: exploration goes on with the pick set full, until the campaign
/// ends or finds `InvDistance`'s failure.
#[test]
fn a_full_pick_set_evicts_its_weakest_and_still_keeps_chains() {
    let settings = Settings {
        max_states: 4,
        calls: 3000,
        seed: 3,
        ..SHORT_CHAINS
    };
    let (verdict, events) = diagnosed("fuzz_full_picks", settings);
    assert!(
        matches!(
            verdict,
            Verdict::NoFailure {
                calls: 3000,
                states: 1..=4,
                ..
            } | Verdict::Fail { .. }
        ),
        "{verdict:?}"
    );
    let chains: Vec<_> = events
        .iter()
        .filter(|event| event[0] == "tree-chain")
        .collect();
    assert!(
        chains.iter().all(|chain| field(chain, 5) <= 4),
        "{chains:?}"
    );
    assert!(
        chains
            .iter()
            .any(|chain| chain[1] == "true" && field(chain, 5) == 4),
        "no chain kept with the pick set full"
    );
    assert!(
        events
            .iter()
            .any(|event| event[0] == "tree-evict" && event[1] == "picks")
    );
}

/// Past `max_tree_bytes`, leaves the chains started from leave the tree, and chains are still
/// kept after. Whether coverage is left to find after the first eviction is the seed's luck:
/// 13 of seeds 1 to 20 keep a chain after one, so this asks it of one of seeds 1 to 5.
#[test]
fn a_tree_over_its_budget_evicts_leaves() {
    let kept_after = (1..=5).any(|seed| {
        let settings = Settings {
            seed,
            calls: 3000,
            max_tree_bytes: 16 << 10,
            ..SHORT_CHAINS
        };
        let (verdict, events) = diagnosed("fuzz_tree_budget", settings);
        assert!(
            matches!(
                verdict,
                Verdict::NoFailure { calls: 3000, .. } | Verdict::Fail { .. }
            ),
            "{verdict:?}"
        );
        events
            .iter()
            .position(|event| {
                event[0] == "tree-evict" && event[1] == "bytes" && field(event, 2) > 0
            })
            .is_some_and(|first| {
                events[first..]
                    .iter()
                    .any(|event| event[0] == "tree-chain" && event[1] == "true")
            })
    });
    assert!(kept_after, "no chain kept after an eviction");
}

/// A chain's call is sometimes the call that made another kept state, made again as it was or
/// with one argument changed, or the call that made the state it is on, changed: each is run
/// onto the tree like a fresh one.
#[test]
fn a_kept_states_call_is_made_again_as_it_was_mutated_and_repeated() {
    let settings = Settings {
        calls: 1000,
        ..SETTINGS
    };
    let (_, events) = diagnosed("fuzz_transplant", settings);
    let kept = |maker: &str| {
        events
            .iter()
            .filter(|event| event[0] == "tree-keep" && event[1] == maker)
            .count()
    };
    assert!(kept("transplant") > 0 && kept("mutated") > 0 && kept("repeat") > 0);
    assert!(kept("call") > kept("transplant"));
}

/// The verdict of `InvDistanceTest`'s first invariant and the campaign's `--diagnose` events,
/// each without its time, from a run under `settings` recorded in `name`.
fn diagnosed(name: &str, settings: Settings) -> (Verdict, Vec<Vec<String>>) {
    let (root, index) = build_fixture("basic", name);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvDistanceTest")
        .unwrap();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(name)
        .join("diagnose");
    ouroboros_forge::diagnose::enable(&dir).unwrap();
    let mut results = fuzz::run(artifact, &index, &options, settings).results;
    ouroboros_forge::diagnose::finish().unwrap();
    let events = std::fs::read_to_string(dir.join("events.tsv")).unwrap();
    let events = events
        .lines()
        .map(|line| line.split('\t').skip(1).map(String::from).collect())
        .collect();
    (results.swap_remove(0).verdict, events)
}

/// Field `at` of `event`, a count.
fn field(event: &[String], at: usize) -> usize {
    event.get(at).unwrap().parse().unwrap()
}

/// The seeds of 8, at `calls` calls each, on which the fuzzer fails `name`'s one invariant,
/// with the counterexample's calls.
fn seeds_failing(fixture: &str, name: &str, calls_each: u64) -> Vec<Vec<String>> {
    let (root, index) = build_fixture("basic", fixture);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == name)
        .unwrap();
    (1..=8)
        .filter_map(|seed| {
            let settings = Settings {
                seed,
                calls: calls_each,
                ..SETTINGS
            };
            let results = fuzz::run(artifact, &index, &options, settings).results;
            let [result] = &results[..] else {
                panic!("{results:?}");
            };
            match &result.verdict {
                Verdict::Fail { .. } => Some(
                    calls(&result.verdict)
                        .into_iter()
                        .map(String::from)
                        .collect(),
                ),
                Verdict::NoFailure { .. } => None,
                other @ (Verdict::Pass { .. }
                | Verdict::ReplayMismatch { .. }
                | Verdict::Unknown { .. }
                | Verdict::Stuck(_)
                | Verdict::Bounded { .. }
                | Verdict::RevertAll { .. }
                | Verdict::Vacuous { .. }
                | Verdict::NotFound { .. }
                | Verdict::Max { .. }
                | Verdict::Rounding { .. }
                | Verdict::Error(_)) => panic!("seed {seed}: {other:?}"),
            }
        })
        .collect()
}

/// Morpho's market gate: `borrow` takes the market's whole struct and needs its hash to be a
/// market. The struct setUp created the market with is drawn whole, from setUp's event, so
/// every seed borrows, and nearly all from that market in one call; a seed may first create a
/// market of its own (7 of 8 borrow alone at seed 1's stream today).
#[test]
fn a_struct_an_event_of_set_up_showed_is_drawn_whole() {
    let found = seeds_failing("fuzz_market_set_up", "MarketSetUpTest", SETTINGS.calls);
    assert_eq!(found.len(), 8, "{found:?}");
    let alone = found.iter().filter(|calls| calls.len() == 1).count();
    assert!(alone >= 6, "{found:?}");
    for calls in found {
        assert!(
            calls
                .last()
                .is_some_and(|last| last.starts_with("Markets.borrow(")),
            "{calls:?}"
        );
    }
}

/// The struct a call created a market with is drawn whole for the next call that takes one,
/// so `borrow` follows a `create` that passed the gates with the same market. 6 seeds of 8
/// find it in 5000 calls, the rest still passing `create`'s gates, and none drawing members
/// one by one.
#[test]
fn a_struct_a_call_succeeded_with_is_drawn_whole() {
    let found = seeds_failing("fuzz_market_created", "MarketCreatedTest", 5000);
    assert!(found.len() >= 4, "{found:?}");
    for calls in found {
        assert!(
            calls
                .last()
                .is_some_and(|last| last.starts_with("Markets.borrow(")),
            "{calls:?}"
        );
    }
}

/// Morpho's `createMarket` gates: `open` needs a rate model and a ratio that are keys setUp
/// enabled in two mappings, checked in turn, and worked out at run time. The keys come from
/// setUp's writes: a call that looks a leaf up in either mapping is hinted its known keys, the
/// registry's own and not those a decoy holds at the same slots.
#[test]
fn a_key_a_mapping_holds_is_drawn_for_an_argument_looked_up_in_it() {
    let found = seeds_failing("fuzz_keyed", "KeyedTest", SETTINGS.calls);
    assert_eq!(found.len(), 8, "{found:?}");
    for calls in found {
        assert!(
            calls
                .last()
                .is_some_and(|last| last.starts_with("Registry.open(")),
            "{calls:?}"
        );
    }
}

/// LenderTester (chimera fixture): Morpho's market creation with a barebones setup, nothing
/// enabled. The campaign must enable the rate model and two ratios while the owner acts, then
/// open a market with each: two keys of two mappings the campaign itself filled, beside junk
/// rate models that pass the enabled check and revert at `borrowRate`. Needs live keys, a
/// state signature for "one market, two ratios", rarity to pick that state, adaptive key
/// draws, and a mapping's entries folded out of slot coverage. Seeds 1 to 20 at 20,000 calls:
/// 15 fail, 7 without the fold. Before the signatures and rarity, 0 of 8 seeds failed at 20,000
/// calls and 5 of 8 at a million.
#[test]
fn keys_the_campaign_enables_open_markets_with_more_than_one_ratio() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_lender");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    "LenderTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        config: ouroboros_evm::Config {
            isolate: false,
            ..options.config
        },
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "LenderTester")
        .unwrap();
    let mut failed = 0;
    for seed in 1..=20 {
        let settings = Settings {
            seed,
            calls: 20_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let result = results
            .iter()
            .find(|result| result.signature == "lender_createMarket(address,uint256)")
            .unwrap();
        match &result.verdict {
            Verdict::Fail { .. } => {
                failed += 1;
                // Two markets with the one rate model that answers and two ratios.
                let markets: Vec<&str> = calls(&result.verdict)
                    .into_iter()
                    .filter(|call| call.starts_with("LenderTester.lender_createMarket("))
                    .collect();
                let [first, second] = markets[..] else {
                    panic!("seed {seed}: {markets:?}");
                };
                let model = |call: &str| call.split(", ").next().map(str::to_owned);
                assert_eq!(model(first), model(second), "seed {seed}");
                assert_ne!(first, second, "seed {seed}");
            }
            Verdict::NoFailure { .. } => {}
            other @ (Verdict::Pass { .. }
            | Verdict::ReplayMismatch { .. }
            | Verdict::Unknown { .. }
            | Verdict::Stuck(_)
            | Verdict::Bounded { .. }
            | Verdict::RevertAll { .. }
            | Verdict::Vacuous { .. }
            | Verdict::NotFound { .. }
            | Verdict::Max { .. }
            | Verdict::Rounding { .. }
            | Verdict::Error(_)) => panic!("seed {seed}: {other:?}"),
        }
    }
    assert!(failed >= 12, "{failed} of 20 seeds");
}

/// Every 32nd kept chain rescores the states' rarity, in LenderTester's campaigns, which keep a
/// few dozen chains each at 20,000 calls.
#[test]
fn a_campaign_rescores_rarity_every_32_kept_chains() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_rescore");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    "LenderTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "LenderTester")
        .unwrap();
    // One record for all the campaigns, as `diagnose` keeps its first: each starts at its
    // `tree-root` line.
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fuzz_chimera_rescore/diagnose");
    ouroboros_forge::diagnose::enable(&dir).unwrap();
    for seed in 1..=5 {
        let settings = Settings {
            seed,
            calls: 20_000,
            ..SETTINGS
        };
        fuzz::run(artifact, &index, &options, settings);
    }
    ouroboros_forge::diagnose::finish().unwrap();
    let events = std::fs::read_to_string(dir.join("events.tsv")).unwrap();
    let mut campaigns: Vec<(usize, usize)> = Vec::new();
    for fields in events
        .lines()
        .map(|line| line.split('\t').skip(1).collect::<Vec<_>>())
    {
        match (fields[0], campaigns.last_mut()) {
            ("tree-root", _) => campaigns.push((0, 0)),
            ("tree-chain", Some((kept, _))) if fields[1] == "true" => *kept += 1,
            ("tree-rescore", Some((_, rescores))) => *rescores += 1,
            _ => {}
        }
    }
    assert_eq!(campaigns.len(), 5, "{campaigns:?}");
    for &(kept, rescores) in &campaigns {
        assert_eq!(rescores, kept / 32, "{campaigns:?}");
    }
    assert!(
        campaigns.iter().any(|&(kept, _)| kept >= 32),
        "{campaigns:?}"
    );
}

/// A diagnosed campaign reports, per function, the paths no call ran and where the closest
/// call left each (`frontier-*` lines). From the root, where nothing is enabled, Lender's
/// `createMarket` (0x34b62dd9) only reverts at `require(isIrmEnabled[irm])`: a reverted call
/// counts, and every deeper path leaves it at that one branch, on its jump, past the three
/// ABI checks. Over all states, seed 3's campaign creates markets, so the exit is no gap.
#[test]
fn a_diagnosed_campaign_reports_where_calls_leave_each_path() {
    // Lender's `createMarket`.
    const MARKET: &str = "34b62dd9";
    let settings = Settings {
        calls: 20_000,
        seed: 3,
        ..SETTINGS
    };
    let events = diagnosed_lender("fuzz_chimera_frontier", &[settings]).concat();
    let lines = |kind: &str, scope: &str, entry: &str| -> Vec<Vec<String>> {
        events
            .lines()
            .map(|line| {
                line.split('\t')
                    .skip(1)
                    .map(String::from)
                    .collect::<Vec<_>>()
            })
            .filter(|fields| fields[0] == kind && fields[1] == scope && fields[3] == entry)
            .collect()
    };
    let [function] = &lines("frontier-function", "0", MARKET)[..] else {
        panic!("{events}");
    };
    assert_eq!(function[5], "1", "{function:?}");
    let gaps = lines("frontier-gap", "0", MARKET);
    let exits: Vec<&Vec<String>> = gaps.iter().filter(|gap| gap[5] == "Leaf(Exit)").collect();
    let [exit] = exits[..] else {
        panic!("{gaps:?}");
    };
    assert_eq!(exit[9..11], ["jump", "3"], "{exit:?}");
    // Rerun, that call's branch there read `isIrmEnabled[irm]`: Lender's storage at the hash
    // of the tester's first argument and the mapping's slot.
    let lender = exit[11]
        .strip_prefix("derived(load(")
        .and_then(|rest| rest.strip_suffix(", hash(calldata[4], const)))"));
    assert!(
        lender.is_some_and(|lender| lender.parse::<Address>().is_ok()),
        "{exit:?}"
    );
    assert!(
        gaps.iter()
            .filter(|gap| gap[10] == "3")
            .all(|gap| gap[8] == exit[8] && gap[9] == "jump"),
        "{gaps:?}"
    );
    let gaps = lines("frontier-gap", "all", MARKET);
    assert!(gaps.iter().all(|gap| gap[5] != "Leaf(Exit)"), "{gaps:?}");
    // Each closest call, rerun from its state, ran its branch the way it had.
    let closest: Vec<Vec<String>> = events
        .lines()
        .map(|line| line.split('\t').skip(1).map(String::from).collect())
        .filter(|fields: &Vec<String>| fields[0] == "frontier-gap" && fields[6] != "-")
        .collect();
    assert!(closest.iter().any(|gap| gap[6] != "0"), "{closest:?}");
    assert!(closest.iter().all(|gap| gap[11] != "-"), "{closest:?}");
    // `switchActor` (0x6801b82e) always succeeds: its exit is reached through kept calls
    // alone, where a market's can also be in a call the tester's assert then reverts.
    let actor = "6801b82e";
    assert_eq!(
        lines("frontier-function", "all", actor).len(),
        1,
        "{events}"
    );
    let gaps = lines("frontier-gap", "all", actor);
    assert!(gaps.iter().all(|gap| gap[5] != "Leaf(Exit)"), "{gaps:?}");
}

/// The `--diagnose` events of a LenderTester campaign under each of `campaigns`, recorded in
/// `name`. Diagnostics are on once per process: the campaigns run one after another into one
/// record, each one's events the part it added.
fn diagnosed_lender(name: &str, campaigns: &[Settings]) -> Vec<String> {
    let (root, index) = build_fixture("chimera", name);
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    "LenderTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "LenderTester")
        .unwrap();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(name)
        .join("diagnose");
    ouroboros_forge::diagnose::enable(&dir).unwrap();
    let mut read = 0;
    campaigns
        .iter()
        .map(|&settings| {
            fuzz::run(artifact, &index, &options, settings);
            ouroboros_forge::diagnose::finish().unwrap();
            let events = std::fs::read_to_string(dir.join("events.tsv")).unwrap();
            let own = events[read..].to_owned();
            read = events.len();
            own
        })
        .collect()
}

/// Under a tree budget that evicts, a state's index goes to a later state: the frontier names
/// no call from a state that is gone, so every closest call reruns from its own state and
/// runs its branch the way it had.
#[test]
fn an_evicting_campaigns_closest_calls_are_from_states_it_holds() {
    let campaigns: Vec<Settings> = (1..=8)
        .map(|seed| Settings {
            calls: 5000,
            seed,
            max_tree_bytes: 16 << 10,
            ..SETTINGS
        })
        .collect();
    for (events, settings) in diagnosed_lender("fuzz_chimera_frontier_evicting", &campaigns)
        .iter()
        .zip(&campaigns)
    {
        let seed = settings.seed;
        let events: Vec<Vec<&str>> = events
            .lines()
            .map(|line| line.split('\t').skip(1).collect())
            .collect();
        assert!(
            events
                .iter()
                .any(|event| event[0] == "tree-evict" && event[1] == "bytes" && event[2] != "0"),
            "seed {seed}: no eviction"
        );
        let closest: Vec<&Vec<&str>> = events
            .iter()
            .filter(|event| event[0] == "frontier-gap" && event[6] != "-")
            .collect();
        assert_ne!(closest, Vec::<&Vec<&str>>::new(), "seed {seed}");
        assert!(
            closest.iter().all(|gap| gap[11] != "-"),
            "seed {seed}: {closest:?}"
        );
    }
}

/// A handler forwards `bytes` to a gate no artifact describes, etched in setUp: the fuzzer
/// draws calldata for the gate's functions from its dispatcher, so each seed sets the owner
/// to the handler, then unlocks.
#[test]
fn bytes_forwarded_to_code_no_artifact_describes_reach_its_functions() {
    let (root, index) = build_fixture("rawcode", "fuzz_rawcode");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "RawGateTest")
        .unwrap();
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 5000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let [result] = &results[..] else {
            panic!("{results:?}");
        };
        let calls = calls(&result.verdict);
        assert!(
            calls
                .iter()
                .any(|call| call.starts_with("GateHandler.anything(0x13af4035")),
            "seed {seed}: {:?}",
            result.verdict
        );
    }
}

/// The first-depositor attack on solmate's vault, under the victim's form of the property:
/// donate to the empty vault, deposit 1, and the next deposit loses up to the donation to
/// rounding. Most seeds find it within 10,000 calls.
#[test]
fn a_vault_depositor_losing_to_rounding_after_a_donation_fails_the_property() {
    let (root, index) = build_fixture("vault", "fuzz_vault");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InflationTest")
        .unwrap();
    let mut failed = 0;
    for seed in 1..=4 {
        let settings = Settings {
            seed,
            calls: 10_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let [result] = &results[..] else {
            panic!("{results:?}");
        };
        if matches!(result.verdict, Verdict::Fail { .. }) {
            assert!(
                calls(&result.verdict)
                    .iter()
                    .any(|call| call.starts_with("VaultHandler.donate(")),
                "seed {seed}: {:?}",
                result.verdict
            );
            failed += 1;
        }
    }
    assert!(failed >= 2, "{failed} of 4 seeds");
}

/// A target function's own assertion, `total != 3000` after adding a `uint8`, as a Recon
/// handler asserts: a state whose call came closer to failing it is kept, so totals step
/// toward 3000 across chains. Without it, no state past the first is kept and five calls
/// reach 1275 at most. Seeds 1 to 20 at 20,000 calls: 14 fail, none without it.
#[test]
fn a_target_call_coming_closer_to_its_assertion_keeps_its_state() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_closer");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    "CloserTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "CloserTester")
        .unwrap();
    let mut failed = 0;
    for seed in 1..=20 {
        let settings = Settings {
            seed,
            calls: 20_000,
            ..SETTINGS
        };
        let results = fuzz::run(artifact, &index, &options, settings).results;
        let result = results
            .iter()
            .find(|result| result.signature == "add(uint8)")
            .unwrap();
        if matches!(result.verdict, Verdict::Fail { .. }) {
            failed += 1;
        }
    }
    assert!(failed >= 5, "{failed} of 20 seeds");
}

/// The settings of a campaign that fuzzes for `timeout`, with the symbolic worker if `worker`.
/// Unblocking is off: it can work a guard's product back to an argument before the worker does.
fn timed(seed: u64, timeout: u64, worker: bool) -> Settings {
    Settings {
        seed,
        calls: u64::MAX,
        timeout: Some(Duration::from_secs(timeout)),
        symbolic_worker: worker,
        unblock: 0,
        ..SETTINGS
    }
}

/// The one call of `contract`'s failure under `settings`, checked by `holds`: what the
/// worker's answer from setUp's state made, replayed and shrunk.
fn worker_finds(
    index: &ouroboros_forge::artifacts::Index,
    options: &Options,
    contract: &str,
    holds: impl Fn(&str) -> bool,
) {
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    for seed in 1..=2 {
        let off = fuzz::run(artifact, index, options, timed(seed, 3, false));
        let [result] = off.results.as_slice() else {
            panic!("{:?}", off.results);
        };
        assert!(
            !matches!(result.verdict, Verdict::Fail { .. }),
            "{contract} seed {seed} without the worker: {:?}",
            result.verdict
        );
        assert!(off.symbolic.is_none());
        let on = fuzz::run(artifact, index, options, timed(seed, 60, true));
        let [result] = on.results.as_slice() else {
            panic!("{:?}", on.results);
        };
        let stats = on.symbolic.unwrap();
        let [only] = calls(&result.verdict)[..] else {
            panic!("{contract} seed {seed}: {:?} {stats:?}", result.verdict);
        };
        assert!(holds(only), "{contract} seed {seed}: {only}");
        assert!(
            stats.jobs > 0 && stats.novel > 0 && stats.run > 0 && stats.failed == 1,
            "{contract} seed {seed}: {stats:?}"
        );
    }
}

/// The two arguments of `call`, a call of `name` with two `uint64` arguments last.
fn last_two(call: &str, name: &str) -> Option<(u64, u64)> {
    let args = call
        .strip_prefix(name)?
        .strip_prefix('(')?
        .split_once(')')?
        .0;
    let mut args = args.rsplit(", ");
    let b = args.next()?.parse().ok()?;
    let a = args.next()?.parse().ok()?;
    Some((a, b))
}

/// Guards no fuzzer draw passes: a product of two arguments, as a branch and as a `require`
/// every drawn call reverts on, the same behind more static paths than the frontier lists gaps
/// for, and a square. The symbolic worker's descent from setUp's
/// storage, all the fuzzer keeps, solves each as new coverage, and the campaign runs its
/// call; without the worker no seed finds them.
#[test]
fn the_symbolic_worker_solves_guards_the_fuzzer_cannot() {
    let (root, index) = build_fixture("basic", "fuzz_worker");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let product = |(a, b): (u64, u64)| a > 2 && b > 2 && a.wrapping_mul(b) == 0x1234_5678_90ab_cdef;
    worker_finds(&index, &options, "WorkerProductTest", |call| {
        last_two(call, "Product.poke")
            .is_some_and(|(a, b)| product((a, b)) && a < (1 << 63) - 1 && b < (1 << 63) - 1)
    });
    worker_finds(&index, &options, "WorkerRequiredTest", |call| {
        last_two(call, "Required.poke")
            .is_some_and(|(a, b)| product((a, b)) && a < (1 << 63) - 1 && b < (1 << 63) - 1)
    });
    worker_finds(&index, &options, "WorkerWideTest", |call| {
        last_two(call, "Wide.poke")
            .is_some_and(|(a, b)| product((a, b)) && a < (1 << 63) - 1 && b < (1 << 63) - 1)
    });
    worker_finds(&index, &options, "WorkerSquareTest", |call| {
        call.strip_prefix("Square.poke(")
            .and_then(|rest| rest.split_once(')'))
            .and_then(|(a, _)| a.parse::<u64>().ok())
            .is_some_and(|a| a.wrapping_mul(a) == 0xa647_5f09_a2f2_a521)
    });
}

/// Under `--jobs`, the worker that fails the last open check tells the others, which stop: the
/// lead's symbolic worker solves `WorkerProductTest`'s product, which the other worker's
/// draws never reach, and the run returns soon after, not at its time limit.
#[test]
fn a_run_whose_every_check_failed_stops_every_worker() {
    let (root, index) = build_fixture("basic", "fuzz_worker_jobs");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "WorkerProductTest")
        .unwrap();
    let limit = 60;
    let settings = Settings {
        jobs: 2,
        ..timed(1, limit, true)
    };
    let started = Instant::now();
    let run = fuzz::run(artifact, &index, &options, settings);
    let took = started.elapsed();
    let [result] = run.results.as_slice() else {
        panic!("{:?}", run.results);
    };
    assert!(
        matches!(result.verdict, Verdict::Fail { .. }),
        "{:?}",
        result.verdict
    );
    assert!(took < Duration::from_secs(limit / 2), "{took:?}");
}

/// One gate guarding three stages through stored secrets: after the first stage both of the
/// gate's sides have run, so only solving it again over each new storage reaches the third.
/// The worker's descent does, a level each stage, the later stages covering nothing new and
/// answered as new state; the campaign without it stops at the first stage. The same holds
/// for the invariant written with `vm.assertLt`, whose comparison only the cheat records. The
/// run credits the first stage's coverage to the worker.
#[test]
fn the_symbolic_worker_solves_a_shared_gate_again_from_each_new_storage() {
    let (root, index) = build_fixture("basic", "fuzz_worker_staged");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    for (name, seed) in ["WorkerStagedTest", "WorkerStagedCheatTest"]
        .into_iter()
        .flat_map(|name| (1..=2).map(move |seed| (name, seed)))
    {
        let artifact = index
            .artifacts()
            .iter()
            .find(|artifact| artifact.name == name)
            .unwrap();
        let off = fuzz::run(artifact, &index, &options, timed(seed, 3, false));
        let [result] = off.results.as_slice() else {
            panic!("{:?}", off.results);
        };
        assert!(
            !matches!(result.verdict, Verdict::Fail { .. }),
            "{name} seed {seed} without the worker: {:?}",
            result.verdict
        );
        let on = fuzz::run(artifact, &index, &options, timed(seed, 90, true));
        let [result] = on.results.as_slice() else {
            panic!("{:?}", on.results);
        };
        let stats = on.symbolic.unwrap();
        let steps = calls(&result.verdict);
        assert_eq!(steps.len(), 3, "{name} seed {seed}: {steps:?} {stats:?}");
        assert!(
            steps.iter().all(|call| call.starts_with("Staged.step(")),
            "{name} seed {seed}: {steps:?}"
        );
        // Stages 2 and 3 cover nothing new: only the new-state fallback asks for them, from
        // one descent or, when one runs out of time under load, the next.
        assert!(
            stats.fallback >= 2 && stats.kept >= 2,
            "{name} seed {seed}: {stats:?}"
        );
        // The first stage is the worker's find, and the run says so.
        let worker = on.found.get("symbolic");
        assert!(
            worker.calls >= 1 && worker.paths + worker.slots >= 1,
            "{name} seed {seed}: {}",
            on.found
        );
        assert_eq!(
            off.found.get("symbolic"),
            Default::default(),
            "{}",
            off.found
        );
        // The fuzzer's own fresh calls: plain, or with a wait from the dictionary.
        let fresh = off.found.get("call").calls + off.found.get("delay-dictionary").calls;
        assert!(fresh >= 1, "{}", off.found);
    }
}

/// Each `DomainGuards` handler's domains from the setUp state (input-domains design, 9):
/// every one of the 256 inputs that succeeds ran the paths of a domain whose box holds it,
/// every input in an Exact domain's box runs that domain's paths, and the domains have the
/// shapes the guards give.
#[test]
fn every_succeeding_input_lies_in_its_paths_domain_and_exact_ones_hold_only_their_paths() {
    let (root, index) = build_fixture("basic", "fuzz_domains");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    let shapes = with_probe(artifact, &index, &options, |probe| {
        let handlers: Vec<_> = probe
            .handlers()
            .filter(|(contract, ..)| *contract == "DomainGuards")
            .map(|(_, address, function)| (address, function.clone()))
            .filter(|(_, function)| {
                function.inputs.len() == 1 && function.inputs[0].ty.ends_with("int8")
            })
            .collect();
        assert_eq!(handlers.len(), 7, "{handlers:?}");
        let sender = probe.senders()[0];
        let mut shapes = BTreeMap::new();
        for (target, function) in handlers {
            let scalar = if function.inputs[0].ty == "int8" {
                Scalar::Int(Width::new(8).unwrap())
            } else {
                Scalar::Uint(Width::new(8).unwrap())
            };
            let arg = |x: u64| vec![ArgValue::Scalar(scalar, U256::from(x))];
            let answer = probe.domains(target, &function, Budget::default()).unwrap();
            assert_eq!(answer.cut, None, "{}", function.name);
            // Each domain by the id of the paths its witness ran.
            let mut by_path = BTreeMap::new();
            for found in &answer.found {
                let id = probe
                    .run(target, &function, &found.witness.args, found.witness.sender)
                    .unwrap_or_else(|| panic!("{}: {found:?}'s witness fails", function.name));
                by_path.insert(id, found);
            }
            for x in 0..256 {
                let Some(id) = probe.run(target, &function, &arg(x), sender) else {
                    continue;
                };
                let found = by_path
                    .get(&id)
                    .unwrap_or_else(|| panic!("{}({x}) ran paths no domain has", function.name));
                let pieces = &found.leaves[0];
                assert!(
                    pieces.is_empty() || pieces.iter().any(|piece| piece.contains(U256::from(x))),
                    "{}({x}) lies outside {pieces:?}",
                    function.name
                );
            }
            for (&id, found) in &by_path {
                if found.label != Label::Exact {
                    continue;
                }
                for x in 0..256 {
                    let inside = found.leaves[0].is_empty()
                        || found.leaves[0]
                            .iter()
                            .any(|piece| piece.contains(U256::from(x)));
                    if inside {
                        assert_eq!(
                            probe.run(target, &function, &arg(x), sender),
                            Some(id),
                            "{}({x}) lies in the Exact {:?} but leaves its paths",
                            function.name,
                            found.leaves[0]
                        );
                    }
                }
            }
            let shape: Vec<_> = answer
                .found
                .iter()
                .map(|found| {
                    let pieces: Vec<_> = found.leaves[0]
                        .iter()
                        .map(|piece| (piece.lo().to::<u64>(), piece.hi().to::<u64>()))
                        .collect();
                    (pieces, found.label == Label::Exact)
                })
                .collect();
            shapes.insert(function.name.clone(), shape);
        }
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| *contract == "DomainGuards" && function.name == "sum")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let answer = probe.domains(target, &function, Budget::default()).unwrap();
        let [found] = answer.found.as_slice() else {
            panic!("{answer:?}");
        };
        // Each of a and b lies in [0, 100], but not every pair of them sums to 100.
        assert!(matches!(found.label, Label::Hint(_)), "{found:?}");
        let byte = Scalar::Uint(Width::new(8).unwrap());
        for a in 0..256 {
            for b in (0..256).step_by(5) {
                let args = [
                    ArgValue::Scalar(byte, U256::from(a)),
                    ArgValue::Scalar(byte, U256::from(b)),
                ];
                if probe.run(target, &function, &args, sender).is_some() {
                    for (leaf, x) in found.leaves.iter().zip([a, b]) {
                        assert!(
                            leaf.iter().any(|piece| piece.contains(U256::from(x))),
                            "sum({a}, {b}) outside {leaf:?}"
                        );
                    }
                }
            }
        }
        shapes
    })
    .unwrap();
    let exact = |pieces: &[(u64, u64)]| vec![(pieces.to_vec(), true)];
    assert_eq!(shapes["range"], exact(&[(10, 200)]));
    assert_eq!(shapes["notEqual"], exact(&[(0, 76), (78, 255)]));
    assert_eq!(shapes["signedRange"], exact(&[(0, 6), (251, 255)]));
    assert_eq!(shapes["wrapped"], exact(&[(156, 205)]));
    assert_eq!(shapes["masked"], exact(&[(5, 245)]));
    assert_eq!(shapes["nested"], exact(&[(3, 255)]));
    assert_eq!(shapes["branches"].len(), 3, "{:?}", shapes["branches"]);
}

/// An address argument is a member of the address pool or fresh, as in the invariant search:
/// no domain passes a guard only the cheat address meets, and one holds the callee's address.
#[test]
fn a_requests_address_arguments_come_from_the_address_pool() {
    let (root, index) = build_fixture("basic", "fuzz_address_pool");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let handler = |name: &str| {
            probe
                .handlers()
                .find(|(contract, _, function)| {
                    *contract == "DomainGuards" && function.name == name
                })
                .map(|(_, address, function)| (address, function.clone()))
                .unwrap()
        };
        let (target, function) = handler("isCheats");
        let answer = probe.domains(target, &function, Budget::default()).unwrap();
        assert!(
            answer.cut.is_none() && answer.found.is_empty(),
            "{answer:?}"
        );
        let (target, function) = handler("isCheck");
        let answer = probe.domains(target, &function, Budget::default()).unwrap();
        let [found] = answer.found.as_slice() else {
            panic!("{answer:?}");
        };
        let sender = found.witness.sender;
        assert!(
            probe
                .run(target, &function, &found.witness.args, sender)
                .is_some(),
            "{found:?}"
        );
    })
    .unwrap();
}

/// A request asked at a call fixes the argument a storage key is made of at the call's value
/// and keeps the other symbolic: `capped(4, 7)` reads `caps[4 % 3]`, so `x` lies in `[0, 80]`,
/// exactly, with `id` at 4. Its answer isn't complete: another `id` may pass where this one
/// doesn't. Asked again knowing `id` keys storage, it skips the exploration that finds it.
#[test]
fn a_request_fixes_the_argument_a_storage_key_is_made_of() {
    let (root, index) = build_fixture("basic", "fuzz_keyed_argument");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| {
                *contract == "DomainGuards" && function.name == "capped"
            })
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let word = Scalar::Uint(Width::WORD);
        let args = [
            ArgValue::Scalar(word, U256::from(4)),
            ArgValue::Scalar(word, U256::from(7)),
        ];
        let answer = probe
            .domains_at(
                target,
                &function,
                (&args, probe.senders()[0], U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(answer.spent.fixed, 1, "{answer:?}");
        // The first exploration stops at the first path that read a key made of `id`, a
        // machine short of running it out.
        assert_eq!(answer.spent.machines, 5, "{answer:?}");
        assert!(answer.cut.is_none() && !answer.complete, "{answer:?}");
        let [found] = answer.found.as_slice() else {
            panic!("{answer:?}");
        };
        assert_eq!(found.label, Label::Exact, "{found:?}");
        let ranges: Vec<Vec<(U256, U256)>> = found
            .leaves
            .iter()
            .map(|pieces| {
                pieces
                    .iter()
                    .map(|piece| (piece.lo(), piece.hi()))
                    .collect()
            })
            .collect();
        assert_eq!(
            ranges,
            [
                vec![(U256::from(4), U256::from(4))],
                vec![(U256::ZERO, U256::from(80))]
            ]
        );
        // `caps[id % 3]` is no entry keyed by `id` itself: `id` stays at the call's value.
        let keyed = [Keyed {
            at: 0,
            mapping: None,
        }];
        assert_eq!(answer.keyed, keyed);
        // Told that `id` keys storage, the next request fixes it up front: one exploration,
        // the same domain.
        let again = probe
            .domains_at(
                target,
                &function,
                (&args, probe.senders()[0], U256::ZERO),
                &answer.keyed,
                Budget::default(),
            )
            .unwrap();
        assert_eq!((again.spent.fixed, again.keyed.as_slice()), (1, &keyed[..]));
        assert!(again.spent.machines < answer.spent.machines, "{again:?}");
        assert_eq!(again.found.len(), 1);
        assert_eq!(again.found[0].leaves, found.leaves);
    })
    .unwrap();
}

/// An argument that keys a mapping by itself is fixed at the call's value if the mapping
/// lists it, else at a key it lists, the one the value picks: `caps` lists 0, 1 and 2, so
/// `listedCap(7, _)` asks at `id` 1 (7 mod 3), where `x` lies in `[0, 80]`, and
/// `listedCap(2, _)` at 2, `[0, 120]`. Told up front, a request makes the same choice.
#[test]
fn a_request_fixes_an_unlisted_key_at_one_its_mapping_lists() {
    let (root, index) = build_fixture("basic", "fuzz_listed_key");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| {
                *contract == "DomainGuards" && function.name == "listedCap"
            })
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let word = Scalar::Uint(Width::WORD);
        let ask = |id: u64, keyed: &[Keyed]| {
            let args = [
                ArgValue::Scalar(word, U256::from(id)),
                ArgValue::Scalar(word, U256::from(5)),
            ];
            probe
                .domains_at(
                    target,
                    &function,
                    (&args, probe.senders()[0], U256::ZERO),
                    keyed,
                    Budget::default(),
                )
                .unwrap()
        };
        let point = |value: u64| vec![(U256::from(value), U256::from(value))];
        let up_to = |value: u64| vec![(U256::ZERO, U256::from(value))];
        let answer = ask(7, &[]);
        assert_eq!(ranges(&answer), [[point(1), up_to(80)]], "{answer:?}");
        let [keyed] = answer.keyed.as_slice() else {
            panic!("{answer:?}");
        };
        assert_eq!(
            (keyed.at, keyed.mapping.map(|(_, slot)| slot.is_zero())),
            (0, Some(false))
        );
        let answer = ask(2, &[]);
        assert_eq!(ranges(&answer), [[point(2), up_to(120)]], "{answer:?}");
        let again = ask(7, &[*keyed]);
        assert_eq!(ranges(&again), [[point(1), up_to(80)]], "{again:?}");
        assert_eq!(again.keyed, [*keyed]);
    })
    .unwrap();
}

/// A request stops after its budget of machines or its time: the answer says it was cut,
/// every domain it found is only a hint, and a path returned after its time is left undecided.
#[test]
fn a_request_stops_at_its_budget_of_paths_machines_or_time() {
    let (root, index) = build_fixture("basic", "fuzz_machine_budget");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| {
                *contract == "DomainGuards" && function.name == "branches"
            })
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let whole = probe.domains(target, &function, Budget::default()).unwrap();
        assert!(
            whole.cut.is_none() && !whole.exhausted && whole.found.len() == 3,
            "{whole:?}"
        );
        assert!(whole.spent.machines > 2, "{:?}", whole.spent);
        let cut = probe
            .domains(
                target,
                &function,
                Budget {
                    machines: 2,
                    ..Budget::default()
                },
            )
            .unwrap();
        assert_eq!(
            cut.cut.as_deref(),
            Some("the budget of 2 machines"),
            "{cut:?}"
        );
        assert!(cut.exhausted && cut.found.len() < 3, "{cut:?}");
        let few = probe
            .domains(
                target,
                &function,
                Budget {
                    paths: 2,
                    ..Budget::default()
                },
            )
            .unwrap();
        assert_eq!(few.cut.as_deref(), Some("the budget of 2 paths"), "{few:?}");
        assert!(few.exhausted, "{few:?}");
        assert!(
            cut.found.iter().all(|found| found.label != Label::Exact),
            "{cut:?}"
        );
        // With no time, the exploration stops at its first machine.
        let late = probe
            .domains(
                target,
                &function,
                Budget {
                    time: Duration::ZERO,
                    ..Budget::default()
                },
            )
            .unwrap();
        assert_eq!(
            late.cut.as_deref(),
            Some("the time limit of 0ns"),
            "{late:?}"
        );
        assert_eq!(late.spent.machines, 1, "{:?}", late.spent);
        assert!(
            late.found.iter().all(|found| found.label != Label::Exact),
            "{late:?}"
        );
    })
    .unwrap();
    // A path returned after the time is left undecided: a handler with no fork returns from
    // the one machine a request with no time follows, and gives no domain.
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsStraightTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| *contract == "DomainStraight" && function.name == "set")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let whole = probe.domains(target, &function, Budget::default()).unwrap();
        assert_eq!(whole.found.len(), 1, "{whole:?}");
        assert_eq!(whole.spent.late, 0, "{:?}", whole.spent);
        let late = probe
            .domains(
                target,
                &function,
                Budget {
                    time: Duration::ZERO,
                    ..Budget::default()
                },
            )
            .unwrap();
        assert_eq!(late.spent.returned, 1, "{:?}", late.spent);
        assert_eq!(late.spent.late, 1, "{:?}", late.spent);
        assert!(late.found.is_empty(), "{late:?}");
    })
    .unwrap();
}

/// The branch checker alone proves a range, a signed range and a guard in a callee Exact:
/// without the solver the domains, labels included, are the solver's, no query is made,
/// and each Exact one is counted as settled by the branch checker.
#[test]
fn the_branch_checker_alone_proves_simple_guards_exact() {
    let (root, index) = build_fixture("basic", "fuzz_branch_only");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let handlers: Vec<_> = probe
            .handlers()
            .filter(|(contract, _, function)| {
                *contract == "DomainGuards"
                    && ["range", "signedRange", "nested"].contains(&function.name.as_str())
            })
            .map(|(_, address, function)| (address, function.clone()))
            .collect();
        assert_eq!(handlers.len(), 3, "{handlers:?}");
        let shown = |answer: &ouroboros_forge::runner::domain::Answer| {
            answer
                .found
                .iter()
                .map(|found| (found.leaves.clone(), found.label.clone()))
                .collect::<Vec<_>>()
        };
        for (target, function) in handlers {
            let both = probe.domains(target, &function, Budget::default()).unwrap();
            let alone = probe
                .domains(
                    target,
                    &function,
                    Budget {
                        solver: false,
                        ..Budget::default()
                    },
                )
                .unwrap();
            assert_eq!(shown(&alone), shown(&both), "{}", function.name);
            assert_eq!(
                alone.spent.queries, 0,
                "{}: {:?}",
                function.name, alone.spent
            );
            let exact = alone
                .found
                .iter()
                .filter(|found| found.label == Label::Exact)
                .count();
            assert!(exact >= 1, "{}: {alone:?}", function.name);
            assert_eq!(
                alone.spent.branch_exact, exact,
                "{}: {:?}",
                function.name, alone.spent
            );
        }
    })
    .unwrap();
}

/// A domain's footprint is what its conditions on inputs read: a slot, a sender's mapping
/// entry as its whole account, the clock, the balances; never the counter every handler
/// bumps, whose overflow check involves no input. And the code of the accounts it ran.
#[test]
fn a_footprint_holds_what_conditions_on_inputs_read() {
    let (root, index) = build_fixture("basic", "fuzz_footprints");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        let handler = |probe: &ouroboros_forge::fuzz::domains::Probe<'_, '_>, name: &str| {
            probe
                .handlers()
                .find(|(contract, _, function)| {
                    *contract == "DomainGuards" && function.name == name
                })
                .map(|(_, address, function)| (address, function.clone()))
                .unwrap()
        };
        let word = |x: u64| vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(x))];
        let byte = |x: u64| {
            vec![ArgValue::Scalar(
                Scalar::Uint(Width::new(8).unwrap()),
                U256::from(x),
            )]
        };
        let mut footprint = |name: &str, args: &[ArgValue<U256>]| {
            let (target, function) = handler(probe, name);
            (
                target,
                probe.footprint(target, &function, args, sender).unwrap(),
            )
        };
        // Only the code it ran: the guards' own.
        let (guards, range) = footprint("range", &byte(20));
        assert_eq!(
            range,
            Footprint {
                codes: BTreeSet::from([guards]),
                ..Footprint::default()
            }
        );
        let (guards, limited) = footprint("belowLimit", &word(5));
        assert_eq!(limited.slots.len(), 1, "{limited:?}");
        assert!(limited.slots.iter().all(|&(address, _)| address == guards));
        assert!(limited.accounts.is_empty() && !limited.balances && !limited.clock);
        let (guards, allowance) = footprint("withinAllowance", &word(0));
        assert_eq!(
            allowance.accounts.iter().copied().collect::<Vec<_>>(),
            [guards]
        );
        let (_, timed) = footprint("beforeNow", &word(0));
        assert!(timed.clock && timed.slots.is_empty(), "{timed:?}");
        let (_, funded) = footprint("withinBalance", &word(0));
        assert!(funded.balances && funded.slots.is_empty(), "{funded:?}");
    })
    .unwrap();
}

/// With `--domains`, calls drawn from the window's domain open it; the other fresh calls
/// rarely do. The same seed gives the same run, requests and draws included.
#[test]
fn calls_drawn_from_a_domain_pass_its_guard_and_repeat_with_the_seed() {
    let (root, index) = build_fixture("basic", "fuzz_domain_draws");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsWindowTest")
        .unwrap();
    let settings = Settings {
        calls: 400,
        domains: Some(answered_at_once()),
        ..SETTINGS
    };
    let run = fuzz::run(artifact, &index, &options, settings);
    let stats = run.domains.unwrap();
    assert!(stats.requests >= 1 && stats.domains >= 1, "{stats:?}");
    assert!(stats.drawn >= 50, "{stats:?}");
    assert_eq!(stats.drawn_succeeded, stats.drawn, "{stats:?}");
    // Every drawn call is counted under its domain's label and ran that domain's path.
    let [exact, hint] = stats.drawn_by_label;
    assert_eq!(exact.calls + hint.calls, stats.drawn, "{stats:?}");
    assert_eq!(exact.on_path + hint.on_path, stats.drawn, "{stats:?}");
    assert!(stats.fresh_succeeded * 10 < stats.fresh, "{stats:?}");
    let again = fuzz::run(artifact, &index, &options, settings);
    assert_eq!(again.domains, run.domains);
    let verdicts = |run: &fuzz::Run| {
        run.results
            .iter()
            .map(|result| (result.signature.clone(), result.verdict.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(verdicts(&again), verdicts(&run));
    // Off, no request is made.
    let off = fuzz::run(
        artifact,
        &index,
        &options,
        Settings {
            domains: None,
            ..settings
        },
    );
    assert_eq!(off.domains, None);
}

/// A handler whose own calls succeed never stalls, so it is never asked about and no call
/// of it is drawn: the campaign runs as without `--domains`.
#[test]
fn a_handler_the_fuzzer_passes_gets_no_domains() {
    let (root, index) = build_fixture("basic", "fuzz_domain_straight");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsStraightTest")
        .unwrap();
    let settings = Settings {
        calls: 400,
        domains: Some(answered_at_once()),
        ..SETTINGS
    };
    let stats = fuzz::run(artifact, &index, &options, settings)
        .domains
        .unwrap();
    assert!(stats.fresh > 100, "{stats:?}");
    assert_eq!((stats.requests, stats.drawn), (0, 0), "{stats:?}");
}

/// A request goes out from whatever state the chain is in when a domain doesn't hold
/// there, mid-chain among them; the tree holds that state until the answer is taken, even
/// when the chain is thrown away, so no answer is dropped.
#[test]
fn answers_are_taken_from_the_state_they_were_asked_in_even_mid_chain() {
    let (root, index) = build_fixture("basic", "fuzz_domain_moving");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsMovingWindowTest")
        .unwrap();
    let settings = Settings {
        calls: 2000,
        domains: Some(answered_at_once()),
        ..SETTINGS
    };
    let stats = fuzz::run(artifact, &index, &options, settings)
        .domains
        .unwrap();
    assert!(stats.requests >= 3, "{stats:?}");
    assert_eq!(stats.dropped, 0, "{stats:?}");
    assert!(stats.drawn_succeeded >= 1, "{stats:?}");
}

/// The revert report counts every call the campaign made, by function: its drawn and
/// undirected columns agree with the domain stats, the drawn calls past the window's guard
/// never revert while nearly every undirected one does, each revert is an empty one (a
/// bare `require`), and the same seed gives the same tallies. Written twice to one
/// directory, the second report reads the first's rates as the previous ones.
#[test]
fn the_revert_report_counts_each_call_by_how_its_arguments_were_chosen() {
    let (root, index) = build_fixture("basic", "fuzz_revert_report");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsWindowTest")
        .unwrap();
    let settings = Settings {
        calls: 400,
        domains: Some(answered_at_once()),
        ..SETTINGS
    };
    let run = fuzz::run(artifact, &index, &options, settings);
    let stats = run.domains.unwrap();
    let tallies = &run.reverts.functions;
    let names: Vec<&str> = tallies.keys().map(String::as_str).collect();
    assert_eq!(names, ["DomainWindow.senderWindow", "DomainWindow.window"]);
    let sum = |column: fn(&fuzz::reverts::Tally) -> u64| tallies.values().map(column).sum::<u64>();
    assert_eq!(sum(|tally| tally.drawn.0), stats.drawn);
    assert_eq!(
        sum(|tally| tally.drawn.1),
        stats.drawn - stats.drawn_succeeded
    );
    assert_eq!(sum(|tally| tally.undirected.0), stats.fresh);
    assert_eq!(
        sum(|tally| tally.undirected.1),
        stats.fresh - stats.fresh_succeeded
    );
    assert_eq!(sum(|tally| tally.drawn.1), 0, "{tallies:?}");
    assert!(
        sum(|tally| tally.undirected.1) * 10 > sum(|tally| tally.undirected.0) * 9,
        "{tallies:?}"
    );
    for tally in tallies.values() {
        assert!(
            tally.drawn.0 + tally.undirected.0 <= tally.calls,
            "{tally:?}"
        );
        assert_eq!(
            tally.reasons.values().sum::<u64>(),
            tally.reverts,
            "{tally:?}"
        );
        assert!(
            tally
                .reasons
                .keys()
                .all(|reason| *reason == fuzz::reverts::Reason::Empty),
            "{tally:?}"
        );
    }
    let again = fuzz::run(artifact, &index, &options, settings);
    assert_eq!(again.reverts, run.reverts);
    // A directory of its own, outside the fixture's sources: start without an earlier run's
    // report.
    let dir = std::env::temp_dir().join(format!("ouroboros-reverts-{}", std::process::id()));
    if dir.exists() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
    run.reverts.write(&dir, &index).unwrap();
    let first = std::fs::read_to_string(dir.join("reverts.json")).unwrap();
    run.reverts.write(&dir, &index).unwrap();
    let second: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(dir.join("reverts.json")).unwrap()).unwrap();
    let first: serde_json::Value = serde_json::from_str(&first).unwrap();
    for (before, after) in first["functions"]
        .as_array()
        .unwrap()
        .iter()
        .zip(second["functions"].as_array().unwrap())
    {
        assert!(before["previous_revert_rate"].is_null());
        assert_eq!(after["previous_revert_rate"], before["revert_rate"]);
        assert_eq!(after["change"], serde_json::json!(0.0));
    }
    let html = std::fs::read_to_string(dir.join("reverts.html")).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(html.contains("DomainWindow.window") && html.contains("empty revert"));
}

/// Echidna's constraint-discovery RFC (#1409, reworked as #1649) on its own fixture, ported
/// in `EchidnaRfc.t.sol`: each handler's one domain is Exact and has the bounds the RFC's
/// tests expect, the stateful one narrowed once `lowerLimit()` has run, as its cross-contract
/// test asks; and on the guards whose wrapped and negative values #1649 lost, both pieces.
/// Each piece's ends pass on the concrete interpreter and the values just past them don't.
#[test]
fn the_echidna_rfc_fixtures_get_the_bounds_its_tests_expect_and_keep_what_it_lost() {
    let (root, index) = build_fixture("basic", "fuzz_echidna_rfc");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "EchidnaRfcTest")
        .unwrap();
    let max = U256::MAX;
    let n = U256::from;
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        // The pieces of each leaf of each of `name`'s domains, all Exact, their ends checked.
        let domains = |probe: &mut Probe<'_, '_>, contract: &str, name: &str| {
            let (target, function) = probe
                .handlers()
                .find(|(c, _, function)| *c == contract && function.name == name)
                .map_or_else(
                    || panic!("no {contract}.{name}"),
                    |(_, address, function)| (address, function.clone()),
                );
            let answer = probe.domains(target, &function, Budget::default()).unwrap();
            assert!(
                answer.cut.is_none() && !answer.found.is_empty(),
                "{name}: {answer:?}"
            );
            let mut all = Vec::new();
            // Whether some domain holds every argument of `args`, each a word.
            let held = |args: &[ArgValue<U256>]| {
                answer.found.iter().any(|found| {
                    found.leaves.iter().enumerate().all(|(leaf, pieces)| {
                        let Some(ArgValue::Scalar(_, x)) = args.get(leaf) else {
                            panic!("{name}: argument {leaf} isn't a word: {args:?}");
                        };
                        pieces.iter().any(|piece| piece.contains(*x))
                    })
                })
            };
            for found in &answer.found {
                assert_eq!(found.label, Label::Exact, "{name}: {found:?}");
                for (leaf, pieces) in found.leaves.iter().enumerate() {
                    for piece in pieces {
                        let mut ends = vec![piece.lo(), piece.hi()];
                        ends.extend(piece.lo().checked_sub(n(1)));
                        ends.extend(piece.hi().checked_add(n(1)));
                        for x in ends {
                            let args = input::set_leaf(&found.witness.args, leaf, x);
                            assert_eq!(
                                probe.run(target, &function, &args, sender).is_some(),
                                held(&args),
                                "{name} leaf {leaf} at {x}: {pieces:?}"
                            );
                        }
                    }
                }
                all.push(
                    found
                        .leaves
                        .iter()
                        .map(|pieces| {
                            pieces
                                .iter()
                                .map(|piece| (piece.lo(), piece.hi()))
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>(),
                );
            }
            all.sort();
            all
        };
        // `name`'s one domain.
        let domain = |probe: &mut Probe<'_, '_>, contract: &str, name: &str| {
            let mut all = domains(probe, contract, name);
            assert_eq!(all.len(), 1, "{name}: {all:?}");
            all.remove(0)
        };
        assert_eq!(
            domain(probe, "ConstraintDiscovery", "constrained"),
            [
                vec![(n(31), max - n(1))],
                vec![(n(0), max)],
                vec![(n(0x99), max)],
                vec![(n(0), n(0x888))]
            ]
        );
        assert_eq!(
            domain(probe, "Ranges", "intersected"),
            [vec![(n(10), n(19))], vec![(n(0), n(99))]]
        );
        // "widens ordinary branches across successful paths": a domain per path, together
        // [10, max], the bound the RFC's test expects.
        assert_eq!(
            domains(probe, "Ranges", "widened"),
            [vec![vec![(n(10), n(19))]], vec![vec![(n(20), max)]]]
        );
        // "drops constraints absent from another successful path": the RFC keeps no bound;
        // each path keeps its own.
        assert_eq!(
            domains(probe, "Ranges", "dropped"),
            [
                vec![vec![(n(0), n(0))], vec![(n(0), max)], vec![(n(0), n(30))]],
                vec![vec![(n(1), n(1))], vec![(n(0), n(20))], vec![(n(0), max)]],
            ]
        );
        let ranges = [
            ("wraps", vec![(n(0), n(52)), (max - n(99), max)]),
            ("signedRange", vec![(n(0), n(100)), (max - n(99), max)]),
            ("negative", vec![(max - n(99), max - n(9))]),
            ("nonzero", vec![(n(1), n(9))]),
            ("offset", vec![(n(1005), n(1005))]),
        ];
        for (name, pieces) in ranges {
            assert_eq!(domain(probe, "Ranges", name), [pieces], "{name}");
        }
        // After `lowerLimit()`, x4's bound is the lowered limit.
        let (target, lower) = probe
            .handlers()
            .find(|(c, _, function)| *c == "ConstraintDiscovery" && function.name == "lowerLimit")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        assert!(probe.keep(target, &lower, &[], sender));
        assert_eq!(
            domain(probe, "ConstraintDiscovery", "constrained")[3],
            [(n(0), n(0x123))]
        );
    })
    .unwrap();
}

/// With coverage and domains on, `StagedWindow.window` stalls and is asked about: its exit past
/// the window is witnessed, the exit `x == low` that can't follow the window is refuted,
/// since every request came back complete; with a budget of one path the requests are cut
/// and refute nothing.
#[test]
fn a_complete_request_refutes_the_exit_no_input_reaches() {
    let (root, index) = build_fixture("basic", "fuzz_path_stages");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PathStagesTest")
        .unwrap();
    runner::coverage::enable();
    let dir = std::env::temp_dir().join(format!("ouroboros-path-stages-{}", std::process::id()));
    let window = |name: &str, domains: fuzz::Domains| {
        let settings = Settings {
            calls: 400,
            domains: Some(domains),
            ..SETTINGS
        };
        let run = fuzz::run(artifact, &index, &options, settings);
        let out = dir.join(name);
        run.paths.write(&out, None).unwrap();
        let text = std::fs::read_to_string(out.join("paths.json")).unwrap();
        let report: serde_json::Value = serde_json::from_str(&text).unwrap();
        let [window] = &report["functions"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|function| function["signature"] == "window(uint256)")
            .cloned()
            .collect::<Vec<_>>()[..]
        else {
            panic!("{text}");
        };
        window.clone()
    };
    let complete = window("complete", answered_at_once());
    let cut = window(
        "cut",
        fuzz::Domains {
            budget: Budget {
                paths: 1,
                ..Budget::default()
            },
            ..answered_at_once()
        },
    );
    let _ = std::fs::remove_dir_all(&dir);
    let stages = &complete["stages"];
    let count = |of: &serde_json::Value, name: &str| of[name].as_u64().unwrap();
    assert!(count(stages, "asked") >= 1, "{complete}");
    assert_eq!(
        count(stages, "complete"),
        count(stages, "asked"),
        "{complete}"
    );
    assert!(count(stages, "witnessed") >= 1, "{complete}");
    assert_eq!(count(stages, "refuted"), 1, "{complete}");
    let refuted: Vec<&serde_json::Value> = complete["unreached"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|unreached| unreached["stage"] == "refuted")
        .collect();
    assert!(
        matches!(&refuted[..], [exit] if exit["end"] == "exit"),
        "{complete}"
    );
    let stages = &cut["stages"];
    assert!(count(stages, "asked") >= 1, "{cut}");
    assert_eq!(
        (count(stages, "complete"), count(stages, "refuted")),
        (0, 0),
        "{cut}"
    );
}

/// Under `--diagnose`, each request's solving time is split into finding witnesses,
/// bounding the boxes and deciding exactness, as the three columns before the arguments it
/// fixed: parts of it, so they add up to no more than it.
#[test]
fn a_diagnosed_request_splits_its_solving_time() {
    let (root, index) = build_fixture("basic", "fuzz_request_times");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PathStagesTest")
        .unwrap();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fuzz_request_times/diagnose");
    ouroboros_forge::diagnose::enable(&dir).unwrap();
    let settings = Settings {
        calls: 400,
        domains: Some(answered_at_once()),
        ..SETTINGS
    };
    fuzz::run(artifact, &index, &options, settings);
    ouroboros_forge::diagnose::finish().unwrap();
    let events = std::fs::read_to_string(dir.join("events.tsv")).unwrap();
    let requests: Vec<Vec<&str>> = events
        .lines()
        .map(|line| line.split('\t').skip(1).collect::<Vec<_>>())
        .filter(|fields| fields.first() == Some(&"domains-request"))
        .collect();
    assert!(!requests.is_empty(), "{events}");
    for fields in &requests {
        let ms = |at: usize| fields[at].parse::<u64>().unwrap();
        assert_eq!(fields.len(), 23, "{fields:?}");
        assert!(ms(19) + ms(20) + ms(21) <= ms(5), "{fields:?}");
    }
}

/// With `jobs: 3`, three campaigns run at once: the failure any of them finds is reported,
/// the shortest, and an invariant that holds counts the budget's calls, every worker's,
/// exactly.
#[test]
fn parallel_workers_share_the_calls_and_the_failures() {
    let (root, index) = build_fixture("basic", "fuzz_jobs");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let settings = Settings {
        jobs: 3,
        calls: 3000,
        ..SETTINGS
    };
    let run = |contract: &str| -> BTreeMap<String, Verdict> {
        let artifact = index
            .artifacts()
            .iter()
            .find(|artifact| artifact.name == contract)
            .unwrap();
        fuzz::run(artifact, &index, &options, settings)
            .results
            .into_iter()
            .map(|result| (result.signature, result.verdict))
            .collect()
    };
    let deep = run("InvDeepTest");
    assert_eq!(calls(&deep["invariant_below_two()"]).len(), 2, "{deep:?}");
    let overflowing = run("InvOverflowingInvariantTest");
    assert_eq!(
        calls(&overflowing["invariant_overflow_is_a_failure()"]).len(),
        2,
        "{overflowing:?}"
    );
    assert!(
        matches!(
            overflowing["invariant_overflows()"],
            Verdict::NoFailure { calls: 3000, .. }
        ),
        "{overflowing:?}"
    );
}

/// The four calls of `ExitQueue`'s exit, each stopped by what the one before it sets, and an
/// argument that fits storage only once scaled and joined by a fee: the fuzzer gets there by
/// working back from what stopped each call, within calls that without it aren't enough.
#[test]
fn a_call_is_got_past_what_stops_it_by_the_calls_it_needs_first() {
    let (root, index) = build_fixture("basic", "fuzz_unblock");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let run = |contract: &str, calls, unblock, seeds: u64| {
        let artifact = index
            .artifacts()
            .iter()
            .find(|artifact| artifact.name == contract)
            .unwrap();
        let found = |seed| {
            let settings = Settings {
                calls,
                seed,
                unblock,
                ..SHORT_CHAINS
            };
            let run = fuzz::run(artifact, &index, &options, settings);
            let [result] = run.results.as_slice() else {
                panic!("{:?}", run.results);
            };
            assert!(
                matches!(
                    result.verdict,
                    Verdict::Fail { .. } | Verdict::NoFailure { .. }
                ),
                "{:?}",
                result.verdict
            );
            matches!(result.verdict, Verdict::Fail { .. })
        };
        (1..=seeds).filter(|&seed| found(seed)).count()
    };
    let queue = [0, 20].map(|unblock| run("UnblockQueueTest", 10_000, unblock, 32));
    let exact = [0, 20].map(|unblock| run("UnblockExactTest", 1_300, unblock, 16));
    let value = [0, 20].map(|unblock| run("UnblockValueTest", 1_300, unblock, 16));
    // Of 96 seeds, 61 against 27 get through the queue. Long chains alone do too.
    assert!(queue[1] >= queue[0] + 6, "{queue:?}");
    assert!(exact[1] == 16 && exact[0] < 16, "{exact:?}");
    assert!(value[1] == 16 && value[0] < 16, "{value:?}");
    // A deposit made again with what an exit still lacks: of 16 seeds, 16 against 3 in
    // ether and 16 against 1 in a token.
    for contract in ["UnblockEtherDuesTest", "UnblockTokenDuesTest"] {
        let dues = [0, 20].map(|unblock| run(contract, 3_000, unblock, 16));
        assert!(dues[1] >= dues[0] + 8, "{contract}: {dues:?}");
    }
}

/// A gap behind a product: the symbolic worker asks the engine for it. The fuzzer alone climbs
/// there too, kept by guesses (in calls that wait, whose states are kept though nothing else
/// changes) whose square came closer to the constant ([`ouroboros_concrete::Conditions`]).
#[test]
fn a_branch_side_no_call_took_is_reached_by_asking_the_engine() {
    let (root, index) = build_fixture("basic", "fuzz_gaps");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "GapTest")
        .unwrap();
    let run = |calls, symbolic_worker| {
        fuzz::run(
            artifact,
            &index,
            &options,
            Settings {
                calls,
                symbolic_worker,
                ..SETTINGS
            },
        )
    };
    let without = run(20_000, false);
    let steps = calls(&without.results[0].verdict);
    assert!(
        matches!(steps.as_slice(), [call] if call.starts_with("GapForward.guess(1111) ")),
        "{steps:?}"
    );
    assert_eq!(without.symbolic, None);
    let with = run(10_000_000, true);
    let steps = calls(&with.results[0].verdict);
    assert!(
        matches!(steps.as_slice(), [call] if call.starts_with("GapForward.guess(1111) ")),
        "{steps:?}"
    );
    let stats = with.symbolic.unwrap();
    assert!(stats.novel >= 1 && stats.run >= 1, "{stats:?}");
}

/// A gap request answers with the first path that takes its branch the goal's way, even one
/// that then reverts: `refuse` reverts at 1111 alone, so some branch's goal is answered with
/// 1111. Every answer has one input at most, which takes the goal's side, and every side
/// `refuse` takes at 0, 1111 or 2e9 is answered.
#[test]
fn a_gap_request_answers_with_a_path_that_reaches_its_branch_and_reverts() {
    let (root, index) = build_fixture("basic", "fuzz_gap_revert");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "GapTest")
        .unwrap();
    let code = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "GapForward")
        .and_then(|artifact| artifact.deployed.clone())
        .unwrap();
    // The pc of each `JUMPI`, past each push's immediate.
    let mut jumps = Vec::new();
    let mut pc = 0;
    while let Some(&op) = code.get(pc) {
        if op == 0x57 {
            jumps.push(pc);
        }
        pc += 1 + if (0x60..=0x7f).contains(&op) {
            usize::from(op - 0x5f)
        } else {
            0
        };
    }
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| *contract == "GapForward" && function.name == "refuse")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let word = |x: u64| vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(x))];
        let mut taken: BTreeSet<(usize, bool)> = BTreeSet::new();
        for x in [0, 1111, 2_000_000_000] {
            taken.extend(probe.sides(target, &function, &word(x), sender));
        }
        let mut found = Vec::new();
        for &pc in &jumps {
            for jumped in [false, true] {
                let goal = fuzz::domains::Goal::Branch {
                    accounts: vec![target],
                    pc,
                    jumped,
                };
                let answer = probe.gap_at(target, &function, &word(0), goal).unwrap();
                assert!(answer.found.len() <= 1, "{answer:?}");
                assert!(
                    !answer.found.is_empty() || !taken.contains(&(pc, jumped)),
                    "{pc} {jumped} {answer:?}"
                );
                for hit in answer.found {
                    let args = hit.witness.args;
                    let sides = probe.sides(target, &function, &args, sender);
                    assert!(sides.contains(&(pc, jumped)), "{pc} {jumped} {args:?}");
                    found.push(args);
                }
            }
        }
        assert!(found.contains(&word(1111)), "{found:?}");
    })
    .unwrap();
}

/// A request aimed at what the coverage lacks answers with a call that adds to it, and once
/// the kept calls cover every relevant side and slot, with the new-state fallback: covering
/// each answer in turn reaches `guess`'s square root, the one call that changes `hits`, and
/// then has only that call, which changes storage, to answer with. `refuse` reverts at the
/// root, so its answers never take that side: a reverting call keeps no state.
#[test]
fn a_novelty_request_answers_with_new_coverage_until_there_is_none() {
    let (root, index) = build_fixture("basic", "fuzz_gap_revert");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "GapTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        let (target, function) = probe
            .handlers()
            .find(|(contract, _, function)| *contract == "GapForward" && function.name == "guess")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let word = |x: u64| vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(x))];
        let mut found = Vec::new();
        for _ in 0..8 {
            let novelty = probe.novelty().unwrap();
            let goal = fuzz::domains::Goal::Novel(novelty);
            let answer = probe.gap_at(target, &function, &word(0), goal).unwrap();
            assert!(answer.found.len() <= 1, "{answer:?}");
            if answer.fallback {
                break;
            }
            let Some(hit) = answer.found.into_iter().next() else {
                break;
            };
            let args = hit.witness.args;
            assert!(probe.cover(target, &function, &args, sender), "{args:?}");
            found.push(args);
        }
        // The root writes `hits`; a call past it takes the side only a branch can tell new.
        assert!(found.len() >= 2 && found.contains(&word(1111)), "{found:?}");
        let goal = fuzz::domains::Goal::Novel(probe.novelty().unwrap());
        let answer = probe.gap_at(target, &function, &word(0), goal).unwrap();
        assert!(answer.fallback, "{found:?} {answer:?}");
        let args: Vec<_> = answer
            .found
            .into_iter()
            .map(|hit| hit.witness.args)
            .collect();
        assert_eq!(args, [word(1111)]);
        // `refuse` changes no storage: once its sides are covered, nothing answers.
        let refuse = probe
            .handlers()
            .find(|(contract, _, function)| *contract == "GapForward" && function.name == "refuse")
            .map(|(_, _, function)| function.clone())
            .unwrap();
        let mut last = None;
        for _ in 0..8 {
            let goal = fuzz::domains::Goal::Novel(probe.novelty().unwrap());
            let answer = probe.gap_at(target, &refuse, &word(0), goal).unwrap();
            let Some(hit) = answer.found.first() else {
                last = Some(answer);
                break;
            };
            assert!(!answer.fallback, "{answer:?}");
            assert_ne!(hit.witness.args, word(1111));
            assert!(probe.cover(target, &refuse, &hit.witness.args, sender));
        }
        let last = last.unwrap();
        assert!(last.found.is_empty() && !last.fallback, "{last:?}");
    })
    .unwrap();
}

/// A novelty request no call can answer ends complete: `refuse` changes no storage, so once
/// the coverage holds each side it takes, its exploration runs every path to its end and
/// none is new. Until then each answer is a novel path's.
#[test]
fn a_novelty_request_no_call_can_answer_ends_complete() {
    let (root, index) = build_fixture("basic", "fuzz_gap_complete");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "GapTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        let (target, refuse) = probe
            .handlers()
            .find(|(contract, _, function)| *contract == "GapForward" && function.name == "refuse")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let word = |x: u64| vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(x))];
        let mut endings = Vec::new();
        for _ in 0..8 {
            let goal = fuzz::domains::Goal::Novel(probe.novelty().unwrap());
            let answer = probe.gap_at(target, &refuse, &word(0), goal).unwrap();
            endings.push(answer.ending());
            let Some(hit) = answer.found.first() else {
                break;
            };
            assert!(probe.cover(target, &refuse, &hit.witness.args, sender));
        }
        let (last, answered) = endings.split_last().unwrap();
        assert_eq!(*last, runner::domain::Ending::Complete, "{endings:?}");
        assert!(
            !answered.is_empty()
                && answered
                    .iter()
                    .all(|&ending| ending == runner::domain::Ending::Reached),
            "{endings:?}"
        );
    })
    .unwrap();
}

/// A path that fails an assertion is an answer though it keeps no state: the failure is
/// what a property handler's new side leads to. A novelty request for `affirm` answers with
/// the square root, where its `vm.assertTrue` fails, once the other sides are covered.
#[test]
fn a_novelty_request_answers_with_a_failed_assertion() {
    let (root, index) = build_fixture("basic", "fuzz_gap_affirm");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "GapAffirmTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        let (target, function) = probe
            .handlers()
            .find(|(_, _, function)| function.name == "affirm")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        let word = |x: u64| vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(x))];
        let mut found = Vec::new();
        for _ in 0..8 {
            let goal = fuzz::domains::Goal::Novel(probe.novelty().unwrap());
            let answer = probe.gap_at(target, &function, &word(0), goal).unwrap();
            let ending = answer.ending();
            let Some(hit) = answer.found.into_iter().next() else {
                break;
            };
            if hit.witness.args == word(1111) {
                assert_eq!(ending, runner::domain::Ending::Failure);
            }
            probe.cover(target, &function, &hit.witness.args, sender);
            found.push(hit.witness.args);
        }
        assert!(found.contains(&word(1111)), "{found:?}");
    })
    .unwrap();
}

/// A slot no kept call changed is new even on a path whose sides are all covered, but a
/// mapping's entries count as one: a request answers with the `push` that writes `log`'s
/// first entry and changes `next` as novel, and once the coverage kept a `push`, one that
/// writes the next entry only as new state.
#[test]
fn a_novelty_request_answers_with_a_write_to_a_new_slot() {
    let (root, index) = build_fixture("basic", "fuzz_novelty_slot");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "NoveltyTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let sender = probe.senders()[0];
        let (target, function) = probe
            .handlers()
            .find(|(_, _, function)| function.name == "push")
            .map(|(_, address, function)| (address, function.clone()))
            .unwrap();
        // How many calls the answer has, and whether it is the fallback's.
        let ask = |probe: &mut fuzz::domains::Probe<'_, '_>| {
            let goal = fuzz::domains::Goal::Novel(probe.novelty().unwrap());
            let answer = probe.gap_at(target, &function, &[], goal).unwrap();
            (answer.found.len(), answer.fallback)
        };
        assert_eq!(ask(probe), (1, false));
        assert!(probe.cover(target, &function, &[], sender));
        assert_eq!(ask(probe), (1, true));
        assert!(probe.keep(target, &function, &[], sender));
        assert_eq!(ask(probe), (1, true));
    })
    .unwrap();
}

/// TailTester (chimera fixture): one `poke` in 16 makes a state that breaks `holds()` and
/// `wide()`, and nothing tells that state from the others, so no chain keeps it, and of 99
/// targets a random later call seldom is the property. A poke writes the slot `holds()`
/// reads, so it runs `holds()` on the state it made: seeds 1 to 8 break it within 20,000
/// calls. `wide()` reads 71 slots, too many to trigger, so a share of chains end with it:
/// seeds 1 to 8 within 50,000 calls, and 7 of 8 within 20,000. With neither, 4 of 8 seeds
/// break `holds()` within 50,000 calls.
#[test]
fn a_property_breaks_on_a_state_no_chain_keeps() {
    let (root, index) = build_fixture("chimera", "fuzz_chimera_tail");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    "TailTester".clone_into(&mut chimera.fuzzed);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        ..options
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "TailTester")
        .unwrap();
    for (property, budget) in [("holds", 20_000), ("wide", 50_000)] {
        for seed in 1..=8 {
            let settings = Settings {
                seed,
                calls: budget,
                ..SETTINGS
            };
            let results = fuzz::run(artifact, &index, &options, settings).results;
            let signature = format!("{property}()");
            let result = results
                .iter()
                .find(|result| result.signature == signature)
                .unwrap();
            let shown = calls(&result.verdict);
            assert!(
                matches!(shown[..], [poke, last]
                    if poke.starts_with("TailTester.poke(")
                        && last.starts_with(&format!("TailTester.{signature}"))),
                "{signature}, seed {seed}: {:?}",
                result.verdict
            );
        }
    }
}

/// `--corpus`: a campaign writes each state its chains start from with the calls that made it
/// from setUp's state, its parent among those (or setUp's), what made it and what that call
/// added; a campaign that keeps nothing lists no state; under `--jobs` each worker's states
/// are filed apart. Recording changes no call: the same seed gives the same results, calls
/// and states included, with the corpus on as off.
#[test]
fn the_corpus_holds_each_chain_starts_sequence_and_changes_no_call() {
    let (root, index) = build_fixture("basic", "fuzz_corpus");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = |name: &str| {
        index
            .artifacts()
            .iter()
            .find(|artifact| artifact.name == name)
            .unwrap()
    };
    let contracts = ["PathFunnelTest", "InvDeepTest", "InvSetUpTest"];
    let all = || {
        contracts
            .iter()
            .flat_map(|name| fuzz::run(artifact(name), &index, &options, SETTINGS).results)
            .collect::<Vec<_>>()
    };
    let off = all();
    runner::corpus::enable();
    assert_eq!(all(), off);
    // Enough calls that each worker makes some, however late its thread starts.
    let two = Settings {
        jobs: 2,
        calls: 20_000,
        ..SETTINGS
    };
    fuzz::run(artifact("InvRevertingInvariantTest"), &index, &options, two);
    let dir = std::env::temp_dir().join(format!("ouroboros-fuzz-corpus-{}", std::process::id()));
    let line = runner::corpus::write(&dir).unwrap().unwrap();
    let read = |path: &Path| -> serde_json::Value {
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
    };
    let listed = |contract: &str| {
        let states = read(&dir.join(contract).join("states.json"));
        states["states"].as_array().unwrap().clone()
    };
    let funnel = listed("PathFunnelTest");
    let sequences: Vec<serde_json::Value> = funnel
        .iter()
        .map(|state| {
            read(
                &dir.join("PathFunnelTest")
                    .join(state["file"].as_str().unwrap()),
            )
        })
        .collect();
    let set_up = listed("InvSetUpTest");
    let workers: BTreeSet<u64> = listed("InvRevertingInvariantTest")
        .iter()
        .map(|state| {
            let worker = state["worker"].as_u64().unwrap();
            let file = format!("sequences/{worker}-{}.json", state["state"]);
            assert_eq!(state["file"], file.as_str(), "{state}");
            worker
        })
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(line.starts_with("corpus: "), "{line}");
    // The run's states count setUp's, which has no sequence.
    let Verdict::NoFailure { states, .. } = off[0].verdict else {
        panic!("{off:?}");
    };
    assert_eq!(funnel.len() + 1, states, "{funnel:?}");
    let numbers: BTreeSet<u64> = funnel
        .iter()
        .map(|state| state["state"].as_u64().unwrap())
        .collect();
    let sources = [
        "call",
        "transplant",
        "mutated",
        "repeat",
        "value-argument",
        "value-dictionary",
        "delay-dictionary",
    ];
    let mut found = 0;
    for (state, sequence) in funnel.iter().zip(&sequences) {
        let parent = state["parent"].as_u64().unwrap();
        assert!(parent == 0 || numbers.contains(&parent), "{state}");
        assert_ne!(parent, state["state"].as_u64().unwrap(), "{state}");
        assert!(
            sources.contains(&state["source"].as_str().unwrap()),
            "{state}"
        );
        assert_eq!(sequence["source"], state["source"]);
        found += state["added"]["paths"].as_u64().unwrap();
        let calls = sequence["sequence"].as_array().unwrap();
        assert_eq!(calls.len() as u64, state["depth"].as_u64().unwrap());
        for call in calls {
            assert_eq!(
                call["call"]["dataAbiValues"]["methodSignature"], "set(uint256)",
                "{call}"
            );
            let [argument] = &call["call"]["dataAbiValues"]["inputValues"]
                .as_array()
                .unwrap()[..]
            else {
                panic!("{call}");
            };
            // A kept call got past `require(x != 0)`.
            assert_ne!(argument, "0", "{call}");
            assert_eq!(call["reverts"], false);
        }
    }
    assert!(found > 0, "{funnel:?}");
    assert_eq!(set_up, Vec::<serde_json::Value>::new());
    assert_eq!(workers, BTreeSet::from([0, 1]));
}

/// The path report lists each id a call ran with the shortest kept sequence that ran it, the
/// call that did last: `Funnel.set`'s two exits by an argument on either side of 10, its
/// `require` by a call that reverted. Every one is a call from setUp's state, which the
/// campaign always holds.
#[test]
fn each_reached_path_has_the_shortest_kept_sequence_that_ran_it() {
    let (root, index) = build_fixture("basic", "fuzz_reached_sequences");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PathFunnelTest")
        .unwrap();
    runner::coverage::enable();
    let run = fuzz::run(artifact, &index, &options, SHORT_CHAINS);
    let dir = std::env::temp_dir().join(format!("ouroboros-reached-{}", std::process::id()));
    run.paths.write(&dir, None).unwrap();
    let text = std::fs::read_to_string(dir.join("paths.json"));
    let page = std::fs::read_to_string(dir.join("paths.html"));
    let _ = std::fs::remove_dir_all(&dir);
    let report: serde_json::Value = serde_json::from_str(&text.unwrap()).unwrap();
    assert!(page.unwrap().contains("\"reached_ids\""));
    let set = report["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|function| function["signature"] == "set(uint256)")
        .unwrap();
    let reached = set["reached_ids"].as_array().unwrap();
    assert_eq!(
        reached.len() as u64,
        set["reached"].as_u64().unwrap(),
        "{set}"
    );
    let calls = report["calls"].as_array().unwrap();
    let mut sides = BTreeSet::new();
    let mut guards = 0;
    for id in reached {
        assert_eq!(id["length"], 1, "{id}");
        let node = &calls[usize::try_from(id["sequence"].as_u64().unwrap()).unwrap()];
        assert_eq!(node["parent"], serde_json::Value::Null, "{id}");
        let call = &node["call"];
        let abi = &call["call"]["dataAbiValues"];
        assert_eq!(abi["methodSignature"], "set(uint256)", "{id}");
        let argument: U256 = abi["inputValues"][0].as_str().unwrap().parse().unwrap();
        match id["end"].as_str().unwrap() {
            "guard" => {
                assert_eq!(
                    (call["reverts"].as_bool(), argument),
                    (Some(true), U256::ZERO)
                );
                guards += 1;
            }
            "exit" => {
                assert_eq!(call["reverts"], false, "{id}");
                assert_ne!(argument, U256::ZERO, "{id}");
                sides.insert(argument > U256::from(10));
            }
            end => panic!("{end}: {id}"),
        }
    }
    assert_eq!((sides, guards), (BTreeSet::from([false, true]), 1));
    // The fuzzer's own calls ran every one.
    assert!(reached.iter().all(|id| id["side"] == "fuzzer"), "{set}");
    assert_eq!(
        set["by_source"],
        serde_json::json!({"fuzzer": 2, "symbolic": 0, "both": 0})
    );
}

/// The path report credits `Product.poke`'s guarded path, which only the symbolic worker's
/// answer passes, to the engine's side, with the worker's source; the paths the fuzzer's own
/// draws run are the fuzzer's, and no id is credited to a side no recorded source ran it on.
#[test]
fn the_path_report_splits_reached_paths_by_the_side_that_ran_them() {
    let (root, index) = build_fixture("basic", "fuzz_worker_sides");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "WorkerProductTest")
        .unwrap();
    runner::coverage::enable();
    let run = fuzz::run(artifact, &index, &options, timed(1, 60, true));
    assert!(
        matches!(run.results[0].verdict, Verdict::Fail { .. }),
        "{:?}",
        run.results
    );
    let dir = std::env::temp_dir().join(format!("ouroboros-sides-{}", std::process::id()));
    run.paths.write(&dir, None).unwrap();
    let text = std::fs::read_to_string(dir.join("paths.json"));
    let _ = std::fs::remove_dir_all(&dir);
    let report: serde_json::Value = serde_json::from_str(&text.unwrap()).unwrap();
    let poke = report["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|function| function["signature"] == "poke(uint64,uint64)")
        .unwrap();
    let answers = ["symbolic", "gap"];
    let mut by_side: BTreeMap<String, u64> = BTreeMap::new();
    for id in poke["reached_ids"].as_array().unwrap() {
        let sources: Vec<&str> = id["sources"]
            .as_array()
            .unwrap()
            .iter()
            .map(|source| source.as_str().unwrap())
            .collect();
        let answered = sources.iter().any(|source| answers.contains(source));
        let drawn = sources.iter().any(|source| !answers.contains(source));
        let side = match (drawn, answered) {
            (true, true) => "both",
            (true, false) => "fuzzer",
            (false, true) => "symbolic",
            (false, false) => panic!("{id}"),
        };
        assert_eq!(id["side"], side, "{id}");
        if id["end"] != "guard" {
            *by_side.entry(side.to_owned()).or_default() += 1;
        }
    }
    assert!(by_side.get("symbolic") >= Some(&1), "{poke}");
    assert!(by_side.get("fuzzer") >= Some(&1), "{poke}");
    for side in ["fuzzer", "symbolic", "both"] {
        assert_eq!(
            poke["by_source"][side].as_u64(),
            Some(by_side.get(side).copied().unwrap_or(0)),
            "{poke}"
        );
    }
}

/// A request on a fork reads a slot no call has fetched from the fork: `take(x)` requires
/// `x <= limit`, and `limit` is 1000 on the fork, unread by the `poke()` that loaded the account.
/// Read as zero, the domain would be `x = 0` alone.
#[test]
fn a_request_on_a_fork_reads_the_slots_no_call_fetched() {
    let (root, index) = build_fixture("fork", "fuzz_fork_limit");
    let code = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ForkLimit")
        .and_then(|artifact| artifact.deployed.clone())
        .unwrap();
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let vault = address!("0x00000000000000000000000000000000000Dec0D");
    let block = BlockEnv {
        chain_id: 1,
        number: 100,
        timestamp: U256::from(1000),
        coinbase: Address::ZERO,
        prevrandao: B256::ZERO,
        gas_limit: U256::from(30_000_000u32),
        base_fee: U256::ZERO,
    };
    let remote = Remote {
        code: code.into(),
        balance: U256::ZERO,
        nonce: 1,
    };
    let empties = [
        SENDER,
        TEST_CONTRACT,
        LIBRARY_DEPLOYER,
        Address::ZERO,
        address!("0x0000000000000000000000000000000000010000"),
        address!("0x0000000000000000000000000000000000020000"),
        address!("0x0000000000000000000000000000000000030000"),
    ]
    .map(|address| (address, Remote::default()));
    let accounts = std::iter::once((vault, remote)).chain(empties);
    let slots = [0, 1000, 0]
        .into_iter()
        .enumerate()
        .map(|(slot, value)| ((vault, U256::from(slot)), U256::from(value)));
    options.fork = Some(Arc::new(Fork::offline(block, accounts, slots)));
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ForkLimitTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let handler = |probe: &Probe<'_, '_>, selector: &str| {
            probe
                .handlers()
                .find(|(_, _, function)| function.signature() == selector)
                .map(|(_, address, function)| (address, function.clone()))
                .unwrap()
        };
        let sender = probe.senders()[0];
        let (target, poke) = handler(probe, "poke()");
        assert!(probe.keep(target, &poke, &[], sender));
        let (target, take) = handler(probe, "take(uint256)");
        let word = Scalar::Uint(Width::WORD);
        let answer = probe
            .domains_at(
                target,
                &take,
                (&[ArgValue::Scalar(word, U256::from(7))], sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        let ranges: Vec<Vec<(U256, U256)>> = answer
            .found
            .iter()
            .flat_map(|found| &found.leaves)
            .map(|pieces| {
                pieces
                    .iter()
                    .map(|piece| (piece.lo(), piece.hi()))
                    .collect()
            })
            .collect();
        assert_eq!(ranges, [vec![(U256::ZERO, U256::from(1000))]], "{answer:?}");
    })
    .unwrap();
}

/// The ranges of `answer`'s domains, per leaf.
fn ranges(answer: &ouroboros_forge::runner::domain::Answer) -> Vec<Vec<Vec<(U256, U256)>>> {
    answer
        .found
        .iter()
        .map(|found| {
            found
                .leaves
                .iter()
                .map(|pieces| {
                    pieces
                        .iter()
                        .map(|piece| (piece.lo(), piece.hi()))
                        .collect()
                })
                .collect()
        })
        .collect()
}

/// A request asked at a call keeps that call's sender and accounts and its numbers symbolic:
/// `spend` from `0x20000` may spend up to 200, that sender's allowance, and `spendFor(0x10000, _)`
/// up to 100, that account's, while `spendFor(0xdead, _)`, an address outside the pool, asks at
/// an account `allowed` lists, and `payOwner(0xdead, _)` and `payOwner(0x10000, _)` at the owner;
/// `spendIf(true, _)` up to 100, its flag fixed; `deposit(7)` sending 7 ties the value to `x`, so the value's box
/// is `x`'s and Exact, while sending 3 leaves the value a number of its own.
#[test]
fn a_request_asked_at_a_call_keeps_its_caller_and_accounts() {
    let (root, index) = build_fixture("basic", "fuzz_domain_callers");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "DomainsCallersTest")
        .unwrap();
    with_probe(artifact, &index, &options, |probe| {
        let handler = |name: &str| {
            probe
                .handlers()
                .find(|(contract, _, function)| {
                    *contract == "DomainCallers" && function.name == name
                })
                .map(|(_, address, function)| (address, function.clone()))
                .unwrap()
        };
        let word = Scalar::Uint(Width::WORD);
        let (sender, other) = (
            address!("0x0000000000000000000000000000000000020000"),
            address!("0x0000000000000000000000000000000000010000"),
        );
        let point = |address: Address| {
            let word = U256::from_be_slice(address.as_slice());
            vec![(word, word)]
        };
        let (target, spend) = handler("spend");
        let args = [ArgValue::Scalar(word, U256::from(5))];
        let answer = probe
            .domains_at(
                target,
                &spend,
                (&args, sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[vec![(U256::ZERO, U256::from(200))]]],
            "{answer:?}"
        );
        let sender_box: Vec<_> = answer.found[0]
            .sender
            .iter()
            .map(|piece| (piece.lo(), piece.hi()))
            .collect();
        assert_eq!(sender_box, point(sender));
        assert_eq!(answer.found[0].label, Label::Exact);
        assert!(
            !answer.complete,
            "another sender may pass where this one doesn't"
        );
        let (target, spend_for) = handler("spendFor");
        let args = [
            ArgValue::Scalar(Scalar::Address, U256::from_be_slice(other.as_slice())),
            ArgValue::Scalar(word, U256::from(5)),
        ];
        let answer = probe
            .domains_at(
                target,
                &spend_for,
                (&args, sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[point(other), vec![(U256::ZERO, U256::from(100))]]],
            "{answer:?}"
        );
        // An address outside the pool that keys a mapping is fixed at a key the mapping
        // lists, the one it picks: of 0x10000 and 0x20000, which the campaign hashed.
        let args = [
            ArgValue::Scalar(Scalar::Address, U256::from(0xdead)),
            ArgValue::Scalar(word, U256::from(5)),
        ];
        let answer = probe
            .domains_at(
                target,
                &spend_for,
                (&args, sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[point(sender), vec![(U256::ZERO, U256::from(200))]]],
            "{answer:?}"
        );
        assert_eq!(answer.spent.fixed, 1, "{answer:?}");
        // One that keys nothing stays a pool member or a fresh address: here the owner.
        let (target, pay_owner) = handler("payOwner");
        let answer = probe
            .domains_at(
                target,
                &pay_owner,
                (&args, sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[point(TEST_CONTRACT), vec![(U256::ZERO, U256::from(10))]]],
            "{answer:?}"
        );
        // A member every path reverts with is given back to the pool, and asked again.
        let args = [
            ArgValue::Scalar(Scalar::Address, U256::from_be_slice(other.as_slice())),
            ArgValue::Scalar(word, U256::from(5)),
        ];
        let answer = probe
            .domains_at(
                target,
                &pay_owner,
                (&args, sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[point(TEST_CONTRACT), vec![(U256::ZERO, U256::from(10))]]],
            "{answer:?}"
        );
        // A flag no storage key is made of is fixed too: one path, the open one.
        let (target, spend_if) = handler("spendIf");
        let args = [
            ArgValue::Scalar(Scalar::Bool, U256::from(1)),
            ArgValue::Scalar(word, U256::from(5)),
        ];
        let answer = probe
            .domains_at(
                target,
                &spend_if,
                (&args, sender, U256::ZERO),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[
                vec![(U256::from(1), U256::from(1))],
                vec![(U256::ZERO, U256::from(100))]
            ]],
            "{answer:?}"
        );
        let (target, deposit) = handler("deposit");
        let args = [ArgValue::Scalar(word, U256::from(7))];
        let answer = probe
            .domains_at(
                target,
                &deposit,
                (&args, sender, U256::from(7)),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[vec![(U256::ZERO, U256::from(50))]]],
            "{answer:?}"
        );
        let [found] = answer.found.as_slice() else {
            panic!("{answer:?}");
        };
        let value: Vec<_> = found
            .value
            .iter()
            .map(|piece| (piece.lo(), piece.hi()))
            .collect();
        assert_eq!(value, [(U256::ZERO, U256::from(50))]);
        assert_eq!(found.value_arg, Some(0));
        assert_eq!(found.label, Label::Exact);
        // Sent 3 with 7, the value is a number of its own: the boxes ignore that they are equal.
        let answer = probe
            .domains_at(
                target,
                &deposit,
                (&args, sender, U256::from(3)),
                &[],
                Budget::default(),
            )
            .unwrap();
        assert_eq!(
            ranges(&answer),
            [[vec![(U256::ZERO, U256::from(50))]]],
            "{answer:?}"
        );
        let [found] = answer.found.as_slice() else {
            panic!("{answer:?}");
        };
        assert_eq!(found.value_arg, None);
        assert!(matches!(found.label, Label::Hint(_)), "{found:?}");
    })
    .unwrap();
}
