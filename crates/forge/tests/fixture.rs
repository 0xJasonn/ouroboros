//! The runner on forge projects of our own, those under `fixtures/`, most of them built with
//! forge's defaults: each test's verdict is the one its comment in the fixture gives.
//! Needs `forge` and `bitwuzla` on PATH, for the racing test `cvc5` and `yices-smt2`, and for
//! the Solar build `solar`.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

mod evm2_replay;
mod fork_slots;
mod replay_cheats;
mod target;

use evm2_replay as reference;

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use alloy_primitives::{Address, U256, address};
use ouroboros_evm::forge_env::StartBlock;
use ouroboros_evm::{Hardfork, Stuck, StuckReason};
use ouroboros_expr::{ExprPool, Width};
use ouroboros_forge::artifacts::{self, Index};
use ouroboros_forge::chimera::{self, DelayLink, Delays};
use ouroboros_forge::natspec::{Dataflow, Overrides};
use ouroboros_forge::replay;
use ouroboros_forge::runner::{self, Limit, Options, TestResult, Verdict};
use regex::Regex;

/// The forge crate's directory, which holds the fixtures.
const FORGE: &str = env!("CARGO_MANIFEST_DIR");

/// The `ouroboros` binary.
fn binary() -> Command {
    Command::new(env!("CARGO_BIN_EXE_ouroboros"))
}

/// The directory this test binary keeps its files under, apart from the other test binaries
/// sharing the workspace's `CARGO_TARGET_TMPDIR`, made if no test has made it yet.
fn tmp_dir() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(env!("CARGO_CRATE_NAME"));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Builds fixture `name` into the output directory `test`, and indexes it. Tests run in
/// parallel: one that names the same directory waits until this one has read what it built.
fn build(name: &str, test: &str) -> Index {
    build_with(name, test, &[])
}

/// [`build`], passing `args` to `forge build` as well.
fn build_with(name: &str, test: &str, args: &[&str]) -> Index {
    let root = Path::new(FORGE).join("tests/fixtures").join(name);
    let dir = tmp_dir().join(test);
    let (out, cache) = (dir.join("out"), dir.join("cache"));
    std::fs::create_dir_all(&dir).unwrap();
    let lock = File::create(dir.join("lock")).unwrap();
    lock.lock().unwrap();
    let status = Command::new("forge")
        .args([
            "build",
            "--build-info",
            "--extra-output",
            "storageLayout",
            "metadata",
            "--out",
        ])
        .arg(&out)
        .args(args)
        .arg("--cache-path")
        .arg(&cache)
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(status.status.success(), "{status:?}");
    Index::new(artifacts::load(&out, &root).unwrap()).with_root(&dir)
}

/// What [`compare_replays`] found: each counterexample whose replays on the concrete
/// interpreter and on the reference, evm2, ended differently.
/// Each test runs in a process of its own.
static REPLAY_DIFFERENCES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

/// Replays `inputs` on the reference as well, which must end as the runner's replay on the
/// concrete interpreter did: both confirming the failure, or both disagreeing in the same
/// way.
fn compare_replays(
    inputs: &replay::Inputs<'_>,
    failure: replay::Failure,
    concrete: &Result<(), replay::Disagreement>,
) {
    compare_replayer(inputs, failure, concrete);
    let reference = &reference::replay(inputs.clone(), failure);
    let agree = match (reference, concrete) {
        (Ok(()), Ok(())) => true,
        (Err(reference), Err(concrete)) => {
            // The reference doesn't say what ran out of gas before it disagreed.
            let concrete = if let replay::Disagreement::OutOfGas { then, .. } = concrete {
                then.as_ref()
            } else {
                concrete
            };
            std::mem::discriminant(reference) == std::mem::discriminant(concrete)
        }
        (Ok(()), Err(_)) | (Err(_), Ok(())) => false,
    };
    let calldata = inputs
        .calls
        .last()
        .map_or(&[][..], |call| call.calldata.as_slice());
    let comparison = format!(
        "{failure:?} after {} calls, the last 0x{}: {} {reference:?}, concrete {concrete:?}",
        inputs.calls.len(),
        alloy_primitives::hex::encode(calldata),
        reference::NAME,
    );
    let outcome = if !hosted(reference) {
        "not compared"
    } else if agree {
        "agree"
    } else {
        REPLAY_DIFFERENCES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(comparison.clone());
        "differ"
    };
    // `REPLAY_LOG` names a file each comparison is added to, so a run can count them.
    if let Some(log) = std::env::var_os("REPLAY_LOG") {
        let test = std::thread::current().name().unwrap_or("?").to_owned();
        let mut log = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(log)
            .unwrap();
        // One write per line, so lines of tests running at once don't interleave.
        log.write_all(format!("{outcome}\t{test}\t{comparison}\n").as_bytes())
            .unwrap();
    }
}

/// Replays `inputs` with a [`replay::Replayer`] as the shrinker does, after one deployment,
/// which must end as the runner's fresh replay did: the sequence, then the sequence without
/// its last call, then the whole again, then a call that runs no code, each ending as a fresh
/// replay of it does. Each starts where `setUp()` left the world, whatever the one before it
/// did.
fn compare_replayer(
    inputs: &replay::Inputs<'_>,
    failure: replay::Failure,
    concrete: &Result<(), replay::Disagreement>,
) {
    let differ = |what: String| {
        REPLAY_DIFFERENCES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(what);
    };
    let mut replayer = match replay::Replayer::new(inputs) {
        Ok(replayer) => replayer,
        Err(error) => {
            if concrete.as_ref().err() != Some(&error) {
                differ(format!(
                    "the replayer's setup: {error:?}, a fresh replay: {concrete:?}"
                ));
            }
            return;
        }
    };
    let shorter = inputs.calls.split_last().map(|(_, before)| before.to_vec());
    let fresh_shorter = shorter.as_ref().map(|calls| {
        replay::replay(
            replay::Inputs {
                calls: calls.clone(),
                ..inputs.clone()
            },
            failure,
        )
    });
    // A call that runs no code, which fails only where a flag the sequence before it set
    // outlives that sequence.
    let idle = vec![replay::Call {
        to: Some(alloy_primitives::address!(
            "0x00000000000000000000000000000000000c0de0"
        )),
        ..replay::Call::test(Vec::new())
    }];
    let fresh_idle = replay::replay(
        replay::Inputs {
            calls: idle.clone(),
            ..inputs.clone()
        },
        failure,
    );
    let first = replayer.replay(&inputs.calls, failure);
    let between = shorter
        .as_ref()
        .map(|calls| replayer.replay(calls, failure));
    let again = replayer.replay(&inputs.calls, failure);
    let idled = replayer.replay(&idle, failure);
    if first != *concrete || again != *concrete || between != fresh_shorter || idled != fresh_idle {
        differ(format!(
            "{failure:?} after {} calls: fresh {concrete:?}, without the last \
             {fresh_shorter:?}, an idle call {fresh_idle:?}; the replayer {first:?}, \
             {between:?}, {again:?}, {idled:?}",
            inputs.calls.len()
        ));
    }
}

/// Whether the reference could replay the counterexample at all: where evm2 has no way to
/// do what the cheats need, the comparison is listed as not made rather than taken as
/// agreeing.
fn hosted(reference: &Result<(), replay::Disagreement>) -> bool {
    !matches!(
        reference,
        Err(replay::Disagreement::Unsupported(reason))
            if reason.starts_with(evm2_replay::UNSUPPORTED)
    )
}
/// [`runner::run_contract`], with each counterexample also replayed on the reference,
/// which must agree with the runner's replay.
#[expect(
    clippy::panic_in_result_fn,
    reason = "a disagreement fails the test, whatever the run returns"
)]
fn run_contract(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &artifacts::Artifact,
    options: &Options,
) -> Result<Vec<TestResult>, ouroboros_smt::SolverError> {
    let options = Options {
        replay_hook: Some(runner::ReplayHook(std::sync::Arc::new(compare_replays))),
        ..options.clone()
    };
    let results = runner::run_contract(pool, index, artifact, &options);
    let differences = std::mem::take(
        &mut *REPLAY_DIFFERENCES
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner),
    );
    assert!(
        differences.is_empty(),
        "the replays disagree:\n{}",
        differences.join("\n")
    );
    results
}

fn run_fixture(name: &str, contract: &str) -> Vec<TestResult> {
    run_fixture_with(name, contract, contract, &Options::default())
}

/// For a test of how paths fork: merging joins the diamonds it counts.
fn run_forking(name: &str, contract: &str) -> Vec<TestResult> {
    run_fixture_with(name, contract, contract, &forking())
}

fn forking() -> Options {
    let mut options = Options::default();
    options.config.merge_diamonds = false;
    options
}

/// Builds into `dir`, as [`build`] does.
fn run_fixture_with(name: &str, contract: &str, dir: &str, options: &Options) -> Vec<TestResult> {
    let index = build(name, dir);
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    assert!(runner::is_test_contract(artifact));
    run_contract(&mut ExprPool::new(), &index, artifact, options).unwrap()
}

fn verdict<'a>(results: &'a [TestResult], signature: &str) -> &'a Verdict {
    &results
        .iter()
        .find(|result| result.signature == signature)
        .unwrap_or_else(|| panic!("no test {signature} in {results:?}"))
        .verdict
}

/// halmos#608: Solar patches an address immutable into a `PUSH20` by rewriting the 32-byte
/// word at its operand, so with a symbolic owner the 12 code bytes after it are symbolic.
/// Execution must still find the `JUMPDEST`s past them.
#[test]
fn jumps_past_a_symbolic_immutable_in_solar_code_land() {
    let index = build_with("solar", "solar_immutable", &["--use", "solar"]);
    let built = tmp_dir().join("solar_immutable/out/Owned.sol/Owned.json");
    let built = std::fs::read_to_string(built).unwrap();
    assert!(
        built.contains("solar") && built.contains(r#""length":20"#),
        "not a Solar build with 20-byte immutables"
    );
    let test = (index.artifacts().iter())
        .find(|artifact| artifact.name == "OwnedTest")
        .unwrap();
    let results = run_contract(&mut ExprPool::new(), &index, test, &Options::default()).unwrap();
    assert!(
        matches!(
            verdict(&results, "check_set(address,uint256)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert!(
        matches!(
            verdict(
                &results,
                "check_reaches_past_the_immutable(address,uint256)"
            ),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn counter_tests_get_the_verdicts_their_comments_give() {
    let results = run_fixture("basic", "CounterTest");
    assert_eq!(
        results.len(),
        9,
        "helper_not_run is not a test: {results:?}"
    );
    assert!(matches!(
        verdict(&results, "check_add_never_decreases(uint256)"),
        Verdict::Pass { .. }
    ));
    let max = alloy_primitives::U256::MAX.to_string();
    let fails_with = |signature: &str, name: &str, value: &str| {
        assert_eq!(
            verdict(&results, signature),
            &Verdict::Fail {
                counterexample: vec![(name.to_owned(), value.to_owned())]
            },
        );
    };
    fails_with("check_add_unchecked_never_decreases(uint256)", "n", &max);
    fails_with("check_symbolic_address(address)", "who", "0xdEaD");
    assert!(matches!(
        verdict(&results, "check_count_stays_with_vm_assert(uint256)"),
        Verdict::Fail { .. }
    ));
    assert!(matches!(
        verdict(&results, "check_assumed_small(uint256)"),
        Verdict::Pass { .. }
    ));
    assert_eq!(
        verdict(&results, "check_assume_nothing(uint256)"),
        &Verdict::Vacuous { limits: Vec::new() }
    );
    let zero_hash = verdict(&results, "check_assume_a_zero_hash(uint256)");
    assert!(
        matches!(zero_hash, Verdict::Vacuous { limits } if matches!(limits[..], [Limit::Preimage(_)])),
        "{zero_hash:?}"
    );
    assert!(matches!(
        verdict(&results, "check_expect_revert()"),
        Verdict::Pass { .. }
    ));
    assert!(matches!(
        verdict(&results, "check_set_up_ran()"),
        Verdict::Pass { .. }
    ));
}

#[test]
fn prank_tests_match_forge_and_replay() {
    let results = run_fixture("basic", "PrankTest");
    assert!(matches!(
        verdict(&results, "check_deploy_code_spends_the_prank()"),
        Verdict::Pass { .. }
    ));
    assert_eq!(
        verdict(&results, "check_pranked_sender(address)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("sender"), String::from("0xdEaD"))]
        },
    );
    // Confirmed only if the replay returns the same svm value the path used, which the
    // counterexample names: -2048 in 12 bits.
    assert_eq!(
        verdict(&results, "check_svm_value()"),
        &Verdict::Fail {
            counterexample: vec![(String::from("x"), String::from("0x800"))]
        },
    );
}

#[test]
fn nested_pranks_follow_forge() {
    let results = run_fixture("basic", "NestedPrankTest");
    for test in [
        "check_an_inner_stop_keeps_the_outer_prank()",
        "check_a_prank_left_deeper_stays()",
        "check_a_single_prank_inside_a_start_prank_is_refused()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    assert_eq!(
        verdict(
            &results,
            "check_the_replay_refuses_a_single_prank_inside(uint256)"
        ),
        &Verdict::Fail {
            counterexample: vec![(String::from("v"), String::from("7"))]
        },
    );
    assert_eq!(
        verdict(&results, "check_the_replay_follows_nested_pranks(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("v"), String::from("9"))]
        },
    );
}

/// The `check_`s in `Expect.t.sol` whose `test_` twins pass in forge, with the arguments
/// those pass with.
#[test]
fn expect_revert_and_expect_emit_match_forge_and_replay() {
    let results = run_fixture("basic", "ExpectTest");
    let fails = [
        "check_full_revert_data_must_match(uint256)",
        "check_the_data_must_match(uint256)",
        "check_console_and_refusal_leave_the_expectation(uint256)",
    ];
    let differs = "check_symbolic_expected_data_differs(uint256,uint256)";
    let Verdict::Fail { counterexample } = verdict(&results, differs) else {
        panic!("{differs}: {:?}", verdict(&results, differs));
    };
    let [(_, x), (_, y)] = counterexample.as_slice() else {
        panic!("{differs}: {counterexample:?}");
    };
    assert_ne!(x, y, "{counterexample:?}");
    for result in &results {
        if fails.contains(&result.signature.as_str()) || result.signature == differs {
            continue;
        }
        assert!(
            matches!(result.verdict, Verdict::Pass { .. }),
            "{}: {:?}",
            result.signature,
            result.verdict
        );
    }
    // Each fails for every value but the one expected: the revert data or the log's data
    // is symbolic, so the path splits on whether it matches, and the replay must agree.
    for (signature, name, passes) in [
        (fails[0], "x", 7u8),
        (fails[1], "value", 5),
        (fails[2], "x", 7),
    ] {
        let Verdict::Fail { counterexample } = verdict(&results, signature) else {
            panic!("{signature}: {:?}", verdict(&results, signature));
        };
        let [(arg, value)] = counterexample.as_slice() else {
            panic!("{signature}: {counterexample:?}");
        };
        assert_eq!(arg, name);
        assert_ne!(
            value.parse::<U256>().unwrap(),
            U256::from(passes),
            "{signature}"
        );
    }
    assert_eq!(results.len(), 20, "{results:?}");
}

/// An unmet `expectRevert` or `expectEmit` fails the test, as in forge, with a
/// counterexample the replay confirms.
#[test]
fn an_unmet_expectation_fails_the_test() {
    let results = run_fixture("basic", "UnmetExpectTest");
    for (signature, passes) in [
        ("check_a_call_that_may_succeed(uint256)", Some(10u8)),
        ("check_the_revert_data_must_match(uint256)", Some(7)),
        ("check_the_emit_must_match(uint256)", Some(5)),
        ("check_an_emit_never_made()", None),
    ] {
        let Verdict::Fail { counterexample } = verdict(&results, signature) else {
            panic!("{signature}: {:?}", verdict(&results, signature));
        };
        if let Some(passes) = passes {
            let [(_, value)] = counterexample.as_slice() else {
                panic!("{signature}: {counterexample:?}");
            };
            let value = value.parse::<U256>().unwrap();
            if passes == 10 {
                assert!(value > U256::from(passes), "{signature}: {value}");
            } else {
                assert_ne!(value, U256::from(passes), "{signature}");
            }
        }
    }
    for signature in [
        "check_a_call_that_always_reverts(uint256)",
        "check_an_emit_made(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, signature), Verdict::Pass { .. }),
            "{signature}: {:?}",
            verdict(&results, signature)
        );
    }
}

/// The lock the fuzzer climbs to by branch distance is one equation for the engine.
#[test]
fn a_transformed_guess_opens_the_distance_lock() {
    let results = run_fixture("basic", "InvDistanceLockTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_closed()")),
        [
            "DistanceLock.guess(20015998343868)",
            "then invariant_closed()"
        ]
    );
}

/// The lock's equality moved into the invariant is the same equation for the engine.
#[test]
fn a_transformed_guess_fails_the_invariants_own_equality() {
    let results = run_fixture("basic", "InvAssertDistanceTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_unguessed()")),
        [
            "DistanceStore.guess(20015998343868)",
            "then invariant_unguessed()"
        ]
    );
}

/// A symbolic callee may be the test contract, as in forge, where a call to it with these
/// inputs fails the test.
#[test]
fn a_symbolic_callee_may_be_the_test_contract() {
    let results = run_fixture("basic", "SelfCalleeTest");
    let signature = "check_value_sent_leaves(address,uint256)";
    let Verdict::Fail { counterexample } = verdict(&results, signature) else {
        panic!("{signature}: {:?}", verdict(&results, signature));
    };
    let [(_, a), (_, x)] = counterexample.as_slice() else {
        panic!("{counterexample:?}");
    };
    // forge's test contract.
    assert_eq!(
        a.parse::<alloy_primitives::Address>().unwrap(),
        alloy_primitives::address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496")
    );
    assert_ne!(x.parse::<U256>().unwrap(), U256::ZERO);
    let signature = "check_value_sent_to_another_leaves(address,uint256)";
    assert!(
        matches!(verdict(&results, signature), Verdict::Pass { .. }),
        "{signature}: {:?}",
        verdict(&results, signature)
    );
}

#[test]
fn a_set_up_meets_its_expectations_or_every_test_is_an_error() {
    let results = run_fixture("basic", "ExpectInSetUpTest");
    assert!(matches!(
        verdict(&results, "check_set_up_ran()"),
        Verdict::Pass { .. }
    ));
    let results = run_fixture("basic", "UnmetEmitInSetUpTest");
    assert_eq!(
        verdict(&results, "check_set_up_ran()"),
        &Verdict::Error(String::from("setUp() reverted on every path"))
    );
}

#[test]
fn the_replay_rejects_inputs_that_dont_fail() {
    let index = build("basic", "replay");
    let artifact = index.find("CounterTest").unwrap();
    let function = &artifact
        .abi
        .function("check_add_unchecked_never_decreases")
        .unwrap()[0];
    let set_up = artifact.abi.function("setUp").unwrap()[0].selector().0;
    let no_env = ouroboros_forge::env::Vars::new();
    let inputs = |n: alloy_primitives::U256| {
        let mut calldata = function.selector().to_vec();
        calldata.extend(n.to_be_bytes::<32>());
        replay::Inputs {
            fork: None,
            initcode: artifact.bytecode.clone().unwrap(),
            set_up: Some(set_up),
            calls: vec![replay::Call::test(calldata)],
            balances: Vec::new(),
            chimera: false,
            start: StartBlock::FORGE,
            installs: Vec::new(),
            deployer: Address::ZERO,
            created: Some(Vec::new()),
            index: &index,
            env: &no_env,
            isolate: true,
            hardfork: Hardfork::default(),
            code_size_limit: usize::MAX,
            memory_limit: ouroboros_evm::forge_env::MEMORY_LIMIT,
        }
    };
    assert_eq!(
        replay::replay(
            inputs(alloy_primitives::U256::MAX),
            replay::Failure::Panic(alloy_primitives::U256::from(1u8))
        ),
        Ok(())
    );
    assert!(matches!(
        replay::replay(
            inputs(alloy_primitives::U256::from(1u8)),
            replay::Failure::Panic(alloy_primitives::U256::from(1u8))
        ),
        Err(replay::Disagreement::NoFailure(_))
    ));
    // The right inputs, but not the failure the path had.
    assert!(matches!(
        replay::replay(
            inputs(alloy_primitives::U256::MAX),
            replay::Failure::Assertion
        ),
        Err(replay::Disagreement::NoFailure(_))
    ));
}

#[test]
fn the_replay_rejects_an_arbitrary_value_the_path_didnt_generate() {
    let index = build("basic", "replay-arbitrary");
    let artifact = index.find("ArbitraryStorageTest").unwrap();
    let test = &artifact.abi.function("check_read_is_arbitrary").unwrap()[0];
    let set_up = artifact.abi.function("setUp").unwrap()[0].selector().0;
    let no_env = ouroboros_forge::env::Vars::new();
    let replayed = replay::replay(
        replay::Inputs {
            fork: None,
            initcode: artifact.bytecode.clone().unwrap(),
            set_up: Some(set_up),
            calls: vec![replay::Call::test(test.selector().to_vec())],
            balances: Vec::new(),
            chimera: false,
            start: StartBlock::FORGE,
            installs: Vec::new(),
            deployer: Address::ZERO,
            created: Some(Vec::new()),
            index: &index,
            env: &no_env,
            isolate: true,
            hardfork: Hardfork::default(),
            code_size_limit: usize::MAX,
            memory_limit: ouroboros_evm::forge_env::MEMORY_LIMIT,
        },
        replay::Failure::Panic(U256::from(1u8)),
    );
    assert!(
        matches!(
            replayed,
            Err(replay::Disagreement::ArbitraryNotGenerated {
                slot: U256::ZERO,
                epoch: 0,
                ..
            })
        ),
        "{replayed:?}"
    );
}

#[test]
fn tests_that_cant_pass_get_their_own_verdicts() {
    let results = run_fixture("basic", "VerdictsTest");
    assert_eq!(
        verdict(&results, "check_revert_all(uint256)"),
        &Verdict::RevertAll { limits: Vec::new() }
    );
    let Verdict::Error(reason) = verdict(&results, "check_unsupported(function)") else {
        panic!("a function pointer argument is an error: {results:?}");
    };
    assert!(reason.contains("`function`"), "{reason}");
    assert_eq!(
        verdict(&results, "check_one_side_replays(bool)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("b"), String::from("false"))]
        },
    );
    let Verdict::Fail { counterexample } = verdict(&results, "check_signed(int8)") else {
        panic!("x <= -100 fails: {results:?}");
    };
    let value: i16 = counterexample[0].1.parse().unwrap();
    assert!(value <= -100, "{value}");
}

#[test]
fn a_reverting_set_up_makes_every_test_an_error() {
    let results = run_fixture("basic", "BrokenSetUpTest");
    assert_eq!(
        verdict(&results, "check_never_runs()"),
        &Verdict::Error(String::from("setUp() reverted on every path"))
    );
}

#[test]
fn a_counterexample_that_relies_on_real_hashes_is_found_by_pinning_them() {
    let results = run_fixture("basic", "RefineTest");
    for test in [
        "check_push_grows_the_list(uint256,uint256)",
        "check_some_hash_is_4_mod_5(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {results:?}"
        );
    }
}

#[test]
fn without_refinement_the_same_counterexample_is_a_mismatch() {
    let results = run_fixture("basic", "UnrefinedRefineTest");
    let found = verdict(&results, "check_push_grows_the_list(uint256,uint256)");
    assert!(
        matches!(found, Verdict::ReplayMismatch { reason, .. } if !reason.contains("the last of")),
        "{found:?}"
    );
}

#[test]
fn libraries_are_linked_and_deployed_as_forge_does() {
    let results = run_fixture("basic", "LinkedTest");
    for signature in [
        "check_twice(uint8)",
        "check_four_times(uint8)",
        "check_libraries_are_where_create2_puts_them()",
        "check_the_library_deployer_has_the_initial_balance()",
    ] {
        assert!(
            matches!(verdict(&results, signature), Verdict::Pass { .. }),
            "{signature}: {results:?}"
        );
    }
    let [(name, x)] = counterexample(&results, "check_four_times_misses_twelve(uint8)") else {
        panic!("one argument");
    };
    assert_eq!((name.as_str(), x.as_str()), ("x", "3"));
}

/// `LinkedTest` from the basic fixture, run in Chimera mode with the settings `edit` makes
/// to the chimera fixture's.
fn run_linked_as_chimera(edit: impl FnOnce(&mut chimera::Chimera)) -> Vec<TestResult> {
    let root = Path::new(FORGE).join("tests/fixtures/chimera");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    edit(&mut chimera);
    let options = Options {
        chimera: Some(chimera),
        ..Options::default()
    };
    let index = build("basic", "LinkedTestChimera");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "LinkedTest")
        .unwrap();
    run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap()
}

/// Echidna has no CREATE2 deployer: crytic-compile links libraries by name where
/// `--compile-libraries` says, and `deployContracts` puts them there, Quadrupling linked
/// against Doubling as the tester is. The replay deploys them the same way.
#[test]
fn chimera_mode_links_libraries_by_name_and_deploys_them_where_echidna_does() {
    let doubling = address!("0x0000000000000000000000000000000000000f01");
    let quadrupling = address!("0x0000000000000000000000000000000000000f02");
    let results = run_linked_as_chimera(|chimera| {
        chimera.libraries = vec![
            (String::from("Doubling"), doubling),
            (String::from("Quadrupling"), quadrupling),
        ];
        chimera.deployments = vec![
            (doubling, String::from("Doubling")),
            (quadrupling, String::from("Quadrupling")),
        ];
    });
    for signature in ["check_twice(uint8)", "check_four_times(uint8)"] {
        assert!(
            matches!(verdict(&results, signature), Verdict::Pass { .. }),
            "{signature}: {results:?}"
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_four_times_misses_twelve(uint8)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    // Not at forge's addresses.
    assert!(
        matches!(
            verdict(&results, "check_libraries_are_where_create2_puts_them()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

/// Echidna deploys the tester at its `initialTimestamp` and `initialBlockNumber`, so the
/// engine starts there in Chimera mode, and so does the replay that confirms a failure.
#[test]
fn chimera_mode_starts_in_echidnas_block_and_forge_in_its_own() {
    let root = Path::new(FORGE).join("tests/fixtures/chimera");
    let options = Options {
        chimera: Some(chimera::load(&root).unwrap().unwrap()),
        ..Options::default()
    };
    let results = run_fixture_with("basic", "StartBlockTest", "StartBlockChimera", &options);
    for test in [
        "check_starts_at_echidnas_block()",
        "check_no_history_contract()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_not_at_echidnas_block()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    let results = run_fixture("basic", "StartBlockTest");
    for test in [
        "check_starts_at_echidnas_block()",
        "check_no_history_contract()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {results:?}"
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_not_at_echidnas_block()"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn a_library_chimera_settings_dont_place_is_an_error() {
    let results = run_linked_as_chimera(|_| {});
    assert_eq!(
        verdict(&results, "check_twice(uint8)"),
        &Verdict::Error(String::from(
            "`test/Linked.t.sol:LinkedTest` needs library `Doubling`, which `--compile-libraries` \
             doesn't place"
        )),
    );
    let at = address!("0x0000000000000000000000000000000000000f01");
    let results = run_linked_as_chimera(|chimera| {
        chimera.libraries = vec![
            (String::from("Doubling"), at),
            (String::from("Quadrupling"), at),
        ];
        chimera.deployments = vec![(at, String::from("Tripling"))];
    });
    assert_eq!(
        verdict(&results, "check_twice(uint8)"),
        &Verdict::Error(String::from(
            "`deployContracts`: no contract is named `Tripling`"
        )),
    );
}

#[test]
fn functions_named_check_or_prove_are_tests_with_or_without_an_underscore() {
    let results = run_fixture("basic", "NamesTest");
    let signatures: Vec<&str> = results
        .iter()
        .map(|result| result.signature.as_str())
        .collect();
    assert_eq!(
        signatures,
        [
            "checkNoUnderscore(uint8)",
            "proveNoUnderscore(uint8)",
            "prove_with_underscore(uint8)"
        ],
        "helper is not a test"
    );
    let fails_at = |signature: &str, value: &str| {
        assert_eq!(
            verdict(&results, signature),
            &Verdict::Fail {
                counterexample: vec![(String::from("x"), String::from(value))]
            },
        );
    };
    fails_at("checkNoUnderscore(uint8)", "7");
    fails_at("prove_with_underscore(uint8)", "8");
    assert!(matches!(
        verdict(&results, "proveNoUnderscore(uint8)"),
        Verdict::Pass { .. }
    ));
}

/// Runs the `ouroboros` binary on fixture `name`, built into `dir`, with `args`.
fn run_binary(name: &str, dir: &str, args: &[&str]) -> std::process::Output {
    build(name, dir);
    binary()
        .arg("--root")
        .arg(tmp_dir().join(dir))
        .arg("--no-build")
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn a_contract_filter_that_matches_nothing_is_an_error_not_a_pass() {
    let output = run_binary("basic", "unmatched_contract", &["--contract", "NoSuchTest"]);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "no test contract named NoSuchTest\n"
    );
}

#[test]
fn symbolic_hash_and_return_sizes_split_into_their_values() {
    let results = run_fixture("basic", "HashSizeTest");
    for (test, fails) in [
        ("check_stored_bytes_hash_as_their_input(bytes)", false),
        ("check_hash_of_a_size_only_a_model_gives(uint256)", true),
        ("check_return_of_a_size_only_a_model_gives(uint256)", true),
    ] {
        let verdict = verdict(&results, test);
        assert!(
            if fails {
                matches!(verdict, Verdict::Fail { .. })
            } else {
                matches!(verdict, Verdict::Pass { .. } | Verdict::Bounded { .. })
            },
            "{test}: {verdict:?}"
        );
    }
}

#[test]
fn a_slot_written_as_a_constant_is_the_mapping_entry_it_folds() {
    let results = run_fixture("basic", "LiteralSlotTest");
    let Verdict::Fail { counterexample, .. } = verdict(&results, "check_same_mapping(uint256)")
    else {
        panic!("{:?}", verdict(&results, "check_same_mapping(uint256)"));
    };
    assert!(
        counterexample
            .iter()
            .any(|(name, value)| name == "k" && value == "3"),
        "{counterexample:?}"
    );
    assert!(
        matches!(
            verdict(&results, "check_other_mapping(uint256)"),
            Verdict::Pass { .. }
        ),
        "{:?}",
        verdict(&results, "check_other_mapping(uint256)")
    );
}

/// Through the binary too: NamesTest has no `check_` function, only `checkNoUnderscore` and
/// `prove…` ones, and the binary once skipped it as having no tests.
#[test]
fn the_binary_runs_check_and_prove_tests_without_underscores() {
    let output = run_binary("basic", "names_binary", &["--contract", "NamesTest"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    for name in [
        "checkNoUnderscore",
        "prove_with_underscore",
        "proveNoUnderscore",
    ] {
        assert!(stdout.contains(name), "{name} didn't run: {output:?}");
    }
}

#[test]
fn the_binary_links_libraries() {
    let output = run_binary("basic", "linked_contract", &["--contract", "LinkedTest"]);
    // One of its checks fails by design.
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("[PASS] check_twice(uint8)"), "{output:?}");
    assert!(
        stdout.contains("[FAIL] check_four_times_misses_twelve(uint8)"),
        "{output:?}"
    );
}

/// The binary runs under the project's `evm_version`, as forge does, in the engine and the
/// replay: a FAIL needs the replay to agree.
#[test]
fn the_binary_runs_the_projects_evm_version() {
    let fixture = Path::new(FORGE).join("tests/fixtures/cancun");
    let dir = tmp_dir().join("cancun_binary");
    build("cancun", "cancun_binary");
    std::fs::copy(fixture.join("foundry.toml"), dir.join("foundry.toml")).unwrap();
    let output = run_binary("cancun", "cancun_binary", &[]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    for line in [
        "[PASS] check_0x0b_is_an_empty_account()",
        "[FAIL] check_clz_runs()",
        "[FAIL] check_no_call_succeeds_at_0x11(address)",
    ] {
        assert!(stdout.contains(line), "{line}: {output:?}");
    }
}

#[test]
fn an_evm_version_after_osaka_is_an_error() {
    let fixture = Path::new(FORGE).join("tests/fixtures/cancun");
    let dir = tmp_dir().join("amsterdam_binary");
    build("cancun", "amsterdam_binary");
    std::fs::copy(fixture.join("foundry.toml"), dir.join("foundry.toml")).unwrap();
    let output = binary()
        .arg("--root")
        .arg(&dir)
        .arg("--no-build")
        .env("FOUNDRY_EVM_VERSION", "amsterdam")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "evm_version amsterdam isn't supported: the newest supported is osaka\n"
    );
}

/// `--timings` writes a line per check test that ran, with the verdict its printed line
/// shows and a time, and nothing for the tests `--match-test` leaves out.
#[test]
fn timings_lists_each_check_test_with_its_verdict_and_time() {
    let dir = tmp_dir().join("timings_binary");
    build("basic", "timings_binary");
    let timings = dir.join("timings.tsv");
    let output = binary()
        .arg("--root")
        .arg(&dir)
        .args(["--no-build", "--no-status", "--contract", "BlockTest"])
        .args(["--match-test", "check_gas_limit"])
        .arg("--timings")
        .arg(&timings)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let printed: Vec<(String, String)> = stdout
        .lines()
        .filter_map(|line| {
            let (label, rest) = line.strip_prefix('[')?.split_once("] ")?;
            let signature = rest
                .split_once(' ')
                .map_or(rest, |(signature, _)| signature);
            Some((signature.to_owned(), label.to_owned()))
        })
        .collect();
    let written = std::fs::read_to_string(&timings).unwrap();
    let rows: Vec<Vec<&str>> = written
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();
    let listed: Vec<(String, String)> = rows
        .iter()
        .map(|row| (row[1].to_owned(), row[2].to_owned()))
        .collect();
    assert_eq!(listed, printed, "{written}\n{stdout}");
    assert_eq!(listed.len(), 2, "{written}");
    for row in &rows {
        assert_eq!(row.len(), 4, "{written}");
        assert_eq!(row[0], "BlockTest");
        assert!(row[3].parse::<f64>().unwrap() >= 0.0, "{written}");
    }
}

/// A `--timings` file that can't be written fails the run rather than leaving no times.
#[test]
fn an_unwritable_timings_file_is_an_error() {
    let dir = tmp_dir().join("timings_unwritable");
    build("basic", "timings_unwritable");
    let output = binary()
        .arg("--root")
        .arg(&dir)
        .args(["--no-build", "--no-status", "--contract", "BlockTest"])
        .arg("--timings")
        .arg(dir.join("no-such-dir/timings.tsv"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("--timings"),
        "{output:?}"
    );
}

/// The same code under Osaka, forge's default, gives the opposite verdicts, as forge does.
#[test]
fn osaka_has_the_precompiles_and_clz_cancun_lacks() {
    let results = run_fixture("cancun", "ForkTest");
    assert!(matches!(
        verdict(&results, "check_0x0b_is_an_empty_account()"),
        Verdict::Fail { .. }
    ));
    for test in [
        "check_clz_runs()",
        "check_no_call_succeeds_at_0x11(address)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
}

#[test]
fn the_block_is_forges_default_in_the_engine_and_the_replay() {
    let results = run_fixture("basic", "BlockTest");
    assert!(matches!(
        verdict(&results, "check_gas_limit()"),
        Verdict::Pass { .. }
    ));
    // FAIL, not MISMATCH: evm2's block has the same gas limit.
    assert_eq!(
        verdict(&results, "check_gas_limit_differs(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("x"), (1u64 << 30).to_string())]
        },
    );
}

#[test]
fn the_cheat_accounts_match_forge_and_halmos_in_the_engine_and_the_replay() {
    let results = run_fixture("basic", "CodeHashTest");
    for test in ["check_cheatcode_account()", "check_svm_account()"] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    assert_eq!(
        verdict(&results, "check_cheatcode_hash_differs(bytes32)"),
        &Verdict::Fail {
            counterexample: vec![(
                String::from("h"),
                String::from("0xb0450508e5a2349057c3b4c9c84524d62be4bb17e565dbe2df34725a26872291")
            )]
        },
    );
}

#[test]
fn the_test_contract_starts_with_forges_balance_in_the_engine_and_the_replay() {
    let results = run_fixture("basic", "BalanceTest");
    assert!(matches!(
        verdict(&results, "check_starting_balance()"),
        Verdict::Pass { .. }
    ));
    let spent: alloy_primitives::U256 = (alloy_primitives::U256::from(1u8) << 96usize)
        - alloy_primitives::U256::from(1u8)
        - alloy_primitives::U256::from(10u8).pow(alloy_primitives::U256::from(18u8));
    assert_eq!(
        verdict(&results, "check_balance_differs(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("b"), spent.to_string())]
        },
    );
}

#[test]
fn the_sender_has_forges_balances_in_the_engine_and_the_replay() {
    let results = run_fixture("basic", "SenderBalanceTest");
    assert!(matches!(
        verdict(&results, "check_sender_balance()"),
        Verdict::Pass { .. }
    ));
    let balance =
        (alloy_primitives::U256::from(1u8) << 96usize) - alloy_primitives::U256::from(1u8);
    assert_eq!(
        verdict(&results, "check_sender_balance_differs(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("b"), balance.to_string())]
        },
    );
}

#[test]
fn the_replay_tells_svm_calls_the_path_didnt_make_from_unsupported_cheats() {
    let index = build("basic", "diverged");
    let artifact = index.find("PrankTest").unwrap();
    let function = &artifact.abi.function("check_svm_value").unwrap()[0];
    let no_env = ouroboros_forge::env::Vars::new();
    let inputs = |created| replay::Inputs {
        fork: None,
        initcode: artifact.bytecode.clone().unwrap(),
        set_up: None,
        calls: vec![replay::Call::test(function.selector().to_vec())],
        balances: Vec::new(),
        chimera: false,
        start: StartBlock::FORGE,
        installs: Vec::new(),
        deployer: Address::ZERO,
        created: Some(created),
        index: &index,
        env: &no_env,
        isolate: true,
        hardfork: Hardfork::default(),
        code_size_limit: usize::MAX,
        memory_limit: ouroboros_evm::forge_env::MEMORY_LIMIT,
    };
    let x = replay::Created::Word(alloy_primitives::U256::from(0x800u16));
    assert_eq!(
        replay::replay(
            inputs(vec![x]),
            replay::Failure::Panic(alloy_primitives::U256::from(1u8))
        ),
        Ok(())
    );
    assert!(matches!(
        replay::replay(
            inputs(Vec::new()),
            replay::Failure::Panic(alloy_primitives::U256::from(1u8))
        ),
        Err(replay::Disagreement::Diverged(_))
    ));
}

#[test]
fn loops_are_bounded_per_side_per_loop_head_per_frame() {
    let results = run_forking("basic", "LoopsTest");
    let Verdict::Bounded { paths, limits } = verdict(&results, "check_symbolic_loop(uint256)")
    else {
        panic!("a symbolic loop is cut at the bound: {results:?}");
    };
    // The loop exits after 0, 1 and 2 iterations; one loop head is cut.
    assert_eq!(*paths, 3, "{results:?}");
    assert!(matches!(limits[..], [Limit::Loop(_)]), "{limits:?}");
    assert_eq!(
        verdict(&results, "check_fails_within_the_bound(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("n"), String::from("1"))]
        },
    );
    // Every symbolic branch counts, not only loop conditions.
    assert!(
        matches!(
            verdict(&results, "check_concrete_loop_symbolic_body(uint256)"),
            Verdict::Bounded { .. }
        ),
        "{results:?}"
    );
    for test in [
        "check_concrete_loop()",
        "check_internal_calls(uint256,uint256,uint256)",
        "check_external_calls(uint256,uint256,uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
}

/// `a > i` for `i` from 0 to 3 holds for a prefix of the `i`, so 5 of the 16 paths are
/// feasible: `a` from 0 to 3, and 4 or more.
#[test]
fn a_higher_loop_bound_covers_a_symbolic_branch_in_a_fixed_loop() {
    let mut options = forking();
    options.config.loop_bound = Some(4);
    let results = run_fixture_with("basic", "LoopsTest", "loop_bound_4", &options);
    assert!(
        matches!(
            verdict(&results, "check_concrete_loop_symbolic_body(uint256)"),
            Verdict::Pass { paths: 5, .. }
        ),
        "{results:?}"
    );
}

#[test]
fn hashes_of_distinct_inputs_differ_and_equal_inputs_collide() {
    let results = run_fixture("basic", "HashesTest");
    for test in [
        "check_distinct_inputs(bytes32,bytes32)",
        "check_different_lengths(bytes1,bytes2)",
        "check_not_the_empty_hash(bytes1)",
        "check_mapping_slots(address,address)",
        "check_mapping_vs_small_slot(address)",
        "check_neighbouring_slots(uint256,bytes32,bytes32)",
        "check_distinct_inputs_xor(bytes32,bytes32)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    let Verdict::Fail { counterexample } = verdict(&results, "check_equal_inputs(bytes32,bytes32)")
    else {
        panic!("equal inputs collide: {results:?}");
    };
    assert_eq!(
        counterexample[0].1, counterexample[1].1,
        "{counterexample:?}"
    );
}

/// A solver that answers `unknown` to every query, as one out of time does.
fn unknown_solver(name: &str) -> std::path::PathBuf {
    executable(
        name,
        "#!/bin/sh\nwhile read -r line; do\n  case \"$line\" in\n    *check-sat*) echo unknown ;;\n    *exit*) exit 0 ;;\n  esac\ndone\n",
    )
}

/// Writes `script` as an executable named `name`. Written from a child process: written
/// from this one, a test thread forking meanwhile could hold the file open for writing,
/// and starting it would fail with ETXTBSY.
fn executable(name: &str, script: &str) -> std::path::PathBuf {
    let path = tmp_dir().join(name);
    let mut writer = Command::new("sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(&path)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    writer
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    assert!(writer.wait().unwrap().success());
    path
}

#[test]
fn a_query_the_solver_doesnt_decide_is_unknown_never_pass_or_fail() {
    let normal = run_fixture("basic", "HashesTest");
    let options = Options {
        solver: ouroboros_smt::Solver::new(unknown_solver("unknown-solver")),
        ..Options::default()
    };
    let undecided = run_fixture_with("basic", "HashesTest", "unknown_solver", &options);
    for (normal, undecided) in normal.iter().zip(&undecided) {
        assert_eq!(normal.signature, undecided.signature);
        if let Verdict::Unknown { query, .. } = &undecided.verdict {
            assert!(!query.is_empty(), "{undecided:?}");
        } else {
            assert_eq!(normal.verdict, undecided.verdict, "{}", undecided.signature);
        }
    }
    // Its PASS needs the solver to rule out a failing path.
    assert!(
        matches!(
            verdict(&undecided, "check_distinct_inputs_xor(bytes32,bytes32)"),
            Verdict::Unknown { .. }
        ),
        "{undecided:?}"
    );
}

/// `--panic-error-codes` names the codes that fail every test, as the tag does for one: the
/// overflow that only ends a path by default fails the test with `0x11` and with `*`, and a
/// code that isn't a number is an error before any test runs.
#[test]
fn the_panic_codes_flag_fails_a_test_on_a_checked_overflow() {
    let test = [
        "--contract",
        "NatspecTest",
        "--match-test",
        "^check_overflow_reverts",
    ];
    let (code, stdout, stderr) = ouroboros("panic_flag", &test);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert!(stdout.contains("[PASS] check_overflow_reverts"), "{stdout}");
    for codes in ["0x11", "*"] {
        let args = [&test[..], &["--panic-error-codes", codes]].concat();
        let (code, stdout, stderr) = ouroboros("panic_flag", &args);
        assert_eq!(code, Some(1), "{codes}: {stdout}{stderr}");
        assert!(
            stdout.contains("[FAIL] check_overflow_reverts"),
            "{codes}: {stdout}"
        );
    }
    let args = [&test[..], &["--panic-error-codes", "0x1g"]].concat();
    let (code, stdout, stderr) = ouroboros("panic_flag", &args);
    assert_eq!(code, Some(2), "{stdout}{stderr}");
    assert!(
        stderr.contains("`0x1g` in `--panic-error-codes 0x1g` isn't a code"),
        "{stderr}"
    );
}

#[test]
fn the_unchecked_wraps_flag_fails_a_test_where_arithmetic_wraps() {
    let verdicts = |stdout: &str| -> Vec<String> {
        let mut lines: Vec<String> = (stdout.lines())
            .filter_map(|line| line.strip_prefix('['))
            .filter_map(|line| line.split_once('('))
            .map(|(verdict, _)| verdict.replace("] ", " "))
            .collect();
        lines.sort();
        lines
    };
    let test = ["--contract", "WrapsTest"];
    let (code, stdout, stderr) = ouroboros("unchecked_wraps", &test);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    for (kind, failing) in [
        (
            "unsigned",
            &[
                "check_concrete_sub",
                "check_small_signed_mul",
                "check_unchecked_mul",
            ][..],
        ),
        ("signed", &["check_unchecked_mul"][..]),
    ] {
        let args = [&test[..], &["--unchecked-wraps", kind]].concat();
        let (code, stdout, stderr) = ouroboros("unchecked_wraps", &args);
        assert_eq!(code, Some(1), "{kind}: {stdout}{stderr}");
        let mut expected: Vec<String> = [
            "check_abandoned_merge",
            "check_caught_revert",
            "check_checked_mul",
            "check_compared_difference",
            "check_concrete_sub",
            "check_guarded_negated_add",
            "check_guarded_sub",
            "check_merged_side",
            "check_newton_sqrt",
            "check_small_signed_mul",
            "check_unchecked_mul",
        ]
        .iter()
        .map(|name| {
            let verdict = if failing.contains(name) {
                "FAIL"
            } else {
                "PASS"
            };
            format!("{verdict} {name}")
        })
        .collect();
        expected.sort();
        assert_eq!(verdicts(&stdout), expected, "{kind}: {stdout}");
        assert!(stdout.contains("wraps = Mul at pc "), "{kind}: {stdout}");
        assert!(!stdout.contains("MISMATCH"), "{kind}: {stdout}");
    }
    let args = [&test[..], &["--unchecked-wraps", "both"]].concat();
    let (code, stdout, stderr) = ouroboros("unchecked_wraps", &args);
    assert_eq!(code, Some(2), "{stdout}{stderr}");
    assert!(
        stderr.contains("is neither unsigned nor signed"),
        "{stderr}"
    );
}

#[test]
fn natspec_options_apply_per_contract_and_per_test() {
    let results = run_fixture("basic", "NatspecTest");
    let Verdict::Bounded { paths, .. } = verdict(&results, "check_contract_bound(uint256)") else {
        panic!("bounded at 3: {results:?}");
    };
    assert_eq!(*paths, 4, "0 to 3 iterations: {results:?}");
    assert_eq!(
        verdict(&results, "check_contract_bound_reaches_three(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("n"), String::from("3"))]
        },
    );
    assert_eq!(
        verdict(&results, "check_function_bound(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("n"), String::from("4"))]
        },
    );
    assert_eq!(
        verdict(&results, "check_overflow_fails(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("x"), alloy_primitives::U256::MAX.to_string())]
        },
    );
    for test in ["check_overflow_reverts(uint256)", "check_set_up_ran()"] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    let Verdict::Error(reason) = verdict(&results, "check_bad_option()") else {
        panic!("a malformed option is an error: {results:?}");
    };
    assert!(reason.contains("--loop many"), "{reason}");
}

#[test]
fn command_line_options_beat_natspec_tags() {
    let options = Options {
        command_line: Overrides {
            loop_bound: Some(Some(2)),
            ..Default::default()
        },
        ..Options::default()
    };
    let results = run_fixture_with("basic", "NatspecTest", "command_line_loop_2", &options);
    for test in [
        "check_contract_bound_reaches_three(uint256)",
        "check_function_bound(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Bounded { .. }),
            "--loop 2 beats the tags: {test}: {results:?}"
        );
    }
}

fn counterexample<'a>(results: &'a [TestResult], test: &str) -> &'a [(String, String)] {
    let Verdict::Fail { counterexample } = verdict(results, test) else {
        panic!("{test} fails: {results:?}");
    };
    counterexample
}

#[test]
fn dynamic_arguments_get_exact_encodings_and_replayed_failures() {
    let results = run_fixture("basic", "DynamicTest");
    for test in ["check_exact_size(bytes)", "check_padding_is_zero(bytes)"] {
        let Verdict::Bounded { limits, .. } = verdict(&results, test) else {
            panic!("{test}: {results:?}");
        };
        assert_eq!(
            limits,
            &[Limit::Lengths(String::from("b"), vec![0, 65, 1024])]
        );
    }
    let [(name, bytes)] = counterexample(&results, "check_bytes_fail(bytes)") else {
        panic!("one argument");
    };
    assert_eq!(name, "b");
    assert_eq!(bytes.len(), 2 + 2 * 65, "{bytes}");
    assert!(bytes.ends_with("42"), "{bytes}");
    let [(_, string)] = counterexample(&results, "check_string_fail(string)") else {
        panic!("one argument");
    };
    assert!(
        string.starts_with("\"hi") || string.starts_with("0x6869"),
        "{string}"
    );
    let [(_, array)] = counterexample(&results, "check_array_fail(uint256[])") else {
        panic!("one argument");
    };
    let items: Vec<U256> = array
        .trim_matches(['[', ']'])
        .split(", ")
        .map(|item| item.parse().unwrap())
        .collect();
    assert_eq!(items.len(), 2, "{array}");
    assert_eq!(items[1], items[0] + U256::from(7u8), "{array}");
    assert_eq!(
        counterexample(&results, "check_tuple_fail((uint256,(bool,uint8[])))"),
        [(String::from("p"), String::from("(3, (true, [9]))"))]
    );
    assert_eq!(
        verdict(&results, "check_array_pass(uint256[])"),
        &Verdict::Bounded {
            paths: 3,
            limits: vec![Limit::Lengths(String::from("a"), vec![0, 1, 2])]
        }
    );
    let Verdict::Bounded { limits, .. } = verdict(&results, "check_named_length(uint256[])") else {
        panic!("{results:?}");
    };
    assert_eq!(limits, &[Limit::Lengths(String::from("a"), vec![5])]);
    let Verdict::Error(reason) = verdict(&results, "check_misnamed_length(uint256[])") else {
        panic!("a misnamed length is an error: {results:?}");
    };
    assert!(reason.contains("`aa`"), "{reason}");
}

#[test]
fn a_pass_with_a_limit_is_bounded() {
    let results = run_fixture("basic", "BoundsTest");
    assert_eq!(
        verdict(&results, "check_static(uint256)"),
        &Verdict::Pass { paths: 1 }
    );
    let bytes = || Limit::Lengths(String::from("b"), vec![0, 65, 1024]);
    let Verdict::Bounded { limits, .. } = verdict(&results, "check_dynamic(bytes)") else {
        panic!("{results:?}");
    };
    assert_eq!(limits, &[bytes()]);
    let Verdict::Bounded { limits, .. } =
        verdict(&results, "check_loop_and_lengths(uint256[],uint256)")
    else {
        panic!("{results:?}");
    };
    assert!(
        matches!(&limits[..], [Limit::Loop(_), Limit::Lengths(name, lengths)]
            if name == "a" && *lengths == [0, 1, 2]),
        "the loop first, then the lengths: {limits:?}"
    );
    // f is never on a passing path, and still limits the verdict.
    let Verdict::Bounded { limits, .. } = verdict(&results, "check_untaken_choice_bounds()") else {
        panic!("{results:?}");
    };
    assert_eq!(
        limits,
        &[Limit::Lengths(
            String::from("createCalldata BoundsTarget.f.data"),
            vec![0, 65, 1024]
        )]
    );
    assert!(
        matches!(
            verdict(&results, "check_f_at_length_three()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    let set_up = run_fixture("basic", "BoundsSetUpTest");
    let Verdict::Bounded { limits, .. } = verdict(&set_up, "check_not_hit()") else {
        panic!("{set_up:?}");
    };
    assert_eq!(
        limits,
        &[Limit::Lengths(
            String::from("createCalldata BoundsTarget.f.data"),
            vec![0, 65, 1024]
        )]
    );
}

#[test]
fn memory_is_capped_where_forges_gas_runs_out() {
    let results = run_fixture("basic", "MemoryCapTest");
    assert_eq!(
        verdict(&results, "check_large_memory()"),
        &Verdict::Pass { paths: 1 }
    );
    assert_eq!(
        counterexample(&results, "check_large_memory_fails(uint8)"),
        [(String::from("x"), String::from("7"))]
    );
    assert_eq!(
        verdict(&results, "check_memory_past_the_gas()"),
        &Verdict::RevertAll { limits: Vec::new() }
    );
}

#[test]
fn a_contract_tag_must_name_an_argument_of_one_of_its_tests() {
    let misnamed = run_fixture("basic", "MisnamedLengthsTest");
    assert_eq!(misnamed.len(), 2);
    for result in &misnamed {
        let Verdict::Error(reason) = &result.verdict else {
            panic!("{misnamed:?}");
        };
        assert!(reason.contains("`missing`"), "{reason}");
    }
    let named = run_fixture("basic", "ContractLengthsTest");
    for (test, name, candidates) in [
        ("check_named(uint256[])", "a", vec![4]),
        ("check_other(bytes)", "b", vec![0, 65, 1024]),
    ] {
        let Verdict::Bounded { limits, .. } = verdict(&named, test) else {
            panic!("{test}: {named:?}");
        };
        assert_eq!(
            limits,
            &[Limit::Lengths(name.to_owned(), candidates)],
            "{test}"
        );
    }
}

#[test]
fn storage_slots_that_cannot_alias_are_decided_during_exploration() {
    let started = std::time::Instant::now();
    let results = run_fixture("basic", "StorageSlotsTest");
    assert!(
        matches!(
            verdict(
                &results,
                "check_slots_stay_apart(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)"
            ),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    let Verdict::Fail { counterexample } =
        verdict(&results, "check_one_mapping_may_alias(uint256,uint256)")
    else {
        panic!("equal keys alias: {results:?}");
    };
    assert_eq!(
        counterexample[0].1, counterexample[1].1,
        "{counterexample:?}"
    );
    eprintln!("storage slots fixture: {:?}", started.elapsed());
}

#[test]
fn reads_at_symbolic_keys_find_the_slots_setup_wrote() {
    let results = run_fixture("basic", "StorageKeysTest");
    for name in [
        "check_rate(bytes32)",
        "check_nested(uint256,uint256)",
        "check_array_of_structs(uint256)",
        "check_zero_overrides(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, name), Verdict::Pass { .. }),
            "{name}: {results:?}"
        );
    }
    let Verdict::Fail { counterexample } = verdict(&results, "check_rate_may_be_set(bytes32)")
    else {
        panic!("the read finds setUp's write: {results:?}");
    };
    assert_eq!(
        counterexample[0].1,
        // `cast format-bytes32-string gold`
        "0x676f6c6400000000000000000000000000000000000000000000000000000000",
        "{counterexample:?}"
    );
}

#[test]
fn equality_asserts_compare_whole_bytes_strings_and_arrays() {
    let results = run_fixture("basic", "DynamicAssertsTest");
    assert!(
        matches!(
            verdict(&results, "check_address_arrays(address)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert_eq!(
        verdict(&results, "check_bytes_equal_to_themselves(bytes)"),
        &Verdict::Bounded {
            paths: 3,
            limits: vec![Limit::Lengths(String::from("b"), vec![0, 65, 1024])]
        }
    );
    assert_eq!(
        counterexample(&results, "check_bytes_differ(bytes)"),
        [(String::from("b"), String::from("0x07"))]
    );
    assert_eq!(
        counterexample(&results, "check_arrays_differ(uint256[])"),
        [(String::from("a"), String::from("[1, 2]"))]
    );
    assert!(
        matches!(
            verdict(&results, "check_lengths_differ(uint256)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn equal_hashes_of_encodings_mean_equal_arrays() {
    let results = run_fixture("basic", "HashedArraysTest");
    assert_eq!(
        verdict(&results, "check_equal_hashes(uint256[],uint256[])"),
        &Verdict::Bounded {
            paths: 2,
            limits: vec![
                Limit::Lengths(String::from("x"), vec![0, 1]),
                Limit::Lengths(String::from("y"), vec![0, 1])
            ]
        }
    );
    assert!(
        matches!(
            verdict(&results, "check_long_concrete_hash(uint256[])"),
            Verdict::Vacuous { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn create_calldata_picks_each_function_on_a_path_of_its_own() {
    let results = run_fixture("basic", "CreateCalldataTest");
    let Verdict::Fail { counterexample } = verdict(&results, "check_two_calls_reach_stage_two()")
    else {
        panic!("{results:?}");
    };
    let picks: Vec<&str> = counterexample
        .iter()
        .map(|(_, value)| value.split(' ').next().unwrap())
        .collect();
    assert_eq!(
        picks,
        ["step(uint256)", "finish(bytes)"],
        "{counterexample:?}"
    );
    // Every choice createCalldata offered limits the verdict, whichever the paths took.
    let finish = || {
        Limit::Lengths(
            String::from("createCalldata Stages.finish.data"),
            vec![0, 65, 1024],
        )
    };
    let fallback = |contract: &str| {
        Limit::Lengths(
            format!("createCalldata {contract}.fallback calldata"),
            vec![4, 69, 1028],
        )
    };
    for (bounded, limits) in [
        ("check_one_call_stays_below_two()", vec![finish()]),
        ("check_views_are_left_out()", vec![finish()]),
        ("check_fallback_and_receive()", vec![fallback("Echo")]),
        (
            "check_fallback_selector_is_no_function()",
            vec![fallback("WithFallback")],
        ),
    ] {
        let Verdict::Bounded { limits: found, .. } = verdict(&results, bounded) else {
            panic!("{bounded}: {results:?}");
        };
        assert_eq!(found, &limits, "{bounded}");
    }
    assert!(
        matches!(
            verdict(&results, "check_views_when_asked()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    // Etched code with no matching artifact: its ABI is recovered from the bytecode and
    // createCalldata finds `poke()`, whose call fails the assert.
    assert!(
        matches!(
            verdict(&results, "check_etched_code_recovers_a_call()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    // Etched code with no dispatcher: nothing is recovered, but a raw call of 69 bytes,
    // a selector and 65 free bytes, is offered and stores.
    let Verdict::Fail { counterexample } =
        verdict(&results, "check_etched_code_without_functions()")
    else {
        panic!("{results:?}");
    };
    assert!(
        counterexample
            .iter()
            .any(|(_, value)| value.starts_with("fallback()")),
        "{counterexample:?}"
    );
    for (test, why) in [
        ("check_unknown_name()", "no artifact is named `Nowhere`"),
        ("check_no_code()", "no code at"),
        ("check_no_functions()", "no functions to call"),
    ] {
        let Verdict::Stuck(stuck) = verdict(&results, test) else {
            panic!("{test}: {results:?}");
        };
        assert!(
            stuck.iter().all(
                |at| matches!(&at.reason, StuckReason::Calldata(reason) if reason.contains(why))
            ),
            "{test}: {stuck:?}"
        );
    }
}

#[test]
fn env_cheats_read_the_variables_forge_would() {
    let options = Options {
        env: [("UINT", "5"), ("NAME", "ouroboros")]
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value.to_owned()))
            .collect(),
        ..Options::default()
    };
    let results = run_fixture_with("basic", "EnvTest", "EnvTest", &options);
    for passes in [
        "check_values()",
        "check_defaults()",
        "check_missing_reverts_as_forge_does()",
        "check_decoding_errors_are_forges()",
    ] {
        assert!(
            matches!(verdict(&results, passes), Verdict::Pass { .. }),
            "{passes}: {results:?}"
        );
    }
    let Verdict::Fail { counterexample } = verdict(&results, "check_value_fails(uint256)") else {
        panic!("{results:?}");
    };
    assert_eq!(counterexample, &[(String::from("x"), String::from("5"))]);
    for fails in ["check_missing_fails()", "check_decoding_error_fails()"] {
        assert!(
            matches!(verdict(&results, fails), Verdict::Fail { .. }),
            "{fails}: {results:?}"
        );
    }
    let Verdict::Stuck(stuck) = verdict(&results, "check_symbolic_name()") else {
        panic!("{results:?}");
    };
    assert!(
        stuck
            .iter()
            .all(|at| at.reason == StuckReason::SymbolicCheatArgument),
        "{stuck:?}"
    );
}

#[test]
fn env_or_takes_a_symbolic_default() {
    let options = Options {
        env: [("UINT", "5"), ("EMPTY", ""), ("BAD", "xyz")]
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value.to_owned()))
            .collect(),
        ..Options::default()
    };
    let results = run_fixture_with("basic", "EnvOrTest", "EnvOrTest", &options);
    for passes in [
        "check_bool_default(bool)",
        "check_set_wins(uint256)",
        "check_garbage_reverts(uint256)",
        "check_overrun_reverts(uint256)",
        "check_dirty_words(uint256)",
        "check_dirty_concrete_words()",
    ] {
        assert!(
            matches!(verdict(&results, passes), Verdict::Pass { .. }),
            "{passes}: {results:?}"
        );
    }
    for (fails, name, value) in [
        ("check_bool_default_fails(bool)", "x", "true"),
        ("check_address_default_fails(address)", "a", "0x1234"),
        ("check_uint_default_fails(uint256)", "x", "7"),
        ("check_int_default_fails(int256)", "x", "-7"),
        (
            "check_bytes32_default_fails(bytes32)",
            "x",
            "0x0000000000000000000000000000000000000000000000000000000000000077",
        ),
        ("check_empty_gives_the_default(uint256)", "x", "9"),
        ("check_invalid_name_gives_the_default(uint256)", "x", "4"),
    ] {
        let Verdict::Fail { counterexample } = verdict(&results, fails) else {
            panic!("{fails}: {results:?}");
        };
        assert_eq!(
            counterexample,
            &[(name.to_owned(), value.to_owned())],
            "{fails}"
        );
    }
    // Any word of 2 or more, which the replay decoded as forge does.
    assert!(
        matches!(
            verdict(&results, "check_dirty_bool_fails(uint256)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    for stuck in [
        "check_symbolic_string_default()",
        "check_symbolic_array_default()",
        "check_symbolic_name(uint256)",
    ] {
        let Verdict::Stuck(paths) = verdict(&results, stuck) else {
            panic!("{stuck}: {results:?}");
        };
        assert!(
            paths
                .iter()
                .all(|at| at.reason == StuckReason::SymbolicCheatArgument),
            "{stuck}: {paths:?}"
        );
    }
}

#[test]
fn symbolic_storage_replays_slots_as_the_engine_reads_them() {
    let results = run_fixture("basic", "SymbolicStorageTest");
    let fail = Verdict::Fail {
        counterexample: Vec::new(),
    };
    for test in [
        "check_list_starts_empty()",
        "check_kept_slot_keeps_its_value()",
        "check_new_contract()",
        "check_read_after_revert_is_any_value()",
        "check_delegatecall_reads_the_callers_storage()",
    ] {
        assert_eq!(verdict(&results, test), &fail, "{test}");
    }
    let Verdict::Fail { counterexample } =
        verdict(&results, "check_write_reverts_to_any_value(uint256)")
    else {
        panic!("a reverted write leaves any value: {results:?}");
    };
    assert_eq!(counterexample.len(), 1);
    for test in ["check_kept_slot_passes()", "check_read_survives_revert()"] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    for test in [
        "check_enable_in_a_reverted_call()",
        "check_enable_in_a_reverted_call_fails()",
    ] {
        let Verdict::Stuck(stuck) = verdict(&results, test) else {
            panic!("an enable in a failed call is stuck: {results:?}");
        };
        assert!(
            stuck
                .iter()
                .all(|at| at.reason == StuckReason::EnableReverted),
            "{test}: {stuck:?}"
        );
    }
}

#[test]
fn the_replay_never_confirms_an_enable_in_a_failed_call() {
    let index = build("basic", "enable_reverted");
    let artifact = index.find("SymbolicStorageTest").unwrap();
    let function = &artifact
        .abi
        .function("check_enable_in_a_reverted_call_fails")
        .unwrap()[0];
    let no_env = ouroboros_forge::env::Vars::new();
    let storage = replay::Created::Storage {
        array: ouroboros_expr::ArrayValue::constant(Width::WORD, Width::WORD, U256::ZERO),
        kept: BTreeSet::new(),
    };
    let inputs = replay::Inputs {
        fork: None,
        initcode: artifact.bytecode.clone().unwrap(),
        set_up: None,
        calls: vec![replay::Call::test(function.selector().to_vec())],
        balances: Vec::new(),
        chimera: false,
        start: StartBlock::FORGE,
        installs: Vec::new(),
        deployer: Address::ZERO,
        created: Some(vec![storage]),
        index: &index,
        env: &no_env,
        isolate: true,
        hardfork: Hardfork::default(),
        code_size_limit: usize::MAX,
        memory_limit: ouroboros_evm::forge_env::MEMORY_LIMIT,
    };
    assert!(matches!(
        replay::replay(inputs, replay::Failure::Panic(U256::from(1u8))),
        Err(replay::Disagreement::Diverged(_))
    ));
}

#[test]
fn a_pranked_create_sees_the_prank_origin() {
    let results = run_fixture("basic", "PrankOriginTest");
    assert!(
        matches!(
            verdict(
                &results,
                "check_a_pranked_create_sees_the_prank_origin(address,address)"
            ),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert!(
        matches!(
            verdict(&results, "check_a_pranked_create_keeps_the_test_origin()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn a_failed_precompile_call_gives_the_value_back() {
    let results = run_fixture("basic", "PrecompileValueTest");
    assert!(
        matches!(
            verdict(
                &results,
                "check_a_failed_precompile_call_gives_the_value_back(uint96)"
            ),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    let [(_, amount)] = counterexample(
        &results,
        "check_a_successful_precompile_call_keeps_the_value(uint96)",
    ) else {
        panic!("one argument");
    };
    assert_ne!(amount, "0");
}

#[test]
fn signatures_follow_forge_and_the_precompile() {
    let results = run_fixture("basic", "SignaturesTest");
    for test in [
        "check_addr_is_a_function(uint256)",
        "check_distinct_keys_have_distinct_addresses(uint256,uint256)",
        "check_signatures_recover_to_the_signer(uint256,bytes32)",
        "check_a_signature_always_recovers(uint256,bytes32)",
        "check_distinct_signers_recover_to_distinct_addresses(uint256,uint256,bytes32)",
        "check_the_twin_recovers_to_the_signer(uint256,bytes32)",
        "check_flipping_v_by_xor_recovers_nothing(uint256,bytes32)",
        "check_signature_ranges(uint256,bytes32)",
        "check_distinct_digests_have_distinct_signatures(uint256,bytes32,bytes32)",
        "check_compact_is_sign_with_the_parity_in_s(uint256,bytes32)",
        "check_concrete_signature_is_forges()",
        "check_invalid_signatures_return_no_data(bytes32,uint256,bytes32,bytes32)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    let forged = "check_no_signature_is_forged(bytes32,uint8,bytes32,bytes32)";
    let Verdict::Bounded { limits, .. } = verdict(&results, forged) else {
        panic!("{results:?}");
    };
    assert_eq!(limits, &[Limit::Forgery]);
    let needs_one = "check_a_call_that_needs_a_signature_reverts(bytes32,uint8,bytes32,bytes32)";
    let reverts = verdict(&results, needs_one);
    let limits = vec![Limit::Forgery];
    assert_eq!(reverts, &Verdict::RevertAll { limits });
    let (label, detail) = runner::show(reverts);
    assert_eq!(label, "REVERT_ALL");
    assert_eq!(
        detail,
        "every path reverted; assumed no signature of an address that signed nothing in the run"
    );
    let assumes_one = "check_an_assumed_signature_checks_nothing(bytes32,uint8,bytes32,bytes32)";
    let vacuous = verdict(&results, assumes_one);
    let limits = vec![Limit::Forgery];
    assert_eq!(vacuous, &Verdict::Vacuous { limits });
    let (label, detail) = runner::show(vacuous);
    assert_eq!(label, "VACUOUS");
    assert_eq!(
        detail,
        "no input reaches the end of any path; assumed no signature of an address that signed nothing in the run"
    );
    let unchecked = "check_a_signature_nobody_checked_can_be_used(uint8,bytes32,bytes32)";
    assert!(
        !matches!(
            verdict(&results, unchecked),
            Verdict::Pass { .. } | Verdict::Bounded { .. }
        ),
        "{results:?}"
    );
    let fails = |test: &str| {
        let Verdict::Fail { counterexample } = verdict(&results, test) else {
            panic!("{test} fails, confirmed by evm2: {results:?}");
        };
        counterexample.clone()
    };
    let equal = fails("check_equal_keys_share_an_address(uint256,uint256)");
    assert_eq!(equal[0].1, equal[1].1);
    assert_eq!(
        fails("check_a_concrete_key_is_found(uint256)"),
        [(String::from("key"), String::from("7"))]
    );
    assert_eq!(
        fails("check_invalid_keys_revert(uint256)"),
        [(String::from("key"), String::from("0"))]
    );
    let large = fails("check_large_keys_revert(uint256)");
    let key: U256 = large[0].1.parse().unwrap();
    assert!(key >= ouroboros_expr::crypto::SECP256K1_ORDER, "{key}");
    fails("check_flipping_v_by_xor_fails(uint256,bytes32)");
    fails("check_some_signature_is_invalid(bytes32,uint256,bytes32,bytes32)");
    fails("check_a_signature_can_be_used_again(bytes32,bytes32,uint8,bytes32,bytes32)");
    let again = verdict(
        &results,
        "check_a_concrete_signature_can_be_used_again(uint8,bytes32,bytes32)",
    );
    assert!(!matches!(again, Verdict::Pass { .. }), "{again:?}");
}

#[test]
fn random_cheats_cover_every_value_forge_can_draw() {
    let results = run_fixture("basic", "RandomTest");
    for test in [
        "check_uint_bits_fit()",
        "check_zero_bits_give_zero()",
        "check_int_bits_are_sign_extended()",
        "check_too_many_bits_revert()",
        "check_range_holds(uint256,uint256)",
        "check_a_single_value_range()",
        "check_reversed_range_reverts(uint256,uint256)",
        "check_small_types_fit()",
        "check_random_bytes_have_their_length()",
        "check_unix_time_fits()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    let fails = |test: &str| {
        let Verdict::Fail { counterexample } = verdict(&results, test) else {
            panic!("{test} fails, confirmed by evm2: {results:?}");
        };
        counterexample.clone()
    };
    let named = |name: &str, value: &str| vec![(String::from(name), String::from(value))];
    assert_eq!(
        fails("check_uint_bits_reach_the_top()"),
        named("vm.randomUint 0", "255")
    );
    assert_eq!(
        fails("check_int_bits_reach_the_bottom()"),
        named("vm.randomInt 0", "-128")
    );
    assert_eq!(
        fails("check_range_reaches_its_ends()"),
        named("vm.randomUint 0", "1000")
    );
    assert_eq!(
        fails("check_bytes4_finds_a_value()"),
        named("vm.randomBytes4 0", "0xdeadbeef")
    );
    assert_eq!(
        fails("check_unix_time_finds_a_value()"),
        named("vm.unixTime 0", "1700000000000")
    );
    assert_eq!(
        fails("check_random_bytes_find_a_value()"),
        named("vm.randomBytes 0", "0x1234")
    );
    let reversed = fails("check_reversed_range_fails(uint256,uint256)");
    let [min, max] = [0, 1].map(|index| reversed[index].1.parse::<U256>().unwrap());
    assert!(min > max, "{reversed:?}");
    fails("check_too_many_bits_fail()");
    let wide = fails("check_256_bits_take_any_value()");
    assert_eq!(
        wide,
        [
            (String::from("vm.randomUint 0"), U256::MAX.to_string()),
            (
                String::from("vm.randomInt 1"),
                alloy_primitives::I256::MIN.to_string()
            ),
        ]
    );
    assert_eq!(
        fails("check_zero_bits_draw_nothing()"),
        named("vm.randomUint 0", "7")
    );
    let equal = fails("check_word_cheats_take_any_value()");
    assert_eq!(equal[0].1, equal[1].1);
    let negative = fails("check_int_takes_negative_values()");
    assert!(negative[0].1.starts_with('-'), "{negative:?}");
    // forge's other random cheats aren't modelled, and stay unsupported.
    let Verdict::Stuck(stuck) = verdict(&results, "check_set_seed_is_not_supported()") else {
        panic!("vm.setSeed is unsupported: {results:?}");
    };
    assert!(
        stuck
            .iter()
            .all(|stuck| matches!(stuck.reason, StuckReason::UnsupportedCheatcode { .. })),
        "{stuck:?}"
    );
}

#[test]
fn the_replay_rejects_random_values_forge_cant_draw() {
    let index = build("basic", "random");
    let artifact = index.find("RandomTest").unwrap();
    let no_env = ouroboros_forge::env::Vars::new();
    let replay_with = |test: &str, value: U256| {
        let function = &artifact.abi.function(test).unwrap()[0];
        replay::replay(
            replay::Inputs {
                fork: None,
                initcode: artifact.bytecode.clone().unwrap(),
                set_up: None,
                calls: vec![replay::Call::test(function.selector().to_vec())],
                balances: Vec::new(),
                chimera: false,
                start: StartBlock::FORGE,
                installs: Vec::new(),
                deployer: Address::ZERO,
                created: Some(vec![replay::Created::Word(value)]),
                index: &index,
                env: &no_env,
                isolate: true,
                hardfork: Hardfork::default(),
                code_size_limit: usize::MAX,
                memory_limit: ouroboros_evm::forge_env::MEMORY_LIMIT,
            },
            replay::Failure::Panic(U256::from(1u8)),
        )
    };
    let ends = "check_range_reaches_its_ends";
    assert_eq!(replay_with(ends, U256::from(1000u16)), Ok(()));
    for outside in [9u16, 1001] {
        assert_eq!(
            replay_with(ends, U256::from(outside)),
            Err(replay::Disagreement::Random(
                "randomUint",
                U256::from(outside)
            ))
        );
    }
    let bottom = "check_int_bits_reach_the_bottom";
    let int8_min = U256::MAX - U256::from(127u8);
    assert_eq!(replay_with(bottom, int8_min), Ok(()));
    // -128 as a uint8, not sign-extended.
    assert_eq!(
        replay_with(bottom, U256::from(128u8)),
        Err(replay::Disagreement::Random("randomInt", U256::from(128u8)))
    );
    let top = "check_uint_bits_reach_the_top";
    assert_eq!(
        replay_with(top, U256::from(511u16)),
        Err(replay::Disagreement::Random(
            "randomUint",
            U256::from(511u16)
        ))
    );
    let four = "check_bytes4_finds_a_value";
    let deadbeef = U256::from(0xdead_beef_u32) << 224usize;
    assert_eq!(replay_with(four, deadbeef), Ok(()));
    assert_eq!(
        replay_with(four, deadbeef | U256::from(1u8)),
        Err(replay::Disagreement::Random(
            "randomBytes4",
            deadbeef | U256::from(1u8)
        ))
    );
}

#[test]
fn low_level_calls_with_symbolic_arguments_keep_a_concrete_selector() {
    let results = run_fixture("basic", "LowLevelCallTest");
    // One path each, as the callee's dispatcher doesn't fork on the selector and `assume`
    // drops the path where its condition fails, even through a low-level call.
    for (test, paths) in [
        ("check_cheat_by_signature(bool)", 1),
        ("check_dispatch_by_selector(uint256)", 1),
        ("check_dispatch_by_signature(uint256,address)", 1),
        ("check_dispatch_by_call(uint256)", 1),
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { paths: found, .. } if *found == paths),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
}

#[test]
fn state_snapshots_follow_forge_with_halmos_ids() {
    let results = run_fixture("basic", "SnapshotTest");
    for test in [
        "check_ids_count_from_setup()",
        "check_an_equal_state_shares_its_id()",
        "check_a_failed_call_leaves_the_id()",
        "check_a_read_shares_the_id()",
        "check_a_shared_id_restores_its_newest_take()",
        "check_a_shared_id_stays_until_each_take_is_deleted()",
        "check_revert_restores_state(uint256)",
        "check_revert_removes_new_accounts()",
        "check_revert_to_the_setup_snapshot()",
        "check_revert_twice_then_delete()",
        "check_unknown_and_deleted_ids()",
        "check_deprecated_names()",
        "check_ids_go_on_after_a_revert()",
        "check_newer_snapshots_stay()",
        "check_a_snapshot_in_a_failed_call_stays()",
        "check_storage_snapshots_follow_writes(uint256)",
        "check_storage_snapshots_differ_by_slots(uint256,uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    let fails = |test: &str| {
        let Verdict::Fail { counterexample } = verdict(&results, test) else {
            panic!("{test} fails, confirmed by evm2: {results:?}");
        };
        counterexample.clone()
    };
    let named = |name: &str, value: &str| vec![(String::from(name), String::from(value))];
    assert_eq!(
        fails("check_fails_after_a_revert(uint256)"),
        named("v", "42")
    );
    assert_eq!(
        fails("check_a_failure_before_a_revert_stays(uint256)"),
        named("v", "7")
    );
    assert_eq!(
        fails("check_symbolic_storage_read_again_after_a_revert()"),
        Vec::new()
    );
    assert_eq!(
        fails("check_the_replay_follows_snapshots(uint256)"),
        named("v", "3")
    );
    assert_eq!(
        fails("check_the_replay_follows_shared_ids(uint256)"),
        named("v", "6")
    );
    assert_eq!(
        fails("check_fails_after_reverting_to_setup(uint256)"),
        named("v", "4")
    );
    assert_eq!(
        fails("check_a_revert_undoes_symbolic_storage()"),
        Vec::new()
    );
    assert_eq!(
        fails("check_a_revert_into_an_isolated_call_takes_its_transient_storage()"),
        Vec::new()
    );
    let by_value = fails("check_storage_snapshots_differ_by_value(uint256)");
    assert_eq!(
        by_value.first(),
        Some(&(String::from("v"), String::from("5")))
    );
    assert_eq!(
        by_value
            .iter()
            .skip(1)
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        [
            "svm.snapshotStorage 0 (from the model)",
            "svm.snapshotStorage 1 (from the model)"
        ]
    );
    for (test, reason) in [
        (
            "check_a_revert_in_a_nested_call_is_stuck()",
            StuckReason::SnapshotRevertInNestedFrame,
        ),
        (
            "check_a_storage_snapshot_with_a_symbolic_key_is_stuck(uint256)",
            StuckReason::SymbolicStorageSnapshot,
        ),
    ] {
        let Verdict::Stuck(stuck) = verdict(&results, test) else {
            panic!("{test} is stuck: {:?}", verdict(&results, test));
        };
        assert!(
            stuck.iter().all(|at| at.reason == reason),
            "{test}: {stuck:?}"
        );
    }
    let Verdict::Stuck(stuck) = verdict(&results, "check_gas_snapshots_are_unsupported()") else {
        panic!("gas snapshots aren't run, so the test is stuck");
    };
    assert!(
        stuck
            .iter()
            .all(|stuck| matches!(stuck.reason, StuckReason::UnsupportedCheatcode { .. }))
    );
}

#[test]
fn symbolic_addresses_split_on_the_accounts_they_may_be() {
    let results = run_fixture("basic", "SymbolicAddressTest");
    for test in [
        "check_deal_sets_the_balance(address,uint256)",
        "check_deals_alias(address,address,uint256,uint256)",
        "check_high_bits_name_the_same_account(address,uint256)",
        "check_a_fresh_account_takes_wei(address,uint256)",
        "check_the_cheat_account_has_forges_code(address)",
        "check_a_fresh_codehash_follows_its_balance(address,uint256)",
        "check_a_symbolic_prank(address,address)",
        "check_forges_system_accounts()",
        "check_high_bits_on_a_concrete_account()",
        "check_paying_oneself_never_overflows()",
        "check_a_funded_fresh_account_has_the_empty_hash(address)",
        "check_a_dealt_account_exists()",
        "check_a_call_never_reaches_the_console(address)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    let fails = |test: &str| {
        let Verdict::Fail { counterexample } = verdict(&results, test) else {
            panic!(
                "{test} fails, confirmed by evm2: {:?}",
                verdict(&results, test)
            );
        };
        counterexample.clone()
    };
    let who = |address: &str| vec![(String::from("who"), String::from(address))];
    // `a` and `b` from setUp, and the test's third create.
    let (a, b, later) = (
        "0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f",
        "0x2e234DAe75C793f67A35089C9d99245E1C58470b",
        "0xF62849F9A0B5Bf2913b396098F7c7019b51A820a",
    );
    assert_eq!(
        fails("check_a_call_may_reach_this(address)"),
        who("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496")
    );
    assert_eq!(
        fails("check_a_deal_reaches_a_deployed_account(address)"),
        who(a)
    );
    assert_eq!(
        fails("check_a_call_reaches_a_deployed_account(address)"),
        who(a)
    );
    assert_eq!(
        fails("check_a_call_with_high_bits_reaches_a_deployed_account(address)"),
        who(b)
    );
    assert_eq!(
        fails("check_a_deal_reaches_a_later_create(address)"),
        who(later)
    );
    assert_eq!(
        fails("check_an_account_with_a_nonce_has_the_empty_hash(address)"),
        who("0x3fAB184622Dc19b6109349B94811493BF2a45362")
    );
    fails("check_a_transfer_that_overflows_saturates(address)");
    let precompile = fails("check_a_codeless_callee_returning_a_word_is_a_precompile(address)");
    assert!(
        [who("0x2"), who("0x3"), who("0x4"),].contains(&precompile),
        "{precompile:?}"
    );
    // The cheat and svm addresses hold the one byte 0x00.
    let coded = fails("check_an_account_with_one_byte_of_code(address)");
    assert!(
        [
            who("0x7109709ECfa91a80626fF3989D68f67F5b1DD12D"),
            who("0xF3993A62377BCd56AE39D773740A5390411E8BC9"),
        ]
        .contains(&coded),
        "{coded:?}"
    );
    assert_eq!(
        fails("check_the_replay_has_the_history_contract(uint256)"),
        vec![(String::from("v"), String::from("3"))]
    );
    // `etch` splits on the accounts `who` may be, as `store` does.
    let test = "check_etch_takes_a_symbolic_account(address)";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
    // The create splits on whether `who` is where it deploys.
    assert!(
        matches!(
            verdict(&results, "check_a_create_that_may_overflow_wraps(address)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    let test = "check_a_stuck_log_past_an_undecided_branch(uint256,uint256)";
    let Verdict::Stuck(stuck) = verdict(&results, test) else {
        panic!("{test} is stuck: {:?}", verdict(&results, test));
    };
    assert!(
        stuck
            .iter()
            .all(|at| at.reason == StuckReason::SymbolicLogSize),
        "{test}: {stuck:?}"
    );
}

/// halmos-sandbox's test of the Odos exploit: an ERC-6492 signature whose signer is a
/// precompile, which has no code yet answers `isValidSignature`, lets anyone make the
/// router call the token.
#[test]
fn the_odos_validator_is_drained_through_a_precompile_signer() {
    let results = run_fixture("basic", "OdosTest");
    let test = "check_a_passer_by_cannot_drain_the_router(bytes)";
    let Verdict::Fail { counterexample } = verdict(&results, test) else {
        panic!("{test} fails: {:?}", verdict(&results, test));
    };
    let value = |name: &str| {
        counterexample
            .iter()
            .find(|(shown, _)| shown == name)
            .map(|(_, value)| value.as_str())
    };
    assert!(
        [
            Some("0x0000000000000000000000000000000000000002"),
            Some("0x0000000000000000000000000000000000000003"),
            Some("0x0000000000000000000000000000000000000004"),
        ]
        .contains(&value("signer")),
        "{counterexample:?}"
    );
    assert_eq!(value("isCounterfactual"), Some("true"));
    // The factory call is the token's `transfer`.
    assert!(
        value("factoryCalldata").is_some_and(|data| data.starts_with("0xa9059cbb")),
        "{counterexample:?}"
    );
}

#[test]
fn a_stuck_path_the_solver_cant_rule_out_stays_stuck() {
    let options = Options {
        solver: ouroboros_smt::Solver::new(unknown_solver("unknown-solver-stuck")),
        ..Options::default()
    };
    let results = run_fixture_with(
        "basic",
        "SymbolicAddressTest",
        "unknown_solver_stuck",
        &options,
    );
    let test = "check_a_stuck_log_past_an_undecided_branch(uint256,uint256)";
    assert!(
        matches!(verdict(&results, test), Verdict::Stuck(_)),
        "{:?}",
        verdict(&results, test)
    );
}

#[test]
fn block_cheats_follow_forge() {
    let results = run_fixture("basic", "BlockCheatsTest");
    for test in [
        "check_coinbase(address)",
        "check_the_default_chain_id()",
        "check_fee_up_to_64_bits(uint256)",
        "check_fee_at_the_limits()",
        "check_a_symbolic_fee_reverts_past_64_bits(uint256)",
        "check_chain_id_at_the_limits(uint64)",
        "check_prevrandao(bytes32,uint256)",
        "check_difficulty_is_gone_at_osaka()",
        "check_block_getters(uint256,uint256)",
        "check_block_hashes()",
        "check_a_roll_fills_the_history_contract()",
        "check_a_far_roll_fills_the_last_8191_blocks()",
        "check_a_roll_back_fills_nothing()",
        "check_a_symbolic_roll_back_fills_nothing(uint256)",
        "check_an_etched_history_isnt_filled()",
        "check_a_dirty_coinbase_is_masked()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    let Verdict::Fail { counterexample } =
        verdict(&results, "check_a_symbolic_fee_always_works(uint256)")
    else {
        panic!("{results:?}");
    };
    let [(name, x)] = counterexample.as_slice() else {
        panic!("{counterexample:?}");
    };
    assert_eq!(name, "x");
    assert!(x.parse::<U256>().unwrap() > U256::from(u64::MAX), "{x}");
    for test in [
        "check_a_revert_restores_the_block_and_chain(uint256)",
        "check_the_replay_fills_the_history(uint256)",
        "check_the_replay_skips_an_etched_history(uint256)",
        "check_the_replay_limits_fee_and_chain_id(uint256)",
        "check_the_replay_gets_the_block(uint256)",
    ] {
        assert_eq!(
            verdict(&results, test),
            &Verdict::Fail {
                counterexample: vec![(String::from("v"), String::from("3"))]
            },
            "{test}"
        );
    }
    let unknown = verdict(
        &results,
        "check_a_symbolic_roll_leaves_the_history_unknown(uint256)",
    );
    assert!(
        matches!(unknown, Verdict::ReplayMismatch { reason, .. } if reason.contains("EIP-2935 history")),
        "{unknown:?}"
    );
    let unsupported = verdict(&results, "check_blob_base_fee_is_unsupported()");
    assert!(
        matches!(unsupported, Verdict::Stuck(stuck)
            if matches!(stuck.as_slice(), [Stuck { reason: StuckReason::UnsupportedCheatcode { .. }, .. }])),
        "{unsupported:?}"
    );
}

/// Runs each of `contracts` from one build of fixture `name` into `dir`.
fn run_contracts(name: &str, dir: &str, contracts: &[&str]) -> Vec<(String, Vec<TestResult>)> {
    let index = build(name, dir);
    contracts
        .iter()
        .map(|&contract| {
            let artifact = index
                .artifacts()
                .iter()
                .find(|artifact| artifact.name == contract)
                .unwrap();
            assert!(runner::is_test_contract(artifact), "{contract}");
            let results =
                run_contract(&mut ExprPool::new(), &index, artifact, &Options::default()).unwrap();
            (contract.to_owned(), results)
        })
        .collect()
}

const INVARIANT_TESTS: [&str; 54] = [
    "InvDeepTest",
    "InvSetUpTest",
    "InvRevertingInvariantTest",
    "InvOverflowingInvariantTest",
    "InvAlwaysRevertingInvariantTest",
    "InvEarlyFailTest",
    "InvEarlyFailLimitTest",
    "InvEarlyFailLimitHoldsTest",
    "InvUnknownThenFailTest",
    "InvTargetContractTest",
    "InvExcludeContractTest",
    "InvTargetSelectorTest",
    "InvExcludeSelectorTest",
    "InvTargetAndExcludeSelectorTest",
    "InvTargetSenderTest",
    "InvExcludeSenderTest",
    "InvSenderTest",
    "InvHandlerAssertTest",
    "InvHandlerCheatAssertTest",
    "InvHandlerCaughtAssertTest",
    "InvHandlerRequireTest",
    "InvAfterInvariantTest",
    "InvDedupTest",
    "InvStateLimitTest",
    "InvRevertOnlyTest",
    "InvStuckTest",
    "InvTwoTypesTest",
    "InvInterfacesTest",
    "InvTestContractSenderTest",
    "InvConstraintsTest",
    "InvAllSendersExcludedTest",
    "InvTestContractTargetTest",
    "InvViewTest",
    "InvDeepHandlerTest",
    "InvHandlerFlagTest",
    "InvFlaggingInvariantTest",
    "InvUndoneCheckTest",
    "InvAlwaysFlagTest",
    "InvClosesTest",
    "InvDynamicHandlerTest",
    "InvCreateCalldataTest",
    "InvCreateCalldataHandlerTest",
    "InvCounterTest",
    "InvSquareTest",
    "InvPhantomTest",
    "InvEarlyTest",
    "InvEarlyExitTest",
    "InvEarlySolverTest",
    "InvSharedTest",
    "InvSharedEarlyTest",
    "InvSharedMixedTest",
    "InvNonceTest",
    "InvPrankedNonceTest",
    "InvGetNonceTest",
];

/// `contract`'s result for its test `signature`.
fn result<'a>(
    all: &'a [(String, Vec<TestResult>)],
    contract: &str,
    signature: &str,
) -> &'a TestResult {
    let (_, results) = all
        .iter()
        .find(|(name, _)| name == contract)
        .unwrap_or_else(|| panic!("no contract {contract}"));
    results
        .iter()
        .find(|result| result.signature == signature)
        .unwrap_or_else(|| panic!("no test {signature} in {results:?}"))
}

/// The verdict and states per depth of `contract`'s test `signature`.
fn invariant<'a>(
    all: &'a [(String, Vec<TestResult>)],
    contract: &str,
    signature: &str,
) -> (&'a Verdict, &'a [usize]) {
    let result = result(all, contract, signature);
    (&result.verdict, &result.states)
}

/// The calls of a FAIL's sequence, without their senders, then what failed.
fn sequence(verdict: &Verdict) -> Vec<String> {
    let Verdict::Fail { counterexample } = verdict else {
        panic!("not a FAIL: {verdict:?}");
    };
    counterexample
        .iter()
        .map(|(name, value)| match name.as_str() {
            "then" | "failed" => format!("{name} {value}"),
            _ => value.split(" sender=").next().unwrap().to_owned(),
        })
        .collect()
}

#[test]
fn a_hand_written_reentrant_exploit_breaks_the_invariant() {
    let results = run_fixture("basic", "ReentrancyAttackTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_solvent()")),
        ["AttackHandler.attack()", "then invariant_solvent()"]
    );
}

/// Whether `verdict` is BOUNDED by `executeFromHere` returning at once `depth` deep.
fn reentry_bounded(verdict: &Verdict, depth: u32) -> bool {
    matches!(verdict, Verdict::Bounded { limits, .. } if limits.contains(&Limit::Reentry(depth)))
}

fn reentry_depth(depth: u32) -> Options {
    let mut options = Options::default();
    options.config.reentry_depth = depth;
    options
}

#[test]
fn execute_from_here_reenters_the_withdraw_that_pays_out_first() {
    let results = run_fixture("basic", "ReentrancyExecuteFromHereTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_solvent()")),
        [
            "ReentrantHandler.deposit(1)",
            "ReentrantHandler.withdraw()",
            "withdraw() 0x3ccfd60b",
            "returned at once: --reentry-depth reached",
            "then invariant_solvent()"
        ]
    );
    // With no reentry, the handler alone can't break the store.
    let results = run_fixture_with(
        "basic",
        "ReentrancyExecuteFromHereTest",
        "reentry_none",
        &reentry_depth(0),
    );
    assert!(
        reentry_bounded(verdict(&results, "invariant_solvent()"), 0),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_in_a_check_test_shows_the_calls_it_made() {
    let results = run_fixture("basic", "ReentrancyCheckTest");
    let Verdict::Fail { counterexample } = verdict(&results, "check_withdraw_is_safe()") else {
        panic!("{results:?}");
    };
    assert_eq!(
        counterexample,
        &[
            (
                String::from("svm.executeFromHere 0"),
                String::from("withdraw() 0x3ccfd60b")
            ),
            (
                String::from("svm.executeFromHere 1"),
                String::from("returned at once: --reentry-depth reached")
            ),
        ]
    );
}

#[test]
fn execute_from_here_nests_as_deep_as_the_reentry_depth() {
    let at_one = run_fixture("basic", "ReentrancyDepthTest");
    // Two pokes deep at the default depth of 1; a reverted boom() leaves nothing behind.
    for signature in ["invariant_shallow()", "invariant_clean()"] {
        assert!(
            reentry_bounded(verdict(&at_one, signature), 1),
            "{signature}: {at_one:?}"
        );
    }
    let results = run_fixture_with(
        "basic",
        "ReentrancyDepthTest",
        "reentry_two",
        &reentry_depth(2),
    );
    assert_eq!(
        sequence(verdict(&results, "invariant_shallow()")),
        [
            "NestHandler.poke()",
            "poke() 0x18178358",
            "poke() 0x18178358",
            "returned at once: --reentry-depth reached",
            "then invariant_shallow()"
        ]
    );
    assert!(
        reentry_bounded(verdict(&results, "invariant_clean()"), 2),
        "{results:?}"
    );
    // Each reentry is shown inside the call it happened in.
    assert_eq!(
        sequence(verdict(&at_one, "invariant_unmarked()")),
        [
            "NestHandler.poke()",
            "poke() 0x18178358",
            "returned at once: --reentry-depth reached",
            "NestHandler.mark()",
            "then invariant_unmarked()"
        ]
    );
}

#[test]
fn execute_from_here_never_reruns_a_test_contracts_set_up_or_invariants() {
    let results = run_fixture("basic", "ReentrancySelfHandlerTest");
    assert!(
        reentry_bounded(verdict(&results, "invariant_set_up_once()"), 1),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_returning_at_once_runs_the_code_after_it() {
    let results = run_fixture("basic", "ReentrancyReturnedTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_unflagged()")),
        [
            "FlagHandler.poke()",
            "returned at once",
            "then invariant_unflagged()"
        ]
    );
    assert!(
        reentry_bounded(verdict(&results, "check_poke_counts()"), 1),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_returns_after_a_reentry_that_reverts() {
    let results = run_fixture("basic", "ReentrancyRevertedTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_unflagged()")),
        [
            "BoomFlagHandler.poke()",
            "boom() 0xa169ce09",
            "then invariant_unflagged()"
        ]
    );
}

#[test]
fn execute_from_here_finds_cross_function_reentrancy() {
    let results = run_fixture("basic", "CrossFunctionReentrancyTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_backed()")),
        [
            "BankHandler.withdraw()",
            "transferToMate() 0xabd8f7ae",
            "then invariant_backed()"
        ]
    );
    let results = run_fixture("basic", "CrossFunctionLockedTest");
    // Holds within the invariant depth; the reentered calls never call back, so none
    // reaches the reentry bound.
    assert!(
        matches!(
            verdict(&results, "invariant_backed()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]
        ),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_finds_cross_contract_reentrancy() {
    let results = run_fixture("basic", "CrossContractReentrancyTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_backed()")),
        [
            "VaultHandler.withdraw()",
            "transferToMate() 0xabd8f7ae",
            "then invariant_backed()"
        ]
    );
    let results = run_fixture("basic", "CrossContractBurnFirstTest");
    // Holds within the invariant depth; the reentered calls never call back, so none
    // reaches the reentry bound.
    assert!(
        matches!(
            verdict(&results, "invariant_backed()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]
        ),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_finds_read_only_reentrancy() {
    let results = run_fixture("basic", "ReadOnlyReentrancyTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_covered()")),
        [
            "LenderHandler.removeAll()",
            "borrowMax() 0x26faf313",
            "returned at once: --reentry-depth reached",
            "then invariant_covered()"
        ]
    );
    let results = run_fixture("basic", "ReadOnlyGuardedTest");
    assert!(
        reentry_bounded(verdict(&results, "invariant_covered()"), 1),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_finds_the_gmx_v1_reentrancy() {
    let results = run_fixture("basic", "GmxReentrancyTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_shorts_tracked()")),
        [
            "GmxHandler.executeOrder()",
            "shortOnVault() 0x3898854f",
            "then invariant_shorts_tracked()"
        ]
    );
    let results = run_fixture("basic", "GmxManagerOnlyTest");
    // Holds within the invariant depth; the reentered calls never call back, so none
    // reaches the reentry bound.
    assert!(
        matches!(
            verdict(&results, "invariant_shorts_tracked()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]
        ),
        "{results:?}"
    );
}

#[test]
fn execute_from_here_finds_the_vyper_split_lock() {
    let results = run_fixture("basic", "SplitLockPoolTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_supply_is_held()")),
        [
            "SplitLockPoolHandler.removeLiquidity()",
            "addLiquidity() 0xe8078d94",
            "then invariant_supply_is_held()"
        ]
    );
    let results = run_fixture("basic", "SharedLockPoolTest");
    assert!(
        matches!(
            verdict(&results, "invariant_supply_is_held()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]
        ),
        "{results:?}"
    );
}

#[test]
fn an_argument_equal_to_an_earlier_calls_hash_is_found() {
    let results = run_fixture("basic", "HashedKeyTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_true()")),
        [
            "Ledger.settle()",
            "Ledger.check(0xc2575a0e9e593c00f959f8c92f12db2869c3395a3b0502d05e2516446f71f85b)",
            "failed in target call Ledger.check(bytes32) at depth 2, not in an invariant"
        ]
    );
}

#[test]
fn a_withdrawal_four_calls_deep_is_found() {
    let results = run_fixture("basic", "SequenceTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_paid_out()")),
        [
            "Locker.deposit(10)",
            "Locker.lock()",
            "Clock.warp(604800)",
            "Locker.withdraw()",
            "then invariant_paid_out()"
        ]
    );
}

#[test]
fn three_calls_are_too_few_for_the_withdrawal() {
    let results = run_fixture("basic", "SequenceShortTest");
    assert!(
        matches!(
            verdict(&results, "invariant_paid_out()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(3)]
        ),
        "{results:?}"
    );
}

#[test]
fn a_command_abi_encoded_in_bytes_is_found() {
    let results = run_fixture("basic", "BytesCommandTest");
    let calls = sequence(verdict(&results, "invariant_paid_within_credit()"));
    // `abi.encode(3, TREASURY, amount)` in the default length of 1024 bytes.
    let data = calls[0]
        .strip_prefix(
            "Router.execute(0x00000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000007ea5",
        )
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or_else(|| panic!("{calls:?}"));
    assert_eq!(data.len(), (1024 - 64) * 2, "{calls:?}");
    assert_ne!(&data[..64], &"0".repeat(64), "{calls:?}");
    assert_eq!(calls[1], "then invariant_paid_within_credit()");
}

#[test]
fn a_packed_path_no_default_length_fits_is_bounded_by_the_lengths() {
    let results = run_fixture("basic", "PackedPathDefaultTest");
    assert!(
        matches!(
            verdict(&results, "invariant_nothing_minted()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Lengths(
                String::from("Swapper.swap.path"),
                vec![0, 65, 1024]
            )]
        ),
        "{results:?}"
    );
}

#[test]
fn a_packed_path_is_found_with_lengths_that_fit() {
    let results = run_fixture("basic", "PackedPathTest");
    let calls = sequence(verdict(&results, "invariant_nothing_minted()"));
    let [call, then] = &calls[..] else {
        panic!("{calls:?}")
    };
    // One hop of fee 100 between a nonzero token and itself.
    let path = call
        .strip_prefix("Swapper.swap(0x")
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or_else(|| panic!("{calls:?}"));
    let (token_in, rest) = path.split_at(40);
    let (fee, token_out) = rest.split_at(6);
    assert_eq!((fee, token_out), ("000064", token_in), "{calls:?}");
    assert_ne!(token_in, "0".repeat(40), "{calls:?}");
    assert_eq!(then, "then invariant_nothing_minted()");
}

#[test]
fn two_deposits_in_one_multicall_are_found() {
    let results = run_fixture("basic", "MulticallTest");
    let found = verdict(&results, "invariant_backed()");
    let calls = sequence(found);
    let [call, then] = &calls[..] else {
        panic!("{calls:?}")
    };
    assert_eq!(
        call, "Pool.multicall([0xd0e30db0, 0xd0e30db0])",
        "{calls:?}"
    );
    let [(value, _)] = sent_values(found)[..] else {
        panic!("{found:?}")
    };
    assert_ne!(value, U256::ZERO);
    assert_eq!(then, "then invariant_backed()");
}

/// The value of each call of `verdict`'s sequence, and who sent it.
fn sent_values(verdict: &Verdict) -> Vec<(U256, String)> {
    let Verdict::Fail { counterexample } = verdict else {
        panic!("not a FAIL: {verdict:?}");
    };
    counterexample
        .iter()
        .filter(|(name, _)| name.starts_with("call "))
        .map(|(_, call)| {
            let field = |name: &str| {
                call.split(' ')
                    .find_map(|field| field.strip_prefix(name))
                    .map(str::to_owned)
            };
            let value = field("value=").map_or(U256::ZERO, |value| value.parse().unwrap());
            (value, field("sender=").unwrap())
        })
        .collect()
}

#[test]
fn a_payable_call_is_sent_at_most_its_senders_balance() {
    let results = run_fixture("basic", "PayableCapTest");
    assert!(
        matches!(
            verdict(&results, "invariant_one_balance_at_most()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]
        ),
        "{results:?}"
    );
}

#[test]
fn two_funded_senders_pay_more_than_either_holds() {
    let results = run_fixture("basic", "PayableTwiceTest");
    let sent = sent_values(verdict(&results, "invariant_one_balance_at_most()"));
    let held = U256::from(u128::MAX >> 32);
    assert!(sent.iter().all(|(value, _)| *value <= held), "{sent:?}");
    assert!(
        sent.iter().map(|(value, _)| *value).sum::<U256>() > held,
        "{sent:?}"
    );
    // Two of the default senders, each funded as forge funds the test contract, which is
    // one of them.
    let mut senders: Vec<&str> = sent.iter().map(|(_, sender)| sender.as_str()).collect();
    senders.sort_unstable();
    senders.dedup();
    let defaults = [
        "0x10000",
        "0x20000",
        "0x30000",
        "0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496",
    ];
    assert_eq!(senders.len(), 2, "{sent:?}");
    assert!(
        senders.iter().all(|sender| defaults.contains(sender)),
        "{sent:?}"
    );
}

#[test]
fn senders_seen_before_they_are_funded_still_pay_in_the_replay() {
    let results = run_fixture("basic", "PayableSeenTest");
    let sent = sent_values(verdict(&results, "invariant_one_balance_at_most()"));
    assert!(
        sent.iter().map(|(value, _)| *value).sum::<U256>() > U256::from(u128::MAX >> 32),
        "{sent:?}"
    );
}

#[test]
fn actions_inside_one_unlock_are_searched_like_calls() {
    let results = run_fixture("basic", "DecoupledTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_paid_for()")),
        [
            "SingletonHandler.start()",
            "take(uint256) 0x4fd9efc40000000000000000000000000000000000000000000000000000000000000001",
            "clear() 0x52efea6e",
            "then invariant_paid_for()"
        ]
    );
}

#[test]
fn a_clamp_changes_the_input_but_not_the_verdict() {
    let unclamped = run_fixture("basic", "UnclampedTest");
    assert_eq!(
        sequence(verdict(&unclamped, "invariant_backed()")),
        ["Shares.deposit(1000)", "then invariant_backed()"]
    );
    let clamped = run_fixture("basic", "ClampedTest");
    assert_eq!(
        sequence(verdict(&clamped, "property_backed()")),
        [
            "SharesHandler.deposit_clamped(999)",
            "then property_backed()"
        ]
    );
}

#[test]
fn a_market_created_in_the_run_is_found_by_its_params() {
    let results = run_fixture("basic", "CreatedMarketTest");
    let shown = sequence(verdict(&results, "invariant_true()"));
    let params = |call: &str, name: &str| {
        let args = call
            .strip_prefix(name)
            .unwrap_or_else(|| panic!("{shown:?}"));
        args[..=args.find(')').unwrap()].to_owned()
    };
    // The same params in both calls, so the market borrowed from is the one created.
    assert_eq!(
        params(&shown[0], "Markets.createMarket("),
        params(&shown[1], "Markets.borrow(")
    );
    assert_eq!(
        shown[2],
        "failed in target call Markets.borrow((address,address,address,uint256),uint256) at depth 2, not in an invariant"
    );
}

#[test]
fn a_user_proxy_at_a_create2_address_is_found_by_its_owner() {
    let results = run_fixture("basic", "UserProxyIdTest");
    let found = verdict(&results, "invariant_true()");
    let Verdict::Fail { counterexample } = found else {
        panic!("{results:?}");
    };
    let sender = |index: usize| counterexample[index].1.split(" sender=").nth(1).unwrap();
    // The owner deploys and deposits; the other sender releases the owner's proxy.
    assert_eq!(sender(0), sender(1));
    assert_ne!(sender(1), sender(2));
    let shown = sequence(found);
    assert_eq!(
        shown[..2],
        ["Governance.deployUserProxy()", "Governance.deposit()"]
    );
    assert!(shown[2].starts_with("Governance.release(0x"), "{shown:?}");
}

#[test]
fn smartians_motivating_example_fails_in_three_calls() {
    let results = run_fixture("basic", "SmartianMotivTest");
    let found = verdict(&results, "invariant_true()");
    let Verdict::Fail { counterexample } = found else {
        panic!("{results:?}");
    };
    // Only the owner, the deployer, sets stateA.
    assert_eq!(counterexample[0].1, "Motiv.f(1) sender=0x20000");
    assert_eq!(
        sequence(found),
        [
            "Motiv.f(1)",
            "Motiv.g(72)",
            "Motiv.h()",
            "failed in target call Motiv.h() at depth 3, not in an invariant"
        ]
    );
}

#[test]
fn an_assertion_in_a_callback_fails_though_its_caller_reverts() {
    let results = run_fixture("basic", "CallbackAssertionTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_true()")),
        [
            "PriceWatcher.removeAll()",
            "addLiquidity() 0xe8078d94",
            "failed in target call PriceWatcher.removeAll() at depth 1, not in an invariant"
        ]
    );
    let results = run_fixture("basic", "CallbackAssertionGuardedTest");
    assert!(
        matches!(verdict(&results, "invariant_true()"), Verdict::Pass { .. }),
        "{results:?}"
    );
}

#[test]
fn a_check_test_that_catches_a_failed_assert_passes() {
    let results = run_fixture("basic", "NestedPanicTest");
    assert!(
        matches!(
            verdict(&results, "check_caught_constructor_assert(bool)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn an_invariant_that_catches_a_failed_assert_passes() {
    let results = run_fixture("basic", "CaughtAssertInvariantTest");
    assert!(
        matches!(
            verdict(&results, "invariant_catches_an_assert()"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]
        ),
        "{results:?}"
    );
}

#[test]
fn create_calldata_in_a_callback_reenters_another_contract() {
    let results = run_fixture("basic", "CreateCalldataReentrancyTest");
    let found = verdict(&results, "invariant_backed()");
    let Verdict::Fail { counterexample } = found else {
        panic!("{results:?}");
    };
    // The call createCalldata made is shown inside the call it was made in.
    let names: Vec<&str> = counterexample
        .iter()
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(
        names,
        ["call 0", "createCalldata 0", "then"],
        "{counterexample:?}"
    );
    let shown = sequence(found);
    assert_eq!(shown[0], "BankCaller.withdraw()");
    assert!(
        shown[1].starts_with("transfer(address,uint256) 0xa9059cbb"),
        "{shown:?}"
    );
}

#[test]
fn execute_from_here_reenters_again_once_a_reentry_returns() {
    let results = run_fixture("basic", "ReentrancyTwiceTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_one_hit()")),
        [
            "TwiceHandler.poke()",
            "hit() 0x2ae3594a",
            "hit() 0x2ae3594a",
            "then invariant_one_hit()"
        ]
    );
}

#[test]
fn an_invariant_with_no_sender_left_is_an_error() {
    let all = run_contracts("basic", "no_sender", &["InvNoSenderLeftTest"]);
    let (verdict, _) = invariant(&all, "InvNoSenderLeftTest", "invariant_never_called()");
    assert_eq!(
        verdict,
        &Verdict::Error(String::from("excludeSenders() rules out every sender"))
    );
}

#[test]
fn invariants_follow_forge() {
    let all = run_contracts("basic", "invariants", &INVARIANT_TESTS);
    // An invariant that holds: the limits it holds within, then its states per depth.
    let holds = |contract: &str, signature: &str| {
        let (verdict, states) = invariant(&all, contract, signature);
        let limits = match verdict {
            Verdict::Pass { .. } => Vec::new(),
            Verdict::Bounded { limits, .. } => limits.clone(),
            Verdict::Fail { .. }
            | Verdict::ReplayMismatch { .. }
            | Verdict::Unknown { .. }
            | Verdict::Stuck(_)
            | Verdict::RevertAll { .. }
            | Verdict::Vacuous { .. }
            | Verdict::Max { .. }
            | Verdict::Rounding { .. }
            | Verdict::Error(_)
            | Verdict::NoFailure { .. }
            | Verdict::NotFound { .. } => panic!("{contract} {signature}: {verdict:?}"),
        };
        (limits, states.to_vec())
    };
    // Holds after every sequence of up to `depth` calls, with states left at that depth.
    let at_depth = |contract: &str, signature: &str, depth: usize| {
        let (limits, states) = holds(contract, signature);
        assert_eq!(limits, [Limit::Depth(depth)], "{contract} {signature}");
        states
    };
    // Holds at every depth: the search found no new state at some level.
    let pass = |contract: &str, signature: &str| {
        let (limits, states) = holds(contract, signature);
        assert_eq!(limits, [], "{contract} {signature}");
        states
    };
    assert_eq!(pass("InvClosesTest", "invariant_true()"), [1, 1, 0]);
    // Each call's bound on its own input is sliced away, and decr back to a count, which
    // writes the slot back, is the state that count had.
    assert_eq!(
        at_depth("InvCounterTest", "invariant_small()", 3),
        [1, 1, 1, 1]
    );
    // The branch checker can't decide the guard, so the solver's model shows the state
    // reachable, and it merges with setUp's.
    assert_eq!(pass("InvSquareTest", "invariant_true()"), [1, 0, 0]);
    assert_eq!(
        at_depth("InvClosesTest", "invariant_true_at_depth_one()", 1),
        [1, 1]
    );
    // The search closes, since put's lengths are the only values `last` takes, but only
    // those lengths were tried. Length 0 writes `last` back to 0, which is setUp's state.
    let (limits, states) = holds("InvDynamicHandlerTest", "invariant_true()");
    assert_eq!(
        limits,
        [Limit::Lengths(
            String::from("BoundsStore.put.data"),
            vec![0, 65, 1024]
        )]
    );
    assert_eq!(states, [1, 2, 0]);
    // createCalldata in the invariant, then in a handler during the search.
    let f_lengths = || {
        vec![Limit::Lengths(
            String::from("createCalldata BoundsTarget.f.data"),
            vec![0, 65, 1024],
        )]
    };
    let (limits, states) = holds("InvCreateCalldataTest", "invariant_not_hit()");
    assert_eq!((limits, states), (f_lengths(), vec![1, 1, 0]));
    // Each poke leaves constraints only on its own choice variables, which nothing in the
    // state mentions, so its state is the setUp state and the search closes.
    let (limits, states) = holds("InvCreateCalldataHandlerTest", "invariant_not_hit()");
    assert_eq!((limits, states), (f_lengths(), vec![1, 0, 0]));
    let fails = |contract: &str, signature: &str| sequence(invariant(&all, contract, signature).0);
    // phantom's state, which no input reaches, stays apart from real's, so the failure
    // after real isn't hidden behind it.
    assert_eq!(
        fails("InvPhantomTest", "invariant_not_broken()"),
        [
            "InvPhantom.real(5)",
            "InvPhantom.step()",
            "then invariant_not_broken()"
        ]
    );
    // A failed create's state differs from its parent only by the factory's nonce, which
    // the create after it reads, so it isn't merged away.
    assert_eq!(
        fails("InvNonceTest", "invariant_not_hit()"),
        [
            "NonceFactory.fail()",
            "NonceFactory.fail()",
            "NonceFactory.make()",
            "then invariant_not_hit()"
        ]
    );
    // So is Alice's, who has no code but is pranked as by code that creates.
    assert_eq!(
        fails("InvPrankedNonceTest", "invariant_not_hit()"),
        [
            "PrankedNonceFactory.fail()",
            "PrankedNonceFactory.fail()",
            "PrankedNonceFactory.make()",
            "then invariant_not_hit()"
        ]
    );
    // And a nonce no create reads but `vm.getNonce` does.
    assert_eq!(
        fails("InvGetNonceTest", "invariant_nonce_unset()"),
        ["NonceSetter.set()", "then invariant_nonce_unset()"]
    );
    // Without early exit, the first failure in search order, which only the solver shows;
    // with it, the first one a witness shows, and the level is left partly built.
    let outcome = |contract: &str, signature: &str| {
        let found = result(&all, contract, signature);
        (
            sequence(&found.verdict),
            found.states.clone(),
            found.partial_depth,
        )
    };
    assert_eq!(
        outcome("InvEarlyTest", "invariant_holds()"),
        (
            vec![
                String::from("InvEarly.a(7)"),
                String::from("then invariant_holds()")
            ],
            vec![1, 3],
            None
        )
    );
    assert_eq!(
        outcome("InvEarlyExitTest", "invariant_holds()"),
        (
            vec![
                String::from("InvEarly.b()"),
                String::from("then invariant_holds()")
            ],
            vec![1, 2],
            Some(1)
        )
    );
    assert_eq!(
        outcome("InvEarlySolverTest", "invariant_not_seven()"),
        (
            vec![
                String::from("InvEarly.a(7)"),
                String::from("then invariant_not_seven()")
            ],
            vec![1, 3],
            None
        )
    );
    // A target call's failure is shared by every invariant: it waits for the solver only
    // when every invariant has early exit, so one without it gets the counterexample it
    // gets without the flag. The failure closes both, and the level stops there.
    let in_a = || {
        vec![
            String::from("InvShared.a(7)"),
            String::from(
                "failed in target call InvShared.a(uint256) at depth 1, not in an invariant",
            ),
        ]
    };
    assert_eq!(
        outcome("InvSharedTest", "invariant_true()"),
        (in_a(), vec![1, 1], None)
    );
    assert_eq!(
        outcome("InvSharedEarlyTest", "invariant_true()"),
        (
            vec![
                String::from("InvShared.b()"),
                String::from("failed in target call InvShared.b() at depth 1, not in an invariant"),
            ],
            vec![1, 1],
            None
        )
    );
    for signature in ["invariant_early()", "invariant_full()"] {
        assert_eq!(
            outcome("InvSharedMixedTest", signature),
            (in_a(), vec![1, 1], Some(1)),
            "{signature}"
        );
    }
    assert_eq!(
        fails("InvDeepTest", "invariant_below_two()"),
        [
            "InvStages.step()",
            "InvStages.step()",
            "then invariant_below_two()"
        ]
    );
    assert_eq!(
        at_depth("InvDeepTest", "invariant_below_two_at_depth_one()", 1),
        [1, 1]
    );
    assert_eq!(
        fails("InvSetUpTest", "invariant_x_is_zero()"),
        ["then invariant_x_is_zero()"]
    );
    // A revert isn't a failure, but the result counts the states it happened on.
    let reverted_on =
        |contract: &str, signature: &str| result(&all, contract, signature).reverted_on;
    assert_eq!(
        at_depth(
            "InvRevertingInvariantTest",
            "invariant_reverts_after_a_step()",
            2
        ),
        [1, 1, 1]
    );
    assert_eq!(
        reverted_on(
            "InvRevertingInvariantTest",
            "invariant_reverts_after_a_step()"
        ),
        2
    );
    assert_eq!(
        at_depth("InvUndoneCheckTest", "invariant_checks_are_undone()", 2),
        [1, 1, 1]
    );
    assert_eq!(
        at_depth("InvOverflowingInvariantTest", "invariant_overflows()", 2),
        [1, 1, 1]
    );
    assert_eq!(
        reverted_on("InvOverflowingInvariantTest", "invariant_overflows()"),
        1
    );
    assert_eq!(
        fails(
            "InvOverflowingInvariantTest",
            "invariant_overflow_is_a_failure()"
        ),
        [
            "InvStages.step()",
            "InvStages.step()",
            "then invariant_overflow_is_a_failure()"
        ]
    );
    assert_eq!(
        invariant(
            &all,
            "InvAlwaysRevertingInvariantTest",
            "invariant_always_reverts()"
        ),
        (
            &Verdict::RevertAll {
                limits: vec![Limit::Depth(2)]
            },
            &[1, 1, 1][..]
        )
    );
    assert_eq!(
        reverted_on(
            "InvAlwaysRevertingInvariantTest",
            "invariant_always_reverts()"
        ),
        3
    );
    assert_eq!(reverted_on("InvDeepTest", "invariant_below_two()"), 0);
    // A failure at depth 1 ends that invariant's search there; the other one goes on.
    assert_eq!(
        fails("InvEarlyFailTest", "invariant_stage_zero()"),
        ["InvStages.step()", "then invariant_stage_zero()"]
    );
    assert_eq!(
        invariant(&all, "InvEarlyFailTest", "invariant_stage_zero()").1,
        [1, 1]
    );
    assert_eq!(
        at_depth("InvEarlyFailTest", "invariant_true()", 2),
        [1, 1, 1]
    );
    // The state limit at depth 2 concerns only an invariant that needs depth 2.
    assert_eq!(
        fails("InvEarlyFailLimitTest", "invariant_stage_zero()"),
        ["InvStages.step()", "then invariant_stage_zero()"]
    );
    assert_eq!(
        fails("InvEarlyFailLimitHoldsTest", "invariant_stage_zero()"),
        ["InvStages.step()", "then invariant_stage_zero()"]
    );
    let (verdict, states) = invariant(&all, "InvEarlyFailLimitHoldsTest", "invariant_true()");
    assert!(
        matches!(verdict, Verdict::Stuck(stuck) if stuck.iter().any(|stuck| stuck.reason == StuckReason::StateLimit)),
        "{verdict:?}"
    );
    assert_eq!(states, [1, 1, 0]);
    // An UNKNOWN at depth 1 doesn't end the search: depth 2 confirms a failure.
    assert_eq!(
        fails("InvUnknownThenFailTest", "invariant_cube()"),
        ["InvCube.step()", "InvCube.step()", "then invariant_cube()"]
    );
    for contract in ["InvTargetContractTest", "InvExcludeContractTest"] {
        at_depth(contract, "invariant_b_untouched()", 2);
        assert_eq!(
            fails(contract, "invariant_a_untouched()"),
            ["InvFlag.bad()", "then invariant_a_untouched()"]
        );
    }
    for contract in [
        "InvTargetSelectorTest",
        "InvExcludeSelectorTest",
        "InvTargetAndExcludeSelectorTest",
    ] {
        // good() packs `last = msg.sender` beside `called`; the second call's state is the
        // first's with another sender, so the search closes at depth 2.
        assert_eq!(
            pass(contract, "invariant_untouched()"),
            [1, 1, 0],
            "{contract}"
        );
    }
    at_depth("InvTargetSenderTest", "invariant_only_beef()", 2);
    at_depth("InvExcludeSenderTest", "invariant_never_excluded()", 2);
    at_depth("InvSenderTest", "invariant_no_excluded_sender()", 2);
    let (third, _) = invariant(&all, "InvSenderTest", "invariant_never_third()");
    assert!(
        matches!(third, Verdict::Fail { counterexample }
            if counterexample[0].1 == "InvFlag.good() sender=0x30000"),
        "{third:?}"
    );
    for (contract, target) in [
        ("InvHandlerAssertTest", "InvAsserting"),
        ("InvHandlerCheatAssertTest", "InvCheatAsserting"),
        ("InvHandlerCaughtAssertTest", "InvCatching"),
    ] {
        let [call, failed] = &fails(contract, "invariant_true()")[..] else {
            panic!("{contract}");
        };
        assert_eq!(
            failed,
            &format!(
                "failed in target call {target}.poke(uint256) at depth 1, not in an invariant"
            )
        );
        let x: U256 = call
            .strip_prefix(&format!("{target}.poke("))
            .and_then(|rest| rest.strip_suffix(')'))
            .unwrap()
            .parse()
            .unwrap();
        assert_eq!(x % U256::from(4u8), U256::from(3u8), "{contract}");
    }
    at_depth("InvHandlerRequireTest", "invariant_true()", 2);
    assert_eq!(
        fails("InvAfterInvariantTest", "invariant_true()"),
        [
            "InvStages.step()",
            "InvStages.step()",
            "then afterInvariant()"
        ]
    );
    assert_eq!(at_depth("InvDedupTest", "invariant_true()", 2), [1, 2, 1]);
    assert_eq!(
        invariant(&all, "InvStateLimitTest", "invariant_true()").0,
        &Verdict::Stuck(vec![Stuck {
            pc: ouroboros_evm::Pc::START,
            reason: StuckReason::StateLimit
        }])
    );
    assert_eq!(pass("InvRevertOnlyTest", "invariant_true()"), [1, 0, 0]);
    assert_eq!(
        invariant(
            &all,
            "InvRevertOnlyTest",
            "invariant_with_a_parameter(uint256)"
        )
        .0,
        &Verdict::Pass { paths: 1 }
    );
    let (stuck, _) = invariant(&all, "InvStuckTest", "invariant_true()");
    assert!(
        matches!(stuck, Verdict::Stuck(stuck)
            if matches!(stuck.as_slice(), [Stuck { reason: StuckReason::SymbolicLogSize, .. }])),
        "{stuck:?}"
    );
    assert_eq!(
        fails("InvTwoTypesTest", "invariant_below_two()"),
        [
            "InvTwoTypes.f(5)",
            "InvTwoTypes.g(0xdEaD)",
            "then invariant_below_two()"
        ]
    );
    let (owned, _) = invariant(&all, "InvTestContractSenderTest", "invariant_untouched()");
    assert!(
        matches!(owned, Verdict::Fail { counterexample }
            if counterexample[0].1 == "InvOwned.inc() sender=0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496"),
        "{owned:?}"
    );
    for signature in ["invariant_not_three()", "invariant_not_thirty()"] {
        assert_eq!(
            fails("InvConstraintsTest", signature),
            [
                String::from("InvBranching.set(")
                    + &signature[14..signature.len() - 2]
                        .replace("three", "3")
                        .replace("thirty", "30")
                    + ")",
                format!("then {signature}")
            ],
        );
    }
    assert_eq!(
        fails("InvAllSendersExcludedTest", "invariant_never_called()"),
        ["InvFlag.good()", "then invariant_never_called()"]
    );
    at_depth("InvTestContractTargetTest", "invariant_not_poked()", 2);
    at_depth("InvViewTest", "invariant_true()", 2);
    assert_eq!(
        fails("InvDeepHandlerTest", "invariant_true()"),
        [
            "InvBoom.step()",
            "InvBoom.boom()",
            "failed in target call InvBoom.boom() at depth 2, not in an invariant"
        ]
    );
    assert_eq!(
        at_depth("InvDeepHandlerTest", "invariant_true_at_depth_one()", 1),
        [1, 2]
    );
    let (flagged, states) = invariant(&all, "InvHandlerFlagTest", "invariant_true()");
    let [call, _] = &sequence(flagged)[..] else {
        panic!("{flagged:?}");
    };
    let x: U256 = call
        .strip_prefix("InvFlagging.maybe(")
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap()
        .parse()
        .unwrap();
    assert_eq!(x % U256::from(2u8), U256::from(1u8));
    // It failed at depth 1, so depth 2 wasn't searched.
    assert_eq!(states, [1, 1]);
    let (always, states) = invariant(&all, "InvAlwaysFlagTest", "invariant_true()");
    assert_eq!(
        sequence(always),
        [
            "InvAlwaysFlagging.always()",
            "failed in target call InvAlwaysFlagging.always() at depth 1, not in an invariant"
        ]
    );
    // It failed at depth 1, so depth 2 wasn't searched.
    assert_eq!(states, [1, 0]);
    assert_eq!(
        fails("InvFlaggingInvariantTest", "invariant_flagged()"),
        ["InvStages.step()", "then invariant_flagged()"]
    );
    assert_eq!(
        invariant(&all, "InvInterfacesTest", "invariant_true()").0,
        &Verdict::Error(String::from("targetInterfaces() isn't supported"))
    );
}

#[test]
fn arbitrary_storage_follows_forge() {
    let all = run_contracts(
        "basic",
        "arbitrary",
        &[
            "ArbitraryStorageTest",
            "ArbitraryStorageSetUpTest",
            "InvArbitraryTest",
        ],
    );
    let (_, results) = &all[0];
    for test in [
        "check_reads_agree()",
        "check_vm_load_then_read_agree()",
        "check_nonzero_is_kept()",
        "check_a_cold_nonzero_is_kept()",
        "check_zero_written_in_the_transaction_is_kept()",
        "check_a_read_before_the_mark_warms()",
        "check_vm_load_before_the_mark_warms()",
        "check_vm_store_before_the_mark_warms()",
        "check_vm_store_after_the_mark_is_kept()",
        "check_a_zero_written_after_the_mark_is_kept()",
        "check_overwrite_generates_once()",
        "check_overwrite_keeps_a_later_write()",
        "check_a_plain_mark_keeps_a_warm_value()",
        "check_an_implementation_mark_leaves_the_proxy()",
        "check_a_failed_call_keeps_the_value()",
        "check_an_account_that_doesnt_exist()",
    ] {
        assert!(
            matches!(verdict(results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(results, test)
        );
    }
    // Each FAIL is confirmed by the replay, which looks the generated values up by account,
    // slot and mark.
    let generated = |results: &[TestResult], test: &str| -> Vec<String> {
        let Verdict::Fail { counterexample } = verdict(results, test) else {
            panic!("{test} fails: {:?}", verdict(results, test));
        };
        counterexample
            .iter()
            .filter(|(name, _)| name.starts_with("vm.setArbitraryStorage"))
            .map(|(_, value)| value.clone())
            .collect()
    };
    for (test, value) in [
        ("check_read_is_arbitrary()", "42"),
        ("check_vm_load_is_arbitrary()", "43"),
        ("check_zero_from_set_up_is_arbitrary()", "44"),
        ("check_a_zero_written_over_a_generated_value_stays()", "15"),
        ("check_overwrite_replaces_nonzero()", "6"),
        ("check_a_mark_forgets_stored_slots()", "8"),
        ("check_a_proxy_mark_covers_its_storage()", "11"),
        ("check_a_static_read_is_arbitrary()", "12"),
    ] {
        assert_eq!(generated(results, test), [value], "{test}");
    }
    // Kept, so nothing is generated.
    assert_eq!(
        generated(results, "check_overwrite_keeps_a_stored_slot()"),
        Vec::<String>::new()
    );
    let redrawn = generated(results, "check_a_mark_with_overwrite_generates_again()");
    assert_eq!(redrawn.len(), 2);
    assert_ne!(redrawn[0], redrawn[1]);
    // The stored value, from enableSymbolicStorage, or a generated one.
    assert!(matches!(
        verdict(results, "check_symbolic_storage_under_a_mark()"),
        Verdict::Fail { .. }
    ));
    // A symbolic slot reads the mark's values where it lands, and is explicit, warm or
    // generated as the slot it equals is.
    for (test, value) in [
        ("check_a_symbolic_slot_is_arbitrary(bytes32)", "101"),
        (
            "check_a_store_at_a_symbolic_slot_leaves_the_others(bytes32)",
            "102",
        ),
    ] {
        assert_eq!(generated(results, test), [value], "{test}");
    }
    // Only an SLOAD overwrites, as in forge.
    assert_eq!(
        generated(results, "check_vm_load_generates_nothing_to_keep(bytes32)").len(),
        1
    );
    for test in [
        "check_a_symbolic_slot_keeps_its_generated_value(bytes32)",
        "check_a_store_at_a_symbolic_slot_keeps_it(bytes32)",
        "check_a_symbolic_read_of_a_warm_slot_keeps_it(bytes32)",
        "check_a_symbolic_read_after_a_generated_slot_keeps_it(bytes32)",
        "check_a_symbolic_read_before_the_mark_warms_its_slot(bytes32)",
        "check_vm_load_doesnt_overwrite()",
    ] {
        assert!(
            matches!(verdict(results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(results, test)
        );
    }
    let (_, set_up) = &all[1];
    assert_eq!(generated(set_up, "check_a_mark_in_set_up_stays()"), ["14"]);
    let (found, _) = invariant(&all, "InvArbitraryTest", "invariant_seen_is_five()");
    assert_eq!(
        sequence(found).get(..3),
        Some(
            [
                "ArbitraryMarker.markOverwrite()",
                "ArbitraryMarker.poke()",
                "then invariant_seen_is_five()"
            ]
            .map(String::from)
            .as_slice()
        )
    );
    let Verdict::Fail { counterexample } = found else {
        unreachable!("a FAIL's sequence");
    };
    assert!(
        counterexample.last().is_some_and(|(name, value)| name
            .starts_with("vm.setArbitraryStorage mark 0:")
            && value != "5"),
        "{counterexample:?}"
    );
}

#[test]
fn arbitrary_storage_writes_cold_as_forge_1_10_1() {
    // The engine's GAS is symbolic, so each fails only where the replay pays for a cold slot,
    // with isolation on and off.
    for contract in ["ArbitraryWarmthTest", "ArbitraryWarmthUnisolatedTest"] {
        let results = run_fixture("basic", contract);
        expect_verdicts(
            &results,
            &[
                ("check_a_generated_read_is_cold()", false),
                ("check_a_copy_leaves_its_source_cold()", false),
                ("check_a_copy_target_is_cold()", false),
                (
                    "check_a_generated_read_after_a_revert_to_set_up_is_cold()",
                    false,
                ),
            ],
        );
    }
}

/// Bugs reported against hevm, which the engine gets right.
#[test]
fn hevm_bugs_stay_fixed() {
    let results = run_fixture("basic", "HevmAuditTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_a_hash_ignores_the_bytes_past_its_length(bytes32,bytes32,bytes32)",
                true,
            ),
            (
                "check_a_symbolic_length_hashes_as_its_value(bytes32,bytes32,uint256)",
                true,
            ),
            ("check_a_calldatacopy_near_2_256_reads_zeros(uint256)", true),
            ("check_a_codecopy_near_2_256_reads_zeros(uint256)", true),
            ("check_an_extcodecopy_near_2_256_reads_zeros(uint256)", true),
            ("check_a_signed_compare_of_an_unsigned_max(uint256)", false),
            ("check_code_is_never_at_a_precompile(address)", true),
            ("check_two_byte_strings(bytes,bytes)", false),
            ("check_two_maps_at_one_key(uint256)", false),
            ("check_seven_calls_to_one_contract(uint256)", true),
            ("check_initcode_ending_in_a_push_deploys(bytes16)", true),
        ],
    );
    for test in [
        "check_a_signed_compare_of_an_unsigned_max(uint256)",
        "check_two_byte_strings(bytes,bytes)",
        "check_two_maps_at_one_key(uint256)",
    ] {
        eprintln!("{test}: {:?}", verdict(&results, test));
    }
}

#[test]
fn constructors_take_symbolic_arguments() {
    let results = run_fixture("basic", "ConstructorsTest");
    for test in [
        "check_a_constructor_branches_on_its_argument(uint256)",
        "check_a_warp_in_a_constructor(uint256)",
        "check_a_prank_in_a_constructor(address)",
        "check_deploy_code_warps(uint256)",
        "check_create2_with_an_argument(uint256)",
        "check_create2_with_a_symbolic_salt(bytes32)",
        "check_an_immutable_is_in_the_code_hash(uint256,uint256)",
        "check_an_immutable_is_in_the_copied_code(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    for (test, value) in [
        ("check_an_argument_is_stored(uint256)", "7"),
        ("check_deploy_code_with_an_argument(uint256)", "8"),
        ("check_an_immutable_from_an_argument(uint256)", "9"),
    ] {
        let Verdict::Fail { counterexample } = verdict(&results, test) else {
            panic!("{test} fails: {:?}", verdict(&results, test));
        };
        assert_eq!(counterexample, &[(String::from("x"), String::from(value))]);
    }
}

#[test]
fn a_symbolic_sender_creates_at_the_hash_of_its_address() {
    let results = run_fixture("basic", "SymbolicCreatorTest");
    for test in [
        "check_a_symbolic_sender_deploys()",
        "check_the_computed_address_is_the_account()",
        "check_two_creates_from_one_sender()",
        "check_two_symbolic_senders()",
        "check_deploy_code_from_a_symbolic_sender()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    // forge's test contract, which a pranked sender may be.
    assert_eq!(
        verdict(&results, "check_the_sender_may_be_this_contract()"),
        &Verdict::Fail {
            counterexample: vec![(
                String::from("owner"),
                String::from("0x7fa9385be102ac3eac297483dd6233d62b3e1496")
            )]
        }
    );
}

#[test]
fn the_step_limit_ends_a_concrete_loop() {
    let results = run_fixture("basic", "StepLimitTest");
    let test = "check_a_long_loop_within_the_default_limit()";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
    let Verdict::Stuck(stuck) = verdict(&results, "check_a_loop_past_a_tagged_limit()") else {
        panic!("the tag's step limit ends the loop");
    };
    assert!(
        stuck
            .iter()
            .all(|stuck| stuck.reason == StuckReason::StepLimit),
        "{stuck:?}"
    );
}

#[test]
fn calls_take_inputs_and_outputs_of_symbolic_size() {
    let results = run_fixture("basic", "CallSizesTest");
    for test in [
        "check_an_input_of_symbolic_size(uint256)",
        "check_an_output_of_symbolic_size(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
}

#[test]
fn recursion_through_calls_counts_toward_the_loop_bound() {
    let results = run_forking("basic", "RecursionTest");
    let test = "check_symbolic_recursion_is_bounded(uint256)";
    assert!(
        matches!(
            verdict(&results, test),
            Verdict::Bounded { limits, .. }
                if !limits.is_empty() && limits.iter().all(|limit| matches!(limit, Limit::Loop(_)))
        ),
        "{test}: {:?}",
        verdict(&results, test)
    );
    let test = "check_concrete_recursion_runs_in_full()";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { paths: 1, .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
    let test = "check_calls_one_after_another_are_not_bounded(uint256,uint256,uint256)";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { paths: 8, .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
}

#[test]
fn the_width_caps_the_paths_followed_only_when_given() {
    let results = run_forking("basic", "WidthTest");
    let test = "check_every_path_without_a_width(uint256)";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { paths: 16_384, .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
    let test = "check_eight_paths_with_width_zero(uint256,uint256,uint256)";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { paths: 8, .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
    let test = "check_eight_paths_past_a_tagged_width(uint256,uint256,uint256)";
    let Verdict::Stuck(stuck) = verdict(&results, test) else {
        panic!("{test}: {:?}", verdict(&results, test));
    };
    assert!(
        !stuck.is_empty()
            && stuck
                .iter()
                .all(|stuck| stuck.reason == StuckReason::PathLimit),
        "{stuck:?}"
    );
}

#[test]
fn create2_deploys_at_symbolic_addresses() {
    let results = run_fixture("basic", "Create2Test");
    // `transfer` gives the account's code 2300 gas, which it is assumed to fit in.
    let test = "check_value_sent_to_the_account(bytes32)";
    assert!(
        matches!(
            verdict(&results, test),
            Verdict::Bounded { limits, .. } if matches!(limits.as_slice(), [Limit::CallGas(_)])
        ),
        "{test}: {:?}",
        verdict(&results, test)
    );
    for test in [
        "check_the_computed_address_is_the_account(uint256,uint256,bytes32)",
        "check_the_second_create2_gives_zero(uint256,bytes32)",
        "check_distinct_salts(bytes32,bytes32)",
        "check_distinct_arguments(uint256,uint256,bytes32)",
        "check_address_inside(bytes32)",
        "check_no_small_address(bytes32)",
        "check_caller_of_a_callee(bytes32)",
        "check_value_and_selfbalance(bytes32)",
        "check_a_create2_from_the_account(bytes32,bytes32)",
        "check_deploy_code_with_a_salt(bytes32)",
        "check_a_create_from_the_account(bytes32)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    for test in [
        "check_the_same_create_twice(uint256,bytes32)",
        "check_equal_arguments_swapped(uint256,uint256,bytes32)",
    ] {
        assert_eq!(
            verdict(&results, test),
            &Verdict::RevertAll { limits: Vec::new() },
            "{test}"
        );
    }
    let Verdict::Fail { counterexample } = verdict(&results, "check_a_salt_fails(bytes32)") else {
        panic!("{results:?}");
    };
    assert_eq!(
        counterexample,
        &[(String::from("salt"), format!("{:#066x}", 5))]
    );
    // An input may be the new account's address: a real input, which the replay confirms.
    let test = "check_an_input_at_the_new_address(address,bytes32)";
    let Verdict::Fail { counterexample } = verdict(&results, test) else {
        panic!("{test}: {:?}", verdict(&results, test));
    };
    let [(other, _), (salt, _)] = &counterexample[..] else {
        panic!("{counterexample:?}");
    };
    assert_eq!((other.as_str(), salt.as_str()), ("other", "salt"));
    for (test, reason) in [
        (
            "check_a_call_to_a_reserved_id()",
            StuckReason::ReservedAddress,
        ),
        (
            "check_a_store_at_a_reserved_id()",
            StuckReason::ReservedAddress,
        ),
    ] {
        let Verdict::Stuck(stuck) = verdict(&results, test) else {
            panic!("{test}: {:?}", verdict(&results, test));
        };
        assert!(
            stuck.iter().all(|stuck| stuck.reason == reason),
            "{test}: {stuck:?}"
        );
    }
    let results = run_fixture("basic", "InvCreate2TargetTest");
    let Verdict::Error(reason) = verdict(&results, "invariant_true()") else {
        panic!("{results:?}");
    };
    assert!(
        reason.contains("Create2Pair was created at a symbolic address"),
        "{reason}"
    );
    // A level that can't be built is an ERROR only for the invariants that need it.
    let results = run_fixture("basic", "InvCreate2EarlyFailTest");
    let Verdict::Fail { counterexample } = verdict(&results, "invariant_never_spawned()") else {
        panic!("{results:?}");
    };
    assert!(
        counterexample
            .iter()
            .any(|(name, value)| name == "call 0"
                && value.starts_with("Create2CountingSpawner.spawn(")),
        "{counterexample:?}"
    );
    assert!(
        matches!(
            verdict(&results, "invariant_true_at_depth_one()"),
            Verdict::Bounded { limits, .. } if limits == &[Limit::Depth(1)]
        ),
        "{results:?}"
    );
    let Verdict::Error(reason) = verdict(&results, "invariant_true()") else {
        panic!("{results:?}");
    };
    assert!(
        reason.contains("at depth 2: a target Create2Pair was created at a symbolic address"),
        "{reason}"
    );
}

/// Aborts the test binary if the test that holds it runs past `seconds`: a waiting loop
/// that never ends then fails the run at once instead of hanging it.
struct Watchdog(Option<std::sync::mpsc::Sender<()>>);

impl Watchdog {
    fn new(seconds: u64) -> Self {
        let (done, wait) = std::sync::mpsc::channel::<()>();
        std::thread::spawn(move || {
            if wait.recv_timeout(Duration::from_secs(seconds))
                == Err(std::sync::mpsc::RecvTimeoutError::Timeout)
            {
                #[expect(clippy::print_stderr, reason = "abort says nothing about why")]
                {
                    eprintln!("a test ran past its {seconds} s watchdog; aborting");
                }
                std::process::abort();
            }
        });
        Self(Some(done))
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        // The watchdog thread may have ended already; then there is nothing to cancel.
        self.0.take().map(|done| done.send(()).ok());
    }
}

/// Options whose solver has `threads` workers, and a time limit far above any fixture's queries,
/// so that no answer depends on how busy the machine is.
fn with_threads(threads: usize) -> Options {
    Options {
        solver: ouroboros_smt::Solver::default()
            .with_time_limit_ms(600_000)
            .with_threads(threads),
        ..Options::default()
    }
}

#[test]
fn solving_ahead_changes_no_result() {
    let index = build("basic", "solving_ahead");
    let serial = with_threads(1);
    let ahead = with_threads(3);
    for artifact in index
        .artifacts()
        .iter()
        .filter(|artifact| runner::is_test_contract(artifact))
    {
        // Fastest takes whichever answer is in first, by design.
        if artifact.name.ends_with("FastestTest") || artifact.name.ends_with("MixedTest") {
            continue;
        }
        let run = |options: &Options| {
            run_contract(&mut ExprPool::new(), &index, artifact, options).unwrap()
        };
        // A refinement's query pins values from the model before it, so nothing could
        // have prefetched it: compared on a solver of its own, outside the lookups below.
        // UserProxyIdTest's CREATE2 address is refined the same way, OdosTest's
        // precompile outputs, PreimageTest's truncated hash, and SignaturesTest's signatures
        // used again. HashSizeTest's sizes ask
        // for a model of the path when they split, which nothing prefetches either.
        // SymbolicCreatorTest's sender may be forge's library deployer, an account with a
        // balance, and the address it creates at is refined too. StorageAliasTest's
        // counterexamples pin real Keccak values at the model's hash inputs. An optimize
        // test's bisection asks for a value above the last model's.
        if artifact.name.ends_with("RefineTest")
            || artifact.name.starts_with("OptimizeTest")
            || artifact.name == "StorageAliasTest"
            || artifact.name == "UserProxyIdTest"
            || artifact.name == "SymbolicCreatorTest"
            || artifact.name == "OdosTest"
            || artifact.name == "PreimageTest"
            || artifact.name == "SignaturesTest"
            || artifact.name == "HashSizeTest"
        {
            assert_eq!(run(&with_threads(3)), run(&serial), "{}", artifact.name);
            continue;
        }
        assert_eq!(run(&ahead), run(&serial), "{}", artifact.name);
        // Every query the judging asked about was one prefetched by the same builder: a miss
        // would mean the two built different text, which loses the speedup but no result.
        let lookups = ahead.solver.lookups();
        assert_eq!(lookups.missed, 0, "{}: {lookups:?}", artifact.name);
    }
    let lookups = ahead.solver.lookups();
    assert!(lookups.answered > 0, "{lookups:?}");
}

/// A rival that saves each query it is given under `log`, then hands the conversation to
/// `program`.
fn logging_rival(name: &str, program: &str, log: &Path) -> std::path::PathBuf {
    std::fs::create_dir_all(log).unwrap();
    executable(
        name,
        &format!(
            "#!/usr/bin/env bash\nquery=\"\"\nwhile IFS= read -r line; do\n  query+=\"$line\"$'\\n'\n  [[ $line == \"(check-sat)\" ]] && break\ndone\nprintf \"%s\" \"$query\" > \"{}/$$-$RANDOM.smt2\"\n# Yices's --timeout dropped: a 1 ms query gets 1 s, which it misses under load.\nargs=()\nfor arg in \"$@\"; do [[ $arg == --timeout=* ]] || args+=(\"$arg\"); done\nexec {program} \"${{args[@]}}\" < <(printf \"%s\" \"$query\"; exec cat)\n",
            log.display()
        ),
    )
}

/// How long the racing test's check gives a rival on each query it logged.
const RIVAL_SECONDS: u64 = 10;

/// How many logged queries the racing test's check asks at once.
const CHECK_THREADS: usize = 8;

/// The first line `program` with `args` prints on the query in `file`, killed after `limit`
/// seconds if one is given.
fn answer(program: &str, args: &[&str], file: &Path, limit: Option<u64>) -> String {
    let mut command = match limit {
        Some(seconds) => {
            let mut command = Command::new("timeout");
            command.args(["-s", "KILL", &seconds.to_string(), program]);
            command
        }
        None => Command::new(program),
    };
    let output = command.args(args).arg(file).output().unwrap();
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .next()
        .unwrap_or_default()
        .to_owned()
}

#[test]
fn racing_changes_no_result_and_bitwuzla_agrees_with_every_rival_unsat() {
    let _watchdog = Watchdog::new(900);
    let index = build("basic", "racing");
    let tmp = tmp_dir();
    let logs = [
        // Bounded, so a query a rival can't solve quickly doesn't hold the test up: it
        // wasn't one that rival decided during the run either. `answer` also kills it at
        // the same 10 s, since cvc5 overran its own `--tlimit` by up to 17 s.
        (
            "cvc5",
            tmp.join("racing-cvc5"),
            vec!["--solve-bv-as-int=iand", "--tlimit=10000"],
        ),
        ("yices-smt2", tmp.join("racing-yices"), vec!["--timeout=10"]),
    ];
    for (_, log, _) in &logs {
        // Left from an earlier run; absent the first time.
        std::fs::remove_dir_all(log).ok();
    }
    // Bitwuzla held back past the race delay, so the rivals join on every query and
    // decide most unsats; a sat still waits for Bitwuzla's model.
    let late = executable(
        "racing-late-bitwuzla",
        "#!/usr/bin/env bash\nquery=\"\"\nwhile IFS= read -r line; do\n  query+=\"$line\"$'\\n'\n  [[ $line == \"(check-sat)\" ]] && break\ndone\n# Nothing more arrives until the answer, and a sleep child would outlive a kill.\nread -r -t 0.3 _\nexec bitwuzla \"$@\" < <(printf \"%s\" \"$query\"; exec cat)\n",
    );
    let racing = Options {
        solver: ouroboros_smt::Solver::new(&late)
            .with_time_limit_ms(600_000)
            .with_rivals(vec![
                (
                    ouroboros_smt::SolverKind::Cvc5,
                    logging_rival("racing-cvc5.sh", "cvc5", &logs[0].1),
                ),
                (
                    ouroboros_smt::SolverKind::Yices,
                    logging_rival("racing-yices.sh", "yices-smt2", &logs[1].1),
                ),
            ])
            .with_threads(3),
        ..Options::default()
    };
    let serial = with_threads(1);
    let mut rival_models = 0;
    for artifact in index
        .artifacts()
        .iter()
        .filter(|artifact| runner::is_test_contract(artifact))
    {
        // Fastest takes whichever answer is in first, by design.
        if artifact.name.ends_with("FastestTest") || artifact.name.ends_with("MixedTest") {
            continue;
        }
        let run = |options: &Options| {
            run_contract(&mut ExprPool::new(), &index, artifact, options).unwrap()
        };
        let (raced, alone) = (run(&racing), run(&serial));
        assert_eq!(raced.len(), alone.len(), "{}", artifact.name);
        for (raced, alone) in raced.iter().zip(&alone) {
            // A result may differ only where Bitwuzla reached its limit and a rival's
            // model, replayed through evm2, gave a failure.
            if raced.model_from.is_some() {
                rival_models += 1;
                assert!(
                    matches!(raced.verdict, Verdict::Fail { .. }),
                    "{}: {raced:?}",
                    artifact.name
                );
            } else {
                assert_eq!(raced, alone, "{}", artifact.name);
            }
        }
    }
    // InvUnknownThenFailTest's depth-1 query is beyond Bitwuzla's limit, and Yices, with
    // no limit here, solves it.
    assert!(rival_models > 0);
    assert_eq!(racing.solver.take_warnings(), Vec::<String>::new());
    let decided = racing.solver.decided();
    let by_rivals: usize = decided
        .iter()
        .filter(|(kind, _)| **kind != ouroboros_smt::SolverKind::Bitwuzla)
        .map(|(_, count)| count)
        .sum();
    assert!(by_rivals > 0, "{decided:?}");
    // Every unsat a rival gives within 10 s, Bitwuzla alone gives too, with no limit. A
    // query raced more than once is logged each time; each text is asked once, since the
    // same text gets the same answer. The queries are asked side by side: most of the time
    // went to cvc5 running to the limit on queries it never decides, one after another.
    let mut jobs = Vec::new();
    for (program, log, args) in &logs {
        let mut asked = BTreeSet::new();
        for entry in std::fs::read_dir(log).unwrap() {
            let file = entry.unwrap().path();
            if asked.insert(std::fs::read(&file).unwrap()) {
                jobs.push((*program, args.as_slice(), file));
            }
        }
    }
    let next = std::sync::Mutex::new(jobs.iter());
    let rival_unsats: Vec<(std::path::PathBuf, String)> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..CHECK_THREADS)
            .map(|_| {
                scope.spawn(|| {
                    let mut found = Vec::new();
                    loop {
                        let Some((program, args, file)) = next.lock().unwrap().next() else {
                            break found;
                        };
                        if answer(program, args, file, Some(RIVAL_SECONDS)) == "unsat" {
                            found.push((file.clone(), answer("bitwuzla", &[], file, None)));
                        }
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().unwrap())
            .collect()
    });
    for (file, bitwuzla) in &rival_unsats {
        assert_eq!(bitwuzla, "unsat", "{}", file.display());
    }
    let checked = rival_unsats.len();
    assert!(checked > 0);
}

#[test]
fn early_exit_waits_for_the_witness_failure_while_solving_ahead() {
    // a(7), which only the solver shows, is solved ahead while b()'s witness failure is
    // found later in the level: early exit still reports b(), as with no workers.
    let results = run_fixture_with("basic", "InvEarlyExitTest", "early_ahead", &with_threads(3));
    let found = &results[0];
    assert_eq!(
        sequence(&found.verdict),
        ["InvEarly.b()", "then invariant_holds()"]
    );
    assert_eq!(found.partial_depth, Some(1));
    assert!(!found.first_to_finish);
}

#[test]
fn early_exit_reports_the_first_failure_in_search_order_whichever_is_solved_first() {
    let _watchdog = Watchdog::new(120);
    // Queries about a's input are answered 3 s late, so d(8) is solved first.
    let slow_a = Path::new(FORGE).join("tests/slow-a-bitwuzla.sh");
    let options = Options {
        solver: ouroboros_smt::Solver::new(&slow_a)
            .with_time_limit_ms(600_000)
            .with_threads(3),
        ..Options::default()
    };
    let results = run_fixture_with("basic", "InvOrderTest", "order_ahead", &options);
    assert_eq!(
        sequence(&results[0].verdict),
        ["InvOrder.a(7)", "then invariant_order()"]
    );
    assert!(!results[0].first_to_finish);
    let results = run_fixture_with("basic", "InvOrderFastestTest", "order_fastest", &options);
    assert_eq!(
        sequence(&results[0].verdict),
        ["InvOrder.d(8)", "then invariant_order()"]
    );
    assert!(results[0].first_to_finish);
    // One invariant under each flag in one run: each is judged by its own.
    let results = run_fixture_with("basic", "InvOrderMixedTest", "order_mixed", &options);
    let failed = |signature| sequence(verdict(&results, signature));
    assert_eq!(
        failed("invariant_order()"),
        ["InvOrder.a(7)", "then invariant_order()"]
    );
    assert_eq!(
        failed("invariant_fastest()"),
        ["InvOrder.d(8)", "then invariant_fastest()"]
    );
    // Failures inside target calls concern both, so the one without the flag decides.
    let results = run_fixture_with(
        "basic",
        "InvSharedOrderMixedTest",
        "shared_order_mixed",
        &options,
    );
    for signature in ["invariant_early()", "invariant_fastest()"] {
        assert_eq!(
            sequence(verdict(&results, signature))[0],
            "InvSharedOrder.a(7)",
            "{signature}"
        );
    }
}

#[test]
fn fastest_early_exit_takes_either_failure() {
    for (dir, threads) in [("fastest_serial", 1), ("fastest_ahead", 3)] {
        let results = run_fixture_with("basic", "InvEarlyFastestTest", dir, &with_threads(threads));
        let holds = results
            .iter()
            .find(|result| result.signature == "invariant_holds()")
            .unwrap();
        let failed = sequence(&holds.verdict);
        // With no workers no answer comes in early, so the witness failure is first, as
        // under plain early exit.
        assert!(
            failed == ["InvEarly.b()", "then invariant_holds()"]
                || (threads > 1 && failed == ["InvEarly.a(7)", "then invariant_holds()"]),
            "{failed:?}"
        );
        assert!(holds.first_to_finish);
        let holds_true = results
            .iter()
            .find(|result| result.signature == "invariant_true()")
            .unwrap();
        assert!(
            matches!(holds_true.verdict, Verdict::Bounded { .. }),
            "{holds_true:?}"
        );
        assert!(!holds_true.first_to_finish);
    }
}

fn matching(pattern: &str) -> Options {
    Options {
        match_test: Some(Regex::new(pattern).unwrap()),
        ..Options::default()
    }
}

fn signatures(results: &[TestResult]) -> Vec<&str> {
    results
        .iter()
        .map(|result| result.signature.as_str())
        .collect()
}

#[test]
fn match_test_runs_only_the_check_tests_it_matches() {
    let results = run_fixture_with("basic", "CounterTest", "match_check", &matching("set_up"));
    assert_eq!(signatures(&results), ["check_set_up_ran()"]);
    assert!(
        matches!(results[0].verdict, Verdict::Pass { .. }),
        "{results:?}"
    );
}

#[test]
fn match_test_keeps_a_contract_tag_that_names_an_argument_of_a_test_it_leaves_out() {
    // `--array-lengths a=4` names `check_named`'s argument; `check_other` alone still runs
    // with the tag accepted, not an error.
    let results = run_fixture_with(
        "basic",
        "ContractLengthsTest",
        "match_contract_lengths",
        &matching("check_other"),
    );
    assert_eq!(signatures(&results), ["check_other(bytes)"]);
    assert!(
        matches!(results[0].verdict, Verdict::Bounded { .. }),
        "{results:?}"
    );
}

#[test]
fn match_test_runs_only_the_invariants_it_matches() {
    let index = build("basic", "match_invariant");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvEarlyFailTest")
        .unwrap();
    let run =
        |pattern| run_contract(&mut ExprPool::new(), &index, artifact, &matching(pattern)).unwrap();
    let failing = run("stage_zero");
    assert_eq!(signatures(&failing), ["invariant_stage_zero()"]);
    assert!(
        matches!(failing[0].verdict, Verdict::Fail { .. }),
        "{failing:?}"
    );
    let holding = run("invariant_true$");
    assert_eq!(signatures(&holding), ["invariant_true()"]);
    assert_eq!(holding[0].states, [1, 1, 1], "{holding:?}");
    assert!(runner::runs_tests(artifact, &matching("true")));
    assert!(!runner::runs_tests(artifact, &matching("^check_")));
}

/// The `ouroboros` binary on fixture `basic`, built into `dir`: its exit code, stdout and
/// stderr.
fn ouroboros(dir: &str, args: &[&str]) -> (Option<i32>, String, String) {
    ouroboros_with_env(dir, args, &[])
}

/// `ouroboros` with the environment variables `vars` set.
fn ouroboros_with_env(
    dir: &str,
    args: &[&str],
    vars: &[(&str, &str)],
) -> (Option<i32>, String, String) {
    build("basic", dir);
    let root = tmp_dir().join(dir);
    let output = binary()
        .arg("--no-build")
        .arg("--root")
        .arg(&root)
        .args(args)
        .envs(vars.iter().copied())
        .output()
        .unwrap();
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// Fixture `import-cycle` fails to compile when forge links tests dynamically, its default,
/// and emits the AST or the full build info (argotorg/solidity#13985); ouroboros's own build
/// links them statically and runs it.
#[test]
fn the_build_compiles_what_dynamic_test_linking_with_the_ast_cannot() {
    let fixture = Path::new(FORGE).join("tests/fixtures/import-cycle");
    let root = tmp_dir().join("import-cycle-build");
    if root.exists() {
        std::fs::remove_dir_all(&root).unwrap();
    }
    let copied = Command::new("cp")
        .arg("-R")
        .arg(&fixture)
        .arg(&root)
        .status()
        .unwrap();
    assert!(copied.success());

    let output = binary()
        .arg("--root")
        .arg(&root)
        .arg("--no-status")
        .env_remove("FOUNDRY_DYNAMIC_TEST_LINKING")
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(0), "{stdout}{stderr}");
    assert!(stdout.contains("[PASS] check_deploys()"), "{stdout}");
}

#[test]
fn match_test_on_the_command_line_runs_only_the_contracts_with_a_match() {
    // NatspecTest has a check_set_up_ran too; only CounterTest has this one.
    let (code, stdout, stderr) = ouroboros("match_cli", &["--mt", "zero_hash$"]);
    assert_ne!(code, Some(2), "{stdout}{stderr}");
    let running: Vec<&str> = stdout
        .lines()
        .filter(|line| line.starts_with("Running "))
        .collect();
    assert_eq!(
        running,
        ["Running test/Counter.t.sol:CounterTest"],
        "{stdout}"
    );
    let verdicts: Vec<&str> = stdout
        .lines()
        .filter(|line| line.starts_with('['))
        .collect();
    assert_eq!(verdicts.len(), 1, "{stdout}");
    assert!(
        verdicts[0].starts_with("[VACUOUS] check_assume_a_zero_hash(uint256)"),
        "{stdout}"
    );
}

#[test]
fn match_test_that_matches_nothing_is_an_error() {
    let (code, stdout, stderr) =
        ouroboros("match_none", &["--match-test", "no_test_is_named_this"]);
    assert_eq!(code, Some(2), "{stdout}{stderr}");
    assert_eq!(
        stderr,
        "no test matches `--match-test no_test_is_named_this`\n"
    );
    assert!(!stdout.contains("Running "), "{stdout}");
}

/// A failure's event says at which of the run's calls, over every worker, it was found, so a
/// benchmark reads calls-to-break exactly rather than from the status line: at least the
/// counterexample's own calls, at most the budget and the call each worker had reserved.
#[test]
fn a_failures_event_says_at_which_of_the_runs_calls_it_was_found() {
    let event = Regex::new(
        r"(?m)^fuzz: \d+:\d\d:\d\d invariant_below_two\(\) failed after (\d+) calls?, at call (\d+) of the run: shrinking$",
    )
    .unwrap();
    for (dir, jobs) in [
        ("fuzz_cli_run_calls", "1"),
        ("fuzz_cli_run_calls_jobs", "2"),
    ] {
        let args = [
            "--calls",
            "300",
            "--seed",
            "7",
            "--jobs",
            jobs,
            "--contract",
            "InvDeepTest",
        ];
        let (code, stdout, stderr) = fuzz_cli("basic", dir, &args);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        let found = event
            .captures(&stderr)
            .unwrap_or_else(|| panic!("{stderr}"));
        let length: u64 = found[1].parse().unwrap();
        let at: u64 = found[2].parse().unwrap();
        assert!((length..=302).contains(&at), "{stderr}");
    }
}

/// `ouroboros fuzz` with `args` on fixture `name`, built into `dir`: its exit code, stdout
/// and stderr.
fn fuzz_cli(name: &str, dir: &str, args: &[&str]) -> (Option<i32>, String, String) {
    build(name, dir);
    let root = tmp_dir().join(dir);
    let output = binary()
        .arg("fuzz")
        .args(["--no-build", "--no-status", "--root"])
        .arg(&root)
        .args(args)
        .output()
        .unwrap();
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// A contract whose only tests are objectives is fuzzed.
#[test]
fn fuzz_maximizes_the_objective_of_a_contract_that_has_no_invariant() {
    let args = "--contract RidgeTest --calls 300 --seed 1";
    let args: Vec<&str> = args.split(' ').collect();
    let (code, stdout, stderr) = fuzz_cli("basic", "fuzz_cli_objective", &args);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert!(stdout.contains("[MAX] optimize_gain()"), "{stdout}{stderr}");
}

#[test]
fn fuzz_prints_a_failures_calls_and_a_holding_invariants_calls_and_seed() {
    let deep = ["--calls", "300", "--seed", "7", "--contract", "InvDeepTest"];
    let (code, stdout, stderr) = fuzz_cli("basic", "fuzz_cli", &deep);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains(
            "[FAIL] invariant_below_two()\n  Call sequence (2 calls):\n    1) InvStages.step() sender=0x"
        ),
        "{stdout}"
    );
    assert!(
        stdout.contains("  then invariant_below_two() fails"),
        "{stdout}"
    );
    // The same seed makes the same calls.
    let (_, again, _) = fuzz_cli("basic", "fuzz_cli_again", &deep);
    assert_eq!(again, stdout);
    let reverting = [
        "--calls",
        "300",
        "--seed",
        "7",
        "--contract",
        "InvRevertingInvariantTest",
    ];
    let (code, stdout, stderr) = fuzz_cli("basic", "fuzz_cli_holds", &reverting);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    // setUp's state, the first step()'s, which adds coverage, and the last of the chain it
    // started; no step() after it adds any.
    assert!(
        stdout.contains(
            "[NO_FAILURE] invariant_reverts_after_a_step() (no failure in 300 calls, 3 states kept, seed 7)"
        ),
        "{stdout}"
    );
    assert!(
        stdout.ends_with("1 of 1 results NO_FAILURE: fuzzed, not proved\n"),
        "{stdout}"
    );
}

/// With `--symbolic-worker` the summary tells how the worker's requests ended, in all and
/// per handler, and each request asked lands in one bucket: the total is the descents'
/// requests and the gaps', and the handlers' lines add up to it. Without the worker there
/// is no such line.
#[test]
fn fuzz_tallies_how_the_symbolic_workers_requests_ended() {
    let tally = Regex::new(
        r"(\d+) asked; (\d+) answered \((\d+) novel, (\d+) new state, (\d+) failure, (\d+) gap\); (\d+) unanswered \((\d+) complete, (\d+) time, (\d+) paths, (\d+) unsolved, (\d+) partial\); (\d+) errors, (\d+) pending$",
    )
    .unwrap();
    // The 14 counts of a tally line, checked to add up.
    let counts = |line: &str| -> [u64; 14] {
        let captures = tally.captures(line).unwrap_or_else(|| panic!("{line}"));
        let counts: [u64; 14] = std::array::from_fn(|at| captures[at + 1].parse().unwrap());
        let [
            asked,
            answered,
            novel,
            fallback,
            failure,
            gap,
            unanswered,
            complete,
            time,
            size,
            unsolved,
            partial,
            errors,
            pending,
        ] = counts;
        assert_eq!(answered, novel + fallback + failure + gap, "{line}");
        assert_eq!(
            unanswered,
            complete + time + size + unsolved + partial,
            "{line}"
        );
        assert_eq!(asked, answered + unanswered + errors + pending, "{line}");
        counts
    };
    let args = [
        "--calls",
        "10000000",
        "--timeout",
        "20",
        "--seed",
        "1",
        "--contract",
        "GapTest",
        "--symbolic-worker",
    ];
    let (code, stdout, stderr) = fuzz_cli("basic", "fuzz_cli_requests", &args);
    assert!(matches!(code, Some(0 | 1)), "{stdout}{stderr}");
    let worker = Regex::new(r"symbolic worker: \d+ jobs, (\d+) requests and (\d+) gaps").unwrap();
    let sent = worker
        .captures(&stderr)
        .unwrap_or_else(|| panic!("{stderr}"));
    let sent: u64 = sent[1].parse::<u64>().unwrap() + sent[2].parse::<u64>().unwrap();
    let mut lines = stderr
        .lines()
        .skip_while(|line| !line.starts_with("symbolic requests: "));
    let total = counts(lines.next().unwrap_or_else(|| panic!("{stderr}")));
    assert!(total[0] > 0 && total[0] == sent, "{stderr}");
    let mut summed = [0; 14];
    for line in lines.take_while(|line| line.starts_with("  ")) {
        for (sum, count) in summed.iter_mut().zip(counts(line)) {
            *sum += count;
        }
    }
    assert_eq!(summed, total, "{stderr}");
    let without = ["--calls", "300", "--seed", "1", "--contract", "GapTest"];
    let (_, stdout, stderr) = fuzz_cli("basic", "fuzz_cli_no_requests", &without);
    assert!(!stderr.contains("symbolic requests"), "{stdout}{stderr}");
}

#[test]
fn fuzz_refuses_what_it_cant_run() {
    // Its flags without `fuzz`, and values that aren't counts.
    let output = binary().args(["--repro", "dir"]).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .starts_with("`--repro` writes the fuzzer's failures: `ouroboros fuzz --repro DIR`\n"),
        "{output:?}"
    );
    let output = binary().args(["--calls", "3"]).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .starts_with("`--calls` sets the fuzzer: `ouroboros fuzz --calls N`\n"),
        "{output:?}"
    );
    for (flag, value, message) in [
        (
            "--calls",
            "many",
            "error: invalid value 'many' for '--calls <N>': isn't a whole number",
        ),
        (
            "--shrink-limit",
            "-1",
            "error: invalid value '-1' for '--shrink-limit <N>': isn't a whole number",
        ),
        (
            "--max-states",
            "0",
            "error: invalid value '0' for '--max-states <N>': isn't a count above 0",
        ),
        (
            "--unblock",
            "101",
            "error: invalid value '101' for '--unblock <P>': isn't a percentage from 0 to 100",
        ),
    ] {
        let output = binary().args(["fuzz", flag, value]).output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{flag}");
        assert!(
            String::from_utf8_lossy(&output.stderr).starts_with(message),
            "{output:?}"
        );
    }
    // A contract with no invariant.
    let (code, _, stderr) = fuzz_cli("basic", "fuzz_cli_none", &["--contract", "PrankTest"]);
    assert_eq!(code, Some(2));
    assert_eq!(
        stderr,
        "no contract named PrankTest has an invariant to fuzz\n"
    );
}

#[test]
fn fuzz_runs_a_chimera_tester_in_assertion_mode() {
    build("chimera", "fuzz_cli_chimera");
    std::fs::copy(
        Path::new(FORGE).join("tests/fixtures/chimera/echidna.yaml"),
        tmp_dir().join("fuzz_cli_chimera/echidna.yaml"),
    )
    .unwrap();
    let (code, stdout, stderr) = fuzz_cli("chimera", "fuzz_cli_chimera", &["--calls", "500"]);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    // The fuzzers' tester with its clamps, not the project's OuroborosTester.
    assert!(
        stdout.contains("Running src/CryticTester.sol:CryticTester in Chimera mode, with"),
        "{stdout}"
    );
    assert!(stdout.contains("[FAIL] a_week_later()"), "{stdout}");
    assert!(
        stdout.contains("[NO_FAILURE] never_fails(uint256)"),
        "{stdout}"
    );
    // A tester that is a forge test too, as Recon's often are.
    let (code, stdout, stderr) = fuzz_cli(
        "chimera",
        "fuzz_cli_chimera",
        &["--calls", "500", "--seed", "1", "--contract", "ForgeTester"],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("Running src/ForgeTester.sol:ForgeTester in Chimera mode, with"),
        "{stdout}"
    );
    assert!(stdout.contains("[FAIL] holds_its_balance()"), "{stdout}");
    // A tester with a `check…` function, a target to the fuzzers, not a halmos test.
    let (code, stdout, stderr) = fuzz_cli(
        "chimera",
        "fuzz_cli_chimera",
        &["--calls", "500", "--seed", "1", "--contract", "HashTester"],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("Running src/HashTester.sol:HashTester in Chimera mode, with"),
        "{stdout}"
    );
    assert!(stdout.contains("[FAIL] checkHash(bytes)"), "{stdout}");
}

#[test]
fn fuzz_runs_a_chimera_tester_in_property_mode_and_forge_fails_its_repros() {
    // The fixture's `PropertyTester` alone, under Echidna's property mode.
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_property");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::copy(
        fixture.join("src/PropertyTester.sol"),
        root.join("src/PropertyTester.sol"),
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: property\n").unwrap();
    let repros = root.join("test/repro");
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "20000",
            "--seed",
            "1",
            "--contract",
            "PropertyTester",
        ])
        .arg("--root")
        .arg(&root)
        .arg("--repro")
        .arg(&repros)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    for line in [
        "Running src/PropertyTester.sol:PropertyTester in Chimera mode, with",
        "[FAIL] echidna_not_1234()",
        "[FAIL] echidna_never_reverts()",
        "[FAIL] echidna_revert_unless_5()",
        "[NO_FAILURE] echidna_holds()",
        "[NO_FAILURE] echidna_revert_always()",
        "[NO_FAILURE] echidna_called_from_psender()",
    ] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    // Property mode checks no assertion.
    assert!(!stdout.contains("asserts(uint256)"), "{stdout}");
    // forge fails each repro as the property failed.
    let output = Command::new("forge")
        .args([
            "test",
            "--match-test",
            "^test_",
            "--match-path",
            "test/repro/*",
        ])
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success(), "{stdout}");
    for line in [
        "[FAIL: echidna_not_1234 isn't true] test_echidna_not_1234()",
        "[FAIL: EvmError: Revert] test_echidna_never_reverts()",
        "[FAIL: echidna_revert_unless_5 doesn't revert] test_echidna_revert_unless_5()",
    ] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// A repro sends each call from its sender under the kind of prank its handler makes, so one
/// that calls `vm.startPrank` and one that calls `vm.prank` both run in forge, which refuses
/// either under the other.
#[test]
fn forge_replays_a_repro_whose_handler_pranks() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_pranking_repro");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::copy(
        fixture.join("src/PrankingTester.sol"),
        root.join("src/PrankingTester.sol"),
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: assertion\n").unwrap();
    let repros = root.join("test/repro");
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "20000",
            "--seed",
            "1",
            "--contract",
            "PrankingTester",
        ])
        .arg("--root")
        .arg(&root)
        .arg("--repro")
        .arg(&repros)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(stdout.contains("[FAIL] check(uint256)"), "{stdout}");
    let output = Command::new("forge")
        .args([
            "test",
            "--match-test",
            "^test_",
            "--match-path",
            "test/repro/*",
        ])
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success(), "{stdout}");
    // Fails at the last call, the failing `check`, not at an earlier `step()`.
    let failed = stdout
        .lines()
        .find(|line| line.contains("test_check()"))
        .unwrap_or_default();
    assert!(
        failed.starts_with("[FAIL: call ") && failed.contains(" fails] "),
        "{stdout}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// A repro runs the tester's own bytecode at its own address, created in the first block, so a
/// tester that depends on its bytecode, its deployment's time and its deployer fails in forge
/// as it does here. One with an `invariant` function that takes arguments, which forge refuses
/// in a test contract, has a repro that runs too.
#[test]
fn forge_replays_a_repro_of_a_tester_that_depends_on_its_deployment() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_deployment_repro");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::write(
        root.join("src/DeployedTester.sol"),
        "// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

contract Child {}

contract DeployedTester {
    uint256 internal immutable deployedAt = block.timestamp;
    address internal immutable deployer = msg.sender;
    Child internal immutable child = new Child();

    function check(uint8 seen) public view {
        assert(
            seen != uint8(uint256(address(this).codehash)) || deployedAt != 1524785992
                || deployer != 0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38
                || address(child) != 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f
        );
    }

    function invariant_takes(uint256 value) public pure {
        assert(value < 1000);
    }
}
",
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: assertion\n").unwrap();
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "20000",
            "--seed",
            "1",
            "--contract",
            "DeployedTester",
        ])
        .arg("--root")
        .arg(&root)
        .arg("--repro")
        .arg(root.join("test/repro"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    for line in ["[FAIL] check(uint8)", "[FAIL] invariant_takes(uint256)"] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    let output = Command::new("forge")
        .args(["test", "--match-path", "test/repro/*"])
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    for line in [
        "[FAIL: call 0 fails] test_check()",
        "[FAIL: call 0 fails] test_invariant_takes()",
    ] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// A tester's call that sets ds-test's flag, or clears it by a revert to a snapshot, fails its
/// own function alone: the functions called after it set nothing.
#[test]
fn a_testers_ds_test_failure_is_its_functions_alone() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_ds_test");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::write(
        root.join("src/FlagTester.sol"),
        "// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

interface Vm {
    function store(address account, bytes32 slot, bytes32 value) external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256 id) external returns (bool);
}

contract FlagTester {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256(\"hevm cheat code\")))));
    uint256 public calls;

    function fail() internal {
        vm.store(address(vm), bytes32(\"failed\"), bytes32(uint256(1)));
    }

    function flags() external {
        calls++;
        fail();
    }

    function flags_and_reverts() external {
        uint256 id = vm.snapshotState();
        fail();
        vm.revertToState(id);
    }

    function innocent(uint256 to) external {
        calls = to;
    }

    function invariant_innocent() external pure {}

    uint256 internal level;

    function sets(uint256 to) external {
        level = to;
        if (to == 0) fail();
    }

    function reads() external {
        if (level > 1000) fail();
    }
}
",
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: assertion\n").unwrap();
    let output = binary()
        .arg("fuzz")
        .args(["--no-status", "--calls", "2000", "--seed", "1"])
        .args(["--contract", "FlagTester"])
        .arg("--root")
        .arg(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    for line in [
        "[FAIL] flags()",
        "[FAIL] flags_and_reverts()",
        "[NO_FAILURE] innocent(uint256)",
        "[NO_FAILURE] invariant_innocent()",
    ] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    // `sets(0)` is simpler, but then the flag is its own.
    let (_, reads) = stdout.split_once("[FAIL] reads()").unwrap();
    let first = reads.lines().find(|line| line.contains("1) ")).unwrap();
    assert!(first.contains("FlagTester.sets(1001)"), "{stdout}");
    std::fs::remove_dir_all(&root).unwrap();
}

/// The repro of an objective's largest value fails in forge while the objective returns that much,
/// called by the sender the campaign called it from.
#[test]
fn forge_replays_a_repro_of_an_objectives_largest_value() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_objective_repro");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    for file in ["foundry.toml", "src/OptimizeTester.sol"] {
        std::fs::copy(fixture.join(file), root.join(file)).unwrap();
    }
    std::fs::write(
        root.join("echidna.yaml"),
        "testMode: optimization\nprefix: echidna_\n",
    )
    .unwrap();
    let args = "--contract OptimizeTester --no-status --calls 5000 --seed 1";
    let output = binary()
        .arg("fuzz")
        .args(args.split(' '))
        .arg("--root")
        .arg(&root)
        .arg("--repro")
        .arg(root.join("test/repro"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("[MAX] echidna_gain()"), "{output:?}");
    let output = Command::new("forge")
        .args(["test", "--match-path", "test/repro/*"])
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("[FAIL: echidna_gain returns 5000 or more] test_echidna_gain()"),
        "{stdout}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// A source with Windows line ends, which forge compiles with Unix ones, is the text the
/// build compiled, so its project runs.
#[test]
fn fuzz_runs_a_project_with_windows_line_ends() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_windows");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    let source = std::fs::read_to_string(fixture.join("src/PropertyTester.sol")).unwrap();
    assert!(!source.contains('\r'), "the fixture has Unix line ends");
    std::fs::write(
        root.join("src/PropertyTester.sol"),
        source.replace('\n', "\r\n"),
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: property\n").unwrap();
    let output = fuzz_briefly(&root, "PropertyTester");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(stdout.contains("[FAIL] echidna_not_1234()"), "{stdout}");
    std::fs::remove_dir_all(&root).unwrap();
}

/// A `deployContracts` name two contracts have is an error that says so, not a tester
/// deployed without the contract.
#[test]
fn fuzz_says_which_deploy_contracts_name_is_ambiguous() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_ambiguous");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    let library = "pragma solidity ^0.8.13;

library Twice {
    function two() external pure returns (uint256) {
        return 2;
    }
}
";
    for file in ["One.sol", "Two.sol"] {
        std::fs::write(root.join("src").join(file), library).unwrap();
    }
    std::fs::write(
        root.join("src/AmbiguousTester.sol"),
        "pragma solidity ^0.8.13;

import {Twice} from \"./One.sol\";
import {Twice as Other} from \"./Two.sol\";

contract AmbiguousTester {
    function check(uint256 x) public pure {
        assert(x != Twice.two() + Other.two());
    }
}
",
    )
    .unwrap();
    std::fs::write(
        root.join("echidna.yaml"),
        "testMode: assertion
cryticArgs: [\"--compile-libraries=(Twice,0x1000)\"]
deployContracts: [[\"0x1000\", \"Twice\"]]
",
    )
    .unwrap();
    let output = fuzz_briefly(&root, "AmbiguousTester");
    let shown = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!output.status.success(), "{shown}");
    assert!(
        shown.contains("`deployContracts`: `Twice` names more than one contract"),
        "{shown}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// `ouroboros fuzz` on `contract` of the project at `root`, for a few thousand calls.
fn fuzz_briefly(root: &Path, contract: &str) -> std::process::Output {
    binary()
        .arg("fuzz")
        .args(["--no-status", "--calls", "5000", "--seed", "1"])
        .args(["--contract", contract])
        .arg("--root")
        .arg(root)
        .output()
        .unwrap()
}

/// Echidna's `--compile-autolink`: crytic-compile places each library a contract needs from
/// 0xa070 on in the order of their names, and a tester with only properties has nothing to
/// call, so its properties are checked on the deployed state alone.
#[test]
fn fuzz_autolinks_libraries_and_checks_a_tester_with_nothing_to_call() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_autolink");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::write(
        root.join("src/AutolinkTester.sol"),
        "// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

library Beta {
    function seven() external pure returns (uint256) {
        return 7;
    }
}

library Alpha {
    function fourteen() external pure returns (uint256) {
        return 2 * Beta.seven();
    }
}

contract AutolinkTester {
    function echidna_calls_through_both() public pure returns (bool) {
        return Alpha.fourteen() == 14;
    }

    function echidna_placed_in_name_order() public pure returns (bool) {
        return address(Alpha) == address(0xa070) && address(Beta) == address(0xa071);
    }

    function echidna_false() public pure returns (bool) {
        return false;
    }
}
",
    )
    .unwrap();
    std::fs::write(
        root.join("echidna.yaml"),
        "testMode: property\ncryticArgs: [\"--compile-autolink\"]\n",
    )
    .unwrap();
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "100",
            "--seed",
            "1",
            "--contract",
            "AutolinkTester",
        ])
        .arg("--root")
        .arg(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    for line in [
        "[NO_FAILURE] echidna_calls_through_both()",
        "[NO_FAILURE] echidna_placed_in_name_order()",
        "[FAIL] echidna_false()",
    ] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// Echidna deploys a tester at its `initialTimestamp` and `initialBlockNumber`; the fuzzer
/// starts there too, and a repro moves forge's clock and block there before its calls.
#[test]
fn fuzz_starts_a_chimera_tester_in_echidnas_block_and_its_repro_moves_there() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_start");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::write(
        root.join("src/StartTester.sol"),
        "// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

contract StartTester {
    bool internal on;

    function start() public {
        if (block.number >= 4370000) {
            on = true;
        }
    }

    function echidna_off() public view returns (bool) {
        return !on;
    }

    function echidna_at_byzantium() public view returns (bool) {
        return block.timestamp >= 1524785992 && block.number >= 4370000;
    }
}
",
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: property\n").unwrap();
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "100",
            "--seed",
            "1",
            "--contract",
            "StartTester",
        ])
        .arg("--root")
        .arg(&root)
        .arg("--repro")
        .arg(root.join("test/repro"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    for line in [
        "[FAIL] echidna_off()",
        "[NO_FAILURE] echidna_at_byzantium()",
    ] {
        assert!(stdout.contains(line), "{line}: {stdout}");
    }
    let output = Command::new("forge")
        .args([
            "test",
            "--match-test",
            "^test_",
            "--match-path",
            "test/repro/*",
        ])
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("[FAIL: echidna_off isn't true] test_echidna_off()"),
        "{stdout}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// Code for solc 0.7 that Solar's analysis rejects, as Echidna's `fullmath.sol`: the run warns
/// and draws the source's literals, as Foundry's dictionary would.
#[test]
fn fuzz_draws_the_literals_of_a_source_solar_cant_analyse() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_literals");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    // Without the fixture's solc pin, which 0.7 code can't build under: forge picks the
    // version the pragma names.
    let config = std::fs::read_to_string(fixture.join("foundry.toml")).unwrap();
    let unpinned = config
        .lines()
        .filter(|line| !line.starts_with("solc_version"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(unpinned.len(), config.len(), "the fixture pins solc");
    std::fs::write(root.join("foundry.toml"), unpinned).unwrap();
    std::fs::write(
        root.join("src/OldTester.sol"),
        "// SPDX-License-Identifier: MIT
pragma solidity 0.7.5;

contract OldTester {
    uint256 internal x;

    function set(uint256 d) public {
        uint256 twos = -d & d;
        if (twos != 0) {
            x = d;
        }
    }

    function echidna_not_40999() public view returns (bool) {
        return x != 40999;
    }
}
",
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: property\n").unwrap();
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "2000",
            "--seed",
            "1",
            "--contract",
            "OldTester",
        ])
        .arg("--root")
        .arg(&root)
        .output()
        .unwrap();
    let (stdout, stderr) = (
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(stdout.contains("[FAIL] echidna_not_40999()"), "{stdout}");
    assert!(
        stderr.contains("warning: Solar can't analyse") && stderr.contains("unary operator"),
        "{stderr}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// Echidna calls a tester's view and pure functions too, so a tester with nothing else is
/// still fuzzed and its failed `assert` found.
#[test]
fn fuzz_calls_a_chimera_tester_whose_targets_are_all_pure() {
    let fixture = Path::new(FORGE).join("tests/fixtures/chimera");
    let root = tmp_dir().join("fuzz_cli_chimera_pure");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::write(
        root.join("src/PureTester.sol"),
        "// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

contract PureTester {
    function misses(uint256 x) public pure {
        assert(x != 4099);
    }
}
",
    )
    .unwrap();
    std::fs::write(root.join("echidna.yaml"), "testMode: assertion\n").unwrap();
    let output = binary()
        .arg("fuzz")
        .args([
            "--no-status",
            "--calls",
            "2000",
            "--seed",
            "1",
            "--contract",
            "PureTester",
        ])
        .arg("--root")
        .arg(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(stdout.contains("[FAIL] misses(uint256)"), "{stdout}");
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn natspec_options_are_command_line_flags_too() {
    for flag in [
        "--array-lengths",
        "--default-array-lengths",
        "--default-bytes-lengths",
        "--max-length-combinations",
        "--invariant-depth",
        "--invariant-max-states",
        "--reentry-depth",
        "--step-limit",
        "--width",
        "--dataflow",
    ] {
        let output = binary().args([flag, "x"]).output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{flag}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        // Rejected for its value, not as an argument it doesn't know.
        assert!(stderr.contains("isn't"), "{flag}: {stderr}");
        assert!(!stderr.starts_with("unknown argument"), "{flag}: {stderr}");
    }
    // And the value reaches the run: invariant_shallow is BOUNDED at the default depth.
    let (code, stdout, stderr) = ouroboros(
        "reentry_cli",
        &[
            "--contract",
            "ReentrancyDepthTest",
            "--mt",
            "invariant_shallow",
            "--reentry-depth",
            "2",
        ],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[FAIL] invariant_shallow()"), "{stdout}");
}

#[test]
fn a_state_no_input_reaches_is_not_kept() {
    let all = run_contracts(
        "basic",
        "reachability",
        &["UnreachableStateTest", "ReachableStateTest"],
    );
    // Without the check, the call left a state with the lock open, and another that
    // differed from setUp's only in constraints nothing else reads.
    let (unreachable, states) = invariant(&all, "UnreachableStateTest", "invariant_closed()");
    assert!(
        matches!(unreachable, Verdict::Pass { .. }),
        "{unreachable:?}"
    );
    assert_eq!(states, [1, 0]);
    let (reachable, states) = invariant(&all, "ReachableStateTest", "invariant_closed()");
    assert_eq!(
        sequence(reachable),
        ["HashKey.open(7)", "then invariant_closed()"]
    );
    assert_eq!(states, [1, 1]);
}

#[test]
fn diagnose_writes_no_query_files_once_a_test_reads_the_environment() {
    // A made-up value, distinctive enough to search for in decimal and in hex.
    let value: u128 = 0x5eed_c0de_7a1e_5eed_c0de_7a1e_5eed_c0de;
    let record = tmp_dir().join("diagnose_env_record");
    // An earlier run's files would stay: --diagnose only adds to a directory.
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros_with_env(
        "diagnose_env_cli",
        &[
            "--contract",
            "DiagnoseEnvTest",
            // Stage 2B would drop `Box.put`'s side, which has to stay undecided here.
            "--no-branch-solver",
            "--diagnose",
            record.to_str().unwrap(),
        ],
        &[("OUROBOROS_TEST_FAKE_KEY", &value.to_string())],
    );
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert!(
        stderr.contains(
            "--diagnose wrote no state, branch or query files, and no events that name slots or \
             values, once the tests read the environment variables OUROBOROS_TEST_FAKE_KEY"
        ),
        "{stderr}"
    );
    let mut files = Vec::new();
    let mut dirs = vec![record.clone()];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else {
                files.push(path);
            }
        }
    }
    // The search still left events, but no file or event the value could be in.
    assert_eq!(files, [record.join("events.tsv")]);
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    for kind in ["\tstate\t", "\tprefetch\t"] {
        assert!(events.lines().any(|line| line.contains(kind)), "{events}");
    }
    for shown in [value.to_string(), format!("{value:x}")] {
        assert!(!events.contains(&shown));
        assert!(!stdout.contains(&shown) && !stderr.contains(&shown));
    }
}

/// A value can also name the artifact a path is stuck on, or be the address of code that forks,
/// which `call` and `branch` events would show.
#[test]
fn diagnose_names_no_artifact_or_account_the_environment_gave() {
    let value: u128 = 0x5eed_c0de_7a1e_5eed_c0de_7a1e_5eed_c0de;
    let record = tmp_dir().join("diagnose_env_names_record");
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros_with_env(
        "diagnose_env_names_cli",
        &[
            "--contract",
            "DiagnoseEnvNamesTest",
            "--diagnose",
            record.to_str().unwrap(),
        ],
        &[("OUROBOROS_TEST_FAKE_KEY", &value.to_string())],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("MissingArtifact"), "{stdout}{stderr}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    assert!(events.contains("\tstate\t"), "{events}");
    for shown in [value.to_string(), format!("{value:x}")] {
        assert!(!events.to_lowercase().contains(&shown), "{events}");
    }
}

#[test]
fn diagnose_records_the_search_and_its_queries() {
    let record = tmp_dir().join("diagnose_record");
    // An earlier run's files would stay: --diagnose only adds to a directory.
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let record_arg = record.to_str().unwrap();
    let (code, stdout, stderr) = ouroboros(
        "diagnose_cli",
        &[
            "--contract",
            "ReentrancyDepthTest",
            "--mt",
            "invariant_shallow",
            "--reentry-depth",
            "2",
            "--diagnose",
            record_arg,
        ],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    let lines: Vec<Vec<&str>> = events
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();
    let of = |kind: &str| -> Vec<&Vec<&str>> {
        lines.iter().filter(|fields| fields[1] == kind).collect()
    };
    assert!(!of("call").is_empty(), "{events}");
    assert!(!of("check").is_empty(), "{events}");
    let states = of("state");
    assert!(!states.is_empty(), "{events}");
    for state in states {
        let file = record
            .join("states")
            .join(format!("ReentrancyDepthTest-n{}.smt2", state[2]));
        let text = std::fs::read_to_string(&file).unwrap();
        assert!(text.starts_with(&format!("; node {} at depth {}", state[2], state[3])));
    }
}

/// By default stage 2B takes `Box.put`'s side: no square is 2 modulo `2^256`, which the
/// integer encoding refutes in one check, so the side is dropped, not recorded.
#[test]
fn stage_2b_drops_a_side_with_a_product_that_stage_1_cannot() {
    let record = tmp_dir().join("diagnose_stage2b_record");
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros(
        "diagnose_stage2b_cli",
        &[
            "--contract",
            "DiagnoseQueriesTest",
            "--invariant-max-states",
            "2",
            "--diagnose",
            record.to_str().unwrap(),
        ],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    let put: Vec<&str> = events
        .lines()
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .find(|fields| fields[1] == "call" && fields[4] == "Box.put")
        .unwrap();
    // Sides feasible, infeasible and inconclusive; then none decided by enumeration, as `x`
    // is a whole word, and stage 2B's queries and unsat answers.
    assert_eq!((put[15], put[16], put[17]), ("1", "1", "0"), "{events}");
    assert!(put[21].starts_with("0/1/1/"), "{events}");
    assert!(
        !events
            .lines()
            .any(|line| line.split('\t').nth(1) == Some("branch")),
        "{events}"
    );
}

#[test]
fn diagnose_records_branch_queries_races_and_writes() {
    let record = tmp_dir().join("diagnose_queries_record");
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    // With the chain kept still, a call that changes nothing gives back a state seen
    // before.
    let still = [
        ("FOUNDRY_INVARIANT_MAX_TIME_DELAY", "0"),
        ("FOUNDRY_INVARIANT_MAX_BLOCK_DELAY", "0"),
    ];
    let (code, stdout, stderr) = ouroboros_with_env(
        "diagnose_queries_cli",
        &[
            "--contract",
            "DiagnoseQueriesTest",
            "--invariant-max-states",
            "2",
            // Stage 2B would drop `Box.put`'s side, which has to stay undecided here.
            "--no-branch-solver",
            "--diagnose",
            record.to_str().unwrap(),
        ],
        &still,
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    let lines: Vec<Vec<&str>> = events
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();
    let of = |kind: &str| -> Vec<&Vec<&str>> {
        lines.iter().filter(|fields| fields[1] == kind).collect()
    };
    // Each call's counts after its milliseconds: passes, reverts, fails, stuck, new, seen
    // (in all, by node), over the limit, unreachable, sides feasible, infeasible and
    // inconclusive, the same by `JUMPI` with stage 2B's queries and unsat answers, the
    // distinct shapes of the new and over-the-limit states, renamed and not, and the sides
    // enumeration decided with stage 2B's queries and its unsat and sat answers, then the
    // states dropped because only storage a fork doesn't hold reaches them.
    let calls: Vec<(&str, &[&str])> = of("call")
        .iter()
        .map(|call| (call[4], &call[6..]))
        .collect();
    let stuck = "SymbolicInitCodex1";
    let digest = "0x2e234DAe75C793f67A35089C9d99245E1C58470b";
    let check_forks = format!("{digest}@223:1/2/0/0/0/0,{digest}@235:1/2/0/0/0/0");
    let put_forks = "0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f@124:1/1/0/1/0/0";
    let none = "0/0/0/0";
    assert_eq!(
        calls,
        [
            (
                "Digest.check",
                &[
                    "1",
                    "1",
                    "1",
                    "",
                    "0",
                    "1",
                    "0x1",
                    "0",
                    "0",
                    "4",
                    "0",
                    "0",
                    &check_forks,
                    "0",
                    "0",
                    none,
                    "0"
                ][..]
            ),
            (
                "Digest.mark",
                &[
                    "1", "0", "0", "", "1", "0", "", "0", "0", "0", "0", "0", "", "1", "1", none,
                    "0"
                ][..]
            ),
            (
                "Digest.stash",
                // The infeasible side: its create's address is the symbolic sender's.
                &[
                    "0", "0", "0", stuck, "0", "0", "", "0", "0", "1", "0", "0", "", "0", "0",
                    none, "0"
                ][..]
            ),
            (
                "Box.put",
                &[
                    "2", "0", "0", "", "0", "0", "", "1", "1", "1", "0", "1", put_forks, "1", "1",
                    none, "0"
                ][..]
            ),
        ],
        "{events}"
    );
    let branches = of("branch");
    assert_eq!(branches.len(), 1, "{events}");
    let branch = branches[0];
    assert_eq!(branch[5], "Box.put", "{events}");
    assert_eq!(branch[7], "n", "{events}");
    let text = std::fs::read_to_string(record.join("branches").join(format!("{}.smt2", branch[2])))
        .unwrap();
    assert_eq!(text.len().to_string(), branch[6]);
    // The side's state goes to the solvers to see whether it is reachable, and it isn't.
    let prefetches = of("prefetch");
    assert_eq!(prefetches.len(), 1, "{events}");
    assert_eq!(prefetches[0][3], "reach", "{events}");
    // First with `value * value` uninterpreted, where any `value` has a square of 2, then
    // for real, where none has.
    let races = of("race");
    assert_eq!(races.len(), 2, "{events}");
    assert_eq!(races[0][6], "sat", "{events}");
    // The query the solvers were asked for is the real one.
    let asked: Vec<&str> = of("decide")
        .iter()
        .map(|decide| decide[2])
        .filter(|&hash| hash != "-")
        .collect();
    assert_eq!(asked, [races[1][2]], "{events}");
    assert_eq!(
        (races[1][2], races[1][3], races[1][6]),
        (prefetches[0][2], "n", "unsat"),
        "{events}"
    );
    let writes: Vec<&str> = of("state").iter().map(|state| state[7]).collect();
    // setUp's writes of `box` and `digest`, then `marked`: a state counts only the writes
    // its parent lacks.
    assert_eq!(writes, ["2", "1"], "{events}");
    // Each reach query's depth, answer and what keeping the state did (its milliseconds
    // vary): `Digest`'s three states are held to merge, and `Box.put`'s side is unreachable.
    let reach: Vec<&[&str]> = of("reach").iter().map(|line| &line[2..5]).collect();
    assert_eq!(
        reach,
        [
            &["1", "sat", "held"][..],
            &["1", "sat", "held"],
            &["1", "sat", "held"],
            &["1", "unsat", "unreachable"],
        ],
        "{events}"
    );
    // The held states once merged: one as setUp's, `marked`, and one past the two states
    // allowed.
    let kept: Vec<&[&str]> = of("kept").iter().map(|line| &line[2..]).collect();
    assert_eq!(
        kept,
        [
            &["1", "seen", "1"][..],
            &["1", "new", "1"],
            &["1", "limited", "1"],
        ],
        "{events}"
    );
    // The query the solvers decided, after its hash: two conjuncts that share no variable,
    // neither satisfied by the witness, 16 nodes.
    let slices: Vec<&[&str]> = of("slices").iter().map(|line| &line[3..]).collect();
    assert_eq!(
        slices,
        [&["reach", "2", "2", "0", "0", "16", "0", "0"][..]],
        "{events}"
    );
    // `marked` is slot 1.
    let state = std::fs::read_to_string(record.join("states/DiagnoseQueriesTest-n1.smt2")).unwrap();
    let digest = "0x2e234DAe75C793f67A35089C9d99245E1C58470b";
    assert_eq!(
        state,
        format!(
            "; node 1 at depth 1, from 0 by Digest.mark\n\
             ; {digest} write 0 key: (_ bv1 256)\n\
             ; {digest} write 0 value: (_ bv1 256)\n"
        )
    );
}

#[test]
fn diagnose_into_a_directory_that_cannot_be_made_is_an_error() {
    let file = tmp_dir().join("diagnose_file");
    std::fs::write(&file, "").unwrap();
    let output = binary()
        .args(["--no-build", "--diagnose"])
        .arg(file.join("record"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.starts_with("--diagnose "), "{stderr}");
}

#[test]
fn match_test_that_is_not_a_regex_is_an_error() {
    let output = binary().args(["--match-test", "check_("]).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.starts_with(
            "error: invalid value 'check_(' for '--match-test <REGEX>': regex parse error"
        ),
        "{stderr}"
    );
    assert!(
        stderr.ends_with("For more information, try '--help'.\n"),
        "{stderr}"
    );
}

#[test]
fn help_lists_the_options_by_heading() {
    for (args, wanted) in [
        (
            &["--help"][..],
            &[
                "Usage: ouroboros [OPTIONS]",
                "Build and selection:",
                "Symbolic execution:",
                "Invariants:",
                "Profit search:",
                "Solvers:",
                "Fork:",
                "Output and diagnostics:",
                "--match-test <REGEX>",
                "--solver-timeout <MS|none>",
                "[default: 60000]",
            ][..],
        ),
        (
            &["-h"],
            &[
                "Symbolic execution and snapshot fuzzing for EVM smart contracts",
                "Loop unrolling bound [default: 2]",
                // Each group under its heading.
                "Build and selection:\n      --root <DIR>",
                "Symbolic execution:\n      --loop <N|none>",
                "Invariants:\n      --invariant-depth <N>",
                "Profit search:\n      --profit ",
                "Solvers:\n      --solver-timeout <MS|none>",
                "Fork:\n      --fork-url <URL>",
                "Output and diagnostics:\n  -v...",
            ],
        ),
        (
            &["fuzz", "--help"],
            &["Fuzzer:", "--calls <N>", "Invariants:"],
        ),
        (
            &["missed", "--help"],
            &["Usage: ouroboros missed [OPTIONS] <DIR>"],
        ),
    ] {
        let output = binary().args(args).output().unwrap();
        assert_eq!(output.status.code(), Some(0), "{args:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        for line in wanted {
            assert!(stdout.contains(line), "{args:?} lacks {line}: {stdout}");
        }
        assert!(
            stdout.lines().all(|line| line.len() <= 100),
            "{args:?} is wider than 100 columns: {stdout}"
        );
    }
}

#[test]
fn version_prints_the_crate_version() {
    let output = binary().arg("--version").output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        format!("ouroboros {}\n", env!("CARGO_PKG_VERSION"))
    );
}

#[test]
fn command_line_mistakes_exit_2_with_a_reason() {
    for (args, wanted) in [
        (
            &["--solver-timout", "5"][..],
            "tip: a similar argument exists: '--solver-timeout'",
        ),
        (
            &["--solver-timeout", "soon"],
            "invalid value 'soon' for '--solver-timeout <MS|none>': isn't a whole number or `none`",
        ),
        (
            &["--solver-race", "cvc5,cvc5"],
            "'--solver-race <SOLVERS|none>': names cvc5 twice",
        ),
        (
            &["--solver-memory", "0"],
            "'--solver-memory <MB|none>': isn't MB above 0; `none` sets no limit",
        ),
        (&["--target", "0x12"], "'--target <ADDR>': isn't an address"),
        (&["--fork-block", "5"], "--fork-url <URL>"),
        (
            &["missed"],
            "the following required arguments were not provided:\n  <DIR>",
        ),
        (
            &["--root", ".", "fuzz"],
            "the subcommand 'fuzz' cannot be used with '--root <DIR>'",
        ),
        (
            &["--domains"],
            "`--domains` sets the fuzzer: `ouroboros fuzz --domains`",
        ),
    ] {
        let output = binary().args(args).output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(stderr.contains(wanted), "{args:?}: {stderr}");
    }
}

/// Runs the Chimera fixture's tester `depth` calls deep with its `echidna.yaml`, as the
/// binary runs a tester, building into `dir`.
fn run_chimera(dir: &str, depth: usize) -> Vec<TestResult> {
    run_chimera_with(dir, depth, |_| {})
}

/// As [`run_chimera`], with the settings changed by `edit` first.
fn run_chimera_with(
    dir: &str,
    depth: usize,
    edit: impl FnOnce(&mut chimera::Chimera),
) -> Vec<TestResult> {
    run_chimera_as(dir, depth, "CryticTester", edit)
}

/// As [`run_chimera_with`], running the contract named `tester`.
fn run_chimera_as(
    dir: &str,
    depth: usize,
    tester: &str,
    edit: impl FnOnce(&mut chimera::Chimera),
) -> Vec<TestResult> {
    let root = Path::new(FORGE).join("tests/fixtures/chimera");
    let mut chimera = chimera::load(&root).unwrap().unwrap();
    edit(&mut chimera);
    let options = Options {
        panic_codes: chimera.panic_codes.clone(),
        chimera: Some(chimera),
        invariant_depth: depth,
        ..Options::default()
    };
    let index = build("chimera", dir);
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == tester)
        .unwrap();
    run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap()
}

#[test]
fn a_function_the_settings_filter_out_is_no_target() {
    let results = run_chimera_with("chimera_filtered", 1, |chimera| {
        chimera.filter = (
            vec![String::from("CryticTester.fails_on_42(uint256)")],
            true,
        );
    });
    assert!(
        results
            .iter()
            .all(|result| result.signature != "fails_on_42(uint256)"),
        "{results:?}"
    );
    assert!(
        results
            .iter()
            .any(|result| result.signature == "never_fails(uint256)"),
        "{results:?}"
    );
}

#[test]
fn an_ouroboros_tester_takes_the_filters_the_settings_give_crytic_tester() {
    let results = run_chimera_as("chimera_ouroboros", 1, "OuroborosTester", |chimera| {
        chimera.filter = (
            vec![String::from("CryticTester.fails_on_42(uint256)")],
            true,
        );
    });
    assert!(
        results
            .iter()
            .all(|result| result.signature != "fails_on_42(uint256)"),
        "{results:?}"
    );
    assert!(
        matches!(verdict(&results, "a_week_later()"), Verdict::Fail { .. }),
        "the inherited targets run: {results:?}"
    );
}

#[test]
fn a_chimera_testers_functions_fail_on_their_own_calls() {
    let results = run_chimera("chimera_depth_1", 1);
    let failed = |signature: &str| matches!(verdict(&results, signature), Verdict::Fail { .. });
    // The search isn't closed at depth 1, so what holds holds to that depth.
    let holds = |signature: &str| matches!(verdict(&results, signature), Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)]);
    for signature in [
        "fails_on_42(uint256)",
        "a_week_later()",
        "two_weeks_later()",
        "holds_its_balance()",
        "sender_funded()",
        "calls_reach_the_tester(address)",
    ] {
        assert!(failed(signature), "{signature}: {results:?}");
    }
    for signature in [
        "never_fails(uint256)",
        "time_moves_with_the_block()",
        "from_a_sender()",
        "property_counter_below_two()",
        "no_create2_deployer()",
        // Getters are targets too, as Echidna calls view functions.
        "counter()",
    ] {
        assert!(holds(signature), "{signature}: {results:?}");
    }
    assert!(
        results
            .iter()
            .all(|result| !result.signature.starts_with("optimize_")),
        "the excluded prefix is no target: {results:?}"
    );
    let Verdict::Fail { counterexample } = verdict(&results, "a_week_later()") else {
        unreachable!()
    };
    let call = &counterexample.first().unwrap().1;
    // One call comes a week later by waiting a week or more.
    let waited: u64 = call
        .split(' ')
        .find_map(|field| field.strip_prefix("time=+"))
        .and_then(|seconds| seconds.parse().ok())
        .unwrap_or_else(|| panic!("{counterexample:?}"));
    assert!(
        call.starts_with("CryticTester.a_week_later() sender=0x") && waited >= 604_800,
        "{counterexample:?}"
    );
}

#[test]
fn a_chimera_tester_reaches_its_property_in_three_calls() {
    let results = run_chimera("chimera_depth_3", 3);
    for signature in ["two_weeks_later()", "property_counter_below_two()"] {
        assert!(
            matches!(verdict(&results, signature), Verdict::Fail { .. }),
            "{signature}: {results:?}"
        );
    }
    assert!(
        matches!(
            verdict(&results, "never_fails(uint256)"),
            Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(3)]
        ),
        "the property's failure isn't never_fails's: {results:?}"
    );
    // Its one check is as a target, failed by its own third call, as in Echidna's assertion
    // mode, not after never_fails's second.
    let property: Vec<_> = results
        .iter()
        .filter(|result| result.signature == "property_counter_below_two()")
        .collect();
    let [only] = property[..] else {
        panic!("{property:?}");
    };
    let Verdict::Fail { counterexample } = &only.verdict else {
        unreachable!()
    };
    let (end, why) = counterexample.last().unwrap();
    assert_eq!(
        (end.as_str(), why.as_str()),
        (
            "failed",
            "in target call CryticTester.property_counter_below_two() at depth 3, not in an \
             invariant"
        ),
        "{counterexample:?}"
    );
}

#[test]
fn coverage_counts_only_lines_some_input_reaches() {
    let index = build("basic", "coverage");
    let artifact = index.find("CoverageTest").unwrap();
    runner::coverage::enable();
    let mut options = Options::default();
    options.config.trail = true;
    // Stage 2B would prove the odd-square side infeasible, and these tests need it explored.
    options.config.branch_budget.exact = false;
    let results = run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap();
    assert!(
        matches!(
            verdict(&results, "check_poke(uint256)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    let root = Path::new(FORGE).join("tests/fixtures/basic");
    let out = tmp_dir().join("coverage/out");
    let report = tmp_dir().join("coverage/report");
    let summary = runner::coverage::write(&report, &index, &root, &out)
        .unwrap()
        .unwrap();
    assert!(summary.starts_with("coverage: "), "{summary}");
    let source = std::fs::read_to_string(root.join("test/Coverage.t.sol")).unwrap();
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
        .find(|record| record.contains("SF:test/Coverage.t.sol"))
        .unwrap_or_else(|| panic!("{lcov}"));
    let hits = |line: usize| {
        record
            .lines()
            .find_map(|entry| entry.strip_prefix(&format!("DA:{line},")))
            .unwrap_or_else(|| panic!("no line {line} in {record}"))
            .to_owned()
    };
    assert_eq!(hits(line("// covered")), "1", "{record}");
    assert_eq!(hits(line("// unreachable")), "0", "{record}");
    assert_eq!(hits(line("// never called")), "0", "{record}");
    assert!(record.contains("FNDA:1,Covered.poke"), "{record}");
    assert!(record.contains("FNDA:0,Covered.never"), "{record}");
    let missed = std::fs::read_to_string(report.join("missed.txt")).unwrap();
    assert!(
        missed.contains(&format!(
            "line {} (reached only on paths not confirmed)",
            line("// unreachable")
        )),
        "{missed}"
    );
    assert!(
        missed.contains("function not covered: Covered.never (nonpayable"),
        "{missed}"
    );
}

#[test]
fn a_flamegraph_names_the_calls_paths_made() {
    let index = build("basic", "flamegraph");
    let out = tmp_dir().join("flamegraph/out");
    runner::flamegraph::enable(&index, &out).unwrap();
    let artifact = index.find("CoverageTest").unwrap();
    let mut options = Options::default();
    options.config.trail = true;
    // Stage 2B would prove the odd-square side infeasible, and these tests need it explored.
    options.config.branch_budget.exact = false;
    let results = run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap();
    assert!(
        matches!(
            verdict(&results, "check_poke(uint256)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    let report = tmp_dir().join("flamegraph/report");
    let summary = runner::flamegraph::write(&report).unwrap().unwrap();
    let paths = std::fs::read_to_string(report.join("paths.folded")).unwrap();
    let instructions = std::fs::read_to_string(report.join("instructions.folded")).unwrap();
    assert!(summary.starts_with("flamegraphs: 4 paths"), "{summary}");
    // check_poke's three paths return from poke and end in the test's own frame.
    assert_eq!(
        paths,
        "CoverageTest;check_poke;CoverageTest.check_poke;[stop] 3\n\
         CoverageTest;setUp();CoverageTest.setUp;[stop] 1\n"
    );
    let calls: Vec<&str> = instructions
        .lines()
        .map(|line| line.rsplit_once(' ').unwrap().0)
        .collect();
    assert_eq!(
        calls,
        [
            "CoverageTest;check_poke;CoverageTest.check_poke",
            "CoverageTest;check_poke;CoverageTest.check_poke;Covered.poke",
            "CoverageTest;setUp();CoverageTest.setUp",
            "CoverageTest;setUp();CoverageTest.setUp;Covered.constructor",
        ],
        "{instructions}"
    );
    for graph in ["paths.svg", "instructions.svg"] {
        let svg = std::fs::read_to_string(report.join(graph)).unwrap();
        assert!(
            svg.contains("Covered.poke") || graph == "paths.svg",
            "{graph}"
        );
        assert!(svg.starts_with("<?xml"), "{graph}");
    }
}

/// Code no artifact maps to source, such as a fork's, is named by the selector whose
/// dispatcher entry a call reached.
#[test]
fn a_flamegraph_names_unmapped_code_by_its_selector() {
    let index = build("basic", "flamegraph_selector");
    let out = tmp_dir().join("flamegraph_selector/out");
    runner::flamegraph::enable(&index, &out).unwrap();
    let artifact = index.find("EtchedCallTest").unwrap();
    let mut options = Options::default();
    options.config.trail = true;
    let results = run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap();
    assert!(
        matches!(verdict(&results, "check_poke_runs()"), Verdict::Pass { .. }),
        "{results:?}"
    );
    let report = tmp_dir().join("flamegraph_selector/report");
    runner::flamegraph::write(&report).unwrap().unwrap();
    let instructions = std::fs::read_to_string(report.join("instructions.folded")).unwrap();
    assert!(
        instructions.lines().any(|line| line
            .starts_with("EtchedCallTest;check_poke_runs;EtchedCallTest.check_poke_runs;<code ")
            && line.contains(">.0x18178358 ")),
        "{instructions}"
    );
}

/// With sibling merging, a sibling that is another with an input fixed to 0 merges into
/// it: `poke`'s early return at 0 and its write of `1 + by` are one state, and the
/// invariant still holds to the depth; so are `Ledger.poke`'s, whose write at 0 is at a
/// symbolic key, which the branch checker proves leaves the slot as it was. A sibling that
/// writes something of its own at 0 stays apart, so its failure is found.
#[test]
fn merged_siblings_join_a_sibling_that_is_another_with_an_input_fixed() {
    for (merge, states) in [(false, [1, 2]), (true, [1, 1])] {
        let options = Options {
            merge_siblings: merge,
            invariant_depth: 1,
            delays: None,
            ..Options::default()
        };
        let results = run_fixture_with(
            "basic",
            "InstanceSiblingsTest",
            &format!("instance_siblings_{merge}"),
            &options,
        );
        let result = results
            .iter()
            .find(|result| result.signature == "invariant_last_is_positive()")
            .unwrap();
        assert!(
            matches!(result.verdict, Verdict::Bounded { .. }),
            "{results:?}"
        );
        assert_eq!(result.states, states, "{results:?}");
        let results = run_fixture_with(
            "basic",
            "ZeroedSiblingsTest",
            &format!("zeroed_siblings_{merge}"),
            &options,
        );
        assert_eq!(
            sequence(verdict(&results, "invariant_never_zeroed()")),
            ["Zeroed.poke(0)", "then invariant_never_zeroed()"],
            "{results:?}"
        );
        let results = run_fixture_with(
            "basic",
            "KeyedSiblingsTest",
            &format!("keyed_siblings_{merge}"),
            &options,
        );
        let (keyed, keyed_states) = (
            verdict(&results, "invariant_poked_or_not()"),
            &results[0].states,
        );
        assert!(matches!(keyed, Verdict::Bounded { .. }), "{results:?}");
        assert_eq!(keyed_states, &states, "{results:?}");
    }
}

/// With sibling merging, a path whose state is the same as a sibling's held already is
/// settled by it, as it is by a kept node without merging: one reach decision for both.
#[test]
fn merged_siblings_settle_paths_that_end_in_a_held_state() {
    let record = tmp_dir().join("settled_siblings_record");
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros_with_env(
        "settled_siblings_cli",
        &[
            "--contract",
            "SettledSiblingsTest",
            "--invariant-depth",
            "1",
            "--diagnose",
            record.to_str().unwrap(),
        ],
        &[
            ("FOUNDRY_INVARIANT_MAX_TIME_DELAY", "0"),
            ("FOUNDRY_INVARIANT_MAX_BLOCK_DELAY", "0"),
        ],
    );
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert!(stdout.contains("\n  states by depth: 1, 1\n"), "{stdout}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    let reach = events
        .lines()
        .filter(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            fields.get(1) == Some(&"decide") && fields.get(3) == Some(&"reach")
        })
        .count();
    assert_eq!(reach, 1, "{events}");
}

#[test]
fn merged_siblings_keep_failures_on_either_side() {
    let runs = run_contracts(
        "basic",
        "merge",
        &["InvUnmergedTest", "InvMergedTest", "InvCorrelatedTest"],
    );
    let [(_, unmerged), (_, merged), (_, correlated)] = &runs[..] else {
        panic!("{runs:?}");
    };
    for (results, states) in [(unmerged, [1, 4]), (merged, [1, 3])] {
        for (invariant, input) in [("invariant_small()", 3), ("invariant_big()", 30)] {
            let result = results
                .iter()
                .find(|result| result.signature == invariant)
                .unwrap();
            assert_eq!(
                sequence(&result.verdict),
                [format!("Merged.set({input})"), format!("then {invariant}")],
                "{results:?}"
            );
            assert_eq!(result.states, states, "{results:?}");
        }
    }
    let calls = sequence(&correlated[0].verdict);
    assert_eq!(calls.len(), 4, "{correlated:?}");
    assert!(calls[0].starts_with("Correlated.setXY("), "{calls:?}");
    assert_eq!(
        calls[1..3],
        ["Correlated.inc()", "Correlated.check()"],
        "{calls:?}"
    );
}

#[test]
fn an_invariant_counts_the_states_it_assumes_away() {
    let results = run_fixture("basic", "InvAssumeTest");
    let result = |signature: &str| {
        results
            .iter()
            .find(|result| result.signature == signature)
            .unwrap_or_else(|| panic!("no {signature} in {results:?}"))
    };
    assert_eq!(
        sequence(&result("invariant_plain()").verdict),
        ["Store.set(7)", "then invariant_plain()"]
    );
    let assumed = result("invariant_assumed()");
    assert!(
        matches!(assumed.verdict, Verdict::Bounded { .. }),
        "{assumed:?}"
    );
    assert_eq!((assumed.assumed_away_on, assumed.reverted_on), (1, 0));
    let required = result("invariant_required()");
    assert!(
        matches!(required.verdict, Verdict::Bounded { .. }),
        "{required:?}"
    );
    assert_eq!((required.assumed_away_on, required.reverted_on), (0, 1));
    let nothing = result("invariant_nothing()");
    assert_eq!(
        nothing.verdict,
        Verdict::Vacuous {
            limits: vec![Limit::Depth(1)]
        },
        "{nothing:?}"
    );
    assert_eq!(nothing.assumed_away_on, 2);
}

#[test]
fn a_named_contract_with_checks_runs_its_tests_not_chimera_mode() {
    // The binary reads the settings from its root, where the build puts only its output.
    let dir = tmp_dir().join("chimera_checks");
    std::fs::create_dir_all(&dir).unwrap();
    let settings = Path::new(FORGE).join("tests/fixtures/chimera/echidna.yaml");
    std::fs::copy(settings, dir.join("echidna.yaml")).unwrap();
    let output = run_binary(
        "chimera",
        "chimera_checks",
        &["--contract", "SymbolicChecks", "--no-status"],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("Chimera mode"), "{output:?}");
    assert_eq!(
        stdout.matches("[FAIL] check_fails_on_42(uint256)").count(),
        1,
        "{output:?}"
    );
}

#[test]
fn address_arguments_come_from_the_pool_or_are_fresh() {
    let results = run_fixture("basic", "AddressPoolTest");
    assert_eq!(results.len(), 6, "{results:?}");
    assert_eq!(
        sequence(verdict(&results, "invariant_labelled_unmarked()")),
        [
            "PoolHandler.mark(0x4ec0)",
            "then invariant_labelled_unmarked()"
        ]
    );
    assert_eq!(
        sequence(verdict(
            &results,
            "invariant_labelled_unmarked_in_a_callback()"
        )),
        [
            "PoolHandler.reenter()",
            "mark(address) 0x7ceeb8800000000000000000000000000000000000000000000000000000000000004ec0",
            "then invariant_labelled_unmarked_in_a_callback()"
        ]
    );
    for test in [
        "invariant_contract_unmarked()",
        "invariant_fresh_unmarked()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {results:?}"
        );
    }
    for test in [
        "invariant_bystander_unmarked()",
        "invariant_cheat_unmarked()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Bounded { .. }),
            "{test}: {results:?}"
        );
    }
}

#[test]
fn a_call_that_changes_nothing_leaves_only_its_parents_states() {
    let results = run_fixture("basic", "NoModifyTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_poked_at_most_twice()")),
        [
            "Ledger.poke()",
            "Ledger.poke()",
            "Ledger.poke()",
            "then invariant_poked_at_most_twice()"
        ]
    );
    let kept = results
        .iter()
        .find(|result| result.signature == "invariant_total_kept()")
        .unwrap();
    assert!(
        matches!(kept.verdict, Verdict::Bounded { .. }),
        "{results:?}"
    );
    // Each withdraw's state is its parent's; pokes and spawns commute, so a depth holds
    // one state per number of spawns.
    assert_eq!(kept.states, [1, 2, 3, 4], "{results:?}");
    // A call that writes no slot but replaces the storage's start is no withdraw.
    let results = run_fixture("basic", "NoModifyStartTest");
    assert_eq!(
        sequence(verdict(&results, "invariant_unset_stays_zero()")),
        ["Forgetful.forget()", "then invariant_unset_stays_zero()"]
    );
}

#[test]
fn an_invariant_with_parameters_holds_for_every_argument() {
    let results = run_fixture("basic", "InvParamTest");
    let Verdict::Fail { counterexample } = verdict(&results, "invariant_not_k(uint8)") else {
        panic!("{results:?}");
    };
    assert!(
        counterexample
            .iter()
            .any(|(name, value)| name == "then" && value == "invariant_not_k(1)"),
        "{counterexample:?}"
    );
    assert!(
        matches!(
            verdict(&results, "invariant_below_k(uint256)"),
            Verdict::Bounded { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn approximate_asserts_compare_the_absolute_difference() {
    let results = run_fixture("basic", "ApproxAssertsTest");
    for test in [
        "check_rounding_is_close(uint256)",
        "check_signs_differ(int256)",
        "check_decimals(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    for test in [
        "check_far_from_a_constant(uint256)",
        "check_extremes_are_far(int256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
}

#[test]
fn a_store_at_a_symbolic_address_splits_on_the_accounts() {
    let results = run_fixture("basic", "StoreSymbolicTest");
    assert!(
        matches!(
            verdict(&results, "check_a_store_loads_back(address)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    let Verdict::Fail { counterexample } =
        verdict(&results, "check_a_store_may_reach_the_box(address)")
    else {
        panic!("{results:?}");
    };
    assert_eq!(counterexample.len(), 1, "{counterexample:?}");
}

#[test]
fn a_symbolic_call_never_reenters_the_tests() {
    let results = run_fixture("basic", "HarnessReentryTest");
    assert!(
        matches!(
            verdict(&results, "check_a_symbolic_call_skips_the_tests(bytes4)"),
            Verdict::Bounded { limits, .. }
                if matches!(limits.as_slice(), [Limit::HarnessReentry(_)])
        ),
        "{results:?}"
    );
    let Verdict::Fail { counterexample } =
        verdict(&results, "check_a_symbolic_call_reaches_a_callback(bytes4)")
    else {
        panic!("{results:?}");
    };
    assert!(!counterexample.is_empty(), "{counterexample:?}");
    assert!(
        matches!(
            verdict(
                &results,
                "check_a_symbolic_call_reaches_another_contracts_test_name(bytes4)"
            ),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    assert!(
        matches!(
            verdict(&results, "check_a_call_to_this_runs_the_test()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    // The only path re-enters, and is cut: bounded, not vacuous.
    assert!(
        matches!(
            verdict(&results, "check_a_call_that_must_reenter_is_cut()"),
            Verdict::Bounded { paths: 0, limits }
                if matches!(limits.as_slice(), [Limit::HarnessReentry(_)])
        ),
        "{results:?}"
    );
}

#[test]
fn an_invariant_target_cannot_reenter_the_tests() {
    let results = run_fixture("basic", "HarnessReentryInvariantTest");
    let Verdict::Bounded { limits, .. } = verdict(&results, "invariant_holds()") else {
        panic!("{results:?}");
    };
    assert!(
        limits
            .iter()
            .any(|limit| matches!(limit, Limit::HarnessReentry(_))),
        "{limits:?}"
    );
}

#[test]
fn a_guess_left_for_last_takes_turns_with_a_search_that_goes_on() {
    let mut options = Options::default();
    options.config.path_limit = 4096;
    options.config.loop_bound = None;
    let results = run_fixture_with("basic", "LateGuessTest", "LateGuessTest", &options);
    for test in [
        "check_smuggled_bytes_are_reached()",
        "check_another_value_of_a_large_operand(uint256,uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
}

#[test]
fn a_function_whose_paths_go_on_leaves_the_others_their_turns() {
    let mut options = Options::default();
    options.config.path_limit = 8192;
    options.config.loop_bound = None;
    let contract = "FairFunctionsTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    for test in [
        "check_no_function_breaks_it()",
        "check_no_raw_call_breaks_it()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {results:?}"
        );
    }
}

#[test]
fn a_callee_has_no_more_gas_than_its_call_names() {
    let results = run_fixture("basic", "NamedGasTest");
    for (test, passes) in [
        ("check_a_direct_transfer_leaves_little(uint64)", true),
        ("check_a_transfer_leaves_little(uint64)", true),
        ("check_a_symbolic_amount_bounds(uint32)", true),
        ("check_the_least_gas_named_bounds()", true),
        ("check_a_constructor_has_no_more()", true),
        ("check_the_stipend_is_left(uint64)", false),
        ("check_a_call_leaves_more(uint64)", false),
        ("check_named_gas_is_not_all(uint64)", false),
    ] {
        let verdict = verdict(&results, test);
        let expected = if passes {
            matches!(verdict, Verdict::Pass { .. } | Verdict::Bounded { .. })
        } else {
            matches!(verdict, Verdict::Fail { .. })
        };
        assert!(expected, "{test}: {results:?}");
    }
}

#[test]
fn a_function_does_not_wait_for_what_other_contracts_calldata_took() {
    let mut options = Options::default();
    options.config.hunt = Some(300);
    options.config.loop_bound = None;
    let contract = "NarrowAfterWideTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    let found = verdict(&results, "check_a_small_function_comes_early(uint256)");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
}

#[test]
fn a_later_calls_functions_have_their_turns_too() {
    let mut options = Options {
        early_exit: true,
        invariant_depth: 2,
        ..Options::default()
    };
    options.config.path_limit = 8192;
    options.config.loop_bound = None;
    let contract = "FairSecondCallTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    let found = verdict(&results, "invariant_not_broken()");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
}

#[test]
fn a_cheats_selector_may_be_one_of_a_few() {
    let results = run_fixture("basic", "SymbolicSelectorTest");
    let test = "check_a_cheat_with_a_symbolic_selector_byte()";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { .. }),
        "{results:?}"
    );
}

#[test]
fn early_exit_judges_a_call_before_all_its_paths_end() {
    let mut options = Options {
        early_exit: true,
        ..Options::default()
    };
    options.config.loop_bound = None;
    let contract = "EarlyBatchInvariantTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    let [result] = results.as_slice() else {
        panic!("{results:?}");
    };
    assert!(matches!(result.verdict, Verdict::Fail { .. }), "{result:?}");
    // Its only target call stopped partway.
    assert_eq!(result.partial_depth, Some(1), "{result:?}");
}

/// Before `MCOPY`, solc copies `bytes` with a loop, which the engine runs as one copy.
#[test]
fn solcs_copy_loop_copies_any_length_at_once() {
    let index = build("shanghai", "copy_loop");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "CopyLoopTest")
        .unwrap();
    let results =
        run_contract(&mut ExprPool::new(), &index, artifact, &Options::default()).unwrap();
    for test in [
        "check_the_copy_has_every_byte(uint256,uint256)",
        "check_nothing_past_the_copy_is_written(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_a_byte_of_one_length(uint256)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn a_hash_equals_a_constant_only_through_a_known_input() {
    let results = run_fixture("basic", "PreimageTest");
    assert!(
        matches!(
            verdict(&results, "check_literal_preimage(bytes5)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    // They hold only on the assumption, which the verdict names.
    for signature in [
        "check_unseen_preimage(bytes32)",
        "check_sha256_of_a_keccak(uint256)",
        "check_jump_on_a_hash(bytes32)",
    ] {
        assert!(
            matches!(
                verdict(&results, signature),
                Verdict::Bounded { limits, .. } if matches!(limits.as_slice(), [Limit::Preimage(_)])
            ),
            "{signature}: {results:?}"
        );
    }
    assert!(
        !matches!(
            verdict(&results, "check_truncated_hash(uint256)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    // A hash of a constant input the run computed concretely is a known one.
    for signature in [
        "check_sha256_of_a_hashed_constant(uint256)",
        "check_ripemd160_of_a_hashed_constant(uint256)",
    ] {
        let Verdict::Fail { counterexample, .. } = verdict(&results, signature) else {
            panic!("{signature}: {:?}", verdict(&results, signature));
        };
        assert!(
            counterexample
                .iter()
                .any(|(name, value)| name == "x" && value == "5"),
            "{signature}: {counterexample:?}"
        );
    }
    // Without the assumption, a preimage the solver makes up is never a PASS.
    let index = build("basic", "PreimageTestChosen");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "PreimageTest")
        .unwrap();
    let mut pool = ExprPool::new();
    pool.allow_chosen_preimages();
    let results = run_contract(&mut pool, &index, artifact, &Options::default()).unwrap();
    assert!(
        !matches!(
            verdict(&results, "check_unseen_preimage(bytes32)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn concrete_states_are_extended_first_to_every_depth() {
    let wide = run_fixture("basic", "InvConcreteFirstTest");
    let concrete_first = Options {
        concrete_first: true,
        ..Options::default()
    };
    let narrow = run_fixture_with(
        "basic",
        "InvConcreteFirstTest",
        "InvConcreteFirstTestFirst",
        &concrete_first,
    );
    let (step, poke) = ("InvConcreteFirst.step()", "InvConcreteFirst.poke()");
    let then = "then invariant_countBelowFour()";
    assert_eq!(
        sequence(verdict(&wide, "invariant_countBelowFour()")),
        [step, step, step, step, then]
    );
    assert_eq!(
        sequence(verdict(&narrow, "invariant_countBelowFour()")),
        [poke, step, step, step, step, then]
    );
    // Concrete first, each depth past the first holds only the calls from one concrete
    // state. The poke's ties with the first step's and goes before it by content hash, so the
    // failure is a call deeper, and from there only a step and an add leave a new state.
    assert_eq!(narrow[0].states, [1, 3, 2, 2, 2, 2], "{narrow:?}");
    assert!(wide[0].states.get(3) > Some(&3), "{wide:?}");
}

/// Two calls that leave the same storage, one of them with a prank still on, leave two states:
/// whichever comes second, the prank must reach the next call. One contract has each order.
#[test]
fn a_state_with_a_prank_left_on_is_not_the_one_without() {
    for (contract, pranks) in [
        ("InvPrankLeftSecondTest", "PranksSecond.b()"),
        ("InvPrankLeftFirstTest", "PranksFirst.a()"),
    ] {
        let results = run_fixture("basic", contract);
        let calls = sequence(verdict(&results, "invariant_door_stays_shut()"));
        assert!(
            calls.iter().any(|call| call.contains(pranks)),
            "{contract}: {calls:?}"
        );
    }
}

/// Two calls that differ only in the nonce they give an account leave two states where a cheat
/// can tell: `setNonce` refuses to lower it, `signDelegation` signs it, and code `etch` puts
/// there creates from it. Each contract has the nonce that breaks the invariant come second.
#[test]
fn a_nonce_a_cheat_reads_tells_states_apart() {
    let after_b = |results: &[TestResult]| {
        let calls = sequence(verdict(results, "invariant_ok()"));
        assert!(calls.iter().any(|call| call.contains(".b()")), "{calls:?}");
    };
    after_b(&run_fixture("basic", "InvSetNonceReadsTest"));
    after_b(&run_fixture("basic", "InvEncodedSetNonceReadsTest"));
    after_b(&run_fixture("basic", "InvEtchedCodeCreatesTest"));
    // The evm2 replay has no `signDelegation`.
    let index = build("cheats", "delegation_nonce");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "InvDelegationNonceTest")
        .unwrap();
    let (mut pool, options) = (ExprPool::new(), Options::default());
    after_b(&runner::run_contract(&mut pool, &index, artifact, &options).unwrap());
}

/// Under `isolate` a pranked call bumps its sender's nonce, so a sender with no code or wei is
/// no longer empty, and its code hash no longer zero.
#[test]
fn a_pranked_sender_has_a_code_hash() {
    let results = run_fixture("basic", "SenderHashTest");
    for (signature, passes) in [
        ("check_a_pranked_sender_has_a_code_hash()", true),
        (
            "check_a_symbolic_pranked_sender_has_a_code_hash(address)",
            true,
        ),
        ("check_no_codeless_account_has_a_code_hash(address)", false),
        ("check_a_call_leaves_nonces_alone(address)", false),
        ("check_a_pranked_senders_code_hash_is_zero()", false),
        ("check_an_untouched_accounts_code_hash_is_zero()", true),
    ] {
        let verdict = verdict(&results, signature);
        assert_eq!(
            matches!(verdict, Verdict::Pass { .. }),
            passes,
            "{signature}: {verdict:?}"
        );
        assert_eq!(
            matches!(verdict, Verdict::Fail { .. }),
            !passes,
            "{signature}: {verdict:?}"
        );
    }
    // Two calls that leave the same storage, the second with a nonce where there was none.
    for contract in ["InvSenderHashTest", "InvCollisionTest"] {
        let results = run_fixture("basic", contract);
        let calls = sequence(verdict(&results, "invariant_ok()"));
        assert!(calls.iter().any(|call| call.contains(".b()")), "{calls:?}");
    }
}

/// A state reached again at a shallower depth than where it was kept is still searched to
/// the full depth: concrete first, the three-call route keeps the state at depth 3 before
/// the two-call route reaches it at depth 2, and only the two-call route fails in time.
#[test]
fn a_state_seen_deeper_is_still_searched_from_where_it_is_shallower() {
    let wide = run_fixture("basic", "SeenAtDepthTest");
    let concrete_first = Options {
        concrete_first: true,
        ..Options::default()
    };
    let narrow = run_fixture_with(
        "basic",
        "SeenAtDepthTest",
        "SeenAtDepthFirst",
        &concrete_first,
    );
    // `c`'s argument is whatever the model picked: compare the functions called.
    let failing = [
        "SeenAtDepth.c",
        "SeenAtDepth.d",
        "SeenAtDepth.g",
        "SeenAtDepth.h",
        "then invariant_neverFour",
    ];
    for results in [&wide, &narrow] {
        let called: Vec<String> = sequence(verdict(results, "invariant_neverFour()"))
            .iter()
            .map(|call| call.split('(').next().unwrap_or_default().to_owned())
            .collect();
        assert_eq!(called, failing, "{results:?}");
    }
}

/// Options that order an invariant search by the data flow `parts`, as `--dataflow` takes
/// them.
fn dataflow_options(parts: &str) -> Options {
    Options {
        command_line: Overrides::parse(&format!("--dataflow {parts}")).unwrap(),
        ..Options::default()
    }
}

#[test]
fn dataflow_parts_are_a_list() {
    let parsed = Overrides::parse("--dataflow raw,novelty").unwrap();
    assert_eq!(
        parsed.dataflow,
        Some(Dataflow {
            value: false,
            novelty: true,
            distance: false,
            raw: true,
        })
    );
    let parsed = Overrides::parse("--dataflow distance").unwrap();
    assert_eq!(
        parsed.dataflow,
        Some(Dataflow {
            value: false,
            novelty: false,
            distance: true,
            raw: false,
        })
    );
    let parsed = Overrides::parse("--dataflow value").unwrap();
    assert!(parsed.dataflow.is_some_and(|dataflow| dataflow.value));
    let error = Overrides::parse("--dataflow novelty,both").unwrap_err();
    assert!(error.contains("`both` isn't"), "{error}");
}

#[test]
fn dataflow_follows_the_calls_that_open_branches() {
    let dataflow = |parts: &str| {
        run_fixture_with(
            "basic",
            "InvDataflowTest",
            &format!("InvDataflowTest-{}", parts.replace(',', "-")),
            &dataflow_options(parts),
        )
    };
    let gates = [
        "InvDataflow.gate1()",
        "InvDataflow.gate2()",
        "InvDataflow.gate3()",
        "then invariant_notBroken()",
    ];
    let wide = run_fixture("basic", "InvDataflowTest");
    assert_eq!(sequence(verdict(&wide, "invariant_notBroken()")), gates);
    assert_eq!(wide[0].states, [1, 3, 7, 15], "{wide:?}");
    // Every state at depth 1 took sides first, the dispatcher's, so they tie, and ties go
    // by content hash; past the first gate's state, the gates' states come first: at the
    // last depth, only the calls from the state the second gate opened.
    let novelty = dataflow("novelty");
    assert_eq!(sequence(verdict(&novelty, "invariant_notBroken()")), gates);
    assert_eq!(novelty[0].states, [1, 3, 7, 3], "{novelty:?}");
    // With sibling merging a call's states are held until all its paths are judged,
    // and each node still gets its paths' scores.
    let merged = run_fixture_with(
        "basic",
        "InvDataflowTest",
        "InvDataflowTest-novelty-merged",
        &Options {
            merge_siblings: true,
            ..dataflow_options("novelty")
        },
    );
    assert_eq!(sequence(verdict(&merged, "invariant_notBroken()")), gates);
    assert_eq!(merged[0].states, [1, 3, 7, 3], "{merged:?}");
    // The gates' slot has three readers, and the mixes' two slots the same two, so the
    // first gate's state is extended first, at every depth.
    for parts in ["raw", "novelty,raw"] {
        let raw = dataflow(parts);
        assert_eq!(sequence(verdict(&raw, "invariant_notBroken()")), gates);
        assert_eq!(raw[0].states, [1, 3, 3, 3], "{parts}: {raw:?}");
    }
    // Past depth 1 no call takes a side first, so states tie, and which is extended next
    // goes by their content hashes: here the failure is found at depth 5, after more of
    // each depth than with `--concrete-first`.
    let deepest = run_fixture_with(
        "basic",
        "InvConcreteFirstTest",
        "InvConcreteFirstTestNovelty",
        &dataflow_options("novelty"),
    );
    let calls = sequence(verdict(&deepest, "invariant_countBelowFour()"));
    assert_eq!(calls.len(), 6, "{calls:?}");
    assert_eq!(deepest[0].states, [1, 3, 5, 5, 7, 9], "{deepest:?}");
}

#[test]
fn distance_follows_a_value_worn_down_call_by_call() {
    let search = |parts: &str| {
        let results = run_fixture_with(
            "basic",
            "InvDistanceTest",
            &format!("InvDistanceTest-{}", parts.replace(',', "-")),
            &dataflow_options(parts),
        );
        let drip = "InvDistance.drip()";
        assert_eq!(
            sequence(verdict(&results, "invariant_notBroken()")),
            [
                drip,
                drip,
                drip,
                drip,
                "InvDistance.fire()",
                "then invariant_notBroken()"
            ],
            "{parts}"
        );
        // How much of the last depth is built before the failure follows the targets'
        // order.
        let mut states = results[0].states.clone();
        states.pop();
        states
    };
    // Past depth 1 only the drips come closer to anything, so only their states are
    // extended, ties between them going by content hash: past depth 2, the calls from one
    // state per depth.
    assert_eq!(search("distance"), [1, 7, 18, 7, 7]);
    // Every state at depth 1 is new, so each is extended first; then only the drips'.
    // Each tick comes closer to its cap too, but at 1 a call out of 2^200 it would never
    // get there, so it doesn't count.
    assert_eq!(search("novelty,distance"), [1, 7, 29, 7, 7]);
}

#[test]
fn value_follows_calls_that_drain_an_account_no_sender_holds() {
    let search = |parts: &str| {
        let results = run_fixture_with(
            "basic",
            "InvValueTest",
            &format!("InvValueTest-{}", parts.replace(',', "-")),
            &dataflow_options(parts),
        );
        let skim = "InvValue.skim()";
        assert_eq!(
            sequence(verdict(&results, "invariant_vaultKeepsTwo()")),
            [skim, skim, skim, skim, "then invariant_vaultKeepsTwo()"],
            "{parts}"
        );
        let mut states = results[0].states.clone();
        states.pop();
        states
    };
    // Only the skims drain the vault, so only their states are extended past depth 1.
    assert_eq!(search("value"), [1, 9, 9, 9]);
    // Without it, the skims take nothing new past the first, so every state at depth 1 is
    // extended first, then those deeper alike, in the order of their content hashes. The
    // test contract, one of the default senders, adds the states its own calls leave. A
    // choice nested in an arm of a choice on the same condition folds, so states that
    // differed only in that spelling are one.
    assert_eq!(search("novelty"), [1, 9, 48, 200]);
}

/// Each state `--dataflow value` scores is one a skim left below the contract's start and
/// its parent's: not one `skim` left after `topUp`, at its start, nor one where a sender paid
/// its own tokens away; one `skimSome` left symbolic counts by its witness.
#[test]
fn value_scores_balances_left_below_their_start_and_parent() {
    let record = tmp_dir().join("value_record");
    // An earlier run's files would stay: --diagnose only adds to a directory.
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros(
        "value_cli",
        &[
            "--contract",
            "InvValueScoredTest",
            "--dataflow",
            "value",
            "--diagnose",
            record.to_str().unwrap(),
        ],
    );
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    let lines: Vec<Vec<&str>> = events
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();
    let calls: BTreeMap<&str, (&str, &str)> = lines
        .iter()
        .filter(|fields| fields[1] == "state")
        .map(|fields| (fields[2], (fields[4], fields[5])))
        .collect();
    let scored: BTreeMap<&str, bool> = lines
        .iter()
        .filter(|fields| fields[1] == "value")
        .map(|fields| (fields[2], !fields[3].is_empty()))
        .collect();
    assert_eq!(scored.len(), calls.len(), "{events}");
    let mut skims = 0;
    for (node, &(parent, call)) in &calls {
        let previous = calls.get(parent).map_or("-", |&(_, call)| call);
        let expected = call == "InvValueScored.skimSome"
            || (call == "InvValueScored.skim" && previous != "InvValueScored.topUp");
        skims += usize::from(expected);
        assert_eq!(
            scored[node], expected,
            "node {node}: {previous} then {call}\n{events}"
        );
    }
    assert!(skims > 2, "{events}");
}

#[test]
fn search_orders_do_not_follow_function_names() {
    let orders = [
        ("concrete", None),
        ("novelty", Some("novelty")),
        ("distance", Some("distance")),
        ("raw", Some("raw")),
        ("all", Some("novelty,distance,raw")),
        ("value", Some("value,novelty,distance,raw")),
    ];
    for (label, parts) in orders {
        let options = parts.map_or_else(
            || Options {
                concrete_first: true,
                ..Options::default()
            },
            dataflow_options,
        );
        for (fixture, invariant, renames) in [
            (
                "InvDataflow",
                "invariant_notBroken()",
                &[
                    ("zMix", "aMix"),
                    ("yMix", "bMix"),
                    ("aOpen", "gate1"),
                    ("bArm", "gate2"),
                    ("cFire", "gate3"),
                ][..],
            ),
            (
                "InvConcreteFirst",
                "invariant_countBelowFour()",
                &[("zAdd", "add"), ("yPoke", "poke"), ("aStep", "step")][..],
            ),
        ] {
            let search = |contract: String| {
                let results = run_fixture_with(
                    "basic",
                    &contract,
                    &format!("{contract}Names{label}"),
                    &options,
                );
                let calls: Vec<String> = sequence(verdict(&results, invariant))
                    .into_iter()
                    .map(|call| {
                        renames.iter().fold(
                            call.replace(&format!("{fixture}Renamed."), &format!("{fixture}.")),
                            |call, (renamed, name)| {
                                call.replace(&format!(".{renamed}("), &format!(".{name}("))
                            },
                        )
                    })
                    .collect();
                // Within the extension that fails, the calls run in the targets' order,
                // which does follow names, so how much of the last depth is built before
                // the failure does too.
                let mut states = results[0].states.clone();
                states.pop();
                (calls, states)
            };
            assert_eq!(
                search(format!("{fixture}RenamedTest")),
                search(format!("{fixture}Test")),
                "{label} on {fixture}"
            );
        }
    }
}

#[test]
fn search_orders_change_no_verdict() {
    let index = build("basic", "search_orders");
    let orders = [
        Options {
            concrete_first: true,
            ..Options::default()
        },
        dataflow_options("novelty"),
        dataflow_options("distance"),
        dataflow_options("raw"),
        dataflow_options("novelty,distance,raw"),
        dataflow_options("value"),
        dataflow_options("value,novelty,distance,raw"),
    ];
    for artifact in index.artifacts().iter().filter(|artifact| {
        runner::is_test_contract(artifact)
            && artifact
                .abi
                .functions()
                .any(|function| function.name.starts_with("invariant"))
    }) {
        let run = |options: &Options| {
            run_contract(&mut ExprPool::new(), &index, artifact, options).unwrap()
        };
        let kinds = |results: Vec<TestResult>| -> Vec<(String, std::mem::Discriminant<Verdict>)> {
            results
                .into_iter()
                .map(|result| (result.signature, std::mem::discriminant(&result.verdict)))
                .collect()
        };
        let breadth_first = kinds(run(&Options::default()));
        for order in &orders {
            assert_eq!(kinds(run(order)), breadth_first, "{}", artifact.name);
        }
    }
}

/// A contract's or test's inline `forge-config:` sets `isolate`, as in forge: the
/// profile's own value first, then `default`'s, and a test's over its contract's.
#[test]
fn inline_config_sets_isolate_as_in_forge() {
    for (profile, expected) in [
        ("default", ["PASS", "FAIL", "PASS"]),
        ("other", ["PASS", "FAIL", "FAIL"]),
    ] {
        let options = Options {
            profile: String::from(profile),
            ..Options::default()
        };
        let dir = format!("InlineIsolateTest-{profile}");
        let results = run_fixture_with("basic", "InlineIsolateTest", &dir, &options);
        for (test, expected) in [
            "check_transient_storage_lasts_without_isolation(uint256)",
            "check_a_test_turns_isolation_back_on(uint256)",
            "check_another_profiles_value_doesnt_apply(uint256)",
        ]
        .into_iter()
        .zip(expected)
        {
            let found = verdict(&results, test);
            let matched = if expected == "PASS" {
                matches!(found, Verdict::Pass { .. })
            } else {
                matches!(found, Verdict::Fail { .. })
            };
            assert!(matched, "{profile}: {test}: {expected} expected, {found:?}");
        }
    }
}

#[test]
fn nonce_cheats_match_forge_in_the_engine_and_the_replay() {
    let results = run_fixture("basic", "NonceTest");
    for test in [
        "check_creates_move_nonces()",
        "check_set_nonce_is_read_back()",
        "check_only_the_unsafe_set_lowers_a_nonce()",
        "check_a_reset_nonce_is_where_the_account_started()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    assert_eq!(
        verdict(&results, "check_two_creates_dont_reach_three(uint8)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("k"), String::from("2"))]
        }
    );
    assert_eq!(
        verdict(
            &results,
            "check_a_symbolic_account_reads_its_nonce(address)"
        ),
        &Verdict::Fail {
            counterexample: vec![(String::from("who"), String::from("0xA11cE"))]
        }
    );
    assert_eq!(
        verdict(
            &results,
            "check_a_symbolic_reset_misses_a_contract(address)"
        ),
        &Verdict::Fail {
            counterexample: vec![(
                String::from("who"),
                String::from("0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f")
            )]
        }
    );
}

#[test]
fn a_prank_setup_leaves_pending_reaches_the_test_as_in_forge() {
    let results = run_fixture("basic", "SetUpPrankTest");
    for test in [
        "check_the_first_call_is_pranked()",
        "check_the_second_call_is_not()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    assert_eq!(
        verdict(&results, "check_the_first_call_is_not_pranked()"),
        &Verdict::Fail {
            counterexample: vec![]
        }
    );
    let results = run_fixture("basic", "SetUpStartPrankTest");
    assert!(
        matches!(
            verdict(&results, "check_every_call_is_pranked()"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn assumed_values_are_concrete_where_the_engine_needs_them() {
    let results = run_fixture("basic", "AssumedValuesTest");
    for test in [
        "check_an_assumed_offset(uint16)",
        "check_an_assumed_cheat_argument(address)",
        "check_a_size_bounded_below(uint256,bool)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
}

#[test]
fn a_cheat_after_an_allocation_of_symbolic_size_runs() {
    let results = run_fixture("basic", "SymbolicAllocTest");
    assert!(
        matches!(
            verdict(
                &results,
                "check_a_cheat_after_a_symbolic_allocation(uint256)"
            ),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert_eq!(
        verdict(&results, "check_a_symbolic_allocation_misses_two(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("n"), String::from("2"))]
        }
    );
}

#[test]
fn etch_refuses_precompiles_and_malformed_delegations_as_forge_does() {
    let results = run_fixture("basic", "EtchTest");
    assert!(
        matches!(
            verdict(&results, "check_etch_refuses_what_forge_refuses()"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert!(
        matches!(
            verdict(&results, "check_store_refuses_a_precompile()"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert_eq!(
        verdict(
            &results,
            "check_a_delegation_of_any_version_is_etched(bool)"
        ),
        &Verdict::Fail {
            counterexample: vec![(String::from("newer"), String::from("true"))]
        }
    );
}

#[test]
fn an_isolated_call_its_sender_cant_pay_moves_the_nonce_as_in_forge() {
    let results = run_fixture("basic", "IsolatedNonceTest");
    assert!(
        matches!(
            verdict(&results, "check_an_underfunded_call_moves_the_nonce()"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert_eq!(
        verdict(&results, "check_an_underfunded_call_keeps_the_nonce()"),
        &Verdict::Fail {
            counterexample: vec![]
        }
    );
}

/// A pranked symbolic sender's bump waits until a nonce or an account's existence is read,
/// and then lands on the account the sender turns out to be.
#[test]
fn a_pranked_symbolic_senders_nonce_moves_when_read() {
    let results = run_fixture("basic", "IsolatedNonceTest");
    assert_eq!(
        verdict(
            &results,
            "check_pranked_calls_keep_one_path(address,address,address)"
        ),
        &Verdict::Pass { paths: 1 }
    );
    for test in [
        "check_pranked_symbolic_senders_move_their_nonces(address,address)",
        "check_a_pranked_symbolic_sender_exists(address)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    assert_eq!(
        verdict(
            &results,
            "check_a_pranked_symbolic_sender_keeps_this_nonce(address)"
        ),
        &Verdict::Fail {
            counterexample: vec![(
                String::from("who"),
                String::from("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496")
            )]
        }
    );
}

#[test]
fn calls_from_the_test_run_as_transactions_of_their_own_as_in_forge() {
    let results = run_fixture("basic", "IsolateTest");
    let Verdict::Fail { counterexample } = verdict(
        &results,
        "check_transient_storage_ends_with_the_call(uint256)",
    ) else {
        panic!("{results:?}");
    };
    assert!(
        counterexample
            .iter()
            .any(|(name, value)| name == "v" && value != "0"),
        "{counterexample:?}"
    );
    for test in [
        "check_a_lock_left_set_is_gone_by_the_next_call()",
        "check_the_tests_own_transient_storage_stays(uint256)",
        "check_each_call_moves_its_senders_nonce()",
        "check_an_arbitrary_slot_written_zero_reads_zero_statically()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    for test in [
        "check_an_arbitrary_slot_written_zero_is_cold_in_the_next_call()",
        "check_a_read_before_the_mark_warms_only_its_call()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    // As forge runs a project that sets `isolate = false`.
    let defaults = Options::default();
    let options = Options {
        config: ouroboros_evm::Config {
            isolate: false,
            ..defaults.config
        },
        ..defaults
    };
    let results = run_fixture_with("basic", "IsolateTest", "IsolateTestOff", &options);
    for (test, expected) in [
        (
            "check_transient_storage_ends_with_the_call(uint256)",
            "PASS",
        ),
        (
            "check_a_lock_left_set_is_gone_by_the_next_call()",
            "REVERT_ALL",
        ),
        (
            "check_the_tests_own_transient_storage_stays(uint256)",
            "PASS",
        ),
        ("check_each_call_moves_its_senders_nonce()", "FAIL"),
        (
            "check_an_arbitrary_slot_written_zero_reads_zero_statically()",
            "PASS",
        ),
        (
            "check_an_arbitrary_slot_written_zero_is_cold_in_the_next_call()",
            "PASS",
        ),
        ("check_a_read_before_the_mark_warms_only_its_call()", "PASS"),
    ] {
        let got = match verdict(&results, test) {
            Verdict::Pass { .. } => "PASS",
            Verdict::RevertAll { .. } => "REVERT_ALL",
            Verdict::Fail { .. } => "FAIL",
            other @ (Verdict::ReplayMismatch { .. }
            | Verdict::Unknown { .. }
            | Verdict::Stuck(_)
            | Verdict::Bounded { .. }
            | Verdict::Vacuous { .. }
            | Verdict::Max { .. }
            | Verdict::Rounding { .. }
            | Verdict::Error(_)
            | Verdict::NoFailure { .. }
            | Verdict::NotFound { .. }) => panic!("{test}: {other:?}"),
        };
        assert_eq!(got, expected, "{test}");
    }
}

#[test]
fn a_create_onto_a_funded_address_splits_on_the_overflow() {
    let results = run_fixture("basic", "CreateOverflowTest");
    assert!(
        matches!(
            verdict(
                &results,
                "check_a_selfdestruct_to_a_full_account_saturates()"
            ),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    assert_eq!(
        verdict(&results, "check_a_create_onto_a_funded_address(uint256)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("held"), U256::MAX.to_string())]
        }
    );
    assert!(
        matches!(
            verdict(
                &results,
                "check_a_create_onto_a_funded_address_twin(uint256)"
            ),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn a_returndatacopy_at_a_symbolic_offset_splits_on_its_bounds() {
    let results = run_fixture("basic", "ReturnDataCopyTest");
    assert!(
        matches!(
            verdict(&results, "check_a_copy_at_a_symbolic_offset(uint256)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert!(
        matches!(
            verdict(&results, "check_a_copy_at_a_symbolic_offset_twin(uint256)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn return_data_of_symbolic_size_is_the_callees_memory() {
    let results = run_fixture("basic", "SymbolicReturnSizeTest");
    for (signature, passes) in [
        ("check_a_revert_has_its_size(uint16)", true),
        ("check_a_revert_has_its_size_twin(uint16)", false),
        ("check_returned_bytes_are_the_callees_memory(uint16)", true),
        (
            "check_returned_bytes_are_the_callees_memory_twin(uint16)",
            false,
        ),
        ("check_forwarded_data_keeps_its_size(uint16)", true),
        ("check_a_copy_past_the_end_halts(uint16,uint16)", true),
        ("check_a_caught_revert_has_its_size(uint16)", true),
        ("check_a_copy_whose_end_wraps_halts(uint16)", true),
        (
            "check_a_call_copies_out_no_more_than_its_buffer(uint16)",
            true,
        ),
        (
            "check_data_returned_from_an_offset_starts_there(uint16)",
            true,
        ),
        ("check_an_expected_revert_of_symbolic_size(uint16)", true),
        ("check_a_copy_from_an_offset_reads_from_there(uint16)", true),
        ("check_panic_bytes_of_another_length_revert(uint8)", true),
        (
            "check_panic_bytes_of_another_length_revert_twin(uint8)",
            false,
        ),
    ] {
        let verdict = verdict(&results, signature);
        assert!(
            if passes {
                matches!(verdict, Verdict::Pass { .. })
            } else {
                matches!(verdict, Verdict::Fail { .. })
            },
            "{signature}: {verdict:?}"
        );
    }
}

#[test]
fn a_call_input_of_symbolic_size_reads_zero_past_its_end() {
    let results = run_fixture("basic", "CallInputSizeTest");
    assert!(
        matches!(
            verdict(&results, "check_a_call_input_of_symbolic_size(uint8)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
    assert_eq!(
        verdict(&results, "check_a_call_input_of_symbolic_size_twin(uint8)"),
        &Verdict::Fail {
            counterexample: vec![(String::from("size"), String::from("200"))]
        }
    );
    assert!(
        matches!(
            verdict(&results, "check_a_call_input_too_large_to_copy(uint16)"),
            Verdict::Pass { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn selfdestruct_follows_eip_6780_as_forge_does() {
    let results = run_fixture("basic", "SelfDestructTest");
    for test in [
        "check_an_old_account_survives(address)",
        "check_a_new_account_burns_what_it_sends_itself()",
        "check_a_static_selfdestruct_fails()",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_an_old_account_survives_twin(address)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    let results = run_fixture("basic", "SelfDestructInvariantTest");
    assert!(
        matches!(
            verdict(&results, "invariant_the_last_has_code()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

/// Asserts each test's verdict in `results`: `true` for a pass, `false` for a failure
/// that replays.
fn expect_verdicts(results: &[TestResult], expected: &[(&str, bool)]) {
    for &(test, passes) in expected {
        let verdict = verdict(results, test);
        let matched = if passes {
            matches!(verdict, Verdict::Pass { .. })
        } else {
            matches!(verdict, Verdict::Fail { .. })
        };
        assert!(matched, "{test}: {verdict:?}");
    }
}

#[test]
fn etch_takes_symbolic_code_and_addresses() {
    let results = run_fixture("basic", "EtchSymbolicTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_symbolic_code_hashes_as_its_bytes(bytes32,bytes32)",
                true,
            ),
            ("check_symbolic_code_is_copied(bytes32,bytes32)", false),
            (
                "check_a_symbolic_delegation_version_is_checked(bytes1)",
                true,
            ),
            ("check_a_zero_version_is_accepted(bytes1)", false),
            ("check_a_symbolic_address_gets_the_code(address)", true),
            ("check_a_symbolic_address_may_be_any(address)", false),
            ("check_a_stored_symbolic_address_may_be_any(address)", false),
        ],
    );
    let test = "check_a_long_symbolic_delegation_is_refused(bytes1)";
    assert_eq!(
        verdict(&results, test),
        &Verdict::RevertAll { limits: Vec::new() },
        "{test}"
    );
}

#[test]
fn isolate_mode_is_the_tests_setting() {
    let results = run_fixture("basic", "IsolateModeTest");
    expect_verdicts(
        &results,
        &[
            ("check_it_is_on()", true),
            ("check_set_up_sees_it_on()", true),
            ("check_a_test_turns_it_off()", true),
        ],
    );
    let results = run_fixture("basic", "IsolateModeOffTest");
    expect_verdicts(
        &results,
        &[
            ("check_it_is_on()", false),
            ("check_set_up_sees_it_on()", false),
            ("check_a_test_turns_it_off()", true),
        ],
    );
}

#[test]
fn set_block_hashes_follow_forge() {
    // forge gives the same verdicts with isolation on and off.
    for contract in ["SetBlockhashTest", "SetBlockhashUnisolatedTest"] {
        let results = run_fixture("basic", contract);
        expect_verdicts(
            &results,
            &[
                ("check_a_set_hash_is_read()", true),
                ("check_an_unset_hash_is_the_default()", true),
                ("check_the_current_block_reads_zero()", true),
                ("check_a_block_too_old_reads_zero()", true),
                ("check_the_history_contract_gets_it()", true),
                ("check_the_history_window_is_longer()", true),
                ("check_a_roll_keeps_it()", true),
                ("check_a_roll_writes_it_to_the_history()", true),
                ("check_a_failed_frame_keeps_the_hash()", true),
                ("check_a_failed_frame_undoes_the_history()", true),
                ("check_a_symbolic_hash(bytes32)", true),
                ("check_a_symbolic_hash_decides_a_failure(bytes32)", false),
                ("check_the_history_holds_a_symbolic_hash(bytes32)", false),
                ("check_a_roll_writes_a_symbolic_hash(bytes32)", false),
                ("check_a_symbolic_number_finds_it(uint256)", true),
                ("check_a_symbolic_number_decides_a_failure(uint256)", false),
            ],
        );
        // forge's errors revert the test.
        for test in [
            "check_a_later_block_is_rejected()",
            "check_a_number_past_64_bits_is_rejected()",
        ] {
            assert_eq!(
                verdict(&results, test),
                &Verdict::RevertAll { limits: Vec::new() },
                "{test}"
            );
        }
    }
}

#[test]
fn expected_reverters_follow_forge() {
    let expected = [
        ("check_its_own_revert()", true),
        ("check_another_reverter_fails()", false),
        ("check_a_bubbled_revert_is_the_inner_ones()", true),
        ("check_a_bubbled_revert_is_not_the_outer_ones()", false),
        ("check_a_caught_revert_still_is_the_first()", true),
        ("check_a_caught_revert_hides_the_outer_one()", false),
        ("check_a_delegatecall_reverts_as_its_caller()", true),
        ("check_a_delegatecall_is_not_its_code()", false),
        ("check_data_and_reverter()", true),
        ("check_the_data_still_counts()", false),
        ("check_a_selector_and_reverter()", false),
        ("check_a_partial_selector_and_reverter()", true),
        ("check_any_failure_names_the_reverter()", true),
        ("check_a_caught_failure_comes_first()", false),
        ("check_an_unpaid_call_comes_first()", false),
        ("check_a_create_reverts_as_the_created()", true),
        ("check_a_create_is_not_its_factory()", false),
        ("check_no_revert_fails()", false),
        ("check_a_symbolic_reverter(address)", false),
        ("check_the_reverter_on_one_side(bool)", false),
    ];
    // forge gives the same verdicts with isolation on and off.
    for contract in [
        "ExpectRevertReverterTest",
        "ExpectRevertReverterUnisolatedTest",
    ] {
        let results = run_fixture("basic", contract);
        expect_verdicts(&results, &expected);
    }
}

#[test]
fn expected_creates_follow_forge() {
    let expected = [
        ("check_a_create_meets_it()", true),
        ("check_a_missing_create_fails()", false),
        ("check_another_deployer_fails()", false),
        ("check_a_create_is_no_create2()", false),
        ("check_a_create2_meets_it()", true),
        ("check_a_create2_is_no_create()", false),
        ("check_a_nested_create_has_its_deployer()", true),
        ("check_an_earlier_create_does_not_count()", false),
        ("check_two_expectations_need_two_creates()", false),
        ("check_two_creates_meet_two()", true),
        ("check_a_prank_is_the_deployer()", true),
        ("check_a_pranked_create_is_not_the_test()", false),
        ("check_a_failed_create_has_no_code()", false),
        ("check_a_rejected_create_has_no_code()", false),
        ("check_empty_code_meets_it()", true),
        ("check_deploy_code_is_a_create()", true),
        ("check_salted_deploy_code_is_a_create2()", true),
        ("check_a_create_in_a_reverted_call_counts()", true),
        ("check_a_symbolic_deployer(address)", false),
        ("check_a_create_on_one_side(bool)", false),
        ("check_a_met_create_leaves_the_assert(uint256)", false),
    ];
    // forge gives the same verdicts with isolation on and off.
    for contract in ["ExpectCreateTest", "ExpectCreateUnisolatedTest"] {
        let results = run_fixture("basic", contract);
        expect_verdicts(&results, &expected);
    }
}

#[test]
fn mock_functions_follow_forge_with_and_without_isolation() {
    let expected = [
        (
            "check_the_target_runs_with_the_callee_storage(uint128)",
            true,
        ),
        ("check_a_redirect_decides_a_failure(uint128)", false),
        ("check_whole_data_comes_before_the_selector(uint128)", true),
        (
            "check_whole_data_matches_only_itself(uint128,uint128)",
            false,
        ),
        ("check_a_new_target_replaces_the_old()", true),
        ("check_expected_calls_and_mocks_see_the_target()", true),
        ("check_clearing_mocked_calls_keeps_it()", true),
    ];
    // forge 1.9 redirects inside an isolated call's transaction too.
    for contract in ["MockFunctionTest", "MockFunctionIsolatedTest"] {
        let results = run_fixture("basic", contract);
        expect_verdicts(&results, &expected);
    }
}

#[test]
fn mock_calls_follow_forge() {
    let results = run_fixture("basic", "MockCallTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_mock_answers_with_symbolic_data(uint256)", true),
            (
                "check_a_mock_matches_its_input_only(uint256,uint256)",
                false,
            ),
            ("check_the_longest_match_wins(uint256)", true),
            ("check_a_value_mock_needs_its_value(uint256)", true),
            ("check_a_mocked_revert_reverts()", true),
            ("check_mocks_answer_in_turn_until_cleared()", true),
            ("check_a_new_mock_replaces_the_old()", true),
            ("check_a_delegatecall_is_mocked_unless_a_value_is()", true),
            ("check_a_mocked_call_spends_the_prank()", true),
            ("check_a_mock_is_for_its_callee(address)", false),
            ("check_a_value_mock_comes_before_one_without()", true),
            ("check_the_longest_match_decides_a_failure(uint256)", false),
            ("check_the_second_answer_decides_a_failure(bool)", false),
            ("check_a_mock_gives_code(uint256)", false),
        ],
    );
}

#[test]
fn expected_calls_follow_forge() {
    let results = run_fixture("basic", "ExpectCallTest");
    expect_verdicts(
        &results,
        &[
            ("check_an_expected_call_is_made(uint256)", true),
            (
                "check_an_expected_call_needs_its_data(uint256,uint256)",
                false,
            ),
            ("check_a_selector_matches_any_arguments(uint256)", true),
            ("check_a_count_is_exact(uint8)", false),
            ("check_expectations_add_up(bool)", false),
            ("check_an_expected_value(bool)", false),
            ("check_reverted_static_and_mocked_calls_count()", true),
            ("check_a_zero_count_forbids_the_call(uint256)", false),
            ("check_an_expectation_is_for_its_callee(address)", false),
            ("check_a_reverting_test_reports_its_revert(uint256)", true),
        ],
    );
    assert!(
        matches!(
            verdict(&results, "check_an_expected_gas_is_unsupported()"),
            Verdict::Stuck(_)
        ),
        "{results:?}"
    );
}

#[test]
fn assume_no_revert_follows_forge() {
    let results = run_fixture("basic", "AssumeNoRevertTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_a_revert_out_of_the_test_is_assumed_away(uint256)",
                true,
            ),
            ("check_a_caught_revert_still_fails(uint256)", false),
            ("check_the_caught_data_is_forges_marker(uint256)", true),
            ("check_an_unfiltered_revert_keeps_its_data(uint256)", false),
            ("check_any_filter_may_match(uint256)", true),
            ("check_a_filter_names_its_reverter(uint256)", false),
            ("check_the_reverter_is_the_first_to_revert(uint256)", true),
            ("check_an_invalid_opcode_spends_the_assumption()", true),
            ("check_a_filter_on_a_later_reverter_fails(uint256)", false),
            ("check_the_marker_decides_a_failure(uint256)", false),
        ],
    );
    let test = "check_every_input_assumed_away(uint256)";
    assert_eq!(
        verdict(&results, test),
        &Verdict::Vacuous { limits: Vec::new() },
        "{test}"
    );
}

#[test]
fn rejected_code_is_never_the_data() {
    // forge gives the same verdicts with isolation on and off.
    for contract in ["RejectedCodeTest", "RejectedCodeUnisolatedTest"] {
        let results = run_fixture("basic", contract);
        expect_verdicts(
            &results,
            &[
                ("check_create(bool)", false),
                ("check_create_after_a_mocked_call(bool)", false),
            ],
        );
    }
}

#[test]
fn named_call_gas_runs_precompiles_out_and_bounds_code() {
    let results = run_fixture("basic", "CallGasTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_precompile_runs_out_of_the_gas_it_names()", true),
            ("check_a_symbolic_gas_splits(uint256)", false),
            ("check_value_brings_a_stipend()", true),
            (
                "check_ecrecover_costs_3000(bytes32,uint8,bytes32,bytes32,uint256)",
                false,
            ),
            ("check_ecrecover_needs_exactly_3000()", true),
            ("check_all_the_gas_left_needs_no_assumption()", true),
        ],
    );
    let test = "check_a_transfer_to_ecrecover_runs_out()";
    assert_eq!(
        verdict(&results, test),
        &Verdict::RevertAll { limits: Vec::new() },
        "{test}"
    );
    let test = "check_a_transfer_to_a_costly_receiver()";
    assert!(
        matches!(
            verdict(&results, test),
            Verdict::ReplayMismatch { reason, .. }
                if reason.contains("code runs out of gas in the replay")
                    && reason.contains("then the replay doesn't fail the test")
        ),
        "{test}: {:?}",
        verdict(&results, test)
    );
    for test in [
        "check_code_is_assumed_to_get_enough()",
        "check_a_symbolic_input_leaves_the_cost_open(bytes32)",
    ] {
        assert!(
            matches!(
                verdict(&results, test),
                Verdict::Bounded { limits, .. }
                    if matches!(limits.as_slice(), [Limit::CallGas(_)])
            ),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    let results = run_fixture("basic", "CallGasInvariantTest");
    let test = "invariant_holds()";
    assert!(
        matches!(
            verdict(&results, test),
            Verdict::Bounded { limits, .. }
                if limits.iter().any(|limit| matches!(limit, Limit::CallGas(_)))
        ),
        "{test}: {:?}",
        verdict(&results, test)
    );
}

#[test]
fn deploy_code_reads_artifact_files() {
    // Creation code of a contract that answers 42, in the shapes solc, Truffle and solc's
    // combined JSON give it.
    let code = "600a600c600039600a6000f3602a60005260206000f3";
    let files = tmp_dir().join("DeployJsonTest/artifacts-files");
    std::fs::create_dir_all(&files).unwrap();
    for (name, json) in [
        (
            "Solc.json",
            format!(r#"{{"abi":[],"evm":{{"bytecode":{{"object":"{code}"}}}}}}"#),
        ),
        (
            "Truffle.json",
            format!(r#"{{"abi":[],"bytecode":"0x{code}"}}"#),
        ),
        ("Combined.json", format!(r#"{{"bin":"{code}"}}"#)),
    ] {
        std::fs::write(files.join(name), json).unwrap();
    }
    let results = run_fixture("basic", "DeployJsonTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_relative_path(uint256)", true),
            ("check_a_plain_path()", true),
            ("check_other_compilers_files()", true),
            ("check_the_wrong_code(uint256)", false),
        ],
    );
    // forge reverts where the file is missing; the engine can't tell a missing artifact
    // from one it failed to find, so the path is stuck.
    let Verdict::Stuck(stuck) = verdict(&results, "check_a_missing_file()") else {
        panic!("{results:?}");
    };
    assert!(
        stuck
            .iter()
            .all(|at| matches!(&at.reason, StuckReason::MissingArtifact(name) if name.ends_with("Nope.json"))),
        "{stuck:?}"
    );
}

#[test]
fn storage_hooks_follow_forge() {
    // forge gives the same verdicts with isolation on and off.
    for contract in ["StorageHooksTest", "StorageHooksUnisolatedTest"] {
        let results = run_fixture("basic", contract);
        expect_verdicts(
            &results,
            &[
                ("check_a_store_calls_back(uint256)", true),
                ("check_a_load_calls_back(uint256)", true),
                ("check_each_store_calls_back(uint256,uint256)", true),
                ("check_a_delegatecall_hooks_the_proxy(uint256)", true),
                (
                    "check_the_callback_sees_the_old_value(address,uint256,uint256)",
                    true,
                ),
                (
                    "check_a_wrong_old_value_fails(address,uint256,uint256)",
                    false,
                ),
                ("check_a_revert_undoes_the_callback(uint256)", true),
                ("check_a_failed_callback_fails_the_store(uint256)", true),
                ("check_the_callbacks_revert_data_reaches_the_caller()", true),
                ("check_a_callback_reverting_on_one_value(uint256)", true),
                (
                    "check_a_callback_reverting_on_one_value_fails(uint256)",
                    false,
                ),
                ("check_no_hook_runs_in_a_callback(uint256)", true),
                ("check_a_callback_writes_under_a_staticcall()", true),
                ("check_a_registration_survives_a_revert(uint256)", true),
                ("check_a_constructor_store_calls_back(uint256)", true),
                ("check_a_callback_skips_mocks(uint256)", true),
                ("check_a_callback_keeps_the_return_data(uint256)", true),
            ],
        );
    }
}

#[test]
fn records_follow_forge() {
    let results = run_fixture("basic", "RecordsTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_a_reverted_calls_logs_are_taken_back(uint256,uint256)",
                true,
            ),
            ("check_getting_logs_starts_recording(uint256)", true),
            ("check_logs_as_json()", true),
            ("check_symbolic_logs_as_json(uint256)", true),
            ("check_a_store_is_a_read_and_a_write(bytes32,bytes32)", true),
            (
                "check_a_reverted_store_stays_recorded(bytes32,bytes32)",
                true,
            ),
            ("check_stopping_keeps_what_was_recorded(bytes32)", true),
            ("check_a_symbolic_target(address,bytes32)", true),
            ("check_a_reverted_log_is_taken_back(uint256)", true),
        ],
    );
}

#[test]
fn computed_create_addresses_follow_forge() {
    let results = run_fixture("basic", "ComputeCreateTest");
    expect_verdicts(
        &results,
        &[
            ("check_known_create_addresses()", true),
            ("check_known_create2_addresses()", true),
            ("check_the_next_create_lands_where_predicted()", true),
            ("check_a_create2_lands_where_predicted(bytes32)", true),
            (
                "check_a_symbolic_deployer_predicts_its_create2(bytes32,address)",
                true,
            ),
            ("check_a_nonce_past_64_bits_reverts()", true),
            ("check_a_symbolic_nonce_gives_one_address(uint32)", true),
            ("check_a_symbolic_nonce_reverts_past_64_bits(uint256)", true),
            ("check_the_wrong_nonce_fails()", false),
        ],
    );
}

#[test]
fn a_deploy_code_under_expect_revert_follows_forge() {
    let results = run_fixture("basic", "DeployCodeExpectRevertTest");
    expect_verdicts(
        &results,
        &[
            ("check_reverting_deploy_returns_address_one()", true),
            ("check_reverting_deploy_with_reason()", true),
            ("check_caught_reverting_deploy_succeeds()", true),
            ("check_succeeding_deploy_then_reverting_call_fails()", false),
            ("check_reverting_deploy_wrong_reason_fails()", false),
            ("check_succeeding_deploy_then_nothing_fails()", false),
            ("check_a_nonzero_argument_fails(uint256)", false),
            ("check_a_direct_revert_fails()", false),
            ("check_a_helper_meets_it_fails()", false),
        ],
    );
}

#[test]
fn clones_and_copies_follow_forge() {
    let results = run_fixture("basic", "CloneCopyTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_clone_copies_code_balance_and_nonce()", true),
            ("check_a_clone_copies_only_loaded_slots()", true),
            ("check_a_clone_copies_a_value_written_now()", true),
            ("check_a_clone_copies_a_symbolic_value(uint256)", true),
            ("check_a_clone_keeps_the_targets_other_slots()", true),
            ("check_a_clone_of_no_code_clears_the_targets()", true),
            ("check_a_clone_to_a_symbolic_target(address)", true),
            ("check_a_copy_copies_only_loaded_slots()", true),
            ("check_a_copy_moves_no_balance_or_code()", true),
            ("check_a_copy_keeps_the_targets_other_slots()", true),
            ("check_a_copy_onto_arbitrary_storage_reverts()", true),
            ("check_a_copy_reads_the_sources_values()", true),
            ("check_a_copy_has_values_loaded_before_it()", true),
            ("check_a_copy_at_a_symbolic_slot(uint256)", true),
            ("check_a_store_at_a_copy_stays()", true),
            ("check_a_copy_overwrites_a_store_at_its_source()", true),
            ("check_a_clone_of_unloaded_slots_fails()", false),
            ("check_a_copied_value_can_be_one_fails()", false),
        ],
    );
    let test = "check_a_copy_read_after_a_generated_one_stuck(uint256)";
    let Verdict::Stuck(stuck) = verdict(&results, test) else {
        panic!("{test} is stuck: {:?}", verdict(&results, test));
    };
    assert!(
        stuck
            .iter()
            .all(|at| at.reason == StuckReason::CopyArbitraryStorage),
        "{test}: {stuck:?}"
    );
}

#[test]
fn checked_quotients_cancel_as_forge_symbolic() {
    let results = run_fixture("basic", "QuotientCancelTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_product_by_a_constant_cancels(uint256)", true),
            ("check_a_product_by_a_factor_cancels(uint256,uint256)", true),
            (
                "check_a_rounded_up_product_divides_back(uint256,uint256)",
                true,
            ),
            ("check_an_unchecked_product_wraps_fails(uint256)", false),
            (
                "check_a_rate_below_the_rounding_error_fails(uint256,uint256)",
                false,
            ),
            (
                "check_a_rescaled_divisor_cancels(uint256,uint256,uint256)",
                true,
            ),
            (
                "check_a_rescaled_down_divisor_cancels(uint256,uint256,uint256)",
                true,
            ),
            ("check_a_product_scaled_down_divides(uint256)", true),
            (
                "check_an_unchecked_rescaled_product_wraps_fails(uint256)",
                false,
            ),
        ],
    );
}

/// Solar's checked `int256` product and solmate's `wadMul` test overflow dividing by different
/// factors; the signed product law reads both as one high word test, so the guarded pair
/// is proved equal and the unguarded one fails at `-1 * MIN`.
#[test]
fn signed_product_checks_by_either_factor_agree() {
    let results = run_fixture("basic", "SignedProductCheckTest");
    expect_verdicts(
        &results,
        &[
            ("check_solar_matches_the_guarded_check(int256,int256)", true),
            (
                "check_solar_matches_the_unguarded_check_fails(int256,int256)",
                false,
            ),
        ],
    );
}

/// Uniswap's `mulDiv` followed by a test of `mulmod(x, y, d)`. Replacing the remainder by 0 in
/// the finished quotient on the exact side hid what it computes, and no solver sees through
/// its Newton steps. solc's and Solar's code spell the test differently.
#[test]
fn a_full_precision_quotient_rounds_the_same_under_solc_and_solar() {
    for (into, args) in [
        ("mul_div_solc", [].as_slice()),
        ("mul_div_solar", &["--use", "solar"]),
    ] {
        let index = build_with("mul_div", into, args);
        let built = tmp_dir()
            .join(into)
            .join("out/MulDivRounding.t.sol/MulDivRoundingTest.json");
        let built = std::fs::read_to_string(built).unwrap();
        assert_eq!(built.contains("solar"), !args.is_empty(), "{into}");
        let test = (index.artifacts().iter())
            .find(|artifact| artifact.name == "MulDivRoundingTest")
            .unwrap();
        let results =
            run_contract(&mut ExprPool::new(), &index, test, &Options::default()).unwrap();
        expect_verdicts(
            &results,
            &[
                (
                    "check_rounding_up_adds_one_unless_exact(uint256,uint256,uint256)",
                    true,
                ),
                (
                    "check_rounding_up_always_adds_one_fails(uint256,uint256,uint256)",
                    false,
                ),
            ],
        );
    }
}

/// Negative `int24` quotients times their divisor: the integer lifting multiplies their
/// magnitudes, where no solver finished on the wrapped words of Uniswap V3's `compress`.
#[test]
fn rounded_ticks_multiply_back_within_a_spacing() {
    let results = run_fixture("basic", "TickRoundingTest");
    expect_verdicts(
        &results,
        &[
            ("check_compress_rounds_down(int24,int24)", true),
            ("check_compress_is_within_one_spacing(int24,int24)", true),
            ("check_division_rounds_down_fails(int24,int24)", false),
        ],
    );
}

#[test]
fn ratios_order_their_terms_and_bound_a_share() {
    let results = run_fixture("basic", "RatioOrderTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_a_ratio_below_one_orders_its_terms(uint80,uint80)",
                true,
            ),
            (
                "check_a_window_below_one_orders_its_terms(uint80,uint80)",
                true,
            ),
            (
                "check_a_gain_is_at_most_the_seized_collateral(uint80,uint80,uint80)",
                true,
            ),
            (
                "check_a_gain_beyond_the_total_deposit_fails(uint80,uint80,uint80)",
                false,
            ),
        ],
    );
}

#[test]
fn a_rounded_balance_stored_back_cancels_as_forge_symbolic() {
    let results = run_fixture("basic", "QuotientStorageTest");
    expect_verdicts(
        &results,
        &[("check_a_rounded_balance_stored_back_cancels(address)", true)],
    );
}

#[test]
fn kontrol_cheats_follow_its_docs() {
    let results = run_fixture("basic", "KevmCheatsTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_fresh_uint_fits_its_bytes()", true),
            ("check_a_fresh_uint_can_fill_its_bytes_fails()", false),
            ("check_a_named_fresh_uint_fits_its_bytes()", true),
            ("check_a_fresh_uint_of_symbolic_bytes_fits(uint8)", true),
            (
                "check_a_fresh_uint_of_symbolic_bytes_can_fill_them_fails(uint8)",
                false,
            ),
            ("check_a_fresh_bool_is_a_bit()", true),
            ("check_a_fresh_bool_can_be_one_fails()", false),
            (
                "check_a_fresh_address_is_neither_the_test_nor_the_cheats()",
                true,
            ),
            ("check_a_fresh_address_can_be_another_fails()", false),
            ("check_fresh_bytes_have_their_size()", true),
            ("check_fresh_bytes_can_hold_anything_fails()", false),
            ("check_symbolic_storage_forgets_a_store_fails()", false),
            ("check_symbolic_storage_again_starts_afresh_fails()", false),
            ("check_symbolic_storage_reads_consistently()", true),
        ],
    );
    let test = "check_a_fresh_uint_of_no_bytes_stuck()";
    let Verdict::Stuck(stuck) = verdict(&results, test) else {
        panic!("{test} is stuck: {:?}", verdict(&results, test));
    };
    assert!(
        stuck
            .iter()
            .all(|at| at.reason == StuckReason::InvalidCheatArgument),
        "{test}: {stuck:?}"
    );
}

#[test]
fn pranks_on_delegatecalls_follow_forge() {
    let results = run_fixture("basic", "PrankDelegateTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_a_delegatecall_runs_in_the_pranked_account(uint256)",
                true,
            ),
            ("check_address_this_is_the_pranked_account()", true),
            ("check_a_delegate_prank_sets_the_origin()", true),
            ("check_a_delegatecall_spends_a_delegate_prank()", true),
            ("check_a_delegate_prank_pranks_a_call()", true),
            ("check_a_delegatecall_ends_a_plain_prank()", true),
            ("check_a_lasting_delegate_prank_lasts()", true),
            ("check_an_eoa_cannot_be_delegate_pranked(address)", true),
            ("check_an_unused_prank_cannot_be_replaced()", true),
            ("check_a_lasting_prank_refuses_a_single_one()", true),
            ("check_the_wallet_keeps_its_value_fails(uint256)", false),
        ],
    );
}

#[test]
fn mapping_hooks_follow_forge() {
    let results = run_fixture("basic", "MappingHooksTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_a_mapping_store_calls_back(uint256,uint256,uint256)",
                true,
            ),
            (
                "check_a_nested_store_resolves_to_its_root(uint256,uint256)",
                true,
            ),
            (
                "check_a_hash_from_an_earlier_call_counts(uint256,uint256)",
                true,
            ),
            ("check_a_constant_equal_to_a_hash_counts(uint256)", true),
            (
                "check_an_equal_hash_from_another_account_counts(uint256,uint256,uint256)",
                true,
            ),
            (
                "check_another_accounts_hash_does_not_count(uint256,uint256)",
                true,
            ),
            (
                "check_offsets_and_packed_hashes_do_not_count(uint256,uint256)",
                true,
            ),
            (
                "check_registering_forgets_earlier_hashes(uint256,uint256)",
                true,
            ),
            (
                "check_a_delegatecall_hashes_for_the_proxy(uint256,uint256)",
                true,
            ),
            ("check_raw_and_mapping_hooks_conflict()", true),
            (
                "check_reverts_undo_and_failing_callbacks_fail(uint256,uint256)",
                true,
            ),
            (
                "check_a_symbolic_hash_size_fails(uint256,uint256,uint256)",
                false,
            ),
        ],
    );
}

#[test]
fn bare_array_lengths_go_in_order_as_in_forge() {
    let results = run_fixture("basic", "PositionalLengthsTest");
    // Bounded, as with named lengths: they pass at the lengths given.
    for (test, lengths) in [
        ("check_one_length(uint256[])", vec![("values", vec![3])]),
        (
            "check_lengths_in_order(bytes,uint256[])",
            vec![("first", vec![4]), ("second", vec![2])],
        ),
        (
            "check_a_name_comes_first(uint256[],uint256[])",
            vec![("named", vec![1]), ("other", vec![7])],
        ),
    ] {
        let expected: Vec<Limit> = lengths
            .into_iter()
            .map(|(name, sizes)| Limit::Lengths(name.to_owned(), sizes))
            .collect();
        assert!(
            matches!(verdict(&results, test), Verdict::Bounded { limits, .. } if *limits == expected),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_the_length_fails(uint256[])"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
    let Verdict::Error(reason) = verdict(&results, "check_too_many_lengths(uint256[])") else {
        panic!("{results:?}");
    };
    assert!(reason.contains("gives 2 lengths in order"), "{reason}");
}

#[test]
fn forge_invariant_delays_move_the_chain_on() {
    // An invariant that holds is bounded by the depth searched.
    let expect = |results: &[TestResult], cases: &[(&str, bool)]| {
        for &(test, holds) in cases {
            let verdict = verdict(results, test);
            let ok = if holds {
                matches!(verdict, Verdict::Bounded { limits, .. } if *limits == [Limit::Depth(1)])
            } else {
                matches!(verdict, Verdict::Fail { .. })
            };
            assert!(ok, "{test}: {verdict:?}");
        }
    };
    let delays = ouroboros_forge::chimera::Delays::forge(Some(100), Some(10));
    let options = Options {
        delays,
        invariant_depth: 1,
        ..Options::default()
    };
    let results = run_fixture_with(
        "basic",
        "InvariantDelaysTest",
        "forge_invariant_delays_move_the_chain_on",
        &options,
    );
    expect(
        &results,
        &[
            ("invariant_time_stays()", false),
            ("invariant_blocks_stay()", false),
            ("invariant_time_moves_forward()", true),
            ("invariant_each_delay_is_below_its_maximum()", false),
            ("invariant_the_longest_delay_is_reached()", false),
            ("invariant_time_moves_with_blocks()", false),
            ("invariant_blocks_trail_time()", false),
            ("invariant_a_call_moves_time()", false),
            ("invariant_a_delay_writes_no_history()", true),
            ("invariant_the_history_fills_with_the_blocks()", false),
            ("invariant_within_a_week()", false),
            ("invariant_a_week_is_reached()", false),
            ("invariant_blocks_move_with_time()", false),
        ],
    );
    // The fuzzers' default.
    let options = Options {
        delays: Some(ouroboros_forge::chimera::Delays::FUZZERS),
        invariant_depth: 1,
        ..Options::default()
    };
    let results = run_fixture_with(
        "basic",
        "InvariantDelaysTest",
        "forge_invariant_delays_fuzzers",
        &options,
    );
    expect(
        &results,
        &[
            ("invariant_time_stays()", false),
            ("invariant_blocks_stay()", false),
            ("invariant_time_moves_forward()", true),
            ("invariant_within_a_week()", false),
            ("invariant_a_week_is_reached()", false),
            ("invariant_time_moves_with_blocks()", true),
            ("invariant_blocks_move_with_time()", true),
            ("invariant_blocks_trail_time()", true),
            ("invariant_a_call_moves_time()", false),
            ("invariant_a_delay_writes_no_history()", true),
            ("invariant_the_history_fills_with_the_blocks()", false),
        ],
    );
    // No delays: the chain stays where it is.
    let options = Options {
        invariant_depth: 1,
        ..Options::default()
    };
    let results = run_fixture_with(
        "basic",
        "InvariantDelaysTest",
        "forge_invariant_delays_default",
        &options,
    );
    expect(
        &results,
        &[
            ("invariant_time_stays()", true),
            ("invariant_blocks_stay()", true),
            ("invariant_time_moves_forward()", true),
            ("invariant_each_delay_is_below_its_maximum()", true),
            ("invariant_time_moves_with_blocks()", true),
            ("invariant_the_longest_delay_is_reached()", true),
            ("invariant_blocks_trail_time()", true),
            ("invariant_a_call_moves_time()", false),
            ("invariant_a_delay_writes_no_history()", true),
            ("invariant_the_history_fills_with_the_blocks()", true),
            ("invariant_within_a_week()", true),
            ("invariant_blocks_move_with_time()", true),
        ],
    );
}

/// With no maximum on delays, a state the delays alone moved is at the same times however
/// many calls moved it, so one that differs from a kept state only in its clock is that
/// state. One whose storage keeps the time is not: after it, a later call can be a week
/// past the stamp, which the stamped state never is. Nor is one whose clock a call argument
/// moved too: it reaches times before the start, which no delay does.
#[test]
fn states_that_differ_only_in_their_clock_are_one_state() {
    let options = Options {
        delays: Some(ouroboros_forge::chimera::Delays::FUZZERS),
        invariant_depth: 4,
        ..Options::default()
    };
    let results = run_fixture_with("basic", "FreeClockTest", "free_clock", &options);
    let result = results
        .iter()
        .find(|result| result.signature == "invariant_on_or_off()")
        .unwrap();
    assert!(
        matches!(result.verdict, Verdict::Pass { .. }),
        "{results:?}"
    );
    // setUp's state, then on and off after a delay; every later call leaves one of those.
    assert_eq!(result.states, [1, 2, 0, 0, 0], "{results:?}");
    assert_eq!(result.uncapped, Some((604_800, 60_480)));
    let options = Options {
        invariant_depth: 2,
        ..options
    };
    let results = run_fixture_with("basic", "StampedClockTest", "stamped_clock", &options);
    let stamped = verdict(&results, "invariant_stamped_within_a_week()");
    assert!(matches!(stamped, Verdict::Fail { .. }), "{stamped:?}");
    let results = run_fixture_with("basic", "JumpedClockTest", "jumped_clock", &options);
    let jumped = verdict(&results, "invariant_never_early()");
    assert!(matches!(jumped, Verdict::Fail { .. }), "{jumped:?}");
}

#[test]
fn forge_delays_are_below_each_maximum_set() {
    // A project that sets neither gets the fuzzers' default; one that sets both to 0, none.
    assert_eq!(Delays::of_project(None, None), Some(Delays::FUZZERS));
    assert_eq!(Delays::of_project(Some(0), Some(0)), None);
    assert_eq!(
        Delays::of_project(Some(100), None),
        Delays::forge(Some(100), None)
    );
    assert_eq!(Delays::forge(None, None), None);
    assert_eq!(Delays::forge(Some(0), Some(1)), None);
    assert_eq!(
        Delays::forge(Some(100), None),
        Some(Delays {
            time: 99,
            blocks: 0,
            link: DelayLink::Independent
        })
    );
}

#[test]
fn an_invariant_says_when_its_senders_are_the_defaults() {
    let options = Options {
        invariant_depth: 1,
        ..Options::default()
    };
    let named_none = run_fixture_with(
        "basic",
        "InvariantDelaysTest",
        "an_invariant_says_when_its_senders_are_the_defaults",
        &options,
    );
    assert!(
        !named_none.is_empty() && named_none.iter().all(|result| result.default_senders),
        "{named_none:?}"
    );
    let named = run_fixture("basic", "AddressPoolTest");
    assert!(
        named.iter().any(|result| !result.states.is_empty())
            && named.iter().all(|result| !result.default_senders),
        "{named:?}"
    );
}

/// Delays are never capped: forge's `max_time_delay` doesn't stop a week from passing, and the
/// invariant's line says which configured cap was ignored.
#[test]
fn invariants_ignore_forges_delay_cap_and_say_so() {
    let args = [
        "--contract",
        "InvariantDelaysTest",
        "--invariant-depth",
        "1",
        "--match-test",
        "invariant_a_week_is_reached",
    ];
    let (code, stdout, stderr) = ouroboros_with_env(
        "delays_cli_forge",
        &args,
        &[("FOUNDRY_INVARIANT_MAX_TIME_DELAY", "100")],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("[FAIL] invariant_a_week_is_reached()"),
        "{stdout}"
    );
    assert!(
        stdout.contains("\n  delays not capped: the configuration allowed at most 99 s"),
        "{stdout}"
    );
}

/// The project's `code_size_limit` and `memory_limit`, from `forge config`, bound the engine
/// and the replay as they bound forge: under each, the `_fails` test FAILs, which needs the
/// replay to agree, and the rest PASS. Without them, forge's defaults give the opposite
/// verdicts but for `_either`'s.
#[test]
fn the_projects_code_size_and_memory_limits_apply() {
    for (contract, var, value, tests) in [
        (
            "ProjectCodeLimitTest",
            "FOUNDRY_CODE_SIZE_LIMIT",
            "24576",
            [
                ("check_code_at_the_limit_either()", "PASS", "PASS"),
                ("check_code_past_the_limit_is_rejected()", "PASS", "FAIL"),
                ("check_code_past_the_limit_fails()", "FAIL", "PASS"),
            ],
        ),
        (
            "ProjectMemoryLimitTest",
            "FOUNDRY_MEMORY_LIMIT",
            "4096",
            [
                ("check_memory_at_the_limit_either()", "PASS", "PASS"),
                ("check_memory_past_the_limit_halts()", "PASS", "FAIL"),
                ("check_memory_past_the_limit_fails()", "FAIL", "PASS"),
            ],
        ),
    ] {
        let args = ["--contract", contract, "--no-status"];
        let dir = format!("project_limits_{var}");
        let (code, limited, stderr) = ouroboros_with_env(&dir, &args, &[(var, value)]);
        assert_eq!(code, Some(1), "{limited}{stderr}");
        let (code, unlimited, stderr) = ouroboros_with_env(&dir, &args, &[]);
        assert_eq!(code, Some(1), "{unlimited}{stderr}");
        for (test, under_limit, by_default) in tests {
            assert!(
                limited.contains(&format!("[{under_limit}] {test}")),
                "{limited}"
            );
            assert!(
                unlimited.contains(&format!("[{by_default}] {test}")),
                "{unlimited}"
            );
        }
    }
}

/// afterInvariant runs on the states exactly the invariant's depth of calls reach, a
/// reverted call among them, as forge runs it once a run has made all its calls: each
/// verdict here is concrete forge's at that `invariant.depth`.
#[test]
fn after_invariant_runs_after_exactly_the_depth_of_calls() {
    for depth in 1..=4 {
        let options = Options {
            invariant_depth: depth,
            ..Options::default()
        };
        for (contract, fails) in [
            ("AfterInvariantToggleTest", depth % 2 == 1),
            ("AfterInvariantRevertTest", true),
        ] {
            let results = run_fixture_with("basic", contract, "after_invariant_depth", &options);
            let verdict = verdict(&results, "invariant_true()");
            let failed = matches!(verdict, Verdict::Fail { .. });
            let held = matches!(verdict, Verdict::Pass { .. } | Verdict::Bounded { .. });
            assert!(
                if fails { failed } else { held },
                "{contract} at depth {depth}: {verdict:?}"
            );
        }
    }
}

/// A `CALL` with a symbolic value inside a `STATICCALL` halts on every value but 0, as in
/// evm2, before the caller's balance is looked at: the verdicts are concrete forge's.
#[test]
fn a_call_with_value_halts_inside_a_static_call() {
    let results = run_fixture("basic", "StaticCallValueTest");
    for (test, fails) in [
        ("check_symbolic_value_holds(uint256)", false),
        ("check_value_one_holds()", false),
        ("check_symbolic_value_fails(uint256)", true),
    ] {
        let verdict = verdict(&results, test);
        let ok = if fails {
            matches!(verdict, Verdict::Fail { .. })
        } else {
            matches!(verdict, Verdict::Pass { .. })
        };
        assert!(ok, "{test}: {verdict:?}");
    }
}

/// The point evaluation precompile's checks before the proof, the versioned hash and that
/// `z` and `y` are field elements, decide a call with symbolic `z` or `y`: each test PASSes,
/// as in concrete forge, where an uninterpreted outcome left the solver free to have the
/// call succeed.
#[test]
fn point_evaluation_checks_its_hash_and_field_elements() {
    let results = run_fixture("basic", "PointEvaluationTest");
    for test in [
        "check_a_wrong_version_fails(bytes32)",
        "check_a_hash_not_of_the_commitment_fails(bytes32)",
        "check_a_field_element_past_the_modulus_fails(uint256,uint256)",
    ] {
        let verdict = verdict(&results, test);
        assert!(
            matches!(verdict, Verdict::Pass { .. }),
            "{test}: {verdict:?}"
        );
    }
}

/// forge's inline `symbolic.array_lengths` gives dynamic arguments their lengths in order,
/// as forge `--symbolic` reads it: the verdicts are forge's.
#[test]
fn inline_symbolic_array_lengths_apply_as_in_forge() {
    let results = run_fixture("basic", "InlineArrayLengthsTest");
    for (test, lengths) in [
        (
            "check_inline_lengths((uint256[],bytes))",
            vec![("payload.values", vec![2]), ("payload.note", vec![3])],
        ),
        (
            "check_the_contracts_lengths(uint256[])",
            vec![("values", vec![5])],
        ),
        (
            "check_the_profiles_lengths(uint256[])",
            vec![("values", vec![1])],
        ),
    ] {
        let expected: Vec<Limit> = lengths
            .into_iter()
            .map(|(name, sizes)| Limit::Lengths(name.to_owned(), sizes))
            .collect();
        let verdict = verdict(&results, test);
        assert!(
            matches!(verdict, Verdict::Bounded { limits, .. } if *limits == expected),
            "{test}: {verdict:?}"
        );
    }
    let options = Options {
        profile: "other".to_owned(),
        ..Options::default()
    };
    let results = run_fixture_with(
        "basic",
        "InlineArrayLengthsTest",
        "inline_symbolic_array_lengths_other",
        &options,
    );
    let verdict = verdict(&results, "check_the_profiles_lengths(uint256[])");
    assert!(matches!(verdict, Verdict::Fail { .. }), "{verdict:?}");
}

/// A `vm.assume` holds on the whole path, as in halmos and forge --symbolic: one whose
/// condition fails inside a call the test catches drops the path rather than reverting the
/// call (concrete forge's meaning), and the paths it allows are still explored.
#[test]
fn an_assume_in_a_caught_call_holds_on_the_whole_path() {
    let results = run_fixture("basic", "CaughtAssumeTest");
    for (test, fails) in [
        ("check_caught_assume_holds(uint256)", false),
        ("check_uncaught_assume_holds(uint256)", false),
        ("check_caught_assume_never_reverts(uint256)", false),
        (
            "check_caught_assume_keeps_the_paths_it_allows(uint256)",
            true,
        ),
    ] {
        let verdict = verdict(&results, test);
        let ok = if fails {
            matches!(verdict, Verdict::Fail { .. })
        } else {
            matches!(verdict, Verdict::Pass { .. })
        };
        assert!(ok, "{test}: {verdict:?}");
    }
}

/// A target call that reverts keeps the mock it set, as in forge, unless a `vm.assume`
/// rejected it: the verdicts are concrete forge's at depth 2. With sibling merging the
/// reverted call's state is held with its siblings and still replays as a reverting call,
/// and a passing sibling of it, merged apart from it, replays as passing.
#[test]
fn a_reverted_target_call_keeps_what_its_cheats_set() {
    for merge_siblings in [false, true] {
        for (contract, fails) in [
            ("RevertedMockKeptTest", true),
            ("RejectedMockDroppedTest", false),
            ("RevertedSiblingTest", true),
        ] {
            let options = Options {
                merge_siblings,
                ..Options::default()
            };
            let dir = format!("reverted_cheats_{contract}_{merge_siblings}");
            let results = run_fixture_with("basic", contract, &dir, &options);
            let verdict = verdict(&results, "invariant_not_broken()");
            let failed = matches!(verdict, Verdict::Fail { .. });
            let held = matches!(verdict, Verdict::Pass { .. } | Verdict::Bounded { .. });
            assert!(
                if fails { failed } else { held },
                "{contract}, merge {merge_siblings}: {verdict:?}"
            );
        }
    }
}

/// A target call that reverts drops the pranks it started, unlike forge: a handler that
/// reverts between `vm.startPrank` and `vm.stopPrank` leaves no prank for later calls.
/// With delays the reverted call's state differs from its parent's in the block too, so
/// it is kept, and a prank it kept would reach the next call.
#[test]
fn a_reverted_target_call_drops_its_pranks() {
    for (dir, delays) in [
        ("reverted_prank_no_delays", None),
        (
            "reverted_prank_fuzzer_delays",
            Some(ouroboros_forge::chimera::Delays::FUZZERS),
        ),
    ] {
        let options = Options {
            delays,
            ..Options::default()
        };
        let results = run_fixture_with("basic", "RevertedPrankDroppedTest", dir, &options);
        let verdict = verdict(&results, "invariant_not_broken()");
        assert!(
            matches!(verdict, Verdict::Pass { .. } | Verdict::Bounded { .. }),
            "{dir}: {verdict:?}"
        );
    }
}

#[test]
fn cheat_arguments_that_overrun_revert_as_forge() {
    let results = run_fixture("basic", "CheatOverrunTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_bare_selector_overruns()", true),
            ("check_a_missing_static_word_overruns()", true),
            ("check_an_offset_past_the_end_overruns()", true),
            ("check_an_array_longer_than_its_words_overruns()", true),
            ("check_bytes_past_the_end_overrun()", true),
            ("check_unpadded_bytes_decode()", true),
            ("check_trailing_bytes_decode()", true),
            ("check_an_incomplete_call_fails(bool)", false),
        ],
    );
}

#[test]
fn storage_slots_alias_where_real_keccak_lets_them() {
    let results = run_fixture("basic", "StorageAliasTest");
    for test in [
        "check_an_array_index_reaches_slot_zero(uint256,uint256)",
        "check_an_array_at_any_base_reaches_slot_zero(uint256,uint256,uint256)",
        "check_a_raw_slot_reaches_a_mapping_entry(uint256,uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Fail { .. }),
            "{test}: {:?}",
            verdict(&results, test)
        );
    }
    // An offset its own hash's input determines can't reach another id's slot.
    let test = "check_solady_ids_never_share_a_slot(uint256,uint256)";
    assert!(
        matches!(verdict(&results, test), Verdict::Pass { .. }),
        "{test}: {:?}",
        verdict(&results, test)
    );
}

/// A prank `setUp` left applies in the test, as in forge 1.9.0 (`PrankFromSetUp.t.sol`, whose
/// `test_` twins pass there).
#[test]
fn a_prank_set_up_left_applies_in_the_test_on_the_engine() {
    for contract in ["StartPrankFromSetUpTest", "PrankFromSetUpTest"] {
        let results = run_fixture("cheats", contract);
        assert!(
            matches!(verdict(&results, "check_carried()"), Verdict::Pass { .. }),
            "{contract}: {results:?}"
        );
    }
}

/// The access list and blob hash cheats (`EnvCheats.t.sol`, whose `test_` twins pass under
/// forge 1.10.1), and `BLOBHASH` at a symbolic index.
#[test]
fn the_access_list_and_blob_hash_cheats_pass_on_the_engine() {
    let results = run_fixture("cheats", "EnvCheatsTest");
    for test in [
        "check_access_lists()",
        "check_blob_hashes()",
        "check_blob_hash_at(uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
}

/// The `cheats` fixture's checks, which pass under forge 1.10.1 as its `test_` twins (the
/// concrete interpreter runs those in `setup_equality.rs`).
#[test]
fn the_cheat_fixture_passes_on_the_engine_as_on_forge() {
    let results = run_fixture("cheats", "CheatParityTest");
    // Not `failed_asserts`: the engine fails a test at any failing `assert*`, caught or not,
    // as it can't show symbolic values in forge's message.
    for name in [
        "asserts",
        "assumed_no_reverts",
        "block_cheats",
        "cheat_account_hashes",
        "clone_and_copy",
        "copy_keeps_other_slots",
        "create_addresses",
        "delegations",
        "deploy_codes",
        "expected_calls",
        "expected_emits",
        "expected_reverts",
        "load_and_deal_warm",
        "mocks",
        "nonces",
        "prank_delegate",
        "prank_in_flight",
        "prank_refusals",
        "prank_sender_and_origin",
        "prank_spending",
        "read_callers",
        "recorded_logs",
        "records",
        "roll_and_blockhash",
        "set_up_records",
        "sign",
        "snapshot_from_set_up",
        "snapshots",
    ] {
        assert!(
            matches!(
                verdict(&results, &format!("check_{name}()")),
                Verdict::Pass { .. }
            ),
            "{name}: {results:?}"
        );
    }
}

/// Foundry's word-XOR benchmark: the chain and the complement cycle hold, and the parity
/// that is off in bit 255 fails.
#[test]
fn checked_xor_tests_get_the_verdicts_their_comments_give() {
    let results = run_fixture("basic", "CheckedXorTest");
    for test in [
        "checkChain(uint256[8])",
        "checkComplementCycle(uint256,uint256,uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { .. }),
            "{test}: {results:?}"
        );
    }
    assert!(
        matches!(
            verdict(&results, "checkWrongHighBit(uint256,uint256,uint256)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

/// The constant sweep finds the one failing balance in a window too wide to enumerate,
/// with no query to a solver.
#[test]
fn a_constant_of_the_assumption_fails_the_square_with_no_solver() {
    let record = tmp_dir().join("constant_sweep_record");
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros(
        "constant_sweep_cli",
        &[
            "--contract",
            "ConstantSweepTest",
            "--diagnose",
            record.to_str().unwrap(),
        ],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("8000000000000000000"), "{stdout}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    for kind in ["prefetch", "race", "in-house", "nia", "cuts"] {
        assert!(
            !events
                .lines()
                .any(|line| line.split('\t').nth(1) == Some(kind)),
            "{kind}: {events}"
        );
    }
}

/// XOR elimination decides every query of the benchmark: the branch checker drops the
/// failing sides and gives the passing ones models, so no query reaches Bitwuzla, the
/// in-house solver or a race.
#[test]
fn checked_xor_tests_send_no_query_to_bitwuzla() {
    let record = tmp_dir().join("checked_xor_record");
    if record.exists() {
        std::fs::remove_dir_all(&record).unwrap();
    }
    let (code, stdout, stderr) = ouroboros(
        "checked_xor_cli",
        &[
            "--contract",
            "CheckedXorTest",
            "--diagnose",
            record.to_str().unwrap(),
        ],
    );
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let events = std::fs::read_to_string(record.join("events.tsv")).unwrap();
    let lines: Vec<Vec<&str>> = events
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();
    for kind in ["prefetch", "race", "in-house"] {
        assert!(
            !lines.iter().any(|fields| fields[1] == kind),
            "{kind}: {events}"
        );
    }
    // Only a query sent to a solver has a hash; the witness and elimination have none.
    assert!(
        lines
            .iter()
            .filter(|fields| fields[1] == "decide")
            .all(|fields| fields[2] == "-"),
        "{events}"
    );
}

#[test]
fn fuzz_shrinks_within_its_shrink_limit() {
    let run = |seed: &str, limit: &[&str]| {
        let mut args = vec!["--calls", "500", "--seed", seed, "--contract", "ShrinkTest"];
        args.extend(limit);
        let (code, stdout, stderr) = fuzz_cli("basic", "fuzz_cli_shrink", &args);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        stdout
    };
    // Shrunk by default: one call, sending nothing.
    let shrunk = run("1", &[]);
    assert!(
        shrunk.contains("Call sequence (1 call):\n    1) Flag.raise("),
        "{shrunk}"
    );
    assert!(!shrunk.contains(" value="), "{shrunk}");
    // With no replays to shrink with, some seed shows more than the failure needs.
    let unshrunk = ["1", "2", "3", "4"].into_iter().any(|seed| {
        let stdout = run(seed, &["--shrink-limit", "0"]);
        !stdout.contains("Call sequence (1 call):") || stdout.contains(" value=")
    });
    assert!(unshrunk);
}

#[test]
fn fuzz_takes_echidnas_test_limit_and_seed_unless_flags_set_them() {
    build("chimera", "fuzz_cli_chimera_limits");
    let yaml =
        std::fs::read_to_string(Path::new(FORGE).join("tests/fixtures/chimera/echidna.yaml"))
            .unwrap();
    std::fs::write(
        tmp_dir().join("fuzz_cli_chimera_limits/echidna.yaml"),
        format!("{yaml}testLimit: 300\nseed: 5\n"),
    )
    .unwrap();
    let held = |args: &[&str]| {
        let (code, stdout, stderr) = fuzz_cli("chimera", "fuzz_cli_chimera_limits", args);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        stdout
            .lines()
            .find(|line| line.contains("[NO_FAILURE] never_fails(uint256)"))
            .map_or_else(|| panic!("{stdout}"), str::to_owned)
    };
    let from_file = held(&[]);
    assert!(
        from_file.contains("in 300 calls") && from_file.ends_with("seed 5)"),
        "{from_file}"
    );
    let flags = held(&["--calls", "200", "--seed", "6"]);
    assert!(
        flags.contains("in 200 calls") && flags.ends_with("seed 6)"),
        "{flags}"
    );
}

#[test]
fn fuzz_writes_each_failure_as_a_forge_test_that_forge_fails() {
    // A project of three of the fixture's files: an invariant that fails after a payable
    // call, and a target call that fails.
    let fixture = Path::new(FORGE).join("tests/fixtures/basic");
    let root = tmp_dir().join("fuzz_cli_repro");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("test")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    for file in ["Payable.t.sol", "Invariant.t.sol", "Cheats.sol"] {
        std::fs::copy(
            fixture.join("test").join(file),
            root.join("test").join(file),
        )
        .unwrap();
    }
    let repros = root.join("test/repro");
    for contract in ["ShrinkTest", "InvHandlerAssertTest", "PayableTwiceTest"] {
        let output = binary()
            .arg("fuzz")
            .args([
                "--no-status",
                "--calls",
                "500",
                "--seed",
                "1",
                "--contract",
                contract,
            ])
            .arg("--root")
            .arg(&root)
            .arg("--repro")
            .arg(&repros)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(stdout.contains("    repro: "), "{stdout}");
    }
    let mut written: Vec<String> = std::fs::read_dir(&repros)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    written.sort();
    assert_eq!(
        written,
        [
            "Repro_InvHandlerAssertTest_invariant_true.t.sol",
            "Repro_PayableTwiceTest_invariant_one_balance_at_most.t.sol",
            "Repro_ShrinkTest_invariant_never_raised.t.sol",
        ]
    );
    // forge fails each repro at the failure ouroboros found; the payable one only once the
    // senders hold what the engine gives them.
    let output = Command::new("forge")
        .args([
            "test",
            "--match-test",
            "^test_",
            "--match-path",
            "test/repro/*",
        ])
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success(), "{stdout}");
    assert!(
        stdout.contains("[FAIL: panic: assertion failed (0x01)] test_invariant_never_raised()"),
        "{stdout}"
    );
    assert!(
        stdout.contains("[FAIL: call 0 fails] test_invariant_true()"),
        "{stdout}"
    );
    assert!(
        stdout.contains(
            "[FAIL: panic: assertion failed (0x01)] test_invariant_one_balance_at_most()"
        ),
        "{stdout}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// forge's `isolate` raises the test contract's nonce with each call `setUp()` makes, which moves
/// what it creates next. A repro has forge call that `setUp()` itself, so its calls reach the
/// contracts the fuzzer's did. What a call after `setUp()` creates can't be moved back: the
/// repro says that it may pass.
#[test]
fn a_repro_reaches_what_an_isolated_set_up_creates_or_says_it_does_not() {
    let fixture = Path::new(FORGE).join("tests/fixtures/basic");
    let root = tmp_dir().join("fuzz_cli_repro_isolate");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("test")).unwrap();
    std::fs::copy(fixture.join("foundry.toml"), root.join("foundry.toml")).unwrap();
    std::fs::copy(
        fixture.join("test/Repro.t.sol"),
        root.join("test/Repro.t.sol"),
    )
    .unwrap();
    let repros = root.join("test/repro");
    let fuzz = |contract: &str, isolate: &str| {
        let output = binary()
            .arg("fuzz")
            .args(["--no-status", "--calls", "2000", "--seed", "1"])
            .args(["--contract", contract])
            .arg("--root")
            .arg(&root)
            .arg("--repro")
            .arg(&repros)
            .env("FOUNDRY_ISOLATE", isolate)
            .output()
            .unwrap();
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    let forge = |test: &str, isolate: &str| {
        let output = Command::new("forge")
            .args(["test", "--match-path", "test/repro/*"])
            .args(["--match-test", test])
            .env("FOUNDRY_ISOLATE", isolate)
            .current_dir(&root)
            .output()
            .unwrap();
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    let read = |name: &str| std::fs::read_to_string(repros.join(name)).unwrap();
    let set_up = "Repro_ReproSetUpTest_invariant_not_broken.t.sol";
    for (isolate, inherits) in [("true", true), ("false", false)] {
        let stdout = fuzz("ReproSetUpTest", isolate);
        assert!(stdout.contains("[FAIL] invariant_not_broken()"), "{stdout}");
        assert!(stdout.contains("(`forge test` fails it)"), "{stdout}");
        assert_eq!(read(set_up).contains(" is ReproSetUpTest {"), inherits);
        let ran = forge("^test_invariant_not_broken", isolate);
        assert!(
            ran.contains("[FAIL: panic: assertion failed (0x01)] test_invariant_not_broken()"),
            "{ran}"
        );
    }
    let stdout = fuzz("ReproHandlerTest", "true");
    assert!(
        stdout.contains("[FAIL] invariant_child_elsewhere()"),
        "{stdout}"
    );
    assert!(stdout.contains(" (`forge test` passes it: "), "{stdout}");
    let handler = read("Repro_ReproHandlerTest_invariant_child_elsewhere.t.sol");
    assert!(handler.contains("test doesn't reproduce."), "{handler}");
    let ran = forge("^test_invariant_child_elsewhere", "true");
    assert!(
        ran.contains("[PASS] test_invariant_child_elsewhere()"),
        "{ran}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// Fuzzes `contract` of fixture `name`, copied with its test `file` into a project at `root`,
/// writing repros to `repros`: what the run printed.
fn fuzz_repro(
    (name, file): (&str, &str),
    root: &Path,
    contract: &str,
    repros: &Path,
    isolate: &str,
) -> String {
    let fixture = Path::new(FORGE).join("tests/fixtures").join(name);
    std::fs::create_dir_all(root.join("test")).unwrap();
    for file in ["foundry.toml", file] {
        std::fs::copy(fixture.join(file), root.join(file)).unwrap();
    }
    let output = binary()
        .arg("fuzz")
        .args(["--no-status", "--calls", "2000", "--seed", "1"])
        .args(["--contract", contract])
        .arg("--root")
        .arg(root)
        .arg("--repro")
        .arg(repros)
        .env("FOUNDRY_ISOLATE", isolate)
        .output()
        .unwrap();
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// A repro runs as the counterexample did: under the `isolate` its test contract sets inline,
/// and with each call's sender as its `tx.origin`. One that forge passes says so, though it
/// fails when replayed: transient storage lasts through a test that isn't isolated.
#[test]
fn a_repro_says_how_forge_ended_it() {
    let root = tmp_dir().join("fuzz_cli_repro_in_forge");
    let _ = std::fs::remove_dir_all(&root);
    let repros = root.join("test/repro");
    let basic = ("basic", "test/Repro.t.sol");
    let ran = fuzz_repro(basic, &root, "ReproInlineIsolateTest", &repros, "false");
    assert!(ran.contains("(`forge test` fails it)"), "{ran}");
    let inline = repros.join("Repro_ReproInlineIsolateTest_invariant_not_broken.t.sol");
    let inline = std::fs::read_to_string(inline).unwrap();
    assert!(
        inline.contains(
            "/// forge-config: default.isolate = true\n/// @dev ouroboros-repro\ncontract Repro_"
        ),
        "{inline}"
    );
    let ran = fuzz_repro(basic, &root, "ReproOriginTest", &repros, "false");
    assert!(ran.contains("(`forge test` fails it)"), "{ran}");
    // Outside the project forge can't run it.
    let outside = tmp_dir().join("fuzz_cli_repro_outside");
    let ran = fuzz_repro(basic, &root, "ReproOriginTest", &outside, "false");
    assert!(
        ran.contains("(not run in forge: it is outside the project)"),
        "{ran}"
    );
    let repro = outside.join("Repro_ReproOriginTest_invariant_not_passed.t.sol");
    let repro = std::fs::read_to_string(repro).unwrap();
    assert!(
        repro.contains("couldn't run when this was written"),
        "{repro}"
    );
    std::fs::remove_dir_all(&outside).unwrap();
    std::fs::remove_dir_all(&root).unwrap();

    let root = tmp_dir().join("fuzz_cli_repro_transient");
    let _ = std::fs::remove_dir_all(&root);
    let repros = root.join("test/repro");
    let cancun = ("cancun", "test/ReproTransient.t.sol");
    for (isolate, note, claim) in [
        (
            "true",
            "(`forge test` fails it)",
            "which `forge test` fails.",
        ),
        (
            "false",
            "(`forge test` passes it: see its first lines)",
            "test doesn't reproduce.",
        ),
    ] {
        let ran = fuzz_repro(cancun, &root, "ReproTransientTest", &repros, isolate);
        assert!(ran.contains(note), "{ran}");
        let repro = repros.join("Repro_ReproTransientTest_invariant_once.t.sol");
        let repro = std::fs::read_to_string(repro).unwrap();
        assert!(repro.contains(claim), "{repro}");
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// Tests of one name in two files have a repro each, which a later run writes again in
/// place. One forge can't compile is no `.sol`, which would break the project's build.
#[test]
fn a_repro_takes_no_file_of_another_and_breaks_no_build() {
    let root = tmp_dir().join("fuzz_cli_repro_names");
    let _ = std::fs::remove_dir_all(&root);
    let repros = root.join("test/repro");
    let files = || {
        let mut names: Vec<_> = (std::fs::read_dir(&repros).unwrap())
            .map(|file| file.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    };
    let basic = ("basic", "test/Repro.t.sol");
    let twin = root.join("test/twin");
    std::fs::create_dir_all(&twin).unwrap();
    let fixture = Path::new(FORGE).join("tests/fixtures/basic/test/Repro.t.sol");
    std::fs::copy(fixture, twin.join("Repro.t.sol")).unwrap();
    for _ in 0..2 {
        let ran = fuzz_repro(basic, &root, "ReproOriginTest", &repros, "false");
        assert_eq!(ran.matches("(`forge test` fails it)").count(), 2, "{ran}");
        assert_eq!(
            files(),
            [
                "Repro_ReproOriginTest_invariant_not_passed.t.sol",
                "Repro_ReproOriginTest_invariant_not_passed_2.t.sol",
            ]
        );
    }
    std::fs::remove_dir_all(&twin).unwrap();
    std::fs::remove_dir_all(&repros).unwrap();
    for _ in 0..2 {
        let ran = fuzz_repro(basic, &root, "ReproClashTest", &repros, "true");
        assert!(ran.contains("(forge doesn't compile it"), "{ran}");
        assert_eq!(
            files(),
            ["Repro_ReproClashTest_invariant_not_broken.t.sol.txt"]
        );
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// A repro is known by the tag ouroboros writes, not its name, which a user's test can have.
#[test]
fn a_users_test_named_as_a_repro_runs() {
    let results = run_fixture("basic", "Repro_Vault_drain");
    let drain = verdict(&results, "check_drain(uint256)");
    assert!(matches!(drain, Verdict::Fail { .. }), "{results:?}");
}

/// A repro that inherits its test contract has the contract's invariants, which later runs
/// leave to the contract itself: no repro of a repro is written, which wouldn't build.
#[test]
fn a_repro_is_not_a_test_contract_to_later_runs() {
    let root = tmp_dir().join("fuzz_cli_repro_again");
    let _ = std::fs::remove_dir_all(&root);
    let repros = root.join("test/repro");
    let basic = ("basic", "test/Repro.t.sol");
    let ran = fuzz_repro(basic, &root, "ReproSetUpTest", &repros, "true");
    assert!(ran.contains("(`forge test` fails it)"), "{ran}");
    let repro = "Repro_ReproSetUpTest_invariant_not_broken";
    let text = std::fs::read_to_string(repros.join(format!("{repro}.t.sol"))).unwrap();
    assert!(text.contains(" is ReproSetUpTest {"), "{text}");
    for command in ["fuzz", "check"] {
        let mut run = binary();
        if command == "fuzz" {
            run.args(["fuzz", "--calls", "200"])
                .args(["--repro", "test/repro"]);
        }
        let output = run
            .args(["--no-status", "--match-test", "invariant_not_broken"])
            .env("FOUNDRY_ISOLATE", "true")
            .current_dir(&root)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            stdout.contains("Running test/Repro.t.sol:ReproSetUpTest"),
            "{output:?}"
        );
        assert!(!stdout.contains(&format!(":{repro}")), "{stdout}");
    }
    assert!(
        !repros
            .join(format!("Repro_{repro}_invariant_not_broken.t.sol"))
            .exists()
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// A repro runs as one forge test, where an account that selfdestructs keeps its code, waiting
/// fills the block history, and a caught panic fails nothing: each repro says it passes, and
/// does. One that waits with nothing reading the history still fails.
#[test]
fn a_repro_that_needs_calls_to_be_transactions_says_it_passes() {
    let fixture = Path::new(FORGE).join("tests/fixtures/basic");
    let root = tmp_dir().join("fuzz_cli_repro_one_test");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("test")).unwrap();
    for file in [
        "foundry.toml",
        "test/Cheats.sol",
        "test/SelfDestruct.t.sol",
        "test/InvariantDelays.t.sol",
        "test/Invariant.t.sol",
    ] {
        std::fs::copy(fixture.join(file), root.join(file)).unwrap();
    }
    let output = binary()
        .arg("fuzz")
        .args(["--no-status", "--calls", "2000", "--seed", "1"])
        .args([
            "--match-test",
            "the_last_has_code|the_history_fills|blocks_stay|invariant_true$",
        ])
        .arg("--root")
        .arg(&root)
        .arg("--repro")
        .arg("test/repro")
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let output = Command::new("forge")
        .args(["test", "--match-path", "test/repro/*"])
        .current_dir(&root)
        .output()
        .unwrap();
    let ran = String::from_utf8_lossy(&output.stdout).into_owned();
    for (repro, passes, why) in [
        (
            "SelfDestructInvariantTest_invariant_the_last_has_code",
            true,
            "test doesn't reproduce.",
        ),
        (
            "InvariantDelaysTest_invariant_the_history_fills_with_the_blocks",
            true,
            "test doesn't reproduce.",
        ),
        (
            "InvHandlerCaughtAssertTest_invariant_true",
            true,
            "a panic that a caller catches",
        ),
        (
            "InvariantDelaysTest_invariant_blocks_stay",
            false,
            "which `forge test` fails.",
        ),
    ] {
        let line = stdout
            .lines()
            .find(|line| line.contains(repro))
            .unwrap_or_else(|| panic!("no {repro} in {stdout}"));
        assert_eq!(line.ends_with("see its first lines)"), passes, "{line}");
        let text =
            std::fs::read_to_string(root.join(format!("test/repro/Repro_{repro}.t.sol"))).unwrap();
        assert!(text.contains(why), "{text}");
        let (_, suite) = ran
            .split_once(&format!(":Repro_{repro}\n"))
            .unwrap_or_else(|| panic!("no {repro} in {ran}"));
        assert_eq!(suite.starts_with("[PASS]"), passes, "{repro}: {suite}");
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// Morpho's market gate, a hash of the whole struct a call takes, symbolically: `borrow`
/// takes the struct setUp created a market with, a preimage setUp's concrete hash recorded,
/// and after a `create` the struct it took, the two hashes equal by their inputs.
#[test]
fn a_market_hashed_from_a_struct_is_borrowed_from_with_that_struct() {
    let set_up = run_fixture("basic", "MarketSetUpTest");
    let calls = sequence(verdict(&set_up, "invariant_unborrowed()"));
    let [borrow, then] = &calls[..] else {
        panic!("{calls:?}");
    };
    assert!(
        borrow.starts_with("Markets.borrow(") && borrow.ends_with(", 770000000000000000))"),
        "{calls:?}"
    );
    assert_eq!(then, "then invariant_unborrowed()");
    let created = run_fixture("basic", "MarketCreatedTest");
    let calls = sequence(verdict(&created, "invariant_unborrowed()"));
    let [create, borrow, _] = &calls[..] else {
        panic!("{calls:?}");
    };
    assert_eq!(
        create.strip_prefix("Markets.create("),
        borrow.strip_prefix("Markets.borrow("),
        "{calls:?}"
    );
}

#[test]
fn a_product_guard_of_two_arguments_fails_symbolically() {
    let results = run_fixture("basic", "WorkerProductTest");
    assert!(
        matches!(
            verdict(&results, "invariant_never_hit()"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

#[test]
fn a_contract_deployed_on_every_call_adds_coverage_once() {
    let args = [
        "--calls",
        "200",
        "--seed",
        "1",
        "--contract",
        "NewEachCallTest",
    ];
    let (code, stdout, stderr) = fuzz_cli("basic", "new_each_call", &args);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    // setUp's state and the first make()'s: the boxes the later calls deploy are the same
    // program, so their slot is covered.
    assert!(
        stdout.contains(
            "[NO_FAILURE] invariant_holds() (no failure in 200 calls, 2 states kept, seed 1)"
        ),
        "{stdout}"
    );
}

#[test]
fn arbitrary_storage_follows_forge_across_reverts() {
    // Foundry PR #18936's verdicts: its symbolic engine had proved several of the FAILs.
    let results = run_fixture("basic", "ArbitraryRevertTest");
    expect_verdicts(
        &results,
        &[
            ("check_constant_key_after_reverted_store(uint256)", false),
            ("check_copy_at_symbolic_key(uint256)", false),
            ("check_delegatecall_after_reverted_store(uint256)", false),
            ("check_guarded_target_store(address,uint256)", false),
            (
                "check_live_read_and_store_before_revert_to_state(uint256)",
                false,
            ),
            ("check_live_read_before_nested_reverts(uint256)", true),
            ("check_live_read_before_reverted_store(uint256)", true),
            ("check_load_after_reverted_store(uint256)", false),
            ("check_nested_reverts(uint256)", false),
            ("check_overwrite_after_reverted_read(uint256)", false),
            ("check_overwrite_restores_set_up_value()", true),
            (
                "check_overwrite_zero_slot_after_reverted_read(uint256)",
                true,
            ),
            ("check_read_after_snapshot_then_store(uint256)", false),
            ("check_read_before_snapshot(uint256)", true),
            ("check_reverted_reads_agree(uint256)", true),
            ("check_reverted_store_other_account(uint256)", true),
            ("check_symbolic_slot_store(uint256,uint256)", false),
            ("check_two_reverted_calls(uint256)", false),
        ],
    );
}

/// Sibling merging is on by default, and `--no-merge-siblings` turns it off: `poke`'s two
/// states at depth 1 are one by default and two with the flag.
#[test]
fn no_merge_siblings_turns_off_the_default_merge() {
    for (flag, states) in [(None, "1, 1"), (Some("--no-merge-siblings"), "1, 2")] {
        let mut args = vec![
            "--contract",
            "InstanceSiblingsTest",
            "--match-test",
            "invariant_last_is_positive",
            "--invariant-depth",
            "1",
        ];
        args.extend(flag);
        let (code, stdout, stderr) = ouroboros_with_env(
            &format!("no_merge_siblings_{}", flag.is_some()),
            &args,
            &[
                ("FOUNDRY_INVARIANT_MAX_TIME_DELAY", "0"),
                ("FOUNDRY_INVARIANT_MAX_BLOCK_DELAY", "0"),
            ],
        );
        assert_eq!(code, Some(0), "{stdout}{stderr}");
        assert!(
            stdout.contains(&format!("\n  states by depth: {states}\n")),
            "{flag:?}: {stdout}"
        );
    }
}

#[test]
fn merged_diamonds_keep_every_verdict_on_fewer_paths() {
    let mut forking = Options::default();
    forking.config.merge_diamonds = false;
    let mut merging = Options::default();
    merging.config.merge_diamonds = true;
    let contract = "MergedDiamondsTest";
    let forked = run_fixture_with("basic", contract, contract, &forking);
    let merged = run_fixture_with("basic", contract, "MergedDiamondsTest-merged", &merging);
    for test in [
        "check_max_is_at_least_each(uint256,uint256)",
        "check_nested_ternary_picks_an_input(uint256,uint256,uint256)",
    ] {
        let (Verdict::Pass { paths: forked }, Verdict::Pass { paths: merged }) =
            (verdict(&forked, test), verdict(&merged, test))
        else {
            panic!("{test}: {forked:?} {merged:?}")
        };
        assert!(
            merged < forked,
            "{test}: {merged} paths merged, {forked} forked"
        );
    }
    // Each ternary's condition settles its subtraction's overflow check inside the side.
    let test = "check_checked_ternaries_merge(uint256,uint256,uint256)";
    let (
        Verdict::Pass {
            paths: forked_paths,
        },
        Verdict::Pass {
            paths: merged_paths,
        },
    ) = (verdict(&forked, test), verdict(&merged, test))
    else {
        panic!("{test}: {forked:?} {merged:?}")
    };
    assert_eq!(
        (*merged_paths, *forked_paths > 1),
        (1, true),
        "{test}: {forked_paths} paths forked"
    );
    let test = "check_runtime_constant_factor_merges(uint256)";
    let (
        Verdict::Pass {
            paths: forked_paths,
        },
        Verdict::Pass {
            paths: merged_paths,
        },
    ) = (verdict(&forked, test), verdict(&merged, test))
    else {
        panic!("{test}: {forked:?} {merged:?}")
    };
    assert_eq!(
        (*merged_paths, *forked_paths > 1),
        (1, true),
        "{test}: {forked_paths} paths forked"
    );
    let test = "check_constant_sides_merge(uint256)";
    let (
        Verdict::Pass {
            paths: forked_paths,
        },
        Verdict::Pass {
            paths: merged_paths,
        },
    ) = (verdict(&forked, test), verdict(&merged, test))
    else {
        panic!("{test}: {forked:?} {merged:?}")
    };
    assert_eq!(
        (*merged_paths, *forked_paths > 1),
        (1, true),
        "{test}: {forked_paths} paths forked"
    );
    let test = "check_constant_index_merges_only_equal_sides(uint256)";
    let (
        Verdict::Pass {
            paths: forked_paths,
        },
        Verdict::Pass {
            paths: merged_paths,
        },
    ) = (verdict(&forked, test), verdict(&merged, test))
    else {
        panic!("{test}: {forked:?} {merged:?}")
    };
    assert_eq!(
        (*merged_paths, *forked_paths),
        (3, 4),
        "{test}: {merged_paths} merged, {forked_paths} forked"
    );
    // One path per size either way; merged, the `&&` must still bound the size.
    let test = "check_an_assumed_range_bounds_a_hash_size(uint256)";
    for results in [&forked, &merged] {
        assert_eq!(
            verdict(results, test),
            &Verdict::Pass { paths: 25 },
            "{test}"
        );
    }
    // A FAIL is a counterexample the replay confirmed, so the merged key reached slot 7.
    for results in [&forked, &merged] {
        let Verdict::Fail { counterexample } =
            verdict(results, "check_ternary_storage_key(bool,uint256,uint256)")
        else {
            panic!("{results:?}")
        };
        let value = |name: &str| {
            let (_, value) = counterexample.iter().find(|(arg, _)| arg == name).unwrap();
            value.as_str()
        };
        let key = if value("pick") == "true" {
            value("a")
        } else {
            value("b")
        };
        assert_eq!(key, "7", "{counterexample:?}");
    }
}

#[test]
fn profit_fails_where_the_senders_end_with_more_ether() {
    let rescue = run_fixture("basic", "ProfitRescueTest");
    let shown = sequence(verdict(&rescue, "profit()"));
    assert_eq!(shown.len(), 3, "{shown:?}");
    assert!(shown[0].starts_with("Rescuable.setWallet("), "{shown:?}");
    assert_eq!(shown[1], "Rescuable.rescue()", "{shown:?}");
    let (gain, most) = gains(&shown[2]);
    assert_eq!(gain, U256::from(5_000_000_000_000_000_000u128), "{shown:?}");
    assert!(most.is_some_and(|most| most >= gain), "{shown:?}");
    let double = run_fixture("basic", "ProfitDoubleTest");
    let shown = sequence(verdict(&double, "profit()"));
    assert_eq!(shown.len(), 3, "{shown:?}");
    assert!(shown[0].starts_with("Doubles.deposit()"), "{shown:?}");
    assert!(
        sent_values(verdict(&double, "profit()"))[0].0 > U256::ZERO,
        "{double:?}"
    );
    assert_eq!(shown[1], "Doubles.withdraw()", "{shown:?}");
    // Doubling pays out at most the 5 ether held besides the deposit itself: the search
    // raises its first gain to within 0.1% of that, and bounds it from above.
    let five = U256::from(5_000_000_000_000_000_000u128);
    let (gain, most) = gains(&shown[2]);
    assert!(
        gain <= five && gain >= five - five / U256::from(1000),
        "{shown:?}"
    );
    assert!(most.is_some_and(|most| most >= five), "{shown:?}");
    let dust = run_fixture("basic", "ProfitDustTest");
    let shown = sequence(verdict(&dust, "profit()"));
    assert_eq!(
        shown.last().map(String::as_str),
        Some("then profit(): the senders gain 1 wei, the most these calls can gain"),
        "{shown:?}"
    );
}

/// The gain a `profit()` line shows, and the most it says the calls can gain, if it bounds
/// them.
fn gains(then: &str) -> (U256, Option<U256>) {
    let amount = |text: &str| U256::from_str_radix(text.split(' ').next().unwrap(), 10).unwrap();
    let gain = amount(then.split("gain ").nth(1).unwrap());
    let most = if then.contains("the most these calls can gain") {
        Some(gain)
    } else {
        then.split("at most ").nth(1).map(amount)
    };
    (gain, most)
}

#[test]
fn profit_holds_where_only_privileged_actors_gain_or_no_one_does() {
    for contract in [
        "ProfitGuardedTest",
        "ProfitHonestVaultTest",
        "ProfitOwnerTest",
        "ProfitDustThresholdTest",
    ] {
        let results = run_fixture("basic", contract);
        let holds = match verdict(&results, "profit()") {
            Verdict::Pass { .. } => true,
            Verdict::Bounded { limits, .. } => *limits == [Limit::Depth(2)],
            Verdict::Fail { .. }
            | Verdict::ReplayMismatch { .. }
            | Verdict::Unknown { .. }
            | Verdict::Stuck(_)
            | Verdict::RevertAll { .. }
            | Verdict::Vacuous { .. }
            | Verdict::Max { .. }
            | Verdict::Rounding { .. }
            | Verdict::Error(_)
            | Verdict::NoFailure { .. }
            | Verdict::NotFound { .. } => false,
        };
        assert!(holds, "{contract}: {results:?}");
    }
}

/// A profit is made within one block, even where the fuzzers' delays let the chain move on
/// between calls: ether a timelock frees holds, and a gain shows no call waiting.
#[test]
fn profit_is_made_without_the_chain_moving_on() {
    let options = Options {
        delays: Some(ouroboros_forge::chimera::Delays::FUZZERS),
        ..Options::default()
    };
    let timelock = run_fixture_with(
        "basic",
        "ProfitTimelockTest",
        "profit_timelock_delays",
        &options,
    );
    let holds = match verdict(&timelock, "profit()") {
        Verdict::Pass { .. } => true,
        Verdict::Bounded { limits, .. } => *limits == [Limit::Depth(2)],
        Verdict::Fail { .. }
        | Verdict::ReplayMismatch { .. }
        | Verdict::Unknown { .. }
        | Verdict::Stuck(_)
        | Verdict::RevertAll { .. }
        | Verdict::Vacuous { .. }
        | Verdict::Max { .. }
        | Verdict::Rounding { .. }
        | Verdict::Error(_)
        | Verdict::NoFailure { .. }
        | Verdict::NotFound { .. } => false,
    };
    assert!(holds, "{timelock:?}");
    let double = run_fixture_with(
        "basic",
        "ProfitDoubleTest",
        "profit_double_delays",
        &options,
    );
    let Verdict::Fail { counterexample } = verdict(&double, "profit()") else {
        panic!("not a FAIL: {double:?}");
    };
    assert!(
        counterexample
            .iter()
            .all(|(_, value)| !value.contains(" later")),
        "{counterexample:?}"
    );
}

/// `--match-test` selects `profit()` by its name, as it does an invariant beside it.
#[test]
fn match_test_runs_profit_only_where_it_matches() {
    let contract = "ProfitBesideInvariantTest";
    let invariant = run_fixture_with(
        "basic",
        contract,
        "match_profit_left_out",
        &matching("holds"),
    );
    assert_eq!(signatures(&invariant), ["invariant_holds()"]);
    let profit = run_fixture_with("basic", contract, "match_profit", &matching("profit"));
    assert_eq!(signatures(&profit), ["profit()"]);
}

/// `--profit-max` searches on past the first FAIL, each state asked to beat the best gain
/// so far, and stops once a gain takes all the native value the other contracts held:
/// plain `--profit` stops at the drip's 1 wei, one call deep.
#[test]
fn profit_max_searches_on_for_the_most_any_sequence_gains() {
    let first = run_fixture("basic", "ProfitFirstTest");
    let shown = sequence(verdict(&first, "profit()"));
    assert_eq!(
        shown,
        [
            "Drip.drip()",
            "then profit(): the senders gain 1 wei, the most these calls can gain"
        ]
    );
    let max = run_fixture("basic", "ProfitMaxTest");
    let shown = sequence(verdict(&max, "profit()"));
    assert_eq!(shown.len(), 4, "{shown:?}");
    assert_eq!(shown[0], "Drip.drip()", "{shown:?}");
    assert!(shown[1].starts_with("Rescuable.setWallet("), "{shown:?}");
    assert_eq!(shown[2], "Rescuable.rescue()", "{shown:?}");
    assert_eq!(
        shown[3],
        "then profit(): the senders gain 5000000000000000001 wei, the most these calls can \
         gain, all the native value the other contracts held"
    );
    // Depth 4 was never built: the search ended once nothing more could be taken.
    let result = max
        .iter()
        .find(|result| result.signature == "profit()")
        .unwrap();
    assert_eq!(result.states.len(), 4, "{result:?}");
    // A smaller gain found after the best, at the same depth, doesn't replace it.
    let level = run_fixture("basic", "ProfitMaxSameLevelTest");
    let shown = sequence(verdict(&level, "profit()"));
    assert_eq!(
        shown,
        [
            "Payouts.big()",
            "then profit(): the senders gain 3 wei, the most these calls can gain"
        ]
    );
}

/// Code with no artifact is an invariant target when `targetContracts()` names it: its ABI is
/// recovered from the bytecode, as `--target` recovers a forked address's, and the contract is
/// named by its address. Unnamed, it stays out, as in forge.
#[test]
fn a_named_target_without_an_artifact_is_called_through_its_recovered_abi() {
    let results = run_fixture("basic", "InvRecoveredTargetTest");
    let shown = sequence(verdict(&results, "invariant_never_poked()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    let etched = address!("0x000000000000000000000000000000000000c0de");
    assert_eq!(shown[0], format!("{etched}.fn@18178358()"), "{shown:?}");
    // `targetSelectors` names it by the dispatcher's selector.
    let results = run_fixture("basic", "InvRecoveredSelectorTest");
    let shown = sequence(verdict(&results, "invariant_never_poked()"));
    assert_eq!(shown[0], format!("{etched}.fn@18178358()"), "{shown:?}");
    // Code with no dispatcher gets a raw call, whose free length finds the 69 bytes it needs.
    let results = run_fixture("basic", "InvRecoveredRawTest");
    let shown = sequence(verdict(&results, "invariant_never_stored()"));
    let data = shown[0]
        .split_once(".fallback(0x")
        .and_then(|(_, rest)| rest.split_once(')'))
        .map(|(hex, _)| hex);
    assert_eq!(data.map(str::len), Some(2 * 69), "{shown:?}");
    // A raw call's calldata is at most 1028 bytes, so code reached only past that holds.
    let results = run_fixture("basic", "InvRecoveredRawBoundTest");
    assert!(
        matches!(
            verdict(&results, "invariant_never_stored()"),
            Verdict::Pass { .. } | Verdict::Bounded { .. }
        ),
        "{results:?}"
    );
    let results = run_fixture("basic", "InvRecoveredUnnamedTest");
    assert!(
        !matches!(
            verdict(&results, "invariant_never_poked()"),
            Verdict::Fail { .. } | Verdict::Error(_)
        ),
        "{results:?}"
    );
}

/// `--corpus`: each kept state's sequence, from its witness, in Medusa's call shape; a raw call
/// with its calldata only.
#[test]
fn the_corpus_holds_each_kept_states_sequence() {
    let index = build("basic", "corpus");
    runner::corpus::enable();
    for contract in ["InvRecoveredTargetTest", "InvRecoveredRawTest"] {
        let artifact = index.find(contract).unwrap();
        run_contract(&mut ExprPool::new(), &index, artifact, &Options::default()).unwrap();
    }
    let report = tmp_dir().join("corpus/report");
    let summary = runner::corpus::write(&report).unwrap().unwrap();
    assert!(summary.starts_with("corpus: "), "{summary}");
    let read = |path: std::path::PathBuf| -> serde_json::Value {
        serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap()
    };
    let calls = |contract: &str| -> Vec<serde_json::Value> {
        let at = report.join(contract);
        let states = read(at.join("states.json"));
        let listed = states["states"].as_array().unwrap();
        assert!(!listed.is_empty(), "{states}");
        listed
            .iter()
            .flat_map(|state| {
                let sequence = read(at.join(state["file"].as_str().unwrap()));
                assert_eq!(sequence["state"], state["state"]);
                let calls = sequence["sequence"].as_array().unwrap().clone();
                assert_eq!(
                    calls.len(),
                    usize::try_from(state["depth"].as_u64().unwrap()).unwrap()
                );
                calls
            })
            .collect()
    };
    let poke = calls("InvRecoveredTargetTest")
        .into_iter()
        .find(|call| call["call"]["data"] == "0x18178358")
        .unwrap();
    assert_eq!(
        poke["call"]["to"],
        address!("0x000000000000000000000000000000000000c0de").to_checksum(None)
    );
    assert_eq!(
        poke["call"]["dataAbiValues"]["methodSignature"],
        "fn@18178358()"
    );
    assert_eq!(
        poke["call"]["from"],
        "0x0000000000000000000000000000000000010000"
    );
    assert_eq!(poke["blockNumberDelay"], 0);
    let raw = calls("InvRecoveredRawTest");
    let stored = raw
        .iter()
        .find(|call| call["call"]["data"].as_str().unwrap().len() == 2 + 2 * 69)
        .unwrap_or_else(|| panic!("{raw:?}"));
    assert!(stored["call"].get("dataAbiValues").is_none(), "{stored}");
}

/// `-v` writes the run's events to stderr, `-vv` adds each counterexample call's trace and
/// `-vvv` the setUp's trace with each target call's outcomes.
#[test]
fn each_verbosity_level_adds_its_lines() {
    let run = |flag: &str| {
        let args = ["--contract", "CrossFunctionReentrancyTest", flag];
        let (code, stdout, stderr) = ouroboros("verbosity", &args);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        (stdout, stderr)
    };
    let (stdout, stderr) = run("-v");
    assert!(
        stderr.contains("CrossFunctionReentrancyTest: setUp() left 1 state in "),
        "{stderr}"
    );
    assert!(stderr.contains("\ndepth 1/1: 4 new states"), "{stderr}");
    assert!(!stdout.contains("→ "), "{stdout}");
    let (stdout, stderr) = run("-vv");
    assert!(
        stdout.contains("\n         → SplitLockBank.withdraw()\n"),
        "{stdout}"
    );
    assert!(
        stdout.contains("\n  then invariant_backed() fails\n    → staticcall BankHandler.MATE()\n      ← ok 0xB0b\n"),
        "{stdout}"
    );
    assert!(stdout.contains("\n    ← revert Panic(0x1)\n"), "{stdout}");
    assert!(!stdout.contains("  setUp:"), "{stdout}");
    assert!(!stderr.contains("depth 1, state"), "{stderr}");
    let (stdout, stderr) = run("-vvv");
    assert!(stdout.contains("\n  setUp:\n"), "{stdout}");
    assert!(stdout.contains("← created SplitLockBank ("), "{stdout}");
    assert!(
        stderr.contains("depth 1, state 1/1: BankHandler.withdraw: 4 passed, 0 reverted; 3 new"),
        "{stderr}"
    );
}

/// `-vvvv` also writes each check test path's ending as the path ends, with its constraint
/// count; `-vvv` doesn't.
#[test]
fn a_check_tests_paths_show_at_the_fourth_level() {
    let run = |flag: &str| {
        let args = [
            "--contract",
            "CounterTest",
            "--match-test",
            "check_add_unchecked_never_decreases",
            flag,
        ];
        let (code, stdout, stderr) = ouroboros("verbosity_check", &args);
        assert_eq!(code, Some(1), "{stdout}{stderr}");
        stderr
    };
    let stderr = run("-vvvv");
    assert!(stderr.contains("\npath 1: fails ("), "{stderr}");
    assert!(stderr.contains(" constraints)\n"), "{stderr}");
    let stderr = run("-vvv");
    assert!(!stderr.contains("\npath 1:"), "{stderr}");
}

/// `--dump-path-conditions` writes each path's constraints, readable and as a script, and
/// `--dump-smt-queries` each query a solver answered, with its answer.
#[test]
fn the_dumps_hold_each_paths_condition_and_each_solved_query() {
    let out = tmp_dir().join("dumps/out");
    let _ = std::fs::remove_dir_all(&out);
    let (paths, queries) = (out.join("paths"), out.join("queries"));
    let args = [
        "--contract",
        "CounterTest",
        "--match-test",
        "check_add_unchecked_never_decreases",
        "--dump-path-conditions",
        paths.to_str().unwrap(),
    ];
    let (code, stdout, stderr) = ouroboros("dumps", &args);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let test = paths.join("CounterTest/check_add_unchecked_never_decreases(uint256)");
    let text = std::fs::read_to_string(test.join("000001-fails.smt2")).unwrap();
    let mut lines = text.lines();
    assert_eq!(
        lines.next(),
        Some("; a path of check_add_unchecked_never_decreases(uint256): fails"),
        "{text}"
    );
    // The variable's number after `#` depends on what the run made before it.
    let c0 = lines.next().unwrap();
    assert!(
        c0.starts_with("; c0: ((p_n#") && c0.ends_with(" + 10) < 10)"),
        "{text}"
    );
    assert!(
        text.contains("(assert (! ") && text.contains("(check-sat)"),
        "{text}"
    );
    let args = [
        "--contract",
        "OdosTest",
        "--dump-smt-queries",
        queries.to_str().unwrap(),
    ];
    let (code, stdout, stderr) = ouroboros("dumps", &args);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    let test = queries.join("OdosTest/check_a_passer_by_cannot_drain_the_router(bytes)");
    let decisions = std::fs::read_to_string(test.join("decisions.tsv")).unwrap();
    let mut rows = decisions.lines();
    assert_eq!(rows.next(), Some("n\tpurpose\tanswer\tby\tms\tfile"));
    let rows: Vec<Vec<&str>> = rows.map(|row| row.split('\t').collect()).collect();
    // Each row names its query's file, or `-` for an answer no script was printed for.
    assert!(
        rows.iter()
            .any(|row| row[1..] == ["reach", "sat", "witness", "0", "-"]),
        "{decisions}"
    );
    let numbers: Vec<usize> = rows.iter().map(|row| row[0].parse().unwrap()).collect();
    assert!(numbers.is_sorted(), "{decisions}");
    // Odos's failure is confirmed by its path's witness, with no query asked; this path's
    // query only Bitwuzla decides.
    let args = [
        "--contract",
        "HashesTest",
        "--match-test",
        "check_distinct_inputs_xor",
        "--dump-smt-queries",
        queries.to_str().unwrap(),
    ];
    let (code, stdout, stderr) = ouroboros("dumps", &args);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    let test = queries.join("HashesTest/check_distinct_inputs_xor(bytes32,bytes32)");
    let decisions = std::fs::read_to_string(test.join("decisions.tsv")).unwrap();
    let solved: Vec<String> = (decisions.lines().skip(1))
        .map(|row| row.split('\t').collect::<Vec<_>>())
        .filter(|row| row[3] == "bitwuzla")
        .map(|row| std::fs::read_to_string(test.join(row[5])).unwrap())
        .collect();
    assert!(
        solved.iter().any(|text| text.starts_with(
            "; reach: whether some input takes the path\n; answer: unsat by bitwuzla in "
        ) && text.contains("(check-sat)")),
        "{decisions}"
    );
}

/// `ouroboros` on `contract` in `Clamp.t.sol`, at depth 2 with no delays.
fn clamp_run(contract: &str) -> (Option<i32>, String, String) {
    ouroboros_with_env(
        &format!("clamp_{contract}"),
        // A clamp reads as an assumption where its wrapping arm forks; merged, the arm
        // joins into the word and its states stay.
        &[
            "--contract",
            contract,
            "--invariant-depth",
            "2",
            "--no-merge-diamonds",
        ],
        &[
            ("FOUNDRY_INVARIANT_MAX_TIME_DELAY", "0"),
            ("FOUNDRY_INVARIANT_MAX_BLOCK_DELAY", "0"),
        ],
    )
}

/// Handlers on the test contract clamp their arguments with Chimera's `between`, one of them
/// a `uint8` widened to a word: each clamp reads as `vm.assume`, so the wrapping arms add no states,
/// and the failure needs two in-range amounts, which replay through the real clamp.
#[test]
fn clamps_in_test_contract_handlers_read_as_assumptions() {
    let (code, stdout, stderr) = clamp_run("ClampHandlersTest");
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("[FAIL] invariant_total_is_not_1777()"),
        "{stdout}"
    );
    assert!(
        stdout.contains("[BOUNDED] invariant_picked_is_at_most_three() (paths: 5;"),
        "{stdout}"
    );
    // Forking into the wrapping arms gives 1, 3, 6 and 10 paths.
    assert!(
        stdout.contains("\n  states by depth: 1, 2, 2\n"),
        "{stdout}"
    );
}

/// The clamp reading stops at the test contract: another target's `%`, and a proof's own,
/// keep their meaning, and each breaks only past the divisor.
#[test]
fn clamps_elsewhere_keep_their_remainders() {
    let (code, stdout, stderr) = clamp_run("ClampOtherTargetTest");
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("[FAIL] invariant_remainder_is_the_argument()"),
        "{stdout}"
    );
    let (code, stdout, stderr) = clamp_run("ClampCheckTest");
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("[FAIL] check_remainder_is_the_argument(uint256)"),
        "{stdout}"
    );
}

/// argotorg/hevm#1288: a mapping key chosen by a branch, merged into an `ite`, hashes to a
/// slot that can't be slot 257, the one literal slot written: no false counterexample, with
/// or without merging.
#[test]
fn a_merged_mapping_key_does_not_alias_a_literal_slot() {
    let test = "check_merged_key_does_not_alias_a_literal_slot(uint256,uint256)";
    for (merge, dir, expected) in [(false, "merged_key_forked", 4), (true, "merged_key", 1)] {
        let mut options = Options::default();
        options.config.merge_diamonds = merge;
        let results = run_fixture_with("hevm", "MergedMappingKeyTest", dir, &options);
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { paths, .. } if *paths == expected),
            "merging {merge}: {results:?}"
        );
    }
}

/// argotorg/hevm#1292 and #1293: calls to symbolic addresses after assumptions that
/// contradict each other are never explored, so each test passes on its one path; a reachable
/// call to the deployed target fails.
#[test]
fn calls_to_symbolic_addresses_after_contradictory_assumptions_are_unreachable() {
    let results = run_fixture("hevm", "SymbolicCallTargetTest");
    for test in [
        "check_one(bool,uint256,uint256,uint256,uint160)",
        "check_three(bool,uint256,uint256,uint256,uint160,uint160,uint160)",
        "check_control_literal(bool,uint256,uint256,uint256)",
    ] {
        assert!(
            matches!(verdict(&results, test), Verdict::Pass { paths: 1, .. }),
            "{test}: {results:?}"
        );
    }
    assert!(
        matches!(
            verdict(&results, "check_control_reachable(bool,uint160)"),
            Verdict::Fail { .. }
        ),
        "{results:?}"
    );
}

/// argotorg/hevm#1295: ABDK's `pow(0, x)` loop. Merging joins the `if` in its body on every
/// trip, so the only forks are the loop's: one path per trip count, 1 to 4. The loop bound
/// still cuts it.
#[test]
fn a_bit_test_in_a_loop_body_merges_on_every_trip() {
    let test = "check_a_nonzero_chunk_clears_the_result(uint256)";
    let run = |bound, dir| {
        let mut options = Options::default();
        options.config.merge_diamonds = true;
        options.config.loop_bound = Some(bound);
        run_fixture_with("hevm", "BitTestsInLoopTest", dir, &options)
    };
    let merged = run(5, "bit_tests_in_loop");
    assert!(
        matches!(verdict(&merged, test), Verdict::Pass { paths: 4, .. }),
        "{merged:?}"
    );
    let cut = run(2, "bit_tests_in_loop_cut");
    assert!(
        matches!(verdict(&cut, test), Verdict::Bounded { .. }),
        "{cut:?}"
    );
}

/// TickMath with checked products, optimized as halmos-sandbox builds it: each bit test's
/// side calls solc's overflow-checked multiply, so `price` is computed on one side only and
/// reaches the next bit test's product. A fork that tests one bit still merges there, as an
/// exponent step, so the check runs on one path; refusing those joins forks at every bit.
#[test]
fn bit_tests_whose_sides_compute_the_product_merge() {
    let index = build("tickmath-checked", "tick_checked");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "TickCheckedTest")
        .unwrap();
    let mut options = Options::default();
    options.config.merge_diamonds = true;
    // Forking at every bit would run for minutes: cap the paths so a refusal fails fast.
    options.config.path_limit = 16;
    let results = runner::run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap();
    assert!(
        matches!(
            verdict(&results, "check_the_price_is_positive(int24)"),
            Verdict::Pass { paths: 1 }
        ),
        "{results:?}"
    );
}

/// TickMath v4 over every tick fails only at tick -887272, and the solvers don't find it in
/// 5 s: merging its exponent diamonds leaves one path, the branch checker's bisection narrows
/// |tick| to 887272, and with |tick| pinned the query is easy. With the in-house stages off,
/// the same limit leaves it unknown.
#[test]
fn bisection_narrows_tickmath_to_the_tick_that_fails() {
    let index = build("tickmath", "tick_strict");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "TickStrictTest")
        .unwrap();
    let signature = "check_the_price_is_above_the_minimum(int24)";
    let run = |in_house: bool| {
        let mut options = Options {
            solver: ouroboros_smt::Solver::default().with_time_limit_ms(5_000),
            ..Options::default()
        };
        options.config.merge_diamonds = true;
        options.config.branch_budget.exact = in_house;
        runner::run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap()
    };
    let found = run(true);
    let Verdict::Fail { counterexample } = verdict(&found, signature) else {
        panic!("{:?}", verdict(&found, signature));
    };
    assert_eq!(
        counterexample.as_slice(),
        [("tick".to_owned(), "-887272".to_owned())]
    );
    let alone = run(false);
    assert!(
        matches!(verdict(&alone, signature), Verdict::Unknown { .. }),
        "{:?}",
        verdict(&alone, signature)
    );
}

#[test]
fn a_high_word_written_from_halves_is_the_products() {
    let results = run_fixture("basic", "SplitHighWordTest");
    expect_verdicts(
        &results,
        &[
            ("check_karatsuba(uint256,uint256)", true),
            ("check_mulhu(uint256,uint256)", true),
            ("check_a_lost_carry_fails(uint256,uint256)", false),
        ],
    );
}

#[test]
fn a_cheat_argument_with_few_values_splits_the_path() {
    let results = run_fixture("basic", "CheatArgumentValuesTest");
    expect_verdicts(
        &results,
        &[
            ("check_a_size_chosen_by_a_condition(bool)", true),
            ("check_a_bounded_array_length(uint8)", true),
            ("check_a_bounded_array_length_fails(uint8)", false),
            ("check_a_nonce_chosen_with_its_account(bool,bool)", true),
        ],
    );
    let Verdict::Stuck(stuck) = verdict(&results, "check_an_open_size(uint16)") else {
        panic!("{:?}", verdict(&results, "check_an_open_size(uint16)"));
    };
    assert!(
        stuck
            .iter()
            .all(|at| at.reason == StuckReason::SymbolicCheatArgument),
        "{stuck:?}"
    );
}

#[test]
fn signed_fixed_point_products_round_down() {
    let results = run_fixture("basic", "SignedFixedPointTest");
    expect_verdicts(
        &results,
        &[
            (
                "check_magnitudes_multiply_within_a_unit(int128,int128)",
                true,
            ),
            (
                "check_magnitudes_multiply_exactly_fails(int128,int128)",
                false,
            ),
        ],
    );
}

/// `--sample`: a draw that fails the test is its verdict; without one, the symbolic run's
/// stands. A test's own `@custom:halmos --sample` samples it without the flag.
#[test]
fn a_sampled_draw_that_fails_is_the_verdict() {
    let count = "check_count(uint8)";
    let fails = |n: &str| Verdict::Fail {
        counterexample: vec![(String::from("n"), String::from(n))],
    };
    let plain = run_fixture("basic", "SampleTest");
    for test in [count, "check_scaled(uint256[8])"] {
        assert!(
            matches!(verdict(&plain, test), Verdict::Bounded { .. }),
            "{plain:?}"
        );
    }
    assert_eq!(verdict(&plain, "check_tagged(uint8)"), &fails("9"));
    assert!(
        matches!(
            verdict(&plain, "check_holds(uint256)"),
            Verdict::Pass { .. }
        ),
        "{plain:?}"
    );
    let options = Options {
        command_line: Overrides::parse("--sample 1000").unwrap(),
        ..Options::default()
    };
    let sampled = run_fixture_with("basic", "SampleTest", "SampleTestSampled", &options);
    assert_eq!(verdict(&sampled, count), &fails("7"));
    assert!(
        matches!(
            verdict(&sampled, "check_scaled(uint256[8])"),
            Verdict::Fail { .. }
        ),
        "{sampled:?}"
    );
    assert!(
        matches!(
            verdict(&sampled, "check_holds(uint256)"),
            Verdict::Pass { .. }
        ),
        "{sampled:?}"
    );
}

/// A setUp() the concrete interpreter can't run alone leaves the test to the symbolic run,
/// and `-v` says why.
#[test]
fn sampling_skips_a_set_up_the_interpreter_cannot_run() {
    let args = [
        "--contract",
        "SampleSymbolicSetUpTest",
        "--sample",
        "1000",
        "-v",
    ];
    let (code, stdout, stderr) = ouroboros("sample_symbolic_set_up", &args);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert!(stdout.contains("[BOUNDED] check_count(uint8)"), "{stdout}");
    assert!(
        stderr.contains("sample: the concrete interpreter can't set the test up"),
        "{stderr}"
    );
    let args = ["--contract", "SampleTest", "--sample", "1000", "-v"];
    let (code, stdout, stderr) = ouroboros("sample_flag", &args);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stdout.contains("[FAIL] check_count(uint8)"), "{stdout}");
    assert!(stderr.contains("sample: draw "), "{stderr}");
}

/// An `optimize…` test's verdict is the largest value it returns: proven when every path is
/// bounded by it, the draws' best where the loop bound cuts the paths, the solver's where
/// no draw takes the one input that returns it.
#[test]
fn an_optimize_test_reports_its_largest_value() {
    let results = run_fixture("basic", "OptimizeTest");
    let max = |test: &str| {
        let Verdict::Max { value, open, .. } = verdict(&results, test) else {
            panic!("{test}: {results:?}");
        };
        (value.to_string(), open.clone())
    };
    assert_eq!(
        max("optimize_floor_error(uint64)"),
        (String::from("6"), None)
    );
    assert_eq!(max("optimize_negative(uint8)"), (String::from("-5"), None));
    assert_eq!(max("optimize_needle(uint256)"), (String::from("100"), None));
    let Verdict::Max { inputs, .. } = verdict(&results, "optimize_needle(uint256)") else {
        unreachable!("checked above");
    };
    assert_eq!(
        inputs,
        &[(
            String::from("x"),
            String::from(
                "754455208733257273912639209562977594466258998279217530248697465039733064107"
            )
        )]
    );
    assert_eq!(
        max("optimize_one_path(uint32)"),
        (String::from("1000002"), None)
    );
    assert_eq!(
        max("optimize_last_path(uint256,uint16)"),
        (String::from("43453"), None)
    );
    let (value, open) = max("optimize_loop(uint8)");
    assert_eq!(value, "255");
    assert!(
        open.is_some_and(|reason| reason.starts_with("the exploration was cut")),
        "{results:?}"
    );
    assert!(
        matches!(verdict(&results, "optimize_unsigned(uint8)"), Verdict::Error(reason) if reason.contains("one int256")),
        "{results:?}"
    );
    assert_eq!(
        verdict(&results, "optimize_reverts(uint8)"),
        &Verdict::RevertAll { limits: Vec::new() }
    );
}

/// Past `--optimize-time` the symbolic search stops, and the draws' value is the verdict,
/// not proven the largest.
#[test]
fn an_optimize_test_reports_what_it_found_when_its_time_runs_out() {
    let options = Options {
        command_line: Overrides::parse("--optimize-time 0").unwrap(),
        ..Options::default()
    };
    let results = run_fixture_with("basic", "OptimizeTest", "OptimizeTestTimed", &options);
    let Verdict::Max { value, open, .. } = verdict(&results, "optimize_floor_error(uint64)") else {
        panic!("{results:?}");
    };
    assert_eq!(value.to_string(), "6");
    assert_eq!(
        open.as_deref(),
        Some("the search stopped at --optimize-time, 0 s")
    );
}

/// An objective without arguments is worth what calls make it, so its value after `setUp()`
/// alone is no largest: the verdict says what searches further.
#[test]
fn an_objective_of_calls_is_not_proven_without_them() {
    let results = run_fixture("basic", "DripperTest");
    let Verdict::Max { value, open, .. } = verdict(&results, "optimize_taken()") else {
        panic!("{results:?}");
    };
    assert_eq!(value.to_string(), "0");
    assert_eq!(
        open.as_deref(),
        Some("no calls were made after setUp(): `ouroboros fuzz` searches for them")
    );
}

/// Without the solver, an amount is climbed to the exact peak no draw or mutation hits.
#[test]
fn an_optimize_tests_amounts_are_climbed_before_the_solver() {
    let options = Options {
        command_line: Overrides::parse("--optimize-time 0").unwrap(),
        ..Options::default()
    };
    let results = run_fixture_with("basic", "PeakTest", "PeakTestTimed", &options);
    let Verdict::Max { value, .. } = verdict(&results, "optimize_peak(uint256)") else {
        panic!("{results:?}");
    };
    assert_eq!(value.to_string(), "0");
}

/// A `rounding…` test reports the largest error it finds each way, the value returned minus
/// the exact value of the same arithmetic: a floor is only below, the round-up idioms only
/// above, dividing before multiplying scales the loss, and a 512-bit `mulDiv` floors.
#[test]
fn a_rounding_test_reports_its_largest_errors_each_way() {
    let results = run_fixture("basic", "RoundingTest");
    let ways = |test: &str| {
        let Verdict::Rounding { above, below } = verdict(&results, test) else {
            panic!("{test}: {results:?}");
        };
        (
            above.as_ref().map(|rounded| rounded.error.clone()),
            below.as_ref().map(|rounded| rounded.error.clone()),
        )
    };
    let under_one = |error: &Option<String>, sign: &str| {
        error
            .as_deref()
            .is_some_and(|error| error.starts_with(&format!("{sign}0.")))
    };
    for test in [
        "rounding_mul_down(uint128,uint128)",
        "rounding_full_mul_div(uint256,uint256,uint256)",
    ] {
        let (above, below) = ways(test);
        assert!(
            above.is_none() && under_one(&below, "-"),
            "{test}: {results:?}"
        );
    }
    for test in [
        "rounding_mul_up(uint128,uint128)",
        "rounding_div_up(uint96,uint96)",
        "rounding_mul_div_up(uint96,uint96,uint96)",
        "rounding_full_mul_div_up(uint256,uint256,uint256)",
        "rounding_flag_last(uint96,uint96,uint96)",
        "rounding_added_twice(uint128)",
    ] {
        let (above, below) = ways(test);
        assert!(
            under_one(&above, "") && below.is_none(),
            "{test}: {results:?}"
        );
    }
    assert_eq!(ways("rounding_exact(uint128,uint128)"), (None, None));
    assert_eq!(ways("rounding_late_equal(uint8)"), (None, None));
    assert_eq!(
        ways("rounding_pinned(uint8)"),
        (None, Some(String::from("-0.1")))
    );
    // Up to nearly 1e18 below: 18 digits before the point.
    let (above, below) = ways("rounding_divide_first(uint128,uint128)");
    assert!(above.is_none(), "{results:?}");
    let below = below.unwrap();
    assert_eq!(below.split('.').next().map(str::len), Some(19), "{below}");
    // About 2^99 below: 30 digits.
    let (above, below) = ways("rounding_full_mul_div_of_floor(uint128)");
    assert!(above.is_none(), "{results:?}");
    let below = below.unwrap();
    assert_eq!(below.split('.').next().map(str::len), Some(31), "{below}");
    let Verdict::Rounding {
        below: Some(rounded),
        ..
    } = verdict(&results, "rounding_mul_down(uint128,uint128)")
    else {
        unreachable!("checked above");
    };
    assert_eq!(
        rounded
            .inputs
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["a", "b"]
    );
    assert!(
        matches!(verdict(&results, "rounding_two_values(uint8)"), Verdict::Error(reason) if reason.contains("one number")),
        "{results:?}"
    );
    assert!(
        matches!(verdict(&results, "rounding_reverts(uint8)"), Verdict::Unknown { reason, .. }
            if reason == "no value was found; none of 10000 draws of the arguments returned"),
        "{results:?}"
    );
}

#[test]
fn a_helper_named_like_an_optimize_or_rounding_test_is_not_one() {
    let results = run_fixture("basic", "PrefixedHelpersTest");
    let mut tests: Vec<&str> = results
        .iter()
        .map(|result| result.signature.as_str())
        .collect();
    tests.sort_unstable();
    assert_eq!(
        tests,
        ["check_nothing()", "optimizeThree()", "roundingThird(uint8)"]
    );
}

/// A search that found no value says REVERT_ALL only if it looked everywhere its limits allow.
#[test]
fn an_optimize_test_without_a_value_says_what_cut_the_search() {
    let results = run_fixture("basic", "NothingFoundTest");
    let shown = |test: &str| {
        let (label, detail) = runner::show(verdict(&results, test));
        format!("{label} {detail}")
    };
    assert_eq!(
        shown("optimize_lengths(bytes)"),
        "REVERT_ALL every path reverted; only lengths data in {0,65,1024}"
    );
    assert_eq!(
        shown("optimize_assumed_away(bytes)"),
        "VACUOUS no input reaches the end of any path; only lengths data in {0,65,1024}"
    );
    assert!(
        shown("optimize_past_the_loop_bound(uint256)")
            .starts_with("UNKNOWN no value was found; the exploration was cut: cut at the loop"),
        "{results:?}"
    );
    assert!(
        shown("optimize_unsupported(uint256)").contains("UnsupportedCheatcode"),
        "{results:?}"
    );
    assert!(
        matches!(
            verdict(&results, "optimize_unsupported(uint256)"),
            Verdict::Stuck(_)
        ),
        "{results:?}"
    );
    assert!(
        shown("optimize_after_calls()")
            .starts_with("UNKNOWN no value was found; no calls were made after setUp()"),
        "{results:?}"
    );
}

/// What an invariant, `afterInvariant`, `setUp` or the constructor assumed bounds an invariant
/// as it does a check test, also where the search closes: forge fails two of these.
#[test]
fn an_invariant_names_what_its_own_call_and_the_set_up_assumed() {
    for (contract, test) in [
        ("AssumedGasInvariantTest", "invariant_stores()"),
        ("AssumedGasAfterInvariantTest", "invariant_true()"),
        ("AssumedGasSetUpTest", "check_stored()"),
        ("AssumedGasSetUpTest", "invariant_stored()"),
        ("AssumedGasConstructorTest", "invariant_stored()"),
        ("AssumedGasGetterTest", "invariant_right_is_off()"),
    ] {
        let results = run_fixture("basic", contract);
        assert!(
            matches!(
                verdict(&results, test),
                Verdict::Bounded { limits, .. } if matches!(limits[..], [Limit::CallGas(_)])
            ),
            "{contract}: {results:?}"
        );
    }
    let options = Options {
        profit: true,
        ..Options::default()
    };
    let contract = "AssumedGasProfitTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    assert!(
        matches!(
            verdict(&results, "invariant_true()"),
            Verdict::Bounded { .. }
        ),
        "{results:?}"
    );
    assert!(
        matches!(verdict(&results, "profit()"), Verdict::Pass { .. }),
        "{results:?}"
    );
    let results = run_fixture("basic", "AssumedPreimageInvariantTest");
    assert!(
        matches!(
            verdict(&results, "invariant_no_preimage()"),
            Verdict::Bounded { limits, .. }
                if limits.iter().any(|limit| matches!(limit, Limit::Preimage(_)))
        ),
        "{results:?}"
    );
    let results = run_fixture("basic", "AssumedReentryInvariantTest");
    assert!(
        matches!(
            verdict(&results, "invariant_shallow()"),
            Verdict::Bounded { limits, .. } if limits.contains(&Limit::Reentry(1))
        ),
        "{results:?}"
    );
}

/// REVERT_ALL and VACUOUS name the limits they hold within, as BOUNDED does: a length or a
/// depth past them may pass.
#[test]
fn a_verdict_that_checked_nothing_names_its_limits() {
    let checks = run_fixture("basic", "NothingFoundTest");
    let invariants = run_fixture("basic", "NothingFoundInvariantTest");
    let shown = |results: &[TestResult], test: &str| {
        let (label, detail) = runner::show(verdict(results, test));
        format!("{label} {detail}")
    };
    assert_eq!(
        shown(&checks, "check_lengths_revert(bytes)"),
        "REVERT_ALL every path reverted; only lengths data in {0,65,1024}"
    );
    assert_eq!(
        shown(&checks, "check_lengths_assumed_away(bytes)"),
        "VACUOUS no input reaches the end of any path; only lengths data in {0,65,1024}"
    );
    assert_eq!(
        shown(&invariants, "invariant_reverts()"),
        "REVERT_ALL every path reverted; only lengths Gate.put.data in {0,65,1024}; \
         only sequences of up to 2 calls"
    );
    assert_eq!(
        shown(&invariants, "invariant_assumed_away()"),
        "VACUOUS no input reaches the end of any path; only lengths Gate.put.data in \
         {0,65,1024}; only sequences of up to 2 calls"
    );
    // A call cut where it enters the test is behaviour no path explored, as a cut loop is.
    let cut = run_fixture("basic", "NothingFoundReentryInvariantTest");
    let Verdict::Bounded { paths: 0, limits } = verdict(&cut, "invariant_reverts()") else {
        panic!("{cut:?}");
    };
    assert!(
        limits
            .iter()
            .any(|limit| matches!(limit, Limit::HarnessReentry(_))),
        "{limits:?}"
    );
}

fn hunt(contract: &str, seconds: u64) -> Vec<TestResult> {
    let mut options = Options {
        // Starts too shallow: the bug takes two calls.
        hunt: Some(Duration::from_secs(seconds)),
        // As a tag or `--invariant-depth` sets it, on top of the options.
        command_line: Overrides {
            invariant_depth: Some(1),
            ..Overrides::default()
        },
        ..Options::default()
    };
    options.config.loop_bound = None;
    run_fixture_with("basic", contract, contract, &options)
}

#[test]
fn a_hunt_gets_past_a_call_whose_paths_do_not_run_out() {
    let results = hunt("HuntInvariantTest", 15);
    let found = verdict(&results, "invariant_not_broken()");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
    let held = verdict(&results, "invariant_armed_once()");
    assert!(matches!(held, Verdict::NotFound { .. }), "{results:?}");
}

#[test]
fn a_hunt_finds_failures_and_proves_nothing() {
    let results = hunt("HuntCheckTest", 15);
    for (test, fails) in [
        ("check_holds(uint8)", false),
        ("check_reverts(uint8)", false),
        ("check_fails(uint256)", true),
    ] {
        let verdict = verdict(&results, test);
        assert_eq!(
            matches!(verdict, Verdict::Fail { .. }),
            fails,
            "{results:?}"
        );
        assert_eq!(
            matches!(verdict, Verdict::NotFound { .. }),
            !fails,
            "{results:?}"
        );
    }
}

#[test]
fn one_failure_ends_a_hunts_round_for_every_invariant() {
    let mut options = Options {
        hunt: Some(Duration::from_secs(15)),
        hunt_workers: 1,
        invariant_depth: 3,
        ..Options::default()
    };
    options.config.loop_bound = None;
    let contract = "HuntOneFailureTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    for result in &results {
        let fails = result.signature == "invariant_not_broken()";
        assert_eq!(
            matches!(result.verdict, Verdict::Fail { .. }),
            fails,
            "{results:?}"
        );
        // No state is two calls deep.
        assert!(
            result.states.iter().skip(2).all(|&states| states == 0),
            "{results:?}"
        );
        assert_eq!(result.first_to_finish, fails, "{results:?}");
    }
}

#[test]
fn an_invariant_another_ones_failure_cut_short_says_so() {
    let mut options = Options {
        hunt: Some(Duration::from_secs(15)),
        hunt_workers: 1,
        invariant_depth: 3,
        ..Options::default()
    };
    options.config.loop_bound = None;
    let contract = "HuntSmallFailureTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    let found = verdict(&results, "invariant_off()");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
    let Verdict::NotFound { rounds: 1, left } = verdict(&results, "invariant_there()") else {
        panic!("{results:?}");
    };
    assert_eq!(left, "left paths or states out");
}

#[test]
fn a_hunt_out_of_time_found_nothing() {
    for contract in ["HuntInvariantTest", "HuntCheckTest"] {
        for result in hunt(contract, 0) {
            assert!(
                matches!(result.verdict, Verdict::NotFound { .. }),
                "{result:?}"
            );
        }
    }
}

#[test]
fn a_hunt_puts_calls_inside_bytes_arguments() {
    let test = "check_nobody_takes_it()";
    let results = hunt("HuntNestedTest", 30);
    let found = verdict(&results, test);
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
    let results = run_fixture("basic", "HuntNestedTest");
    let bounded = verdict(&results, test);
    assert!(matches!(bounded, Verdict::Bounded { .. }), "{results:?}");
}

#[test]
fn a_hunt_follows_a_long_sequence_past_calls_that_lead_nowhere() {
    let results = hunt("HuntSequenceTest", 60);
    let found = verdict(&results, "invariant_nobody_leaps()");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
}

#[test]
fn a_hunts_workers_find_what_one_does_and_no_more() {
    let mut options = Options {
        hunt: Some(Duration::from_secs(15)),
        hunt_workers: 3,
        command_line: Overrides {
            invariant_depth: Some(1),
            ..Overrides::default()
        },
        ..Options::default()
    };
    options.config.loop_bound = None;
    let contract = "HuntInvariantTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    let [_, _] = results.as_slice() else {
        panic!("one result for each invariant: {results:?}");
    };
    let found = verdict(&results, "invariant_not_broken()");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
    let held = verdict(&results, "invariant_armed_once()");
    assert!(matches!(held, Verdict::NotFound { .. }), "{results:?}");
}

#[test]
fn a_round_cut_short_judges_what_it_found() {
    let mut options = Options {
        hunt: Some(Duration::from_secs(10)),
        hunt_memory: 1 << 20,
        ..Options::default()
    };
    options.config.loop_bound = None;
    let contract = "HuntCutShortTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    let found = verdict(&results, "invariant_not_broken()");
    assert!(matches!(found, Verdict::Fail { .. }), "{results:?}");
}

#[test]
fn a_hunt_ends_with_its_time_when_no_round_may_hold_anything() {
    let mut options = Options {
        hunt: Some(Duration::from_secs(1)),
        hunt_memory: 0,
        ..Options::default()
    };
    options.config.loop_bound = None;
    let contract = "HuntInvariantTest";
    let results = run_fixture_with("basic", contract, contract, &options);
    for result in &results {
        assert!(
            matches!(result.verdict, Verdict::NotFound { .. }),
            "{results:?}"
        );
    }
}
