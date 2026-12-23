//! The runner over a fork: `ForkSlotsTest` (`fixtures/fork`) reads a fork's account at a
//! symbolic key, and refinement against the fork's slots decides it. Run without the
//! reference replay, which has no fork.

use super::*;

use alloy_primitives::{B256, Bytes, hex};
use ouroboros_evm::forge_env::{LIBRARY_DEPLOYER, SENDER, TEST_CONTRACT};
use ouroboros_fork::{BlockEnv, Fork, Remote};

/// `ForkSlotsTest` over an offline fork with its vault, and empty accounts for the sender,
/// the test contract, the library deployer the replay's setup touches and the block's
/// coinbase, as an endpoint answers them.
fn run_fork_slots(refinements: usize, dir: &str) -> Vec<TestResult> {
    run_fork_contract(
        "ForkSlotsTest",
        Options {
            refinements,
            ..Options::default()
        },
        dir,
    )
}

/// `contract` of the `fork` fixture over the offline fork, under `options` with the fork set.
fn run_fork_contract(contract: &str, options: Options, dir: &str) -> Vec<TestResult> {
    const VAULT: Address = address!("0x000000000000000000000000000000000000F0bb");
    let block = BlockEnv {
        chain_id: 1,
        number: 100,
        timestamp: U256::from(1000),
        coinbase: Address::ZERO,
        prevrandao: B256::ZERO,
        gas_limit: U256::from(30_000_000u32),
        base_fee: U256::ZERO,
    };
    // Returns slot `calldata[0..32]`.
    let vault = Remote {
        code: Bytes::from_static(&hex!(
            "366040146013576000355460005260206000f35b6020356000355500"
        )),
        balance: U256::ZERO,
        nonce: 1,
    };
    let accounts = [
        (VAULT, vault),
        (SENDER, Remote::default()),
        (TEST_CONTRACT, Remote::default()),
        (LIBRARY_DEPLOYER, Remote::default()),
        (Address::ZERO, Remote::default()),
        // `ForkSlotsInvariantTest`'s reader, created by the test contract at nonce 1, and
        // the invariant search's default senders.
        (
            address!("0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f"),
            Remote::default(),
        ),
        (
            address!("0x0000000000000000000000000000000000010000"),
            Remote::default(),
        ),
        (
            address!("0x0000000000000000000000000000000000020000"),
            Remote::default(),
        ),
        (
            address!("0x0000000000000000000000000000000000030000"),
            Remote::default(),
        ),
    ];
    let slots = [(0u8, 7u8), (1, 9), (2, 0), (3, 5)]
        .map(|(key, value)| ((VAULT, U256::from(key)), U256::from(value)));
    let options = Options {
        fork: Some(std::sync::Arc::new(Fork::offline(block, accounts, slots))),
        ..options
    };
    let index = build("fork", dir);
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    runner::run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap()
}

#[test]
fn a_symbolic_key_over_fork_storage_is_refined_to_the_forks_slots() {
    let results = run_fork_slots(8, "fork_slots");
    let found = verdict(&results, "check_no_slot_holds_9(uint256)");
    assert!(
        matches!(found, Verdict::Fail { counterexample } if counterexample.iter().any(|(_, value)| value == "1")),
        "{found:?}"
    );
    let proved = verdict(&results, "check_no_slot_holds_8(uint256)");
    assert!(matches!(proved, Verdict::Pass { .. }), "{proved:?}");
}

/// With a solver that answers unknown and no refinement, only the path's witness, its slots fetched from
/// the fork, can show the failure.
#[test]
fn a_witness_over_fork_slots_fails_at_the_forks_values() {
    let options = Options {
        refinements: 0,
        solver: ouroboros_smt::Solver::new(unknown_solver("unknown-solver-fork-witness")),
        ..Options::default()
    };
    let results = run_fork_contract("ForkSlotsTest", options, "fork_slots_witness");
    let found = verdict(&results, "check_no_slot_is_set(uint256)");
    assert!(matches!(found, Verdict::Fail { .. }), "{found:?}");
}

#[test]
fn without_refinement_unfetched_fork_slots_are_a_mismatch() {
    let results = run_fork_slots(0, "fork_slots_unrefined");
    let found = verdict(&results, "check_no_slot_holds_8(uint256)");
    assert!(matches!(found, Verdict::ReplayMismatch { .. }), "{found:?}");
}

/// Under `--early-exit-fastest` a failure is first judged by the path's witness alone,
/// whose unfetched slots may hold 8; that judgement leaves a query over a fork's slots to
/// refinement, so the invariant passes rather than replaying a made-up slot.
#[test]
fn early_exit_leaves_a_witness_over_fork_slots_to_refinement() {
    let options = Options {
        refinements: 8,
        invariant_depth: 1,
        early_exit_fastest: true,
        early_exit: true,
        ..Options::default()
    };
    let results = run_fork_contract("ForkSlotsInvariantTest", options, "fork_slots_invariant");
    let found = verdict(&results, "invariant_no_slot_kept_is_8()");
    assert!(
        matches!(found, Verdict::Pass { .. } | Verdict::Bounded { .. }),
        "{found:?}"
    );
}

/// The default search over states reached on the fork's real slots still finds `read(1)`,
/// which keeps slot 1's 9.
#[test]
fn an_invariant_over_fork_slots_fails_at_a_real_slot() {
    let options = Options {
        refinements: 8,
        invariant_depth: 1,
        ..Options::default()
    };
    let results = run_fork_contract("ForkSlotsInvariantTest", options, "fork_slots_invariant_9");
    let found = verdict(&results, "invariant_no_slot_kept_is_9()");
    assert!(
        matches!(found, Verdict::Fail { counterexample } if counterexample.iter().any(|(_, value)| value.starts_with("SlotReader.read(1) "))),
        "{found:?}"
    );
}

/// States that only made-up slot values reach are dropped, and the verdict says so rather
/// than passing.
#[test]
fn states_no_real_slot_reaches_bound_the_invariant() {
    let options = Options {
        refinements: 8,
        invariant_depth: 2,
        ..Options::default()
    };
    let results = run_fork_contract("ForkEightInvariantTest", options, "fork_slots_eight");
    let found = verdict(&results, "invariant_nothing_kept()");
    assert!(
        matches!(found, Verdict::Bounded { limits, .. } if limits.contains(&Limit::ForkStorage)),
        "{found:?}"
    );
}
