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
    let (index, options) = fork_project(options, dir, Vec::new(), Vec::new());
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    runner::run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap()
}

/// The `fork` fixture built into `dir`, and `options` with the offline fork set: the vault,
/// the empty accounts a run touches, and `more` accounts and `more_slots`.
fn fork_project(
    options: Options,
    dir: &str,
    more: Vec<(Address, Remote)>,
    more_slots: Vec<((Address, U256), U256)>,
) -> (Index, Options) {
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
    // Returns slot `calldata[0..32]`, or with 64 bytes of calldata sets it to the rest.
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
        fork: Some(std::sync::Arc::new(Fork::offline(
            block,
            accounts.into_iter().chain(more),
            slots.into_iter().chain(more_slots),
        ))),
        ..options
    };
    (build("fork", dir), options)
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

/// `ForkProxyTargetTest` over a fork holding, at `0xD71B1`, `basic`'s `Erc1967Proxy` in front
/// of its `Drip` at `0xD71B0`, with the wei `drip` pays: the test names the proxy, which
/// setUp never touches.
fn fork_proxy(dir: &str) -> (Index, Options) {
    const PROXY: Address = address!("0x00000000000000000000000000000000000D71B1");
    const DRIP: Address = address!("0x00000000000000000000000000000000000D71B0");
    let slot = U256::from_be_bytes(hex!(
        "360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc"
    ));
    let remote = |code: Vec<u8>, balance: u64| Remote {
        code: code.into(),
        balance: U256::from(balance),
        nonce: 1,
    };
    fork_project(
        Options::default(),
        dir,
        vec![
            (
                PROXY,
                remote(super::target::deployed_code("Erc1967Proxy"), 1),
            ),
            (DRIP, remote(super::target::deployed_code("Drip"), 0)),
        ],
        vec![
            ((PROXY, U256::ZERO), U256::ZERO),
            ((PROXY, slot), U256::from_be_slice(DRIP.as_slice())),
        ],
    )
}

/// A named fork proxy setUp never touched is still a target, called by its implementation's
/// functions, as `--target` calls one: the search calls `drip()` at the proxy.
#[test]
fn a_named_fork_proxy_is_called_by_its_implementations_functions() {
    let (index, options) = fork_proxy("fork_proxy_target");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ForkProxyTargetTest")
        .unwrap();
    let options = Options {
        invariant_depth: 1,
        ..options
    };
    let results = runner::run_contract(&mut ExprPool::new(), &index, artifact, &options).unwrap();
    let shown = sequence(verdict(&results, "invariant_never_dripped()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    assert!(
        shown[0].starts_with("0x00000000000000000000000000000000000D71B1.fn@"),
        "{shown:?}"
    );
}

/// The fuzzer takes the same targets: it calls `drip()` at the named proxy.
#[test]
fn the_fuzzer_calls_a_named_fork_proxy_by_its_implementations_functions() {
    let (index, options) = fork_proxy("fork_proxy_fuzz");
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "ForkProxyTargetTest")
        .unwrap();
    let settings = ouroboros_forge::fuzz::Settings {
        calls: 200,
        seed: 1,
        max_states: 1000,
        shrink_limit: 1000,
        max_chain: ouroboros_forge::fuzz::MAX_CHAIN,
        timeout: None,
        max_tree_bytes: usize::MAX,
        unblock: 0,
        symbolic_worker: false,
        domains: None,
        jobs: 1,
    };
    let run = ouroboros_forge::fuzz::run(artifact, &index, &options, settings);
    let shown = sequence(verdict(&run.results, "invariant_never_dripped()"));
    assert!(
        shown
            .first()
            .is_some_and(|call| call.starts_with("0x00000000000000000000000000000000000D71B1.fn@")),
        "{shown:?}"
    );
}
