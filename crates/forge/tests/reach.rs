//! The fuzzer's magic values (`ouroboros_forge::reach::constants`): the constants a deployed
//! contract's code can reach, folded, on the `reach` fixture.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::sync::Arc;

use alloy_primitives::{U256, keccak256};
use ouroboros_forge::artifacts::Project;
use ouroboros_forge::reach;

use common::build_fixture;

mod common;

/// The `reach` fixture's project, as its build into `dir` records it.
fn project(dir: &str) -> Project {
    let (_, index) = build_fixture("reach", dir);
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "Reach")
        .unwrap();
    (*artifact.project).clone()
}

/// A project of `sources`, by name and text, as no build left them on disk.
fn in_memory(remappings: &[&str], sources: &[(&str, &str)]) -> Project {
    Project {
        remappings: remappings
            .iter()
            .map(|&remapping| remapping.to_owned())
            .collect(),
        sources: sources
            .iter()
            .map(|&(name, text)| (name.to_owned(), Arc::from(text)))
            .collect(),
    }
}

#[test]
fn a_contract_has_the_constants_its_entry_points_reach_folded() {
    let project = project("reach_folded");
    assert_eq!(project.remappings, ["fees/=src/fees/"]);
    let constants = reach::constants(&project, &[("src/Reach.sol", "Reach")]).unwrap();
    // `keccak256("reach.slot")`'s preimage, for `bytes` and `string` arguments.
    assert_eq!(
        constants.strings,
        [b"cap".to_vec(), b"magic".to_vec(), b"reach.slot".to_vec()]
    );
    let words = constants.words;
    let reached = [
        (
            7919,
            "a library function it calls, through the remapped import",
        ),
        (10_000, "the same"),
        (5003, "a modifier's argument"),
        (13, "a modifier"),
        (
            2003,
            "the override the modifier's call of `limit()` dispatches to",
        ),
        (11, "an override"),
        (3001, "the base function it calls through `super`"),
        (7, "a state variable's initializer"),
        (2011, "a public override"),
        (0xC0_FFEE, "a file-level constant it reads"),
        (u64::MAX, "a member, `type(uint64).max`"),
    ];
    for (number, why) in reached {
        assert!(
            words.contains(&U256::from(number)),
            "{why}: {number} not in {words:?}"
        );
    }
    assert!(words.contains(&U256::from((1u64 << 40) - 1)), "{words:?}");
    // A negation, as its two's complement word.
    assert!(words.contains(&(U256::ZERO - U256::from(5))), "{words:?}");
    assert!(
        words.contains(&U256::from_be_bytes(keccak256("reach.slot").0)),
        "{words:?}"
    );
    // The overridden base functions, an unused library function and helper and the constant
    // only it reads, and what only a contract it doesn't deploy mentions.
    for number in [1009, 1013, 6143, 8191, 6151, 4093] {
        assert!(
            !words.contains(&U256::from(number)),
            "{number} in {words:?}"
        );
    }
    // `this.deposit.selector`, which a word holds left-aligned.
    let mut selector = [0u8; 32];
    selector[..4].copy_from_slice(&keccak256("deposit(uint256,int256)")[..4]);
    assert!(!words.contains(&U256::from_be_bytes(selector)), "{words:?}");
    assert!(words.is_sorted());
}

#[test]
fn each_contract_named_adds_its_own_constants() {
    let project = project("reach_each");
    let words = reach::constants(
        &project,
        &[("src/Reach.sol", "Reach"), ("src/Reach.sol", "ReachTest")],
    )
    .unwrap()
    .words;
    assert!(words.contains(&U256::from(4093)), "{words:?}");
    assert!(words.contains(&U256::from(7919)), "{words:?}");
}

#[test]
fn a_contract_solar_doesnt_find_is_an_error() {
    let project = project("reach_missing");
    let error = reach::constants(&project, &[("src/Reach.sol", "Missing")]).unwrap_err();
    assert!(
        error.contains("no contract `Missing` in src/Reach.sol"),
        "{error}"
    );
}

#[test]
fn the_builds_texts_are_compiled_with_its_remappings_not_the_disks() {
    let project = in_memory(
        &["lib/=deps/lib/"],
        &[
            (
                "src/T.sol",
                "import {K} from \"lib/K.sol\"; contract T { function f(uint x) external pure returns (bool) { return x == K; } }",
            ),
            ("deps/lib/K.sol", "uint256 constant K = 4099;"),
        ],
    );
    let constants = reach::constants(&project, &[("src/T.sol", "T")]).unwrap();
    assert!(constants.words.contains(&U256::from(4099)), "{constants:?}");
}

#[test]
fn a_source_the_build_didnt_read_is_an_error() {
    let project = in_memory(&[], &[("src/T.sol", "contract T {}")]);
    let error = reach::constants(&project, &[("src/U.sol", "U")]).unwrap_err();
    assert!(
        error.contains("the build read no source src/U.sol"),
        "{error}"
    );
}

#[test]
fn a_source_solar_cant_parse_is_an_error() {
    let project = in_memory(
        &[],
        &[("src/Bad.sol", "contract Bad { function f( external {} }")],
    );
    let error = reach::constants(&project, &[("src/Bad.sol", "Bad")]).unwrap_err();
    assert!(error.contains("expected"), "{error}");
}

/// solc 0.7 negates a `uint256`, which Solar's analysis rejects: as Foundry's dictionary does,
/// the source's literals are taken instead, unreachable ones too, with Solar's diagnostics.
#[test]
fn a_source_solar_parses_but_cant_analyse_gives_its_literals() {
    let project = in_memory(
        &[],
        &[(
            "src/Old.sol",
            "pragma solidity 0.7.5; contract Old { \
             address constant OWNER = 0x00000000000000000000000000000000000Fe11a; \
             function f(uint256 d) external pure returns (uint256) { \
             if (d == 4099) { return -d & d; } int256 n = -6; return 2 ether + uint256(n); } \
             function unused() internal pure returns (bytes memory) { return hex\"beef\"; } \
             function g(string calldata s) external pure returns (bool) { \
             return keccak256(bytes(s)) == keccak256(\"open\"); } }",
        )],
    );
    let constants = reach::constants(&project, &[("src/Old.sol", "Old")]).unwrap();
    let diagnostics = constants.literals_only.unwrap();
    assert!(diagnostics.contains("unary operator"), "{diagnostics}");
    for word in [
        U256::from(4099),
        U256::from(6),
        U256::ZERO - U256::from(6),
        U256::from(2) * U256::from(10).pow(U256::from(18)),
        U256::from(0xfe11a),
    ] {
        assert!(
            constants.words.contains(&word),
            "{word}: {:?}",
            constants.words
        );
    }
    assert_eq!(constants.strings, [b"open".to_vec(), vec![0xbe, 0xef]]);
}

#[test]
fn a_remapping_solar_cant_read_is_an_error() {
    let project = in_memory(&["no equals sign"], &[("src/Bad.sol", "contract Bad {}")]);
    let error = reach::constants(&project, &[("src/Bad.sol", "Bad")]).unwrap_err();
    assert!(error.contains("remapping `no equals sign`"), "{error}");
}
