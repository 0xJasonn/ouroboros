//! A confirmed counterexample written as a forge test (`fuzzer-tasks.md` 3.3), as Recon's
//! `CryticToFoundry` repros are: a contract that inherits the test contract, so forge
//! deploys it where the test contract was and runs the same `setUp()`, then a test that
//! makes the counterexample's calls and ends as it does. `forge test` failing that test is
//! the bug reproduced outside ouroboros.
//!
//! What the replay gives an account before `setUp()` the repro's constructor gives: it runs
//! after the test contract's own constructor and before forge calls `setUp()`. Each call
//! moves the clock and block on by its wait (`vm.warp`, `vm.roll`), then is sent from its
//! sender with its value and calldata. The sender is set with `vm.startPrank` and cleared after
//! the call, not with `vm.prank`: forge refuses a handler's own `vm.startPrank` under a single
//! `vm.prank`, which the fuzzers, setting the sender directly, never see. A caught failing
//! panic in a call below a target's makes forge's run fail but no test, so such a repro only
//! marks the call.

use std::fmt::Write as _;

use alloy_primitives::{Address, I256, U256, hex};
use ouroboros_evm::forge_env::{CHEATCODES, StartBlock};

use crate::replay::{Call, Failure};

/// A confirmed counterexample: the calls after `setUp()`, what accounts hold before it, and
/// how it ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repro {
    /// The block the tester was deployed in, which the repro moves to before `setUp()`.
    pub start: StartBlock,
    pub balances: Vec<(Address, U256)>,
    pub calls: Vec<Call>,
    pub ending: Ending,
    pub failure: Failure,
}

/// How a counterexample ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ending {
    /// The invariant by this name is called after the calls, and fails.
    Invariant(String),
    /// The last call is the target call that fails.
    Target,
    /// The property by this name, called from `sender` after the calls, fails as the
    /// repro's failure says: it isn't `true`, or doesn't revert.
    Property { name: String, sender: Address },
    /// The objective by this name, called from `sender` after the calls, returns `value`:
    /// the repro fails while it returns that much.
    Objective {
        name: String,
        sender: Address,
        value: I256,
    },
}

/// The forge test that makes `repro`'s calls on the contract `contract` of the source file
/// `source` (a path from the project's root) for its function `function`, under the pragma
/// `pragma` (`pragma solidity …;`).
pub fn forge_test(
    source: &str,
    contract: &str,
    function: &str,
    pragma: &str,
    repro: &Repro,
) -> String {
    let name = format!("Repro_{contract}_{function}");
    let mut out = String::new();
    let _ = writeln!(out, "// SPDX-License-Identifier: UNLICENSED");
    let _ = writeln!(
        out,
        "// Written by ouroboros: the counterexample to {contract}.{function}, which `forge test` fails."
    );
    let _ = writeln!(out, "{pragma}");
    let _ = writeln!(out);
    let _ = writeln!(out, "import {{{contract}}} from \"{source}\";");
    let _ = writeln!(out);
    let _ = writeln!(out, "interface ReproVm {{");
    for cheat in [
        "deal(address, uint256)",
        "startPrank(address)",
        "stopPrank()",
        "warp(uint256)",
        "roll(uint256)",
    ] {
        let _ = writeln!(out, "    function {cheat} external;");
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "contract {name} is {contract} {{");
    let _ = writeln!(
        out,
        "    ReproVm internal constant REPRO_VM = ReproVm({});",
        CHEATCODES.to_checksum(None)
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "    constructor() {{");
    if repro.start != StartBlock::FORGE {
        let _ = writeln!(out, "        REPRO_VM.warp({});", repro.start.timestamp);
        let _ = writeln!(out, "        REPRO_VM.roll({});", repro.start.number);
    }
    for (account, balance) in &repro.balances {
        let _ = writeln!(
            out,
            "        REPRO_VM.deal({}, {balance});",
            account.to_checksum(None)
        );
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    function test_{function}() public {{");
    let _ = writeln!(out, "        bool ok;");
    let last = repro.calls.len().saturating_sub(1);
    for (index, call) in repro.calls.iter().enumerate() {
        let (time, blocks) = call.delay;
        if !time.is_zero() {
            let _ = writeln!(out, "        REPRO_VM.warp(block.timestamp + {time});");
        }
        if !blocks.is_zero() {
            let _ = writeln!(out, "        REPRO_VM.roll(block.number + {blocks});");
        }
        // The repro is deployed where the test contract was, so its address stands.
        let to = call
            .to
            .map_or_else(|| String::from("address(this)"), |to| to.to_checksum(None));
        let value = if call.value.is_zero() {
            String::new()
        } else {
            format!("{{value: {}}}", call.value)
        };
        let _ = writeln!(
            out,
            "        REPRO_VM.startPrank({});",
            call.sender.to_checksum(None)
        );
        let _ = writeln!(
            out,
            "        (ok,) = {to}.call{value}(hex\"{}\");",
            hex::encode(&call.calldata)
        );
        let _ = writeln!(out, "        REPRO_VM.stopPrank();");
        let failing = index == last && repro.ending == Ending::Target;
        let line = match (failing, repro.failure) {
            (true, Failure::NestedPanic(code)) => format!(
                "        // Fails by a caught Panic({code}) below this call, which fails no test."
            ),
            (true, Failure::DsTest) => String::from("        // Fails by setting ds-test's flag."),
            (
                true,
                Failure::Assertion
                | Failure::Panic(_)
                | Failure::Unmet
                | Failure::Untrue
                | Failure::Unreverted,
            ) => {
                format!("        require(ok, \"call {index} fails\");")
            }
            (false, _) if call.reverts => {
                format!("        require(!ok, \"call {index} reverts\");")
            }
            (false, _) => format!("        require(ok, \"call {index} succeeds\");"),
        };
        let _ = writeln!(out, "{line}");
    }
    match &repro.ending {
        Ending::Invariant(invariant) => {
            let _ = writeln!(out, "        {invariant}();");
        }
        Ending::Property { name, sender } => {
            let _ = writeln!(
                out,
                "        REPRO_VM.startPrank({});",
                sender.to_checksum(None)
            );
            let line = if repro.failure == Failure::Unreverted {
                format!(
                    "        try this.{name}() {{ revert(\"{name} doesn't revert\"); }} catch {{}}"
                )
            } else {
                format!("        require(this.{name}(), \"{name} isn't true\");")
            };
            let _ = writeln!(out, "{line}");
            let _ = writeln!(out, "        REPRO_VM.stopPrank();");
        }
        Ending::Objective {
            name,
            sender,
            value,
        } => {
            let _ = writeln!(
                out,
                "        REPRO_VM.startPrank({});",
                sender.to_checksum(None)
            );
            // The least `int256` has no literal.
            let least = if *value == I256::MIN {
                String::from("type(int256).min")
            } else {
                value.to_string()
            };
            let _ = writeln!(
                out,
                "        require(this.{name}() < {least}, \"{name} returns {value} or more\");"
            );
            let _ = writeln!(out, "        REPRO_VM.stopPrank();");
        }
        Ending::Target => {}
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    out
}

/// The first `pragma solidity …;` line of `text`, or one any 0.8 compiler takes.
pub fn pragma(text: &str) -> String {
    text.lines()
        .map(str::trim)
        .find(|line| line.starts_with("pragma solidity") && line.ends_with(';'))
        .map_or_else(|| String::from("pragma solidity ^0.8.0;"), str::to_owned)
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloy_primitives::address;

    #[test]
    fn calls_wait_send_from_their_sender_and_end_as_the_counterexample_does() {
        let sender = address!("0x0000000000000000000000000000000000010000");
        let target = address!("0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f");
        let call = |delay: (u64, u64), value: u64, reverts| Call {
            sender,
            value: U256::from(value),
            delay: (U256::from(delay.0), U256::from(delay.1)),
            to: Some(target),
            calldata: vec![0xab, 0x01],
            reverts,
        };
        let repro = Repro {
            start: StartBlock::FORGE,
            balances: vec![(sender, U256::from(7u8))],
            calls: vec![call((5, 0), 0, true), call((0, 2), 3, false)],
            ending: Ending::Invariant(String::from("invariant_x")),
            failure: Failure::Panic(U256::from(1u8)),
        };
        let test = forge_test(
            "test/A.t.sol",
            "ATest",
            "invariant_x",
            "pragma solidity ^0.8.20;",
            &repro,
        );
        for line in [
            "pragma solidity ^0.8.20;",
            "import {ATest} from \"test/A.t.sol\";",
            "contract Repro_ATest_invariant_x is ATest {",
            "        REPRO_VM.deal(0x0000000000000000000000000000000000010000, 7);",
            "    function test_invariant_x() public {",
            "        REPRO_VM.warp(block.timestamp + 5);",
            "        REPRO_VM.startPrank(0x0000000000000000000000000000000000010000);",
            "        (ok,) = 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f.call(hex\"ab01\");",
            "        REPRO_VM.stopPrank();",
            "        require(!ok, \"call 0 reverts\");",
            "        REPRO_VM.roll(block.number + 2);",
            "        (ok,) = 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f.call{value: 3}(hex\"ab01\");",
            "        require(ok, \"call 1 succeeds\");",
            "        invariant_x();",
        ] {
            assert!(test.lines().any(|found| found == line), "{line}\n{test}");
        }
        assert!(!test.contains("block.number + 0") && !test.contains("block.timestamp + 0"));
        // Ending as a target call: its last call must fail, or is marked when no test can.
        let target_end = |failure| {
            let repro = Repro {
                ending: Ending::Target,
                failure,
                ..repro.clone()
            };
            forge_test("test/A.t.sol", "ATest", "invariant_x", "", &repro)
        };
        let failing = target_end(Failure::Panic(U256::from(1u8)));
        assert!(
            failing.contains("require(ok, \"call 1 fails\");"),
            "{failing}"
        );
        assert!(!failing.contains("invariant_x();"), "{failing}");
        let nested = target_end(Failure::NestedPanic(U256::from(0x11u8)));
        assert!(nested.contains("caught Panic(17)"), "{nested}");
    }

    /// An objective's repro fails while it still returns the value found.
    #[test]
    fn an_objectives_repro_requires_less_than_the_value_found() {
        let test = |value| {
            let repro = Repro {
                start: StartBlock::FORGE,
                balances: Vec::new(),
                calls: Vec::new(),
                ending: Ending::Objective {
                    name: String::from("optimize_x"),
                    sender: Address::with_last_byte(1),
                    value,
                },
                failure: Failure::Assertion,
            };
            forge_test("test/A.t.sol", "ATest", "optimize_x", "", &repro)
        };
        let negative = test(I256::try_from(-5).unwrap());
        assert!(
            negative
                .contains("require(this.optimize_x() < -5, \"optimize_x returns -5 or more\");"),
            "{negative}"
        );
        assert!(test(I256::MIN).contains("this.optimize_x() < type(int256).min,"));
    }

    #[test]
    fn the_pragma_is_the_sources_or_any_0_8() {
        assert_eq!(
            pragma("// x\npragma solidity >=0.8.13 <0.9.0;\ncontract A {}"),
            "pragma solidity >=0.8.13 <0.9.0;"
        );
        assert_eq!(pragma("contract A {}"), "pragma solidity ^0.8.0;");
    }
}
