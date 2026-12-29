//! A confirmed counterexample written as a forge test: a test that
//! makes the counterexample's calls and ends as it does. `forge test` failing that test is
//! the bug reproduced outside ouroboros.
//!
//! forge runs a repro as one test, which a counterexample's calls aren't, so a repro can't
//! always run as the counterexample did. forge's `isolate` runs what a call it makes itself
//! calls as transactions of their own, each raising its sender's nonce, but not what a call in
//! a test does: a contract the test contract creates after a call then gets another address.
//! An account that selfdestructs stays until the test ends, and `vm.roll` fills the EIP-2935
//! block history, which a fuzzer's wait doesn't. Each [`Form`] is replayed as forge would run
//! it, and the first that fails is written, or the repro says that none does.
//!
//! In [`Form::Deploys`] the test runs on the test contract itself, its own bytecode at its own address, since
//! addresses it derives from bytecode, its own included, depend on both. forge deploys the
//! repro where the test contract was, so the test empties its own account and has forge's
//! sender create the test contract there, in the counterexample's first block. It goes on
//! running, as the EVM reads a running contract's code only when the call starts. Then come
//! what the replay gives accounts and `setUp()`. The sender makes both calls through code put
//! at its address and taken away after, not a prank, so either can prank as it likes. In
//! [`Form::Inherits`] forge deploys the repro, a contract that inherits the test contract, and
//! calls its `setUp()` as it does the test contract's.
//!
//! Each call moves the clock and block on by its wait (`vm.warp`, `vm.roll`), then is sent
//! from its sender with its value and calldata. The sender is set with `vm.startPrank` and
//! cleared after the call, or with `vm.prank` for a call that itself makes a `vm.prank` first:
//! forge refuses either under the other, which the fuzzers, setting the sender directly, never
//! see. A call that makes both can't run in forge under any prank. A caught failing
//! panic in a call below a target's makes forge's run fail but no test, so such a repro only
//! marks the call.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use alloy_primitives::{Address, I256, U256, hex};
use ouroboros_evm::forge_env::{SENDER, StartBlock};

use crate::artifacts::Artifact;
use crate::replay::{Call, Failure};

/// How a repro has the test contract deployed and its `setUp()` run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// The test creates the test contract at its own address and calls its `setUp()`: its own
    /// bytecode, but what `setUp()` calls runs without forge's `isolate`.
    Deploys,
    /// The repro inherits the test contract: other bytecode, but forge calls `setUp()`.
    Inherits,
}

/// A confirmed counterexample: the calls after `setUp()`, what accounts hold before it, and
/// how it ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repro {
    /// The form it fails in when replayed as forge runs it; `None` if it does in neither.
    pub form: Option<Form>,
    /// The block the test contract was deployed in.
    pub start: StartBlock,
    /// Whether the test contract has a `setUp()`.
    pub set_up: bool,
    pub balances: Vec<(Address, U256)>,
    pub calls: Vec<Call>,
    /// By call, with the ending's check after them, whether it makes a `vm.prank` before any
    /// `vm.startPrank` ([`crate::replay::single_pranks`]).
    pub single_pranks: Vec<bool>,
    pub ending: Ending,
    pub failure: Failure,
}

/// The test a repro is of, and what its file takes from it.
#[derive(Clone, Copy, Debug)]
pub struct Origin<'a> {
    /// The source file, from the project's root.
    pub source: &'a str,
    pub contract: &'a str,
    pub function: &'a str,
    /// `pragma solidity …;`.
    pub pragma: &'a str,
    /// The `isolate` the contract sets inline, with the profile the run used.
    pub isolate: Option<(&'a str, bool)>,
    /// The function with its parameter types, which tells overloads apart.
    pub signature: &'a str,
    /// The block of the fork the run was on.
    pub fork: Option<u64>,
    /// Which file of its name it goes to, from 1: tests of the same name in two files, or two
    /// overloads, have a repro each.
    pub copy: usize,
}

impl Origin<'_> {
    /// The repro's contract, which its file is named after.
    pub fn name(&self) -> String {
        let name = format!("{PREFIX}{}_{}", self.contract, self.function);
        if self.copy > 1 {
            format!("{name}_{}", self.copy)
        } else {
            name
        }
    }

    /// The line of its file that says which test it is of.
    fn line(&self) -> String {
        format!("{OF}{}:{}.{}", self.source, self.contract, self.signature)
    }

    /// Whether the file `text` was written for this test, by this version or by one that
    /// didn't say which test its files are of, so that writing it again loses nothing.
    pub fn wrote(&self, text: &str) -> bool {
        text.lines().any(|line| line.starts_with(WRITTEN))
            && (text.lines())
                .find(|line| line.starts_with(OF))
                .is_none_or(|line| line == self.line())
    }
}

/// What a repro's first lines say `forge test` does with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    Fails,
    /// It passes, or fails before it gets to the bug.
    Passes,
    /// It fails in no [`Form`] when replayed, and forge hasn't run it.
    MayPass,
    /// forge couldn't run it.
    NotRun,
}

/// How `forge test` ended a repro.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InForge {
    Fails,
    Passes,
    /// It failed for this reason, on the way to the bug.
    Diverges(String),
    /// It doesn't compile, for this reason.
    NotCompiled(String),
    /// forge didn't run it, for this reason.
    NotRun(String),
}

/// How a counterexample ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ending {
    /// An invariant, which `check` calls after the calls, fails.
    Invariant { check: Call },
    /// The last call is the target call that fails.
    Target,
    /// The property by this name, which `check` calls after the calls, fails as the repro's
    /// failure says: it isn't `true`, or doesn't revert.
    Property { name: String, check: Call },
    /// The objective by this name, which `check` calls after the calls, returns `value`: the
    /// repro fails while it returns that much.
    Objective {
        name: String,
        check: Call,
        value: I256,
    },
}

impl Repro {
    /// Whether `forge test` fails the repro, as far as replaying it as forge would run it
    /// tells. A caught panic fails a fuzzer's run but no test.
    pub fn fails_in_forge(&self) -> bool {
        self.form.is_some() && !matches!(self.failure, Failure::NestedPanic(_))
    }

    /// The lines that wait and send `call`, the counterexample's at `index`, under the kind of
    /// prank it makes itself, with what it returns bound to `results`.
    fn send(&self, index: usize, call: &Call, results: &str) -> String {
        let mut out = String::new();
        let (time, blocks) = call.delay;
        if !time.is_zero() {
            let _ = writeln!(out, "        REPRO_VM.warp(block.timestamp + {time});");
        }
        if !blocks.is_zero() {
            let _ = writeln!(out, "        REPRO_VM.roll(block.number + {blocks});");
        }
        let single = self.single_pranks.get(index).copied().unwrap_or(false);
        let prank = if single { "prank" } else { "startPrank" };
        let sender = call.sender.to_checksum(None);
        // As both the caller and `tx.origin`, which a prank of the caller alone leaves.
        let _ = writeln!(out, "        REPRO_VM.{prank}({sender}, {sender});");
        // The test contract is at the repro's address.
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
            "        ({results}) = {to}.call{value}(hex\"{}\");",
            hex::encode(&call.calldata)
        );
        if !single {
            let _ = writeln!(out, "        REPRO_VM.stopPrank();");
        }
        out
    }
}

/// The cheatcodes, in a repro.
const VM: &str = "ReproVm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D)";

/// Reverts the test as the check it called last did.
const BUBBLE: &str = "        if (!ok) {
            assembly {
                revert(add(out, 32), mload(out))
            }
        }
";

/// How the name of a repro's contract starts.
const PREFIX: &str = "Repro_";

/// What a repro's doc comment has that tells it from a user's test contract. Not a `@custom:`
/// tag, which compilers before 0.8 refuse.
pub const TAG: &str = "@dev ouroboros-repro";

/// How the line starts that says ouroboros wrote a file.
const WRITTEN: &str = "// Written by ouroboros: ";

/// How the line starts that says which test a repro is of.
const OF: &str = "// Repro of ";

/// How the reason starts when a repro fails on the way to the bug.
const DIVERGED: &str = "repro diverged: ";

/// What the first lines say of a repro that doesn't reproduce the bug, after saying so.
const UNFAITHFUL: &str =
    "// forge runs it as one test. A contract created after a call can have another address:
// forge's `isolate` raises an account's nonce with each call it makes, but not in a call a
// test makes. Without `isolate`, transient storage lasts from call to call. An account that
// selfdestructs stays until the test ends, and `vm.roll` fills the EIP-2935 block history,
// which a fuzzer's wait doesn't. forge deploys from foundry.toml's `sender` where ouroboros
// uses the default one, and `vm.random*` draws other values each time.";

/// What the first lines say of a repro whose failure is a caught panic.
const CAUGHT: &str = "which passes in
// `forge test`: a panic that a caller catches fails a fuzzer's run but no test.";

/// The lines that give accounts what they hold before `setUp()`, by the cheatcodes `vm`.
fn deals(vm: &str, repro: &Repro) -> String {
    let mut out = String::new();
    for (account, balance) in &repro.balances {
        let account = account.to_checksum(None);
        let _ = writeln!(out, "        {vm}.deal({account}, {balance});");
    }
    out
}

/// The contract put at forge's sender while it creates the test contract and calls its
/// `setUp()`. It does both in one call, as forge may run each call a test makes as a
/// transaction of its own, which raises the test's nonce and so moves what the test contract
/// creates next.
fn sender_contract(contract: &str, repro: &Repro) -> String {
    let mut out = String::from(
        "/// Put at forge's sender, creates the test contract in its caller's place and sets it up.\n",
    );
    let _ = writeln!(
        out,
        "contract ReproSender {{
    function deploy() external {{
        ReproVm vm = {VM};
        vm.etch(msg.sender, \"\");
        vm.setNonceUnsafe(msg.sender, 0);
        bytes memory code = type({contract}).creationCode;
        address made;
        assembly {{
            made := create(0, add(code, 32), mload(code))
        }}
        require(made == msg.sender, \"{DIVERGED}{contract} isn't deployed\");"
    );
    out.push_str(&deals("vm", repro));
    if repro.set_up {
        let _ = writeln!(
            out,
            "        (bool ok,) = made.call(abi.encodeWithSignature(\"setUp()\"));
        require(ok, \"{DIVERGED}setUp() reverted\");"
        );
    }
    out.push_str("    }\n}\n");
    out
}

/// The forge test that makes `repro`'s calls for the test `origin`, whose first lines make
/// `claim`.
pub fn forge_test(origin: Origin<'_>, repro: &Repro, claim: Claim) -> String {
    let Origin {
        source,
        contract,
        function,
        pragma,
        isolate,
        signature: _,
        fork,
        copy: _,
    } = origin;
    let name = origin.name();
    let mut out = String::new();
    let _ = writeln!(out, "// SPDX-License-Identifier: UNLICENSED");
    let ends = match claim {
        Claim::Fails => String::from("which `forge test` fails."),
        Claim::Passes | Claim::MayPass if matches!(repro.failure, Failure::NestedPanic(_)) => {
            String::from(CAUGHT)
        }
        Claim::Passes => format!("which this\n// test doesn't reproduce.\n{UNFAITHFUL}"),
        Claim::MayPass => format!("which this\n// test may not reproduce.\n{UNFAITHFUL}"),
        Claim::NotRun => String::from("which `forge test`\n// couldn't run when this was written."),
    };
    let _ = writeln!(
        out,
        "{WRITTEN}the counterexample to {contract}.{function}, {ends}"
    );
    let _ = writeln!(out, "{}", origin.line());
    if let Some(block) = fork {
        let _ = writeln!(
            out,
            "// It needs the fork the run was on: `forge test --fork-url <URL> --fork-block-number {block}`."
        );
    }
    // Its waits read the clock again after moving it, which forge's linter warns of.
    let _ = writeln!(out, "// forge-lint: disable-start");
    let _ = writeln!(out, "{pragma}");
    let _ = writeln!(out);
    let _ = writeln!(out, "import {{{contract}}} from \"{source}\";");
    let _ = writeln!(out);
    let _ = writeln!(out, "interface ReproVm {{");
    for cheat in [
        "deal(address, uint256)",
        "etch(address, bytes calldata)",
        "setNonceUnsafe(address, uint64)",
        "prank(address, address)",
        "startPrank(address, address)",
        "stopPrank()",
        "warp(uint256)",
        "roll(uint256)",
    ] {
        let _ = writeln!(out, "    function {cheat} external;");
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let inherits = match repro.form {
        Some(Form::Inherits) => true,
        Some(Form::Deploys) | None => false,
    };
    if !inherits {
        out.push_str(&sender_contract(contract, repro));
        let _ = writeln!(out);
    }
    if let Some((profile, isolate)) = isolate {
        let _ = writeln!(out, "/// forge-config: {profile}.isolate = {isolate}");
    }
    let _ = writeln!(out, "/// {TAG}");
    if inherits {
        let _ = writeln!(out, "contract {name} is {contract} {{");
    } else {
        let _ = writeln!(out, "contract {name} {{");
    }
    let _ = writeln!(out, "    ReproVm internal constant REPRO_VM = {VM};");
    let _ = writeln!(out);
    if inherits && !repro.balances.is_empty() {
        let _ = writeln!(out, "    constructor() {{");
        out.push_str(&deals("REPRO_VM", repro));
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "    function test_{function}() public {{");
    let _ = writeln!(out, "        bool ok;");
    if repro.ending != Ending::Target {
        let _ = writeln!(out, "        bytes memory out;");
    }
    if !inherits {
        if repro.start != StartBlock::FORGE {
            let _ = writeln!(out, "        REPRO_VM.warp({});", repro.start.timestamp);
            let _ = writeln!(out, "        REPRO_VM.roll({});", repro.start.number);
        }
        let sender = SENDER.to_checksum(None);
        let _ = writeln!(
            out,
            "        REPRO_VM.etch({sender}, type(ReproSender).runtimeCode);
        REPRO_VM.setNonceUnsafe({sender}, 1);
        ReproSender({sender}).deploy();
        REPRO_VM.etch({sender}, \"\");"
        );
    }
    let last = repro.calls.len().saturating_sub(1);
    for (index, call) in repro.calls.iter().enumerate() {
        out.push_str(&repro.send(index, call, "ok,"));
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
                format!("        require(!ok, \"{DIVERGED}call {index} succeeded\");")
            }
            (false, _) => {
                format!("        require(ok, \"{DIVERGED}call {index} reverted\");")
            }
        };
        let _ = writeln!(out, "{line}");
    }
    let checked = repro.calls.len();
    match &repro.ending {
        Ending::Invariant { check } => {
            out.push_str(&repro.send(checked, check, "ok, out"));
            out.push_str(BUBBLE);
        }
        Ending::Property { name, check } => {
            out.push_str(&repro.send(checked, check, "ok, out"));
            if repro.failure == Failure::Unreverted {
                let _ = writeln!(out, "        require(!ok, \"{name} doesn't revert\");");
            } else {
                out.push_str(BUBBLE);
                let _ = writeln!(
                    out,
                    "        require(abi.decode(out, (bool)), \"{name} isn't true\");"
                );
            }
        }
        Ending::Objective { name, check, value } => {
            out.push_str(&repro.send(checked, check, "ok, out"));
            out.push_str(BUBBLE);
            // The least `int256` has no literal.
            let least = if *value == I256::MIN {
                String::from("type(int256).min")
            } else {
                value.to_string()
            };
            let _ = writeln!(
                out,
                "        require(abi.decode(out, (int256)) < {least}, \"{name} returns {value} or more\");"
            );
        }
        Ending::Target => {}
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    out
}

/// Whether `artifact` is a repro [`forge_test`] wrote, by its [`TAG`]: a name like a repro's
/// may be a user's own test contract. One that inherits its test contract has its invariants
/// too, which the test contract itself is run for.
pub fn is_repro(artifact: &Artifact) -> bool {
    artifact.natspec.repro
}

/// How `forge`, a `forge test` command that builds the project as the run did, ends the repro
/// of `origin` at `path`, in the project at `root`.
pub fn run(forge: &mut Command, root: &Path, path: &Path, origin: Origin<'_>) -> InForge {
    let inside = root
        .canonicalize()
        .and_then(|root| Ok((path.canonicalize()?, root)));
    let inside = match &inside {
        Ok((path, root)) => path.strip_prefix(root),
        Err(error) => return InForge::NotRun(error.to_string()),
    };
    let Ok(inside) = inside else {
        return InForge::NotRun(String::from("it is outside the project"));
    };
    let name = origin.name();
    let test = format!("test_{}", origin.function);
    // `$` can be part of a name.
    let exactly = |name: &str| format!("^{}", name.replace('$', "\\$"));
    let output = forge
        .arg("--json")
        .arg("--match-path")
        .arg(inside)
        .args(["--match-contract", &format!("{}$", exactly(&name))])
        .args(["--match-test", &format!("{}\\(", exactly(&test))])
        .current_dir(root)
        .output();
    match output {
        Ok(output) => in_forge(&output.stdout, &output.stderr, &name, &test),
        Err(error) => InForge::NotRun(format!("could not run forge: {error}")),
    }
}

/// What `forge test --json` printed says of the contract `name`'s `test`.
fn in_forge(stdout: &[u8], stderr: &[u8], name: &str, test: &str) -> InForge {
    let Ok(printed) = serde_json::from_slice::<serde_json::Value>(stdout) else {
        let text = String::from_utf8_lossy(stderr);
        let mut errors = text.lines().filter(|line| line.contains("rror"));
        let Some(first) = errors.next() else {
            return InForge::NotRun(String::from("forge printed no result"));
        };
        let failed = ["Compiler run failed", "incompatible versions"];
        return if failed.iter().any(|how| text.contains(how)) {
            // The first line only says that it failed.
            InForge::NotCompiled(errors.next().unwrap_or(first).trim().to_owned())
        } else {
            InForge::NotRun(first.trim().to_owned())
        };
    };
    let suite = printed.as_object().and_then(|suites| {
        let mut suites = suites.iter();
        suites.find_map(|(id, suite)| (id.rsplit(':').next() == Some(name)).then_some(suite))
    });
    let Some(results) = suite.and_then(|suite| suite.get("test_results")) else {
        return InForge::NotRun(String::from("forge found no test in it"));
    };
    let field = |test: &str, field: &str| Some(results.get(test)?.get(field)?.as_str()?.to_owned());
    let test = format!("{test}()");
    match field(&test, "status").as_deref() {
        Some("Success") => InForge::Passes,
        Some("Failure") => {
            let reason = field(&test, "reason").unwrap_or_default();
            match reason.split_once(DIVERGED) {
                Some((_, how)) => InForge::Diverges(how.to_owned()),
                None => InForge::Fails,
            }
        }
        Some(other) => InForge::NotRun(format!("forge calls it {other}")),
        // forge runs no test when its `setUp()` fails.
        None if field("setUp()", "status").is_some() => {
            InForge::Diverges(String::from("setUp() reverted"))
        }
        None => InForge::NotRun(String::from("forge found no test in it")),
    }
}

/// The first `pragma solidity …;` line of `text`, or one any 0.8 compiler takes.
pub fn pragma(text: &str) -> String {
    text.lines()
        .map(str::trim)
        .filter(|line| line.starts_with("pragma solidity"))
        // A comment may follow it.
        .find_map(|line| line.get(..=line.find(';')?))
        .map_or_else(|| String::from("pragma solidity ^0.8.0;"), str::to_owned)
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloy_primitives::address;
    use ouroboros_evm::forge_env::CHEATCODES;

    /// A test contract's `function`, with neither a pragma nor an `isolate` of its own.
    fn origin(function: &str) -> Origin<'_> {
        Origin {
            source: "test/A.t.sol",
            contract: "ATest",
            function,
            pragma: "",
            isolate: None,
            signature: function,
            fork: None,
            copy: 1,
        }
    }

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
        let check = Call {
            sender: SENDER,
            value: U256::ZERO,
            delay: (U256::ZERO, U256::ZERO),
            to: None,
            calldata: vec![0xcd, 0x02],
            reverts: false,
        };
        let repro = Repro {
            form: Some(Form::Deploys),
            start: StartBlock::ECHIDNA,
            balances: vec![(sender, U256::from(7u8))],
            calls: vec![call((5, 0), 0, true), call((0, 2), 3, false)],
            single_pranks: vec![false, true, false],
            set_up: true,
            ending: Ending::Invariant {
                check: check.clone(),
            },
            failure: Failure::Panic(U256::from(1u8)),
        };
        let test = forge_test(
            Origin {
                pragma: "pragma solidity ^0.8.20;",
                ..origin("invariant_x")
            },
            &repro,
            Claim::Fails,
        );
        for line in [
            "pragma solidity ^0.8.20;",
            "import {ATest} from \"test/A.t.sol\";",
            "contract Repro_ATest_invariant_x {",
            "        REPRO_VM.warp(1524785992);",
            "        bytes memory code = type(ATest).creationCode;",
            "        vm.deal(0x0000000000000000000000000000000000010000, 7);",
            "    function test_invariant_x() public {",
            "        REPRO_VM.warp(block.timestamp + 5);",
            "        REPRO_VM.startPrank(0x0000000000000000000000000000000000010000, 0x0000000000000000000000000000000000010000);",
            "        (ok,) = 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f.call(hex\"ab01\");",
            "        REPRO_VM.stopPrank();",
            "        require(!ok, \"repro diverged: call 0 succeeded\");",
            "        REPRO_VM.roll(block.number + 2);",
            "        REPRO_VM.prank(0x0000000000000000000000000000000000010000, 0x0000000000000000000000000000000000010000);",
            "        (ok,) = 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f.call{value: 3}(hex\"ab01\");",
            "        require(ok, \"repro diverged: call 1 reverted\");",
            "        (ok, out) = address(this).call(hex\"cd02\");",
        ] {
            assert!(test.lines().any(|found| found == line), "{line}\n{test}");
        }
        assert_eq!(VM, format!("ReproVm({})", CHEATCODES.to_checksum(None)));
        // The single prank ends with its call; the first call's and the check's are stopped.
        assert_eq!(test.matches("REPRO_VM.stopPrank();").count(), 2, "{test}");
        // The block is set before the test contract is created, the balances after, then
        // `setUp()` runs.
        let at = |text: &str| test.find(text).unwrap_or_else(|| panic!("{text}\n{test}"));
        assert!(at("REPRO_VM.warp(1524785992)") < at(").deploy();"));
        assert!(at(":= create(") < at("vm.deal(0x"));
        assert!(at("vm.deal(0x") < at("\"setUp()\""));
        assert!(!test.contains("block.number + 0") && !test.contains("block.timestamp + 0"));
        // Ending as a target call: its last call must fail, or is marked when no test can.
        let target_end = |failure| {
            let repro = Repro {
                ending: Ending::Target,
                failure,
                ..repro.clone()
            };
            forge_test(origin("invariant_x"), &repro, Claim::Fails)
        };
        let failing = target_end(Failure::Panic(U256::from(1u8)));
        assert!(
            failing.contains("require(ok, \"call 1 fails\");"),
            "{failing}"
        );
        assert!(!failing.contains("cd02"), "{failing}");
        // A property ends the test unless it is `true`, or reverts.
        for (failure, ending) in [
            (
                Failure::Untrue,
                "require(abi.decode(out, (bool)), \"x isn't true\");",
            ),
            (Failure::Unreverted, "require(!ok, \"x doesn't revert\");"),
        ] {
            let property = Repro {
                set_up: false,
                ending: Ending::Property {
                    name: String::from("x"),
                    check: check.clone(),
                },
                failure,
                ..repro.clone()
            };
            let property = forge_test(origin("x"), &property, Claim::Fails);
            assert!(property.contains(ending), "{property}");
            assert!(!property.contains("setUp()\""), "{property}");
        }
        let nested = target_end(Failure::NestedPanic(U256::from(0x11u8)));
        assert!(nested.contains("caught Panic(17)"), "{nested}");
    }

    /// The form that fails in forge is the one written, and a repro that fails in none says so.
    #[test]
    fn a_repro_is_written_in_the_form_that_fails() {
        let test = |form, claim| {
            let repro = Repro {
                form,
                start: StartBlock::FORGE,
                balances: vec![(Address::with_last_byte(1), U256::from(7u8))],
                calls: Vec::new(),
                single_pranks: Vec::new(),
                set_up: true,
                ending: Ending::Invariant {
                    check: Call::test(vec![0xcd, 0x02]),
                },
                failure: Failure::Assertion,
            };
            forge_test(origin("invariant_x"), &repro, claim)
        };
        let deploys = test(Some(Form::Deploys), Claim::Fails);
        assert!(deploys.contains("contract Repro_ATest_invariant_x {"));
        assert!(deploys.contains("which `forge test` fails."));
        let inherits = test(Some(Form::Inherits), Claim::Fails);
        for line in [
            "contract Repro_ATest_invariant_x is ATest {",
            "    constructor() {",
            "        REPRO_VM.deal(0x0000000000000000000000000000000000000001, 7);",
            "        (ok, out) = address(this).call(hex\"cd02\");",
        ] {
            assert!(
                inherits.lines().any(|found| found == line),
                "{line}\n{inherits}"
            );
        }
        assert!(inherits.contains("which `forge test` fails."));
        // forge deploys it and calls `setUp()`.
        assert!(!inherits.contains("ReproSender") && !inherits.contains("setUp()"));
        let neither = test(None, Claim::MayPass);
        assert!(neither.contains("may not reproduce"), "{neither}");
        assert!(!neither.contains("which `forge test` fails."));
        assert!(neither.contains("ReproSender"), "{neither}");
    }

    /// An objective's repro fails while it still returns the value found.
    #[test]
    fn an_objectives_repro_requires_less_than_the_value_found() {
        let test = |value| {
            let repro = Repro {
                form: Some(Form::Deploys),
                start: StartBlock::FORGE,
                balances: Vec::new(),
                calls: Vec::new(),
                single_pranks: Vec::new(),
                set_up: false,
                ending: Ending::Objective {
                    name: String::from("optimize_x"),
                    check: Call {
                        sender: Address::with_last_byte(1),
                        ..Call::test(vec![0xcd, 0x02])
                    },
                    value,
                },
                failure: Failure::Assertion,
            };
            forge_test(origin("optimize_x"), &repro, Claim::Fails)
        };
        let negative = test(I256::try_from(-5).unwrap());
        for line in [
            "REPRO_VM.startPrank(0x0000000000000000000000000000000000000001, 0x0000000000000000000000000000000000000001);",
            "(ok, out) = address(this).call(hex\"cd02\");",
            "require(abi.decode(out, (int256)) < -5, \"optimize_x returns -5 or more\");",
        ] {
            assert!(negative.contains(line), "{line}\n{negative}");
        }
        assert!(test(I256::MIN).contains("abi.decode(out, (int256)) < type(int256).min,"));
    }

    /// The first lines name the test, by which a later run knows the file for its own, and the
    /// fork it needs.
    #[test]
    fn the_first_lines_name_the_test_and_its_fork() {
        let repro = Repro {
            form: Some(Form::Deploys),
            start: StartBlock::FORGE,
            balances: Vec::new(),
            calls: Vec::new(),
            single_pranks: Vec::new(),
            set_up: false,
            ending: Ending::Invariant {
                check: Call::test(vec![0xcd, 0x02]),
            },
            failure: Failure::Assertion,
        };
        let fork = Origin {
            signature: "invariant_x()",
            fork: Some(123),
            ..origin("invariant_x")
        };
        let text = forge_test(fork, &repro, Claim::Fails);
        assert!(
            text.contains("// Repro of test/A.t.sol:ATest.invariant_x()\n"),
            "{text}"
        );
        assert!(
            text.contains("--fork-url <URL> --fork-block-number 123"),
            "{text}"
        );
        assert!(!forge_test(origin("invariant_x"), &repro, Claim::Fails).contains("fork-url"));
        assert!(fork.wrote(&text));
        let other = Origin {
            source: "test/B.t.sol",
            ..fork
        };
        assert!(!other.wrote(&text));
        assert!(!fork.wrote("contract Repro_ATest_invariant_x {}"));
        // One from before files named their test.
        assert!(fork.wrote("// Written by ouroboros: the counterexample to ATest.invariant_x"));
        assert_eq!(
            Origin { copy: 2, ..fork }.name(),
            "Repro_ATest_invariant_x_2"
        );
    }

    /// Each way `forge test --json` can end, and what it prints when it builds nothing.
    #[test]
    fn what_forge_printed_says_how_a_repro_ended() {
        let ended = |results: &str| {
            let printed = format!(r#"{{"test/R.t.sol:R":{{"test_results":{{{results}}}}}}}"#);
            in_forge(printed.as_bytes(), b"", "R", "test_x")
        };
        let test = |status: &str, reason: &str| {
            ended(&format!(
                r#""test_x()":{{"status":"{status}","reason":{reason}}}"#
            ))
        };
        assert_eq!(test("Success", "null"), InForge::Passes);
        assert_eq!(test("Failure", "null"), InForge::Fails);
        assert_eq!(test("Failure", r#""call 1 fails""#), InForge::Fails);
        assert_eq!(
            test("Failure", r#""repro diverged: call 0 reverted""#),
            InForge::Diverges(String::from("call 0 reverted"))
        );
        assert_eq!(
            ended(r#""setUp()":{"status":"Failure","reason":"no"}"#),
            InForge::Diverges(String::from("setUp() reverted"))
        );
        for (stdout, stderr, reason) in [
            ("{}", "", "forge found no test in it"),
            ("", "", "forge printed no result"),
            ("", "x\nError: no solc\n", "Error: no solc"),
        ] {
            assert_eq!(
                in_forge(stdout.as_bytes(), stderr.as_bytes(), "R", "test_x"),
                InForge::NotRun(reason.to_owned())
            );
        }
        for (stderr, reason) in [
            (
                "Error: Compiler run failed:\nError (1686): Defined twice.\n",
                "Error (1686): Defined twice.",
            ),
            (
                "Error: Encountered invalid solc version: incompatible versions\n",
                "Error: Encountered invalid solc version: incompatible versions",
            ),
        ] {
            assert_eq!(
                in_forge(b"", stderr.as_bytes(), "R", "test_x"),
                InForge::NotCompiled(reason.to_owned())
            );
        }
        assert_eq!(
            test("Skipped", "null"),
            InForge::NotRun(String::from("forge calls it Skipped"))
        );
    }

    #[test]
    fn the_pragma_is_the_sources_or_any_0_8() {
        assert_eq!(
            pragma("// x\npragma solidity >=0.8.13 <0.9.0;\ncontract A {}"),
            "pragma solidity >=0.8.13 <0.9.0;"
        );
        assert_eq!(
            pragma("pragma solidity 0.7.6; // pinned"),
            "pragma solidity 0.7.6;"
        );
        assert_eq!(pragma("contract A {}"), "pragma solidity ^0.8.0;");
    }
}
