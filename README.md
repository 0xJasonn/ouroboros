# ouroboros

ouroboros is a symbolic execution tool and snapshot fuzzer for EVM smart contracts. Both
halves run a Foundry project's own tests:

- **Symbolic testing.** It runs a project's `check*` and `prove*` tests and its invariants
  the way halmos does, on an EVM engine of its own written in Rust. It proves a test for
  every input, finds an input that breaks it, or names the limit that stopped it.
- **Snapshot fuzzing.** `ouroboros fuzz` runs the same invariants on a concrete EVM
  interpreter that keeps the states its calls reach and starts new call sequences from
  them.

Point it at a Foundry project and it prints a verdict for each test. Every `FAIL` it
prints has been replayed on the concrete interpreter, which follows evm2 (the EVM forge
runs) with exact gas, and fails there the same way. `ouroboros fuzz --repro` writes each
failing call sequence out as an ordinary `forge test` file.

> [!NOTE]
> ouroboros is a research tool under active development. Nothing is published to
> crates.io, flags change without notice, and the verdicts are only as good as the model.
> Finding where that model breaks is the point of sharing it. See
> [Reporting problems](#reporting-problems).

## Contents

- [What makes it different](#what-makes-it-different)
- [Install](#install)
- [Quick start](#quick-start) and [examples](examples/README.md)
- [Verdicts](#verdicts)
- [Fuzzing](#fuzzing)
- [Reporting problems](#reporting-problems)
- [Contributing](#contributing)
- [Repository layout](#repository-layout)
- [Development](#development)
- [Licenses](#licenses)

New to ouroboros? [`docs/getting-started.md`](docs/getting-started.md) walks through one
project step by step, and [`docs/faq.md`](docs/faq.md) answers the common questions. The full user manual, covering every flag, verdict, cheatcode and
limitation, is in [`crates/forge/README.md`](crates/forge/README.md).

## What makes it different

### The symbolic engine

- **No `FAIL` without a replay.** A counterexample is printed only after the concrete
  interpreter fails the same way with its inputs. When a model got a hash or a signature
  wrong, the real values are pinned and the query solved again (`--refinements`, 8 by
  default) before the verdict becomes `MISMATCH`.
- **Verdicts that name their limits.** `BOUNDED` says what left inputs out: a loop bound
  and its pc, the invariant depth, dynamic lengths, re-entry depth, call gas, an assumed
  hash preimage. `STUCK`, `UNKNOWN`, `VACUOUS` and `REVERT_ALL` say when nothing was
  proven, rather than passing the test.
- **Most branches never reach an SMT solver.** An in-house branch checker decides each
  `JUMPI`: congruence closure, ranges and known bits, XOR elimination, and an exact
  integer solver (simplex, Farkas certificates, DPLL(T)). Its limits count work, not time,
  so its answers are the same on every run.
- **Nonlinear arithmetic.** Products and quotients of two unknowns, where bit-blasting
  solvers stall, get three more tries: an abstraction that makes them uninterpreted, a
  race of three Z3 configurations over integers, and Z3 proofs of chained divisions one
  step at a time, as in Solady's `sqrt`. See [Solvers](crates/forge/README.md#solvers).
- **A solver race.** Bitwuzla, cvc5 and Yices race each final query. The one that has done
  best on a test's similar queries starts first.
- **Exact memory and storage.** Symbolic memory offsets and sizes stay symbolic rather than
  being fixed to one value, and storage keeps writes at symbolic keys for every later read
  to check.
- **Invariants and re-entry.** Invariants are searched breadth-first over call sequences
  with symbolic arguments, senders and waits. `svm.executeFromHere()`, called from a
  handler's `receive` or `fallback`, explores a callback into every target function.
- **Live contracts.** `--fork-url` runs the tests against a chain's state at a block.
  `--target ADDR` needs no project: it searches a deployed contract for call sequences
  that leave an attacker with more ether. The ABI comes from Etherscan or is recovered
  from the bytecode, and proxies are called with their implementation's ABI.

### The snapshot fuzzer

- **States, not sequences.** Each state the fuzzer keeps is stored as the change its call
  made, in a tree. Moving to another state undoes and applies only those changes, so a
  call sequence can start from any kept state without replaying the calls that reached it.
- **State coverage.** A call is kept when it runs a path no kept call ran, changes a slot
  none changed, makes a new combination of mapping entries, or comes closer than any kept
  call to a comparison outcome not yet seen.
- **Rare states first.** Start states are drawn by how rare what they reached is and by
  how often chains from them were kept.
- **Past what stops a call.** When a call reverts, the fuzzer finds the storage read or
  argument the failing check used, and tries what may change it: the argument at the check's
  edge, another sender, a wait, or first a call that writes that storage. If that call
  reverts too, it is worked on the same way.
- **The symbolic engine as a helper.** `--symbolic-worker` asks the engine for calls that
  take branch sides no call has taken, and follows them up to 8 calls deep. `--domains`
  asks it for the argument ranges that a stalled handler's paths allow.
- **Parallel campaigns.** One campaign per CPU but one, each with its own interpreter
  and state tree, sharing the call budget and the failures.
- **Fits existing setups.** Chimera projects for Echidna or Medusa run as they are.
  `--corpus` writes each kept state's call sequence in Medusa's format, and `--coverage`
  writes each function's path funnel and each target's reverts.

## Install

ouroboros runs on Linux and macOS, on x86_64 or arm64. It needs Rust, Foundry and three SMT
solvers. `scripts/install.sh` installs Foundry, if you don't have it, and the solvers.

**1. Install Rust**, if you don't have it:

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh   # Rust, from rustup.rs
```

You don't need a particular Rust version: [`rust-toolchain.toml`](rust-toolchain.toml) pins
one (1.100.1), and rustup fetches it on the first build.

**2. Clone the repository:**

```sh
git clone https://github.com/0xJasonn/ouroboros.git
cd ouroboros
```

**3. Run the install script:**

```sh
scripts/install.sh                 # into ~/.local/bin; --prefix DIR for elsewhere
```

It does four things:

- **Foundry.** If `forge` isn't on `PATH`, it installs foundryup from
  `https://foundry.paradigm.xyz`, as Foundry's README does, and runs it, which installs
  the latest Foundry into `~/.foundry/bin`. Add that directory to `PATH` in your shell's
  profile, as the script reminds you. A Foundry you already have is left as it is.
- **Solvers.** It downloads the three solvers below from their projects' GitHub releases,
  at the versions ouroboros is tested with. It checks each download against a SHA-256
  recorded in the script, then installs it.
- **ouroboros.** It builds `ouroboros` with `cargo build --locked --profile dist`, which
  takes several minutes the first time, and installs it beside the solvers.
- **Checks.** It warns if the install directory isn't on `PATH`, or if another copy of a
  solver comes before it there.

Rerunning it skips solvers that are already at the right version and rebuilds ouroboros, so
it is also how to update after `git pull`. `--no-solvers` and `--no-build` skip either half.

| Solver | Version | Role |
| --- | --- | --- |
| [Bitwuzla](https://bitwuzla.github.io) (`bitwuzla`) | 0.9.1 | The main solver for final queries. Required. |
| [cvc5](https://cvc5.github.io) (`cvc5`) | 1.4.2 | Raced against Bitwuzla. |
| [Yices](https://yices.csl.sri.com) (`yices-smt2`) | 2.7.0 | Raced against Bitwuzla. |

There are two gaps in the solvers' release builds:

- **Bitwuzla on Intel macOS.** Bitwuzla 0.9.1 has no release build for it, so the script
  stops there. Build Bitwuzla from source
  ([instructions](https://bitwuzla.github.io/docs/install.html)) into the same directory,
  then rerun.
- **Yices on Linux arm64.** Yices 2.7.0 has no release build for it, so the script skips
  Yices with a warning. ouroboros then races Bitwuzla and cvc5 alone.

Z3 is linked into the binary: the `z3` crate downloads a Z3 release during the first
build, so that build needs network access.

**4. Check the installation.** The script ends by printing the version of each tool it
installed. In a new shell, check that ouroboros is on your `PATH`:

```sh
ouroboros --version      # ouroboros 0.1.0
ouroboros --help         # every option, by group
```

Then try the [quick start](#quick-start) in any Foundry project.

**Installing by hand.** Put `bitwuzla`, `cvc5` and `yices-smt2` at the versions above on
`PATH`, then run:

```sh
cargo build --locked --profile dist -p ouroboros-forge
cp target/dist/ouroboros ~/.local/bin/
```

`dist` is the fat-LTO profile that ouroboros's benchmarks measure. `--release` builds faster
and runs a little slower.

## Quick start

Write a property as a test function whose name starts with `check` (or `prove`). Its
parameters become symbolic inputs:

```solidity
// test/Average.t.sol
import {Test} from "forge-std/Test.sol";

contract AverageTest is Test {
    function check_average(uint256 a, uint256 b) external pure {
        uint256 average;
        unchecked {
            average = (a + b) / 2;
        }
        assertGe(average, a <= b ? a : b);
    }

    function check_average_safe(uint256 a, uint256 b) external pure {
        uint256 average = (a & b) + (a ^ b) / 2;
        assertGe(average, a <= b ? a : b);
    }
}
```

Invariants are written as forge writes them: `invariant*` functions, with targets set in
`setUp`.

```solidity
// test/Vault.t.sol: Vault mints a share per asset but keeps a 1% fee off the books
contract VaultTest is Test {
    Vault vault;

    function setUp() public {
        vault = new Vault();
        targetContract(address(vault));
    }

    /// Every share is backed by an asset.
    function invariant_assets_cover_shares() public view {
        assertGe(vault.totalAssets(), vault.totalShares());
    }
}
```

Run ouroboros from the project root, or pass `--root DIR`:

```text
$ ouroboros
Running test/Average.t.sol:AverageTest
[FAIL] check_average(uint256,uint256)
  Counterexample:
    a = 115792089237316195423570985008687907853269984665640564039457584007913129639935
    b = 115792089237316195423570985008687907853269984665640564039457584007913129639934
  first to finish; may differ between runs
[PASS] check_average_safe(uint256,uint256) (paths: 2)
Running test/Vault.t.sol:VaultTest
[FAIL] invariant_assets_cover_shares()
  Call sequence (2 calls):
    1) Vault.deposit(1) sender=0x10000
    2) Vault.deposit(100) sender=0x10000
  then invariant_assets_cover_shares() fails
  states by depth: 1, 2, 2
  senders: the defaults 0x10000, 0x20000 and 0x30000, the test contract and the addresses setUp labelled, as the test names none
  delays not capped: the configuration allowed at most 604800 s and 60480 blocks
  first to finish; may differ between runs
```

"First to finish; may differ between runs" means several SMT solvers raced on the query
and the first answer was taken. The counterexample is still replayed before it is printed.

Common options:

```sh
ouroboros --match-test check_average      # only tests whose names match the regex (also --mt)
ouroboros --contract VaultTest            # only this test contract
ouroboros --invariant-depth 4             # invariant call sequences up to 4 calls (default 2)
ouroboros --loop 8                        # unroll loops 8 times (default 2)
ouroboros --solver-timeout 120000         # ms per final query (default 60000)
ouroboros -vv                             # trace each counterexample's calls
```

`ouroboros --help` lists every option by group (`-h` for one line each), and
`ouroboros fuzz --help` the fuzzer's. The manual explains each one.

## Verdicts

| Verdict | Meaning |
| --- | --- |
| `PASS` | No path fails, none is stuck, and no limit left inputs out. The test holds for every input under the model. |
| `FAIL` | A path fails, and its inputs or call sequence fail the same way on the concrete interpreter. |
| `BOUNDED` | No path fails, but a limit left inputs out, and the line names it: loop bound, invariant depth, dynamic lengths, an assumed hash preimage, call gas, re-entry depth. The test holds only within those limits. |
| `STUCK` | Some path couldn't be followed to its end (step limit, path width, an unsupported construct). Nothing is established. |
| `UNKNOWN` | A failing path's query ran out of solver time. Nothing is established. |
| `MISMATCH` | The engine found a failing path, but the replay doesn't fail with its inputs. Either the replay ran out of gas, which the symbolic run doesn't model, or it is an ouroboros bug: if gas isn't the cause, please report it. |
| `REVERT_ALL` | Every path reverted, so no input passes the test either. It names the limits it holds within, as `BOUNDED` does. |
| `VACUOUS` | No input reaches the end of any path. `vm.assume` ruled them all out, so the test checked nothing. It names its limits as `REVERT_ALL` does. |
| `ERROR` | The test couldn't run: its arguments, the deployment or `setUp` failed. |
| `NO_FAILURE` | `fuzz` only: the fuzzer made its calls and none failed the invariant. Nothing is proven. |
| `NOT_FOUND` | `--hunt` only: the hunt found no failure. Nothing is proven. |
| `MAX` | `optimize…` tests only: the largest value returned, proven if the line says no path returns more. |
| `ROUNDING` | `rounding…` tests only: the largest rounding error found each way. Measured, never proven. |

`MAX` and `ROUNDING` come from [experimental features](docs/experimental.md), which also cover unchecked
wraps (`--unchecked-wraps`) and drawn inputs before the symbolic run (`--sample`).

## Fuzzing

`ouroboros fuzz` runs a test contract's invariants on the concrete interpreter, with the
same harness. It is a snapshot fuzzer: every state worth keeping is stored in a tree as
the change its call made, and each new call sequence starts from one of those states
rather than from `setUp`. A state is worth keeping when its call covered something new:
a path, a storage slot, a combination of mapping entries, or a step closer to an unseen
comparison outcome. The run takes 50,000 calls by default, across one campaign per CPU
but one, or a single one with `--seed`. See
[What makes it different](#the-snapshot-fuzzer) and the
[manual](crates/forge/README.md#fuzzing).

```text
$ ouroboros fuzz --seed 1 --repro test/repro
[FAIL] invariant_assets_cover_shares()
  Call sequence (2 calls):
    1) Vault.deposit(1) sender=0x20000
    2) Vault.deposit(113) sender=0x20000
  then invariant_assets_cover_shares() fails
    repro: test/repro/Repro_VaultTest_invariant_assets_cover_shares.t.sol (`forge test` fails it)
```

`--repro DIR` writes each failure as a forge test and runs it, so `forge test` reproduces
the bug without ouroboros:

```text
$ forge test --match-path 'test/repro/*'
[FAIL: assertion failed: 113 < 114] test_invariant_assets_cover_shares() (gas: 150517)
```

Projects set up for Echidna or Medusa (`echidna.yaml` or `medusa.json`, as Chimera and
Recon produce) run in Chimera mode: the `CryticTester` functions are the targets, and its
`invariant`/`property` functions are checked after every call. See the manual.

## Reporting problems

Open an [issue](https://github.com/0xJasonn/ouroboros/issues/new/choose) with the bug
report form. The most useful reports, in order:

1. **A wrong `PASS`.** A property ouroboros passes that forge, Echidna, Medusa, halmos or
   hevm breaks.
2. **A `MISMATCH`**, or a `FAIL` whose counterexample doesn't fail in `forge test`.
3. **A crash or panic**, or a test stuck far longer than halmos takes on it.
4. **A property found much later than another tool finds it**, or not at all within a
   reasonable `--invariant-depth`.

Please include:

- the command line;
- the full output (with `-vv` for a failure);
- `git rev-parse HEAD` of ouroboros;
- `forge --version`, `bitwuzla --version`, `cvc5 --version` and `yices-smt2 --version`;
- ideally, a minimal Foundry project that shows the problem.

The form asks for each of these. Security problems in ouroboros itself go through
[private vulnerability reporting](https://github.com/0xJasonn/ouroboros/security/advisories/new)
instead.

## Contributing

Pull requests are welcome. [`CONTRIBUTING.md`](CONTRIBUTING.md) says how to propose a
change, the checks it must pass and the tests it needs. Every pull request is reviewed
before it is merged.

## Repository layout

| Path | What it holds |
| --- | --- |
| [`crates/forge`](crates/forge) | The `ouroboros` CLI: builds the project, runs the tests, fuzzes, replays counterexamples. [User manual](crates/forge/README.md). |
| [`crates/evm`](crates/evm) | The symbolic engine: decoding, execution over concrete or symbolic words, path exploration. |
| [`crates/expr`](crates/expr) | The hash-consed expression arena and its folding constructors. |
| [`crates/branch`](crates/branch) | The in-house branch checker that decides `JUMPI` feasibility without an external solver. |
| [`crates/arith`](crates/arith) | Exact linear arithmetic for the branch checker: simplex, Farkas certificates, DPLL(T). |
| [`crates/smt`](crates/smt) | SMT-LIB printing and the external solver race (Bitwuzla, cvc5, Yices). |
| [`crates/concrete`](crates/concrete) | The concrete interpreter: exact gas, fuzzing, counterexample replay. |
| [`crates/fork`](crates/fork) | A chain's state at one block over JSON-RPC, cached in memory and on disk. |
| [`crates/sat`](crates/sat) | A vendored fork of the [platsat](https://github.com/dewert99/platsat) SAT solver (MIT). |
| [`fuzz/evm2-bench`](fuzz/evm2-bench) | Speed benchmarks of the concrete interpreter against [evm2](https://github.com/alloy-rs/evm2) and revm. |
| [`crates/forge/tests/fixtures`](crates/forge/tests/fixtures) | Solidity test projects whose verdicts the test suite asserts: a good source of examples. |

## Development

```sh
cargo build --workspace                       # build
cargo nextest run --workspace                 # tests (see below)
cargo clippy --workspace --all-targets        # lints: the tree has zero warnings
cargo fmt --all                               # format
ast-grep scan                                 # structural style rules (sgconfig.yml)
```

The whole test suite needs a lot of disk: the forge fixture tests grow `target/tmp` to
about 40 GB. Run `-p ouroboros-forge` and `--workspace --exclude ouroboros-forge` as
separate steps, and clear `target/tmp` between them.

After an engine change, `uv run python -I examples/check.py --ouroboros target/dist/ouroboros`
checks that every example still gets the verdict in `examples/expected.tsv` (it needs the
libraries [`examples/README.md`](examples/README.md) installs).

Guidance for AI coding agents, with the codebase's conventions and the engine's invariants,
is in [`AGENTS.md`](AGENTS.md) and [`crates/evm/AGENTS.md`](crates/evm/AGENTS.md). Each
`CLAUDE.md` is a symlink to the `AGENTS.md` beside it, as in Foundry.

Some parts depend on files that aren't in the repository, and don't run without them:

- `fuzz/evm-smith-diff` is outside the workspace and needs a local checkout of an
  evm-smith fork beside this one.
- `scripts/bench.py` reads its cases from `~/ouroboros-sandbox`, and its builds, results and
  corpora from the directory `OUROBOROS_WORK` names.
- A few tests run only when an environment variable points at a corpus, as their module
  comments say: `REAL_CORPUS`, `SOLSMITH_CORPUS`, `OUROBOROS_MAINNET`, `ENTRY_CORPUS`, and the `t8n` EVM
  paths.

## Licenses

ouroboros is licensed under either of

- Apache License, Version 2.0 ([`LICENSE-APACHE`](LICENSE-APACHE) or
  <https://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([`LICENSE-MIT`](LICENSE-MIT) or <https://opensource.org/licenses/MIT>)

at your option. The vendored [`crates/sat`](crates/sat) is MIT, as its `LICENSE` says.
`fuzz/evm-smith-diff` builds against evm-smith, which is AGPL-3.0; it stays outside the
workspace, so ouroboros builds without it.

Unless you explicitly state otherwise, any contribution intentionally submitted for
inclusion in ouroboros by you, as defined in the Apache-2.0 license, shall be dual licensed
as above, without any additional terms or conditions.
