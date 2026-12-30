# AGENTS.md

Guidance for AI coding agents working in this repository.

## Project Overview

ouroboros is a symbolic execution engine for the EVM that runs a Foundry project's `check_` and
`invariant_` tests, halmos-style, plus a concrete interpreter that fuzzes and replays
counterexamples. The repository is a Cargo workspace: crates live under `crates/`, Solidity
fixtures under `crates/forge/tests/fixtures/`, and two crates under `fuzz/`: the evm2
benchmarks in the workspace, the evm-smith differential tests outside it (its license).
Plans, logs and benchmark results live outside the repository, in the directory
`$OUROBOROS_WORK` names.

## Commands

```bash
cargo build --workspace                              # Build the workspace
cargo nextest run --workspace                        # Run tests
cargo fmt --all                                      # Format Rust code
cargo clippy --workspace --all-targets               # Lint Rust code
cargo doc --workspace --no-deps                      # Check doc links (rustdoc lints warn)
ast-grep scan                                        # Structural style rules (sgconfig.yml)
ast-grep test --skip-snapshot-tests                  # Check those rules against their examples
cargo deny --locked check                            # Advisories, licenses and sources (deny.toml)
cargo nextest run -p ouroboros-concrete --test differential  # Interpreter against evm2
scripts/bench.py run                                 # Benchmark HEAD against its parent
scripts/bench.py compare                             # HEAD against evm2 and forge --symbolic
```

The whole test suite doesn't fit on the disk in one run: the forge fixture tests grow
`target/tmp` to about 40 GB. Run `-p ouroboros-forge` and `--workspace --exclude ouroboros-forge`
as separate steps under a free-space watchdog, and end each step with
`trash target/tmp && trash-rm "$PWD/target/tmp"`.

## Architecture

- `crates/forge`: the `ouroboros` CLI: builds a Foundry project, runs its tests, replays
  counterexamples
- `crates/evm`: the symbolic engine: decoding, execution over concrete or symbolic words, path
  exploration
- `crates/expr`: the hash-consed expression arena and its folding constructors
- `crates/branch`: the in-house branch checker that decides `JUMPI` feasibility without a solver
- `crates/arith`: exact linear arithmetic for the branch checker (simplex, Farkas certificates,
  DPLL(T))
- `crates/sat`: a vendored fork of the platsat SAT solver, which `crates/arith`'s DPLL(T)
  runs on; upstream style, outside the workspace's lints
- `crates/smt`: SMT-LIB printing and the solvers for final counterexample queries: Bitwuzla,
  raced against cvc5 and Yices
- `crates/concrete`: the concrete interpreter: exact gas, fuzzing, counterexample replay
- `crates/fork`: a chain's state at one block over JSON-RPC, shared by both interpreters and
  kept in memory and on disk
- `fuzz/`: `evm2-bench`, speed against evm2 and revm and the execution spec tests' runner, and
  `evm-smith-diff`, differential tests on generated programs

For work under `crates/evm`, `crates/expr`, `crates/branch`, `crates/arith` or `crates/smt`, read
`crates/evm/AGENTS.md` first: it holds the engine's invariants (halts as data, stuck paths,
determinism, memory and storage models, solving).

## Reuse and ownership

Before you build, convert or compare an EVM value by hand, use the owning type:
`alloy-primitives` (`U256`, `Address`, `B256`) for EVM values, `ouroboros_evm::forge_env` for
forge's addresses and limits, and `ouroboros_evm::cheats` for the cheat table and its error
encoding. Where the concrete interpreter must behave as the engine does rather than as forge
1.10.1 does, branch on `concrete::Semantics`, never on a new flag.

## Testing

- Every behaviour change gets a test, and every error path the code handles gets one that
  triggers it: empty inputs, boundaries, malformed data, missing files.
- Mock only what is slow, non-deterministic or external.
- evm2 (alloy-rs/evm2, what forge 1.10 and later run) is the reference for concrete semantics and
  revm (latest release, dev-dependency) the second. Where they differ, follow evm2: counterexamples
  replay in forge. Where evm2 differs from Ethereum's execution specs in a state only a cheat can
  build, comment the divergence at the site. The concrete interpreter's differential tests
  (`crates/concrete/tests/differential.rs`) run the same bytecode through it and evm2 and compare
  halt (its exceptional reason included), return data, storage, logs, balances and gas. Read
  evm2 and revm source with `gh`, never from memory; check every semantics question in both.
- A counterexample is reported only after a replay on the concrete interpreter reaches the same
  failure. A replay that disagrees is a modelling bug in ouroboros.
- Commit `*.proptest-regressions` files: they are the regression suite for shrunk cases.
- Prove a test catches its bug: break the code, watch the test go red, restore. Use hand
  mutations (a script of exact before/after strings, each with its test filter) rather than
  cargo-mutants.
- Forge fixtures: a test contract under `crates/forge/tests/fixtures/basic/test/`, its verdicts
  asserted in `crates/forge/tests/fixture.rs`.
- Solar results come from the Solar that ships with the latest stable forge from foundryup
  (`forge build --use solar`), what forge users run, not a nightly Solar build: their codegen
  differs.

## Performance

- Profile before optimizing (`cargo flamegraph` on a real run).
- Design for speed before caching: flat arrays with indices over hash tables and pointers,
  structure of arrays where a pass reads one or two fields, inline-capacity lists, bitsets over
  `Vec<bool>`. A cache is the last step, added only if it still helps after that.
- Measure changes with `scripts/bench.py run` (rules in `$OUROBOROS_WORK/bench/STANDARD.md`):
  `instructions:u` medians against the exact parent commit, never wall time alone. Its table calls
  a gain or regression only past the threshold and the layout and run spreads; trust its cycles
  only when it doesn't warn of a busy machine.
- Profiles: `release` is thin LTO in 16 units for everyday builds; `dist` is fat LTO in one unit,
  what ships and what `scripts/bench.py` measures (it forces fat LTO on any commit). Both keep
  `panic = "unwind"`. `target-cpu=native` only for local builds.

## Commit Style

Match recent `git log`: an imperative sentence saying what changed, no conventional-commit
prefix, no trailing period. Add a body for bug fixes, performance changes and anything a reader
can't infer from the diff: what was wrong, why this fixes it, and real measurements for
performance. Plain, factual words. End with the `Co-Authored-By` line.

## Notes

- Shipping is a local commit. The remote, `github` (github.com/0xJasonn/ouroboros), is public:
  push or open a PR only when the user asks. No crate is published.
- Dependabot opens weekly PRs for `Cargo.lock` and the GitHub Actions; `.github/workflows/ci.yml`
  checks every PR, and `deny.toml` says which advisories, licenses and sources are accepted.
- `~/ouroboros` has `main` checked out, which trails the work in the `wt` worktrees
  (`~/ouroboros.<branch>`). Before reading code, run
  `git for-each-ref --sort=-committerdate refs/heads` and read the newest branch's worktree,
  its uncommitted diff included.
- Look up the current stable version before adding a dependency, runtime or tool; never assume
  one from memory. Justify each new dependency.
- Use `wt` for worktrees, `trash` for deletion, `gh` for reading code on GitHub.
- Replace, don't deprecate: remove the old implementation entirely, with no shims or dual
  paths, and flag dead code you find.

## Scope

Deliver what was asked, at the scope intended. If the request seems mistaken or a better approach
exists, say so in a sentence and continue with the task as asked. Finish the whole task (the edge
cases you can see, cleanup of what you touched, adjacent breakage flagged) but stop short of
actions clearly beyond it. Build the simplest thing that works: no features, abstractions or
validation beyond what the task needs; validate only at system boundaries.

When the user is describing a problem or asking a question, the deliverable is your assessment:
report and stop until they ask for a fix. Before a command that changes system state, check the
evidence supports that specific action.

## Communication

Lead with the outcome: the first sentence answers "what happened" or "what did you find". Final
summaries are for a reader who didn't watch the work: complete sentences, terms spelled out.
Report only what a tool result from this session shows; say plainly what is unverified, skipped
or failing, with the output. End the turn when the task is complete or blocked on the user, never
on a plan you could carry out yourself.

## Code Style

- Zero warnings from every tool. A warning that truly can't be fixed gets an inline `#[expect]`
  with a reason.
- Comments explain why, never what; refactor instead. Delete commented-out code.
- Prefer structure-aware tools (ast-grep, LSPs, the compiler) over text patterns.

### Rust

Mechanical rules are enforced by tools, so these lines name the tool rather than restate it:
clippy (`[workspace.lints]`, `clippy.toml`), rustfmt, and `ast-grep scan` (rules in
`ast-grep/rules/`, each with examples in `ast-grep/tests/`).

- Maps: `FxIndexMap`/`FxIndexSet` by default (insertion order), `FxHashMap`/`FxHashSet` only for
  maps never iterated, `BTreeMap` when sorted order is the point, `imbl::OrdMap` for per-path
  state cloned at forks. Randomly seeded maps are denied in `clippy.toml`.
- Match exhaustively: no `_` arm on an enum (`wildcard_enum_match_arm`).
- Newtypes for engine quantities (`Pc`, stack indices, memory sizes), never bare `usize`/`u64`.
- EVM arithmetic is total: `wrapping_*` on `U256`, the spec's edge cases for `DIV`, `SDIV` and
  shifts. `checked_*` only for the engine's own quantities.
- Imports go at the top of the file, private `use` in one group and `pub use` in a separate one.
  Test modules start with `use super::*` and hold their own imports.
- `///` comes before attributes; module docs are `//!` at the top of the module's file.
- A blank line between items, except a one-shot struct with its single `impl` or a run of very
  similar impls.
- Constructors first in an `impl`; new items at the bottom of their scope, matching the file's
  existing order.
- `let … else` for early exits, including several in a row: it keeps the happy path unindented.
  Combined `if let … && let …` chains over nested `if let`.
- Borrow the scrutinee (`&x`, `&mut x`) before reaching for `ref`; a `ref` binding is for a
  pattern that copies one part and borrows another.
- Entry APIs (`entry`, `or_insert_with`) over a lookup followed by an insert of the same key.
- Type annotations or turbofish, whichever reads better at the site; both compile the same.
