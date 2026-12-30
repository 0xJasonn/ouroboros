# Frequently asked questions

Short answers, each with a link to the part of the
[user manual](../crates/forge/README.md) that explains it in full. New to ouroboros? Start
with [Getting started](getting-started.md).

- [Results](#results)
- [Writing tests](#writing-tests)
- [Running](#running)
- [Compared with other tools](#compared-with-other-tools)
- [When something goes wrong](#when-something-goes-wrong)

## Results

### Can a `FAIL` be wrong?

Not in the sense of a made-up counterexample. Before a `FAIL` is printed, its inputs or
call sequence are replayed on ouroboros's concrete interpreter, which follows evm2 (the EVM
forge runs) with exact gas, and the replay must fail the same way. If it doesn't, the
verdict is `MISMATCH`: the replay ran out of gas, which the symbolic run doesn't model, or
ouroboros has a modelling bug. A `FAIL` from `ouroboros fuzz` is
likewise replayed from a fresh deployment before it is reported.

### What does a `PASS` guarantee?

That no input breaks the test under ouroboros's model of the EVM, with no limit leaving
inputs out. The model makes a few assumptions, listed in
[EVM semantics and known limitations](../crates/forge/README.md#evm-semantics-and-known-limitations).
The ones most likely to matter: gas isn't modelled, a call to an address with no code just
succeeds, and a hash of symbolic input equals a constant only if the run saw a matching
input. Where a row there says "assumed", a `PASS` relies on it.

### Why `BOUNDED` and not `PASS`?

A limit left some inputs out, and the line names it: the loop bound (`--loop`, default 2),
the invariant depth (`--invariant-depth`, default 2), dynamic argument lengths, the re-entry
depth, a hash preimage, signatures, call gas or fork storage, for example. The test holds for every input within those limits. Raise the named limit to
search further. `BOUNDED` exits with status 0, like `PASS`.

### What do `STUCK` and `UNKNOWN` mean?

Neither says anything about the test. `STUCK` means some path couldn't be followed to its
end, and the line says why: a symbolic argument to a cheatcode that needs a
concrete one, an unsupported cheatcode, the step
limit, too many paths or states. `UNKNOWN` means a final solver query ran past
`--solver-timeout`. See [Troubleshooting](../crates/forge/README.md#troubleshooting) for
what to try.

### Is ouroboros deterministic?

The verdicts are, with two exceptions on a loaded machine: a solver query near the
timeout, and an invariant search deciding whether a passing state is reachable. Neither can
turn a `PASS` into a false `FAIL`. The counterexample printed can differ between runs
because several solvers race and the first answer wins; `--deterministic` gives the
same one every run. `--early-exit-fastest`, `fuzz --symbolic-worker` and
`fuzz --domains` depend on timing by design, and so does `--hunt`: it ends by the clock, so
whether it finds a failure can differ. A `fuzz` run with a fixed `--seed` repeats exactly,
without those two `fuzz` flags and with one campaign, which `--seed` alone gives it.

## Writing tests

### Why doesn't my test fail when the contract reverts?

Only assertions fail a test: `assert`, forge-std's `assert*` and `vm.assert*`. Any other
revert, including a checked-arithmetic overflow, only ends that path. This follows halmos,
and Echidna's and Medusa's assertion modes. To catch an overflow, compute in `unchecked`
and assert on the result. To check that a call reverts, make a low-level call and assert on
`success`. See [Writing symbolic tests](../crates/forge/README.md#writing-symbolic-tests).

### Do I need halmos's cheatcodes?

No. Test parameters are already symbolic, and `vm.assume` narrows them. halmos's `svm`
cheatcodes (`createUint256`, `createCalldata`, `snapshotStorage`, …) also work, as do
forge's `Vm` cheatcodes in the [cheatcode table](../crates/forge/README.md#cheatcodes). Any
other `Vm` cheatcode makes the test `STUCK` and names it, except `vm.env*`, `projectRoot`,
`isContext` and `toString`, which also run.

### How are dynamic arrays and `bytes` parameters handled?

Each dynamic array takes the lengths 0, 1 and 2, and `bytes` and `string` take 0, 65 and
1024, as in halmos. Change them with `--default-array-lengths`, `--default-bytes-lengths`,
`--array-lengths NAME=SIZES`, or a `@custom:halmos` tag on the test.

### Can I set options per test?

Yes, with halmos's NatSpec tags on the contract or the function:
`/// @custom:halmos --loop 4 --invariant-depth 3`. A function's tags override its
contract's. See [Per-test settings](../crates/forge/README.md#per-test-settings) for the
options read.

### Does it run my Echidna or Medusa project?

Yes. A project with an `echidna.yaml` or `medusa.json` runs its tester (`CryticTester` by
default) as the fuzzers would, symbolically or with `ouroboros fuzz`. See
[Chimera mode](../crates/forge/README.md#chimera-mode-echidna-and-medusa-projects),
including how to keep `between` clamps from multiplying paths.

## Running

### Do I have to change `foundry.toml`?

No. ouroboros runs `forge build` itself with the extra outputs it needs (storage layouts,
statically linked tests), kept apart from your own build. Running it after a plain
`forge build` with `--no-build` is the one case that fails; drop `--no-build`.

### Which solvers do I need?

Bitwuzla is required. cvc5 and Yices race it on each query by default; a rival that isn't
installed is left out with a warning, and `--solver-race none` turns racing off. Most branch
decisions never reach them: ouroboros's own solver decides them first. See
[Solvers](../crates/forge/README.md#solvers).

### How do I run against mainnet state?

`--fork-url URL`, with `--fork-block N` to pin a block (the latest otherwise). Storage is
fetched as the run reads it and cached in `~/.cache/ouroboros/fork`. `--target ADDR`
searches a live contract for profit with no project at all. See
[Forks and live contracts](../crates/forge/README.md#forks-and-live-contracts).

### How do I turn a counterexample into a forge test?

For an invariant found by `ouroboros fuzz`, pass `--repro DIR`: each failure becomes a
forge test that `forge test` fails until the bug is fixed. For a symbolic `FAIL`, the
printed arguments or call sequence are concrete; `-vv` traces the calls, which you can copy
into a forge test.

### It's slow. What can I change?

Narrow the run first: `--contract`, `--match-test`. Then look at what the slow test does:
`--timings FILE` records each check test's time, and `--diagnose DIR` records where an
invariant search spends it. For invariants, `--early-exit` stops at the first failure, as
`--hunt` does without the flag. A
lower `--solver-timeout` trades `UNKNOWN`s for speed.

## Compared with other tools

### How does it differ from halmos?

It reads the same tests, cheatcodes and `@custom:halmos` tags, with the same defaults
(`--loop 2`, `--invariant-depth 2`, the same dynamic lengths). The engine is its own,
written in Rust; most branches are decided without an SMT solver; every `FAIL` is replayed
concretely; and it adds `fuzz`, forks, Chimera projects and a profit search.

### How does it differ from `forge test --symbolic`?

forge 1.11 also fails a `check` test that reverts; ouroboros only fails on assertions.
forge sets no loop bound and searches invariants 10 calls deep by default, against
ouroboros's 2 and 2. ouroboros builds with whatever forge you have installed, and its
counterexamples replay in forge.

### How does `ouroboros fuzz` compare with Echidna and Medusa?

It fuzzes the same invariants, or a Chimera tester, from a tree of kept states, shrinks
each failure as they do (`--shrink-limit`), and replays it before reporting it.
`--symbolic-worker` and `--domains` let the symbolic engine propose calls the fuzzer hasn't
found. See [Fuzzing](../crates/forge/README.md#fuzzing).

## When something goes wrong

### I got `MISMATCH`.

The engine found a failing path that the concrete replay doesn't reproduce. There are two
causes. The common one is gas: the symbolic run doesn't model it, and the replay counts it
exactly, so a counterexample whose calls run out of gas in the replay (expensive work such
as `console.log` in a callee given little gas, or a call forwarding a fixed stipend) fails
there differently or not at all. The reason then starts with `0x…'s code runs out of gas in the
replay`. Removing that work, as the inumi example's invariant version does, settles it. Otherwise it is a modelling bug in ouroboros: please report it with the
project.

### I think a `PASS` is wrong.

That is the most useful report. Check the line for a `BOUNDED` limit and the
[limitations](../crates/forge/README.md#evm-semantics-and-known-limitations) first; if
another tool breaks the property, see
[Reporting problems](../README.md#reporting-problems) for what to send.
