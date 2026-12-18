# ouroboros examples

One Foundry project with small, runnable examples of symbolic tests and invariants. Each
folder under `test/` shows something different. The verdict every test should get is in
[`expected.tsv`](expected.tsv).

New to ouroboros? Start with the [getting-started guide](../docs/getting-started.md), which
builds the `token` example step by step. The [user manual](../crates/forge/README.md)
explains every verdict and option.

## Setup

From this directory, install the two libraries once. `--no-git` keeps them out of the
ouroboros repository's submodules.

```sh
forge install --no-git foundry-rs/forge-std@v1.18.0 OpenZeppelin/openzeppelin-contracts@v4.4.2
```

OpenZeppelin is pinned at 4.4.2, the version Origin's OUSD was built with (it uses `SafeMath`,
which OpenZeppelin 5 removed).

## Running

```sh
ouroboros                                  # every example, about 20 s
ouroboros --contract TokenTest             # one test contract
ouroboros --match-test check_stateChange   # one test
```

## The examples

### `token`: the getting-started guide

[`test/token/Token.t.sol`](test/token/Token.t.sol) tests the guide's token, whose
`transfer` reads both balances before writing either, so a transfer to yourself mints.

| Test | Verdict | Shows |
| --- | --- | --- |
| `TokenTest.check_transfer` | `FAIL` | A symbolic test finds the self-transfer. |
| `TokenInvariants.invariant_holders_within_supply` | `FAIL` | An invariant finds it in one call. |

### `overflow`: integer overflows behind real exploits

Each test runs the vulnerable code and the fixed code against the same property.

| Test | Verdict | Shows |
| --- | --- | --- |
| `BecTest.check_bec_vuln` / `_fixed` | `FAIL` / `PASS` | BeautyChain's `batchTransfer`: `count * value` wraps to 0, so a sender with nothing pays nothing and the receivers are credited 2^255 each. |
| `TruebitTest.check_truebit_vuln` / `_fixed` | `FAIL` / `PASS` | Truebit's bonding-curve price: an unchecked addition wraps, so a large purchase is priced at 0, below the reserve already backing the tokens. The `_t75` and `_onchain` variants fix some inputs to the on-chain values. |
| `UmbrellaTest.check_umbrella_vuln` / `_fixed` | `FAIL` / `PASS` | Umbrella's staking `withdraw`: an unchecked subtraction underflows, so a withdrawal larger than the balance succeeds. |

### `sandbox`: small puzzles

From the [halmos sandbox](https://github.com/karmacoma-eth/halmos-sandbox), unchanged
except for the import of the `svm` cheatcodes and two removed tests (see the end of this
file).

| Test | Verdict | Shows |
| --- | --- | --- |
| `BadVaultTest.check_BadVault_solution` | `FAIL` | A concrete exploit of a vault, written as a test. |
| `BadVaultTest.check_BadVault_usingExploitLaunchPad` | `FAIL` | The same exploit found symbolically: three symbolic calls through a helper contract. |
| `BadVaultTest.check_BadVault_withdrawFromEOA` / `FromContract` | `VACUOUS` | Every path is assumed away, so the test checks nothing. ouroboros says so instead of reporting `PASS`. |
| `Test78.check_expRefinement` / `check_modRefinement` | `FAIL` | Nonlinear arithmetic (`x ** 4`, `x % 7`) that wraps or divides to 0. |
| `Test94.check_inumi_k1` | `PASS` | Deployed mainnet bytecode (the INUMI token) called with 100 symbolic calldata bytes: no single call lets the caller take ether. |
| `Test94Invariant.invariant_inumi_keeps_its_ether` | `FAIL` | The same token as an invariant: any calldata through a handler, and two calls drain its ether (`0x5d098b38…`, then `0xce31a06b…`), the sequence halmos found with `check_inumi_k2` in 62 s. ouroboros finds it at depth 2 in about 0.4 s. |
| `PopcountStorageTest.check_popcount_equiv_byte` | `FAIL` | A bit-counting trick checked against a slow reference over every byte. |
| `PopcountStorageTest.check_popcount_sanity` / `check_validate_counterexample` | `PASS` | Concrete checks of the same functions. |
| `Test2.check_isPowerOfTwo_fast_buggy` / `_ok` | `BOUNDED` | The reference loops 256 times, and `--loop` stops at 2 by default, so neither result is a proof. `ouroboros --loop 257 --match-test fast_buggy` finds the bug at `x = 0`. |
| `Test126.check_stateChange` | `FAIL` | `svm.createCalldata` calls any function of a contract, and `svm.snapshotStorage` checks whether storage changed. `setX(0)` changes nothing. |

### `ousd`: rebasing rounding

[`test/ousd/OUSD.t.sol`](test/ousd/OUSD.t.sol) asks whether Origin Dollar's rebasing
balances, credits divided by a rate and rounded down, let a transfer credit the receiver
with less than the amount sent. The question comes from Rappie's
[halmos-ousd-rounding](https://github.com/rappie/halmos-ousd-rounding); the tests here are
our own.

| Test | Verdict | Shows |
| --- | --- | --- |
| `OUSDTest.check_transfer_credits_amount` | `PASS` | At the starting rate the receiver gains exactly the amount. |
| `OUSDTest.check_transfer_after_rebase_credits_amount` | `FAIL` | After a rebase the receiver can gain one wei less: mint 1, change the supply to 2, transfer 1. |

## Keeping the verdicts current

`check.py` runs ouroboros over this project and compares every verdict with
`expected.tsv`:

```sh
uv run python -I examples/check.py --ouroboros target/dist/ouroboros
```

It exits 1 if any verdict changed, a test is missing, or a new test has no expected
verdict. Run it after any change to the engine, and update `expected.tsv` only for a change
you meant.

## Sources and licenses

| Files | Source | License |
| --- | --- | --- |
| `src/token`, `test/token` | the getting-started guide | MIT |
| `src/overflow`, `test/overflow` | ouroboros's overflow benchmark, reconstructions of the BeautyChain, Truebit and Umbrella exploits | MIT |
| `test/sandbox` | [karmacoma-eth/halmos-sandbox](https://github.com/karmacoma-eth/halmos-sandbox), copyright (c) 2022 Maurelian | MIT |
| `test/utils/SymTest.sol` | ours: declarations of the halmos `svm` cheatcodes the examples call | MIT |
| `src/ousd` | Origin Protocol's OUSD as published in [rappie/halmos-ousd-rounding](https://github.com/rappie/halmos-ousd-rounding), copyright (c) 2018 Origin Protocol Inc | MIT |
| `test/ousd` | ours | MIT |

Removed from the sandbox copies: `check_popcount_equiv` and its two `Fuzz` wrappers, whose
256-bit query runs past the solver timeout, and `check_inumi_k2`. In that check the test
contract's `receive` and `fallback` log with `console.log`, which costs more than the 2,300
gas the token's `transfer` forwards. ouroboros doesn't model gas, so it finds the drain, but
the concrete replay runs out of gas there and the verdict is `MISMATCH`.
`InumiInvariant.t.sol` asks the same question through a handler whose `receive` is empty.
