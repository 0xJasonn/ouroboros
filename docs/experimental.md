# Experimental features

These features have no counterpart in halmos or `forge test --symbolic`. They work today, but
their flags, output and limits may change. Each one answers a question an assertion doesn't:

| Question | Feature | Verdict |
| --- | --- | --- |
| Can unchecked arithmetic wrap here? | [`--unchecked-wraps`](#find-unchecked-wraps) | `FAIL` with the wrap's place, or the usual verdicts |
| Is there a quick failure before the slow search? | [`--sample N`](#sample-before-searching) | `FAIL`, or whatever the symbolic run finds |
| What is the most this function can return? | [`optimize…` tests](#find-the-largest-value) | `MAX`, proven or the best found |
| Which way does this code round, and how far? | [`rounding…` tests](#measure-rounding) | `ROUNDING`, measured, never proven |

The examples all test this contract. Every output below is from a real run.

```solidity
/// Shares at a fixed price of 1.1 assets each, with 18 decimals.
contract Vault {
    uint256 public constant PRICE = 1.1e18;

    /// Shares minted for `assets`. Rounds up: a bug.
    function previewDeposit(uint256 assets) public pure returns (uint256) {
        return (assets * 1e18 + PRICE - 1) / PRICE;
    }

    /// Assets paid for `shares`, rounded down.
    function previewRedeem(uint256 shares) public pure returns (uint256) {
        return shares * PRICE / 1e18;
    }

    /// The fee on `amount` in basis points, unchecked to save gas.
    function fee(uint256 amount, uint256 bps) public pure returns (uint256) {
        unchecked {
            return amount * bps / 10_000;
        }
    }
}
```

## Find unchecked wraps

`--unchecked-wraps unsigned` (or `signed`) fails a test where an `ADD`, `SUB` or `MUL` wraps
on a path that returns. The test needs no assertion, only a call:

```solidity
function check_fee(uint256 amount, uint16 bps) public view {
    vault.fee(amount, bps);
}
```

```text
$ ouroboros --match-test check_fee --unchecked-wraps unsigned
[FAIL] check_fee(uint256,uint16)
  Counterexample:
    amount = 115792089237316195423570985008687907853269984665640564039457584007913129639935
    bps = 65535
    wraps = Mul at pc 0x1e6 of 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f
```

Without the flag this test passes. It also passes with the flag once the inputs are limited to
real ones (`bps` up to 10,000 and `amount` up to `type(uint128).max`), which proves that no such
amount wraps.

- Checked arithmetic is never reported, as it reverts instead of wrapping.
- Bytecode doesn't say whether a word is signed. Pick the kind that fits the contract:
  `unsigned` reports ordinary signed math as wraps.
- Code that wraps on purpose, such as a hash mix or a 512-bit `mulDiv`, is reported too.
- It is a command-line flag only, with no `@custom:halmos` tag.

## Sample before searching

`--sample N` runs each check test on N drawn inputs before the symbolic run. A draw takes
microseconds, so this finds failures whose inputs are common but whose paths are slow to solve or
past a limit:

```solidity
function check_steps(uint8 steps) public pure {
    uint256 total;
    for (uint256 i = 0; i < steps; i++) {
        total += 3;
    }
    assert(total != 600);
}
```

```text
$ ouroboros --match-test check_steps
[BOUNDED] check_steps(uint8) (paths: 3; cut at the loop bound at pc 584)

$ ouroboros --match-test check_steps --sample 1000
[FAIL] check_steps(uint8)
  Counterexample:
    steps = 200
```

- A failing draw is replayed like any counterexample before it is reported.
- If no draw fails, the symbolic run judges the test as it would without the flag. Draws prove
  nothing themselves.
- The draws are the same on every run. They favour constants in the deployed code, the test
  contract's included, so a test that names its expected counterexample will find it.
- Per test: `/// @custom:halmos --sample 1000`.

## Find the largest value

A test named `optimize…` that takes arguments and returns an `int256` gets the largest value any
input makes it return. Return an attacker's gain or a user's loss, and the verdict is the worst case:

```solidity
function optimize_round_trip(uint64 assets) public view returns (int256) {
    uint256 back = vault.previewRedeem(vault.previewDeposit(assets));
    return int256(back) - int256(uint256(assets));
}
```

```text
$ ouroboros --match-test optimize_
[MAX] optimize_round_trip(uint64) 1, the largest: no path returns more
  Inputs:
    assets = 7667630742379082320
```

A deposit and a redemption gain 1 wei, and never more. With `previewDeposit` rounded down, the same
test gives `0`.

- "No path returns more" is a proof. Without those words, the value is the best found before
  `--optimize-time` (120 s) or another limit, and the line names what was left out.
- `MAX` reports a value, so it isn't a failure: the run exits with 0. To fail above a threshold,
  write a `check_` test with an `assert`.
- Per test: `/// @custom:halmos --optimize-time 300`.
- An `optimize…` function *without* arguments is an objective for `ouroboros fuzz`, which looks for
  the sequence of calls that makes it largest. See
  [Objectives](../crates/forge/README.md#objectives).

## Measure rounding

A test named `rounding…` returns one integer that the code computed. The run compares it with the
exact value of the same arithmetic, fractions kept. There is no formula to write, as the code's own
is the specification:

```solidity
function rounding_deposit(uint64 assets) public view returns (uint256) {
    return vault.previewDeposit(assets);
}
```

```text
$ ouroboros --match-test rounding_
[ROUNDING] rounding_deposit(uint64) up to 0.90909090909090909… above, never below the exact value
  most above: returns 6970573402162802110, exact 6970573402162802109.090909090909090909…, error 0.90909090909090909…
    assets = 7667630742379082320
```

Shares are rounded up, in the depositor's favour: the bug. A vault should round against the user, so
`previewDeposit` should read "never above". Look for an error the wrong way, or one much larger than
a unit, which often means a division before a multiplication.

- It is a measurement over draws (10,000, or `--sample N`), not a proof. "Never above" means that no
  draw was. To prove a direction, write a `check_` or `optimize…` test.
- It compares the code with its own formula, so it can't tell that the formula is wrong.
- Wraps aren't counted as errors. Use `--unchecked-wraps` for those.

The user manual has the exact rules: [Writing symbolic
tests](../crates/forge/README.md#writing-symbolic-tests).
