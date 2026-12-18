# Getting started with ouroboros

This guide walks through one small Foundry project: a token with a bug, a symbolic test and
an invariant that find it, a fix, and a fuzzing run that writes the failure out as a
`forge test`. It assumes you have written Foundry fuzz tests before. It takes about fifteen
minutes.

Each output below is what ouroboros printed for these exact files. Where several SMT
solvers race, the counterexample you get can differ from the one shown.

## 0. Install

Follow [Install](../README.md#install) in the README. Then check that the binary and the
solvers are on your `PATH`:

```sh
ouroboros --version
forge --version
bitwuzla --version
```

## 1. Make a project

Any Foundry project works. ouroboros runs `forge build` itself, with the extra outputs it
needs (storage layouts, statically linked tests) kept apart from your own build, so
`foundry.toml` needs no changes.

```sh
forge init token-demo
cd token-demo
rm src/Counter.sol script/Counter.s.sol test/Counter.t.sol
```

## 2. The contract

`src/Token.sol` is a minimal token. `transfer` reads both balances before writing either,
which is the bug: when `to` is the sender, the second write overwrites the first, and the
sender's balance grows by `amount`.

```solidity
// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Token {
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;

    constructor(address[] memory holders, uint256 amount) {
        for (uint256 i = 0; i < holders.length; i++) {
            balanceOf[holders[i]] = amount;
            totalSupply += amount;
        }
    }

    function transfer(address to, uint256 amount) external {
        uint256 fromBalance = balanceOf[msg.sender];
        uint256 toBalance = balanceOf[to];
        require(fromBalance >= amount, "balance");
        balanceOf[msg.sender] = fromBalance - amount;
        balanceOf[to] = toBalance + amount;
    }
}
```

## 3. A symbolic test

A symbolic test is a function whose name starts with `check` (or `prove`). Put it in
`test/Token.t.sol`:

```solidity
// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";
import {Token} from "../src/Token.sol";

contract TokenTest is Test {
    Token token;
    address[] holders;

    function setUp() public {
        holders.push(address(0x10000));
        holders.push(address(0x20000));
        holders.push(address(0x30000));
        token = new Token(holders, 1_000e18);
    }

    function check_transfer(address from, address to, uint256 amount) public {
        uint256 fromBefore = token.balanceOf(from);
        uint256 toBefore = token.balanceOf(to);

        vm.prank(from);
        token.transfer(to, amount);

        if (from == to) {
            assertEq(token.balanceOf(from), fromBefore);
        } else {
            assertEq(token.balanceOf(from), fromBefore - amount);
            assertEq(token.balanceOf(to), toBefore + amount);
        }
    }
}
```

It looks like a fuzz test, and the structure is the same: set up, call, assert. The
difference is in the parameters. A fuzz test runs with some sampled values of `from`, `to`
and `amount`. Here each parameter is a symbol that stands for every value of its type at
once, so the test is checked for every sender, every receiver and every amount, including
the case `from == to` that a fuzzer has to stumble on.

`setUp` runs first, as in forge, and its state is the starting point for every test.

## 4. Run it

From the project root:

```text
$ ouroboros
Running test/Token.t.sol:TokenTest
[FAIL] check_transfer(address,address,uint256)
  Counterexample:
    from = 0x30000
    to = 0x30000
    amount = 1000000000000000000000
  first to finish; may differ between runs
```

The counterexample is a self-transfer of a holder's whole balance: afterwards the holder
has twice what it had. Before printing it, ouroboros replayed these inputs on its concrete
interpreter and saw the assertion fail there too, so a `FAIL` is never a guess from the
solver. "First to finish" means more than one solver raced on the final query and the first
answer was taken; another run may print a different self-transfer.

`--match-test REGEX` (or `--mt`) and `--contract NAME` narrow the run, and `-vv` traces the
counterexample's calls.

## 5. What counts as a failure

Only assertions fail a test: `assert`, a forge-std `assert*`, or a `vm.assert*`. Every other
revert only ends that path. In `check_transfer`, the inputs where `amount` exceeds the
sender's balance revert on the `require` and are silently dropped, which is what we want.
The same goes for checked arithmetic: an overflow in `toBefore + amount` reverts and is not
reported.

This is how halmos works, and it differs from `forge test --symbolic`, which also fails a
test that reverts. Two consequences:

- To find an overflow, write the arithmetic in `unchecked` and assert on the result.
- To check that a call reverts when it should, make it a low-level call and assert on the
  returned `success`.

To narrow the inputs, use `vm.assume(condition)` (a `require` in the test does the same).
Prefer it to `bound`, whose arithmetic the solver has to reason through.

## 6. An invariant

Invariants are written exactly as for forge: `invariant*` functions, with the contracts to
call set in `setUp`. Add this to `test/Token.t.sol`:

```solidity
contract TokenInvariants is Test {
    Token token;
    address[] holders;

    function setUp() public {
        holders.push(address(0x10000));
        holders.push(address(0x20000));
        holders.push(address(0x30000));
        token = new Token(holders, 1_000e18);
        targetContract(address(token));
    }

    function invariant_holders_within_supply() public view {
        uint256 sum;
        for (uint256 i = 0; i < holders.length; i++) {
            sum += token.balanceOf(holders[i]);
        }
        assertLe(sum, token.totalSupply());
    }
}
```

ouroboros explores call sequences breadth first: from the state `setUp` left, one call of
every target function with symbolic arguments and a symbolic sender, then the invariant on
each new state, then the next depth.

```text
$ ouroboros --contract TokenInvariants
Running test/Token.t.sol:TokenInvariants
[FAIL] invariant_holders_within_supply()
  Call sequence (1 call):
    1) Token.transfer(0x30000, 1) sender=0x30000
  then invariant_holders_within_supply() fails
  states by depth: 1, 1
  senders: the defaults 0x10000, 0x20000 and 0x30000, the test contract and the addresses setUp labelled, as the test names none
  delays not capped: the configuration allowed at most 604800 s and 60480 blocks
  first to finish; may differ between runs
```

- **Call sequence** is the failing sequence, one call per line.
- **States by depth** counts the distinct states kept at each depth, starting from `setUp`'s.
- **Senders** says who the calls come from. The test named no `targetSender`, so these are
  the defaults. That is why `setUp` gives the balances to `0x10000`, `0x20000` and
  `0x30000`: they are the senders that can move them.
- **Delays** says that time and block number move between calls by symbolic amounts, with
  no cap.

## 7. Fix and run again

Write each balance as it is read:

```solidity
    function transfer(address to, uint256 amount) external {
        require(balanceOf[msg.sender] >= amount, "balance");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
    }
```

```text
$ ouroboros
Running test/Token.t.sol:TokenInvariants
[BOUNDED] invariant_holders_within_supply() (paths: 3; only sequences of up to 2 calls)
  states by depth: 1, 1, 1
  senders: the defaults 0x10000, 0x20000 and 0x30000, the test contract and the addresses setUp labelled, as the test names none
  delays not capped: the configuration allowed at most 604800 s and 60480 blocks
Running test/Token.t.sol:TokenTest
[PASS] check_transfer(address,address,uint256) (paths: 2)
1 of 2 results BOUNDED: each holds only within the limits it lists
```

`PASS` means the test holds for every input. `BOUNDED` means it holds within the limits the
line lists, here call sequences of up to two calls, the default `--invariant-depth`. Raise
it to search deeper: `ouroboros --invariant-depth 5`. Loops are bounded the same way, by
`--loop` (default 2); a test whose loop was cut is `BOUNDED` rather than `PASS`. Both exit
with status 0.

The manual's [verdict table](../crates/forge/README.md#verdicts-in-detail) explains the
others: `STUCK`, `UNKNOWN`, `REVERT_ALL`, `VACUOUS` and the rest. None of them means the
test holds.

## 8. Fuzz the invariants

The same invariants can be fuzzed on the concrete interpreter, with the buggy `transfer`
back in place:

```text
$ ouroboros fuzz --calls 2000 --seed 1 --repro test/repro
Running test/Token.t.sol:TokenInvariants
fuzz: 0:00:00 invariant_holders_within_supply() failed after 4 calls, at call 796 of the run: shrinking
fuzz: 0:00:00 invariant_holders_within_supply() shrunk to 1 call
fuzz: 0:00:00 every check failed: stopping
...
[FAIL] invariant_holders_within_supply()
  Call sequence (1 call):
    1) Token.transfer(0x30000, 1) sender=0x30000
  then invariant_holders_within_supply() fails
```

`--repro DIR` writes each failure as an ordinary forge test,
`test/repro/Repro_TokenInvariants_invariant_holders_within_supply.t.sol`, which inherits
the invariant contract, makes the calls, and checks the invariant. `forge test` fails it
the same way:

```text
$ forge test --match-path 'test/repro/*'
[FAIL: assertion failed: 3000000000000000000001 > 3000000000000000000000] test_invariant_holders_within_supply() (gas: 83427)
```

The generated contract also inherits the invariant itself, so forge's own invariant fuzzer
runs it too and reports a second failure.

## 9. Coming from halmos or `forge test --symbolic`

ouroboros reads halmos's `svm` cheatcodes and `@custom:halmos` options and forge's
invariant harness. The differences to know:

| | ouroboros | halmos | `forge test --symbolic` 1.11 |
| --- | --- | --- | --- |
| A revert in a `check` test | ends the path | ends the path | fails the test |
| Loop bound | `--loop`, default 2 | `--loop`, default 2 | none by default |
| Invariant call depth | `--invariant-depth`, default 2 | `--invariant-depth`, default 2 | 10 by default |

Every `FAIL` ouroboros prints has been replayed on its concrete interpreter, which is tested
against evm2, the EVM forge runs. A replay that disagrees is reported as `MISMATCH`, never as a
`FAIL`: either the replay ran out of gas, which the symbolic run doesn't model, or ouroboros
has a bug.

## Next

- The [FAQ](faq.md) answers the common questions in a few lines each.
- [`examples/`](../examples/README.md) has this token and more: overflow exploits, halmos
  sandbox puzzles, and Origin's OUSD, each with its expected verdict.
- The [user manual](../crates/forge/README.md) covers every option, cheatcode and verdict.
- [EVM semantics and known limitations](../crates/forge/README.md#evm-semantics-and-known-limitations)
  lists what the model assumes. A `PASS` relies on it.
- [Troubleshooting](../crates/forge/README.md#troubleshooting) covers the common errors.
- [Reporting problems](../README.md#reporting-problems) says what to send when a verdict
  looks wrong.
