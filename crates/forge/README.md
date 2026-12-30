# ouroboros: user manual

This crate is the `ouroboros` command line. It builds a Foundry project with `forge`,
then does one of two things:

- runs the project's symbolic tests on the engine in [`crates/evm`](../evm), and prints a
  verdict for each test as soon as it has one;
- with `fuzz`, runs the project's invariants on the concrete interpreter in
  [`crates/concrete`](../concrete).

Build and requirements are in the [repository README](../../README.md). This page covers
using the tool. Where it says "as halmos" or "as forge", ouroboros follows that tool's
behaviour on purpose.

- [Running](#running)
- [Verdicts in detail](#verdicts-in-detail)
- [Writing symbolic tests](#writing-symbolic-tests)
- [Invariant tests](#invariant-tests)
- [Chimera mode (Echidna and Medusa projects)](#chimera-mode-echidna-and-medusa-projects)
- [Fuzzing](#fuzzing)
- [Forks and live contracts](#forks-and-live-contracts)
- [Solvers](#solvers)
- [Options reference](#options-reference)
- [Per-test settings](#per-test-settings)
- [Cheatcodes](#cheatcodes)
- [Output files](#output-files)
- [EVM semantics and known limitations](#evm-semantics-and-known-limitations)
- [Troubleshooting](#troubleshooting)

## Running

```sh
ouroboros [--root DIR] [--contract NAME] [--match-test REGEX] [options]   # symbolic
ouroboros fuzz [fuzz options] [the same options]                          # fuzzing
ouroboros missed DIR [--solver-timeout MS] [--solver-threads N] [--solver-race SOLVERS|none]
```

`--help` (`-h` for a summary) lists the options of each, grouped as the tables below group
them, and `--version` prints the version. A mistyped flag gets a suggestion, and a fuzzer
flag given without `fuzz` says so.

ouroboros first runs, in the project root (`--root`, default the current directory):

```sh
FOUNDRY_DYNAMIC_TEST_LINKING=false forge build --extra-output storageLayout metadata
```

It needs storage layouts and statically linked tests. Its output lives beside the
project's own build outputs. `--no-build` skips the build and reads `out/` as it is.

**Which tests run.** Each test contract's functions are matched by prefix:

- `check*` and `prove*` are symbolic tests. Their parameters are symbolic inputs.
- `optimize_*` and `rounding_*` report a value instead of a verdict (experimental, see
  [Writing symbolic tests](#writing-symbolic-tests)). Without the underscore, only a
  function that returns one `int256`, or one integer for `rounding*`, is such a test.
- `invariant*` and `statefulFuzz*` are invariants, explored as bounded call sequences.
- `--contract NAME` keeps one test contract.
- `--match-test REGEX` (or `--mt`) keeps the tests whose function name the regex matches
  anywhere, as forge does. A run in which no test matches is an error.

**Exit status.** The status is 0 when every verdict is `PASS`, `BOUNDED`, `NO_FAILURE`,
`NOT_FOUND`, `MAX` or `ROUNDING`, 1 when any test got another verdict, and non-zero with a message on stderr when the run
itself fails (bad flag, failed build).

**Progress.** On a terminal, a status line at the bottom shows:

- the contract and test, and the time each has taken;
- an invariant search's depth, state and target;
- the paths ended and waiting;
- the solvers' queries.

When stderr isn't a terminal, the same goes to stderr as a `status:` line every 30 seconds.
`--no-status` turns it off.

**Verbosity.**

- `-vv` traces, under each counterexample call, what a rerun of the replay did: the calls
  it made, the events it emitted, the storage it wrote, and how each frame ended.
- `-vvvv` prints every path's ending as the path ends, and every query's answer.

## Verdicts in detail

| Verdict | Meaning | Exit |
| --- | --- | --- |
| `PASS (paths: N)` | No path fails, none is stuck, at least one returns, and no limit left inputs out. The test holds under the model for every input. | 0 |
| `FAIL` | A path fails for the printed arguments or call sequence, and the replay on the concrete interpreter fails the same way. | 1 |
| `BOUNDED (paths: N; …)` | No path fails and none is stuck, but the run's limits left inputs out. It holds only for the inputs within them. | 0 |
| `STUCK` | Some path couldn't be followed to its end. The line says why: step limit, path width, state cap, an unsupported construct. | 1 |
| `UNKNOWN` | A failing path's final query ran past the solver timeout, or the solvers disagreed under `--solver-race-deterministic`. For an `optimize…` or `rounding…` test: no value was found, and the line says what the search left out. | 1 |
| `MISMATCH` | The engine found a failing path, but the replay doesn't fail with its inputs, even after re-solving. Either the replay ran out of gas, which the symbolic run doesn't model (see [Gas](#evm-semantics-and-known-limitations)), or it is a modelling bug in ouroboros. | 1 |
| `REVERT_ALL` | Every path reverted, so no input passes the test either. It names the limits it holds within, as `BOUNDED` does: an input past them may pass. | 1 |
| `VACUOUS` | No input reaches the end of any path: `vm.assume` ruled them all out, or no path left is reachable. The test checked nothing. It names its limits as `REVERT_ALL` does. | 1 |
| `ERROR` | The test couldn't run: its arguments, the deployment or `setUp` failed. | 1 |
| `NO_FAILURE` | `fuzz` only: the fuzzer made this many calls from this seed and none failed. Nothing is proven about calls it didn't make. | 0 |
| `NOT_FOUND` | `--hunt` only: the hunt followed this many rounds of paths and none failed. Nothing is proven about what it left out. | 0 |
| `MAX` | An `optimize…` test's largest return value, with its inputs: proven the largest when the line says no path returns more, otherwise the largest found. | 0 |
| `ROUNDING` | A `rounding…` test's largest error found above and below the exact value, with each one's inputs. Measured on draws, never proven. | 0 |

A `BOUNDED` line lists each limit that left inputs out:

- **loop bound:** a loop was cut at `--loop` iterations; the `JUMPI` pc is given.
- **lengths:** a dynamic argument took only the listed lengths.
- **depth:** an invariant was checked after up to N calls; longer sequences could reach
  new states.
- **re-entry:** a callback from `svm.executeFromHere` went no deeper than `--reentry-depth`.
- **call gas:** a call named its callee's gas, and the callee ran as if that were enough
  (gas isn't modelled).
- **preimage:** a comparison took a hash of a symbolic input as unequal to a constant
  whose preimage the run never saw (see [Hashes](#evm-semantics-and-known-limitations)).
- **fork storage:** on a fork, states that only storage the fork doesn't hold could reach
  were dropped.
- **signatures:** a signature that recovers to an address nobody in the run signed for was
  taken as a forgery, so one published elsewhere wasn't searched for.
- **test re-entry:** a call to a symbolic address was cut where it would enter one of the
  test contract's own tests or setup hooks, which a deployed protocol never calls.

## Writing symbolic tests

```solidity
function check_withdraw_never_exceeds_balance(address user, uint256 amount) external {
    vm.assume(user != address(0));
    // ...
    assertLe(vault.balanceOf(user), before);
}
```

- **Inputs.** Every ABI type works as a parameter. Dynamic arrays take the lengths
  `0, 1, 2` and `bytes`/`string` take `0, 65, 1024` (halmos's defaults; 65 bytes is an
  ECDSA signature). Change them with `--default-array-lengths`, `--default-bytes-lengths`,
  or per parameter with `--array-lengths NAME=SIZES`. A test with more than
  `--max-length-combinations` (256) combinations is an `ERROR`.
- **What fails a test:**
  - `assert` (`Panic(0x01)`), or the panic codes `--panic-error-codes` or a
    `@custom:halmos --panic-error-codes` tag names: `0x11` for checked arithmetic that
    overflows, `0x12` for division by zero, `*` for every code;
  - a failing `vm.assert*` or forge-std assertion;
  - the ds-test fail flag;
  - with `--unchecked-wraps unsigned` or `signed` (a prototype), an `ADD`, `SUB` or `MUL`
    that wraps on a path that returns, as unsigned or signed words. Checked arithmetic's
    wraps revert, so these are the unchecked ones (`unchecked`, assembly, Vyper's
    `unsafe_*`), and the test needs no property. Bytecode doesn't say which kind a word is:
    unsigned reports the signed math in a contract as wraps (`x - 1e36` for `x` below it),
    and signed drops an instruction whose path rules out its unsigned wrap, a guard having
    checked it as unsigned; one the solvers can't show guarded within 10 s counts as
    unguarded. An `ADD` of a constant with its top bit set is read as the subtraction
    compilers write that way. The branch checker judges a path's wraps as it ends, leaving
    out those its cheapest stages rule out; the ones it leaves open go to the solvers in
    the background, judged once answered, so a hard query holds up no other path. A path
    with eight wraps or fewer left asks about each alone, as one query over all of them
    can be what times out. As with any failure, the replay must return having wrapped
    there, or the verdict is `MISMATCH`.

  Other reverts only end the path, checked-arithmetic panics too unless their code is named.
  Vyper's checked arithmetic (0.3.10) reverts with no data, so no code makes it fail.
- The three below and `--unchecked-wraps` have examples in
  [Experimental features](../../docs/experimental.md).
- **`--sample N`** (experimental, also a `@custom:halmos` tag) first runs each check test on
  the concrete interpreter with N argument draws, as the fuzzer draws a call's arguments
  from the constants the deployed code reaches; half the number draws are a digit times a
  power of ten, each call's up to a power picked for it, so its arguments share a scale.
  A draw that fails the test, confirmed by a replay, is the verdict; otherwise the symbolic
  run judges the test as without the flag. It finds failures whose inputs fill a wide
  region but whose paths are slow to solve: yETH's first-deposit mint in 0.1 s, where the
  symbolic run alone doesn't finish. A draw proves nothing, and the test contract's own
  constants are in the dictionary, so a test that names its expected counterexample finds it.
- **`optimize…` tests** (experimental) return an `int256`, and the verdict is the largest
  value any input makes them return. Draws and mutations on the concrete interpreter find a
  first value; then each returning path is asked for one above it, by bisection, until no
  path returns more (the value is proven the largest) or `--optimize-time` (120 s) runs out.
  Return a loss, `int256(minted) - int256(deposited)`, and the verdict is the worst case
  with its inputs. One without arguments is an objective for `ouroboros fuzz`, which looks
  for the calls that make it largest ([Objectives](#objectives)); here it is only read after
  `setUp()`.
- **`rounding…` tests** (experimental) return one integer the code computed, and the run
  measures it against the exact value of the same arithmetic without its rounding. Each
  word carries its exact error: a division keeps the fraction it floored, and sums and
  products carry their operands' errors, so dividing before multiplying shows as the
  amplified loss it is. No property is written: the code's formula is the specification.
  The verdict is the largest error each way, returned minus exact, with its inputs, over
  `--sample` draws (10,000 by default) and then mutations of each way's worst. A pool
  should round against the trader; an error the wrong way, or one far past a wei, is the
  bug. Round-up idioms read as rounding: `(x + d - 1) / d`, `(x - 1) / d + 1`, a comparison's
  0 or 1 added, and a 512-bit `mulDiv` (Uniswap's `FullMath`, Solady's `fullMulDiv`), whose
  quotient the shadow takes from its `mulmod(a, b, d)`. Wraps aren't errors here
  (`--unchecked-wraps` judges them). Byte writes, hashes and copies from code start a word
  exact again, and so does a `mulDiv` by `2^256 - 1`. Balancer v2's 2025 exploit shows at
  once: on the osETH/wETH pool's parameters, the exploit's swap charges 625,492 wei where its
  own arithmetic gives 957,169. So does Kyber Elastic's: the swap step's price rounds up,
  above its exact value, where the source says it rounds down, and on the exploit's amount
  the exact price stays inside the tick while the rounded one passes it.
- **`vm.assume`** narrows a symbolic test's inputs, and `require` does the same.
- **Code from solc before 0.8.0** compiles `assert` to `INVALID`, which counts as a revert
  (as in halmos), so such an assertion never fails a test.
- **Loops** are unrolled `--loop` times (default 2, halmos's default). A path cut there makes
  the test `BOUNDED`, not `PASS`.
- **Isolation.** Each `CALL` the test makes from its own frame runs as a transaction of its
  own, as forge's default `isolate = true` runs it. That transaction moves its sender's
  nonce, starts with every slot cold and no transient storage, and loses its transient
  storage on return. The project's `isolate` setting, or an inline
  `forge-config: default.isolate = false`, changes this.

## Invariant tests

Invariants use forge's harness:

- `targetContract`, `targetSelector`, `targetSender` and their `exclude*` forms
  (`targetInterface`, `targetArtifact`, `targetArtifactSelector` and `excludeArtifact` aren't
  supported: a test contract that uses one is an `ERROR`);
- `setUp()` runs once.

The search is breadth-first. From each kept state it explores one symbolic call of every
target, with symbolic arguments and sender, and checks the invariant on each new state.

| Setting | Default | Effect |
| --- | --- | --- |
| `--invariant-depth N` | 2 (halmos's) | Longest call sequence explored. A pass at the limit is `BOUNDED (… only sequences of up to N calls)`. |
| `--invariant-max-states N` | 4096 | States the search keeps, over all depths. Past it the test is `STUCK`. |
| `--early-exit` | off | Stop at the first confirmed failure. The last depth's count is marked partial. |
| `--early-exit-fastest` | off | Take whichever failure the solvers confirm first, as halmos does. Which one may differ between runs. |
| `--hunt [S]` | off | Search for a failure instead of a proof, for this many seconds (600 without a number) for each `check_` test and for each contract's invariants together. See below. |
| `--no-merge-siblings` | merged | By default, states one call leaves that hold the same expressions are merged into one state whose condition is the disjunction. This keeps them apart. |
| `--concrete-first` | off | Experimental. Extend the most concrete state first, instead of a whole depth at a time. Reaches the same states. |
| `--dataflow value,novelty,distance,raw` | off | Experimental. Choose the next state by what its call did (moved a token balance, took a new branch side, came closer to a comparison, wrote widely read storage). |
| `--no-merge-diamonds` | merged | By default, simple `if/else` diamonds are joined into `ite` words instead of forking. This forks at every one. |

**Hunting.** `--hunt` starts the search over in rounds. Each gives a call only so much
work and extends only so many states, so one call with endless paths can't keep it from
longer sequences. Some rounds stay at `--invariant-depth` and others go past it. Up to four
run at once, and the first failure confirmed by a replay ends them all. A hunt of a
`check_` test is a single round that takes turns between several parts of the test's
paths, so one part with endless paths can't keep it from the others. The lengths of a
dynamic argument are searched one after another in the same time, though, so endless paths
at one length do keep it from the next. A hunt proves
nothing: where a proof would say `PASS`, `BOUNDED`, `STUCK`, `REVERT_ALL` or `VACUOUS`, it
says `NOT_FOUND`, names what it left out, and exits 0. `UNKNOWN`, `MISMATCH` and `ERROR`
stay as they are, but for an `UNKNOWN` because the time ran out.

Invariant rounds run on half the CPUs, at most four, and share half the machine's memory. A
`check_` test's hunt runs on one thread and has no memory limit. `optimize…` tests,
`rounding…` tests and `fuzz` ignore the flag.

**Senders.** Without `targetSender`, calls come from the default senders `0x10000`,
`0x20000` and `0x30000`, the test contract, and the addresses `setUp` labelled. The
invariant's line says so.

**Time between calls.** Before each call the chain moves on by a symbolic delay, as
Echidna and Medusa move it: either neither time nor blocks move or both do, with no more
blocks than seconds. Under forge's `invariant.max_time_delay` / `max_block_delay`, they
instead move as forge's fuzzer moves them, and setting both to 0 keeps the clock where
`setUp` left it. As in halmos, no delay is capped, and the line names the configured cap it
ignored. A counterexample may therefore wait longer than a fuzzer would; its replay still
runs it.

**Reverts and assumptions.** An invariant fails only on an assertion. A revert inside the
invariant function doesn't fail it (forge 1.8.5 fails it; ouroboros follows halmos and the
assertion modes of Echidna and Medusa). The line counts the states it reverted on, and an
invariant that reverts on every state is `REVERT_ALL`. A `vm.assume` in an invariant skips
the state rather than failing it, and the line counts those states. One that assumes every
state away is `VACUOUS`.

**Re-entry.** `svm.executeFromHere()`, called from a handler's `receive` or `fallback`,
explores what the handler could do from inside the callback:

- on one path, it returns at once;
- on one path per target function, the handler calls that function on itself with symbolic
  arguments.

`--reentry-depth` (default 1) bounds the nesting.

**Profit search.** `--profit`, or `@custom:halmos --profit` on the contract, also checks on
every kept state that the senders hold no more native value than after `setUp`, beyond
`--profit-threshold` wei. The test contract and labelled addresses don't count as senders.
A gain is a `FAIL`; the line gives the sequence and the gain, then raises the gain toward
the most the same calls can make. `--profit-max` keeps searching past the first gain, to
the depth limit, for the largest gain any sequence makes.

## Chimera mode (Echidna and Medusa projects)

A project with an `echidna.yaml` (or, failing that, a `medusa.json`) runs its tester as
the fuzzers would. The tester is the contract `--contract` names, or `CryticTester`, as
Chimera and Recon generate it.

- The tester's own functions are the targets. They are called from the configured
  senders, each call after a symbolic delay within the configured maximums.
- Each target gets a verdict of its own: `FAIL` when an assertion in a call of it is
  reachable, as in assertion mode.
- No-argument `invariant*` and `property*` functions are checked after every call.
- The settings' function filters apply.
- `check`/`prove` tests and ordinary forge tests in the project run as usual.

Testers usually clamp arguments with modulo arithmetic (`between(x, low, high)`), which
forks a symbolic search into a path per clamp outcome. Two ways around that:

- In a symbolic run, a contract named `OuroborosTester` runs in place of the tester. It is
  typically `CryticTester` with its clamps written as `vm.assume`s. `fuzz` always keeps the
  real tester.
- In a symbolic run, in a handler on the test contract itself, `x % n` of the handler's
  own unsigned-integer argument is read as `vm.assume(x < n)`, so a `between` clamp adds
  no paths. Clamps in other contracts, and in `check` tests, keep their remainders.

## Fuzzing

`ouroboros fuzz` runs each test contract's invariants on the concrete interpreter, with the
same harness. Its calls start from a tree of kept states, the `setUp` state among them.

How a campaign works:

- **The state tree.** Each kept state is the change its transaction made to its parent,
  with the block and the cheats' state it left. Loading another state undoes the
  changes up to the two states' common ancestor and applies those down to the target, so
  the interpreter only ever runs on one flat world. Past `--max-states`, the weakest
  state can no longer be picked; past `--max-tree-mb`, the weakest leaf is evicted.
- **What is kept.** After each call, the state it made is kept if the call ran a path no
  kept call ran (a path id over the branches that matter), changed a slot none changed,
  made a new combination of mapping entries (how many each mapping holds, read through the
  storage layout), or came closer than any kept call to a comparison outcome not yet seen
  (branch distance).
- **Where a chain starts.** A state never picked goes first. Then states are drawn by the
  rarity of what they first reached, times one plus the chains from them that were kept,
  over one plus their picks. Three chains in five are of any
  length up to 100 calls, to go on from states that add no coverage and so aren't kept; the
  others are one to five calls.
- **What a call is.** A fresh call to a target function, the call that made another kept
  state run again, or the call that made the current state with one argument changed,
  which gains depth on counters that move one step per call. Arguments come from a
  dictionary seeded with the contracts' storage and reachable constants and grown from
  return values and events, from the words a function's earlier calls were compared
  against, and from the target's own storage.
- **Getting past what stops a call.** Up to `--unblock` percent of the calls go to functions
  that mostly revert. A call that reverted is rerun with each word's source recorded, to find
  the last branches, up to three, that a storage read, an argument, the sender or the time
  decided. What may turn one of them is tried: the argument, or the ether sent, where the comparison turns, worked
  back through the arithmetic on it; another sender; a wait; another key of the mapping; or, made first, a
  call seen to write that slot or mapping, its amount raised where the slot holds too little. A try counts if the call then runs further. A call
  made first that reverts is worked on the same way, two deep. The calls that got it further
  then start a chain. While fewer than one attempt in five helps, the share falls, to a
  tenth at the least.
- **Several campaigns** (`--jobs`). Each has its own interpreter, tree and seed, without
  locks. They share the call budget and the verdicts: once one fails an invariant, the
  others stop checking it, and the shortest counterexample is reported.

| Option | Default | Effect |
| --- | --- | --- |
| `--calls N` | 50,000 | Calls for each test contract's invariants, shared by its campaigns, and as many again for each of its objectives. |
| `--seed N` | the time | Seed of the first campaign. |
| `--jobs N` | CPUs − 1 (1 with `--seed`) | Campaigns at once, each on its own thread and seed, sharing calls and failures. |
| `--timeout S` | none | Stop starting calls after S seconds, as Echidna's `timeout`, counted as `--calls` is: for each contract and each objective. Shrinking may go on a tenth of that longer. |
| `--shrink-limit N` | 5,000 | Replays spent shrinking a failure, as Echidna and Medusa. |
| `--max-states N` | 10,000 | States chains start from. Past it the weakest are evicted. |
| `--max-tree-mb N` | 1,024 | Memory for the state tree, split between the workers. Past it the weakest states are evicted, those no chain has started from yet among them. |
| `--unblock P` | 20 | Percent of the calls spent getting reverted calls past what stops them. 0 turns it off. |
| `--repro DIR` | off | Write each failure as a forge test in `DIR`, and run it with `forge test`. |
| `--symbolic-worker` | off | A depth-first symbolic descent beside the campaign. It asks the engine for calls that take branch sides no kept call took, then runs them first. For an objective it also asks for amounts that raise it. |
| `--domains` | off | When a handler has stalled (16 of its last 32 undirected calls reverted), the engine explores it from the current state, and half its fresh calls then draw arguments from the ranges a path allows. |
| `--domains-branch-only` | off | `--domains` without the SMT solver: only the in-house branch checker. |

An invariant fails on an assertion, as in the invariant search: one that reverts with a
message or a custom error counts as holding, though forge fails it. `afterInvariant()` is
checked in every state a call made too, as if a run ended there, with a result of its own;
forge calls it only after `depth` calls.

`vm.random*` gives a handler values that depend only on the calls before it, so a failure
replays with the same ones, but forge draws others. A handler can revert to a snapshot it took
in the same call. A call that needs a cheatcode the fuzzer doesn't run changes nothing, and a
warning names the function, how many of its calls stopped, and the cheatcode.

A failure is reported only once a replay from a fresh deployment fails the same way. In
Chimera mode, the settings file's `testLimit`, `shrinkLimit` and `seed` stand in for flags
not given. With `--symbolic-worker`, `--domains` or `--jobs` above 1, a run doesn't repeat
exactly from its seed.

A `--repro` file's test creates the test contract in its own place, so the contract has the
address, bytecode, deployer and first block it had in the run, and calls its `setUp()`. Where
that wouldn't fail under forge's `isolate`, which raises an account's nonce with each call it
makes, the test inherits the test contract instead, and forge calls `setUp()`. ouroboros runs
`forge test` on each file it writes, so `DIR` must be in the project's test folder, and the
output and the file's first lines say how the test ended. The repro of a run on a fork needs
the same fork, which its first lines give the block of. A file forge can't compile is kept as
`.t.sol.txt`, out of the project's build, and one of another test's name gets a number. One that passes doesn't reproduce the bug in forge,
though the bug is real: that happens when it needs calls to be transactions of their own, such
as an account gone after it selfdestructs, or when it is a panic that a caller catches, which
fails no forge test. The test makes the counterexample's calls, with their senders, values, waits and
calldata, and ends as the counterexample did:

```sh
ouroboros fuzz --repro test/repro
forge test --match-path 'test/repro/*'     # fails until the bug is fixed
```

### Objectives

`ouroboros fuzz` also maximizes (experimental). An objective is a function without arguments
that returns one `int256`, named `optimize…`, or `invariant…` as in forge's optimization mode:

```solidity
function optimize_profit() public returns (int256) {
    attacker.withdrawEverythingAndSwapToWeth(); // undone after each reading
    return int256(weth.balanceOf(address(attacker))) - int256(START);
}
```

The objective is read after every kept call and what it changes is undone, so it can unwind
the attacker's positions itself: the search then needs only the calls that make the profit,
not those that collect it. Each objective gets a campaign of its own with the whole `--calls`
budget. Its chains are one to five calls, which the climb lengthens. A handler's failed
assertion counts as a revert there and doesn't end it.

- **What is kept.** Besides new coverage, a state is kept when its call moved the value
  further, down or up, than any call of its function after the same function had. States
  aren't ranked by their value: an attack pays before it collects.
- **Climbing.** Half the calls go to the best sequences found, one for each order of
  functions. A climb drops the calls a sequence doesn't need, and then raises the value:
  amounts together or alone in growing steps up to the edge of a revert, one amount after
  another moved, one more call, and, once the amounts have settled, blocks of calls repeated.
  A sequence that ends in a loss is only given more calls, since the one that collects may be
  all it lacks. A call that reverts is mended from what it was compared with just before.
- **Solving.** With `--symbolic-worker`, a climb also asks the engine for the integer
  arguments and value of one of the sequence's last nine calls that end above what it has,
  the calls after it run as they are. It is the same bisection `optimize…` tests are proven
  with, and each answer is run before it counts. It reaches what no step toward it hints at,
  such as the pair two equations allow. Where steps do lead there, the same time spent on
  more `--calls` found more on the protocols tried.
- **Compounding.** A fifth of the calls after the first 50,000 look for a block of one or two
  calls that gains more each round, as rounding in the caller's favour does when it moves the
  price the next round uses. The amounts are worked out again every round, as the edge of a
  rounding the call makes (the least or the most with the same quotient), and rounds are
  compared with each other, not with what the calls before them cost. Those calls are made
  with the largest amounts that lose nothing, and tried again with others once a block has
  compounded.
- **The verdict** is `MAX`, the largest value found with its calls, returned again after a
  fresh deployment and shrunk. It is never proven the largest. More calls are made only for
  more than a millionth of the value, and a sequence has 200 at most, or 512 if a block
  compounds: the verdict says when the best one is that long, as an objective that rises with
  every call has no largest value.
- With `--repro DIR` the calls become a forge test that fails while they still return that
  much.

In Chimera mode the objectives are those of Echidna's `testMode: optimization` (functions
with `prefix`) and of Medusa's `optimizationTesting`.

## Forks and live contracts

- `--fork-url URL [--fork-block N]` runs the tests against a chain's state at that block,
  read over JSON-RPC. It is cached in `$XDG_CACHE_HOME/ouroboros/fork` (default
  `~/.cache/ouroboros/fork`).
- `--target ADDR` needs no project. With `--fork-url`, it reads the address's code from the
  fork and runs the profit search against it, with the default senders as attackers. Pass
  `--profit` or `--profit-max` to choose which.
  - The ABI comes from Etherscan when `ETHERSCAN_API_KEY` is set and the contract is
    verified. Otherwise it is recovered from the bytecode, each function named
    `fn@<selector>`.
  - Proxies (clones, EIP-1967, EIP-7702 delegations) are called with their implementation's
    ABI.

## Solvers

Most branch decisions never reach an external solver:

1. A first stage decides what it can.
2. A side whose variables have few values left is decided by trying each value.
3. A side that multiplies or divides by an unknown goes to the in-house solver
   ([`crates/branch`](../branch), [`crates/arith`](../arith)). Its limits count work, not
   time, so its answers are the same on every run.
4. What none of these decides stays undecided, and that side is explored.

Final queries, the ones that decide a verdict, follow these steps:

1. The path's own witness, enumeration and XOR elimination are tried first. Then the
   in-house solver, where the query has products or quotients of unknowns; only its `unsat`
   decides.
2. Then the external solvers get the query with each product and quotient of two unknowns
   uninterpreted. `unsat` decides, and so does a model that the real query also holds
   under.
3. Only then do they get the real query.
4. If the external solvers haven't answered within a second, two Z3 jobs join them, one of
   them after 0.1 s on a query with products or quotients of unknowns: see
   [Nonlinear arithmetic and Z3](#nonlinear-arithmetic-and-z3).

The external solvers race each other. Bitwuzla always takes part; `--solver-race`
(default `cvc5,yices`) adds rivals.

- cvc5 sits out queries with arrays, and Yices those with constant arrays.
- The solver that has done best on a test's similar queries starts first, and the others
  join after 0.25 s, or at once on a query with products or quotients of unknowns.
- The first `sat` or `unsat` decides. A rival that can't run is left out with a warning.

Every `FAIL` is replayed concretely, so a wrong model can't give a false `FAIL`. With
`--solver-race-deterministic`, a rival's `sat` waits for Bitwuzla's model, so the
counterexample is Bitwuzla's unless it reaches its limit. Solvers that disagree then give `UNKNOWN`.

A check test's failing paths are judged as their answers come in: the first failure
confirmed ends the test, while paths whose queries are still racing wait, so a hard query
on an early path doesn't hold up an easy failure on a later one. `--deterministic` judges
them in search order instead, and implies `--solver-race-deterministic`: the same
counterexample every run, slower where an early failure's query is hard.

### Nonlinear arithmetic and Z3

A product or quotient of two unknowns, such as `x * y` or `a / b` with both symbolic, is
where bit-vector solvers struggle: bit-blasting a 256-bit multiplication gives them a
circuit too large to search. Overflow checks, `mulDiv` and square roots are full of them.
ouroboros tries four things, and each keeps `unsat` sound for the real query:

1. **The in-house solver, over integers.** Words become integers in `[0, 2^w)`, with a
   carry variable where a value can wrap. A product becomes a variable tied to its factors
   lazily: each model that gets it wrong earns lemmas that rule it out, as in Z3's and
   MathSAT's nonlinear solvers, along with bound propagation on products and axioms for
   division. This runs for branches as well as final queries, on work limits.
2. **Uninterpreted products for the external race.** Bitwuzla, cvc5 and Yices first get
   the query with every product, quotient and remainder of two unknowns replaced by an
   uninterpreted function. Its `unsat` holds for the real query, and a model counts only
   if the real query holds under it. On 92 of Morpho's nonlinear reachability queries,
   this cut the race from 211.9 s to 44.5 s, and the in-house solver before it to 8.5 s.
3. **A race of three Z3 configurations** ([`crates/branch/src/nia.rs`](../branch/src/nia.rs)).
   Z3 is linked into the binary as a library. The query's integer translation, with every
   product exact, goes to three racers at once, each in its own thread and Z3 context:
   - Z3's `QF_NIA` preamble, then nlsat;
   - the same preamble, then Z3's SMT core;
   - Z3's default solver.

   No one of them wins everywhere: on Truebit's overflow, nlsat answered in 0.07 s where
   the SMT core took 7 s, and on a power query the SMT core answered where nlsat didn't.
   `QF_NIA`'s third stage, bit-blasting with 64-bit bounds, is left out: it ran out of
   memory on `x·y = 391` and answered none of the overflow queries it was tried on.
   `unsat` decides; a model counts only once the original words satisfy every assertion,
   and then it is replayed like any other.
4. **Cut proofs for chained divisions** ([`crates/branch/src/cuts.rs`](../branch/src/cuts.rs)).
   Code like Solady's `sqrt` divides by the result of an earlier division, seven Newton
   steps deep. Each divisor gets bounds in terms of an input, found by bisection and
   proved with Z3; once proved, the divisor becomes a fresh value with only those bounds.
   Each Z3 check then sees a single step, which it proves in well under a second at 256
   bits, where Bitwuzla and cvc5 can't prove one step in two minutes, nor Z3 the whole
   chain at once. Only `unsat` counts here.

The cut proofs start once the external solvers have run for a second without an answer, and
the race after 0.1 s on a query with products or quotients of unknowns (a second on others),
and the first decisive answer stops the rest. They run on Z3's work budget (`rlimit`)
with fixed seeds rather than its wall-clock limits, so whether a check answers doesn't
depend on how busy the machine is. Z3 spends work it doesn't count on many products, so
both jobs cap them. The race keeps a query's first 64 products exact and leaves the rest
as variables bounded by their factors: its `unsat` still holds, and a model still counts
only once the original words satisfy it. Cut proofs skip a query with more than 32
products, or a power above degree 8. Branch decisions never call Z3.

| Option | Default | Effect |
| --- | --- | --- |
| `--solver-timeout MS\|none` | 60,000 | Time per final query. Running past it gives `UNKNOWN`. |
| `--solver-threads N` | CPUs − 1 | Solver processes at once. They solve queries ahead of the search; verdicts are the same for any N. Racing needs N > 1. |
| `--solver-memory MB\|none` | half the machine's memory, shared | Per process. A Bitwuzla that reaches it answers unknown. |
| `--solver-race SOLVERS\|none` | `cvc5,yices` | Rivals raced against Bitwuzla. |
| `--no-branch-solver` | on | Turn the in-house solver off, for branches and final queries. |
| `--refinements N` | 8 | Re-solves of a counterexample that a hash or signature got wrong, with the real values pinned, before `MISMATCH`. |

## Options reference

The options not covered in the sections above:

| Option | Default | Effect |
| --- | --- | --- |
| `--root DIR` | `.` | Project root. |
| `--no-build` | build | Use `out/` as it is. |
| `--loop N\|none` | 2 | Loop unrolling bound. |
| `--width N` | none | Paths one transaction's exploration follows, halmos's name. Past it, a fork follows one side and the test is `STUCK`. `0` means no limit. |
| `--step-limit N` | 500,000,000 | Instructions one path of one transaction may run. Gas isn't modelled, so this is what ends a loop that never exits. |
| `--allow-chosen-preimages` | off | Let the solver choose hash preimages (see below). |
| `--array-lengths NAME=SIZES,...` | | Lengths for one named dynamic parameter. |
| `--default-array-lengths N,...` | `0,1,2` | Lengths for dynamic arrays. |
| `--default-bytes-lengths N,...` | `0,65,1024` | Lengths for `bytes` and `string`. |
| `--max-length-combinations N` | 256 | More combinations is an `ERROR`. |
| `--reentry-depth N` | 1 | Nesting of `svm.executeFromHere` callbacks. |

## Per-test settings

halmos's `@custom:halmos` NatSpec tags on a contract or function. A function's tags
override its contract's.

```solidity
/// @custom:halmos --loop 4 --invariant-depth 3 --solver-timeout-assertion 120000
contract VaultTest is Test { ... }
```

Read: `--loop`, `--width`, `--step-limit`, `--invariant-depth`, `--invariant-max-states`,
`--array-lengths`, `--default-array-lengths`, `--default-bytes-lengths`,
`--max-length-combinations`, `--panic-error-codes`, `--solver-timeout-assertion`,
`--solver-race-deterministic`, `--no-branch-solver`, `--refinements`, `--reentry-depth`,
`--early-exit`, `--early-exit-fastest`, `--no-merge-siblings`, `--concrete-first`,
`--dataflow`, `--profit`, `--profit-max`, `--profit-threshold`, `--sample`,
`--optimize-time`. Other halmos options are
named in a warning and ignored.

Of forge's inline `forge-config:` lines, `isolate` and `symbolic.array_lengths` are read;
other `symbolic.*` keys are named in a warning.

## Cheatcodes

ouroboros decodes cheatcode calls with one table that the engine and the concrete
interpreter share: [`crates/evm/src/interp/cheat/table.rs`](../evm/src/interp/cheat/table.rs).
It covers forge's `Vm`, halmos's `svm`, and Kontrol's `kevm` symbolic helpers.

| Area | Cheatcodes |
| --- | --- |
| Inputs | `assume`, `assumeNoRevert`, `createUint`, `createInt`, `createBytes`, `createBytes4`, `createBytes32`, `createString`, `createBool`, `createAddress`, `createCalldata`, `random*`, `unixTime`, `enableSymbolicStorage`, `setArbitraryStorage`, `symbolicStorage`, Kontrol's `freshUInt`, `freshBool`, `freshBytes`, `freshAddress` |
| Accounts and storage | `deal`, `etch`, `store`, `load`, `copyStorage`, `cloneAccount`, `setNonce`, `setNonceUnsafe`, `resetNonce`, `getNonce`, `getCode`, `deployCode`, `label`, `computeCreateAddress`, `computeCreate2Address` |
| Callers | `prank`, `startPrank`, `stopPrank`, `readCallers`, `isIsolateMode` |
| Block | `warp`, `roll`, `fee`, `chainId`, `coinbase`, `difficulty`, `prevrandao`, `setBlockhash`, `blobhashes`, `getBlobhashes`, `getBlockNumber`, `getBlockTimestamp`, `accessList`, `noAccessList` |
| Expectations | `expectRevert`, `expectPartialRevert`, `expectEmit`, `expectCall`, `expectCreate`, `expectCreate2`, `expectDelegateCall` |
| Mocks | `mockCall`, `mockCalls`, `mockCallRevert`, `mockFunction`, `clearMockedCalls` |
| Recording | `record`, `accesses`, `stopRecord`, `recordLogs`, `getRecordedLogs`, `getRecordedLogsJson`, `registerSloadHook`, `registerSstoreHook`, `registerMappingSstoreHook` |
| Snapshots | `snapshotStorage`, `snapshotState`, `revertToState`, `revertToStateAndDelete`, `deleteStateSnapshot(s)`, and the older `snapshot`/`revertTo` names |
| Keys | `addr`, `sign`, `signCompact`, `signDelegation`, `signAndAttachDelegation`, `attachDelegation` |
| Assertions | forge-std and `vm.assert*`, including `assertApproxEqAbs` and `assertApproxEqAbsDecimal` |
| Re-entry | `svm.executeFromHere` (ouroboros's own) |

A few `Vm` cheats outside the table run too: `vm.env*`, `projectRoot`, `isContext` and
`toString`. Any other leaves the path
stuck, and the test is `STUCK`, with the cheat named. A call to a selector that isn't in forge's `Vm` reverts
with `CheatcodeError`, as forge does.

## Output files

| Option | Writes |
| --- | --- |
| `--coverage DIR` | `DIR/lcov.info`: the lines, branches and functions that reachable paths ran. `DIR/missed.txt`: what was missed and why. A fuzz run adds `reverts.json` (each target's reverts) and `paths.json`/`paths.html` (each function's path funnel). |
| `--corpus DIR` | For every kept state, the concrete call sequence that reaches it, as JSON in Medusa's call shape. |
| `--flamegraph DIR` | Flame graphs of the calls paths made: one counting paths by where and how they ended, one counting instructions. |
| `--timings FILE` | `contract test verdict seconds` per check test, from the end of `setUp` to its verdict. |
| `--dump-smt-queries DIR` | Each final query whose answer the run used, as SMT-LIB. |
| `--dump-path-conditions DIR` | Each path's constraints, as SMT-LIB. |
| `--diagnose DIR` | A record of what invariant searches did (`events.tsv` and more), to find where their time goes. `ouroboros missed DIR` then races the solvers on the branch sides that run left undecided. |

## EVM semantics and known limitations

What a symbolic run models exactly, what it bounds, and what it can't follow. Three rules
hold throughout:

- A construct the engine can't follow makes its path stuck, never silently dropped, and
  the test `STUCK`.
- A limit that leaves inputs out makes the test `BOUNDED` and names the limit.
- Every `FAIL` is replayed on the concrete interpreter. The concrete interpreter runs
  forge's EVM (evm2) semantics with exact gas, so a modelling error shows up as a
  `MISMATCH`, never as a false `FAIL`.

The risk is in `PASS`. Where a row below says "assumed", a `PASS` relies on that
assumption, and nothing checks it.

| Area | What a symbolic run does |
| --- | --- |
| Forks | The project's `evm_version`, as `forge config` reports it. Homestead is the oldest supported, Osaka the newest. An instruction the fork doesn't have halts as `INVALID` does, and a precompile it doesn't have is an empty account. |
| Gas | Not modelled. There is no out-of-gas halt, and `GAS` / `gasleft()` gives a fresh symbolic value each time it runs. A call that names how much gas its callee gets runs the callee as if that were enough, and the test is `BOUNDED` (call gas). A precompile given a named amount of gas can still run out. The replay counts gas exactly, so a counterexample that runs out of gas there is a `MISMATCH`, not a `FAIL`. |
| Non-terminating code | `--step-limit` (500 million instructions per path per transaction) ends it, and the test is `STUCK`. |
| Loops | Unrolled `--loop` times (default 2). Inputs that need more iterations are left out, and the test is `BOUNDED` with the loop's pc. |
| Paths and states | Past `--width` paths in one transaction, or `--invariant-max-states` states in one invariant search, the rest is unexplored and the test is `STUCK`. |
| Invariant depth | Sequences up to `--invariant-depth` calls (default 2). A pass is `BOUNDED` at that depth. |
| Jumps | A symbolic destination is split over every `JUMPDEST` it may be, and any other value is an invalid jump. It is `STUCK` only in initcode whose instructions depend on symbolic bytes. |
| Memory | Symbolic offsets and sizes are encoded, never fixed to one value, so code that allocates dynamic memory keeps all its paths. Each frame's memory is capped at about 23.7 MB, where forge's gas would run out; past it the frame halts. `KECCAK256`, `LOG`, a call's output, `CREATE`'s initcode, and the input of a cheat or precompile need a concrete size. A symbolic one is split over values its path allows, up to 16 from models and up to 32 of the smallest; a path with any other size is `STUCK`. |
| Storage | Exact. Concrete slots are a map; writes at symbolic keys form a chain that every read checks. A read at a symbolic key over initial storage is compared with each slot that holds a value, up to 4,096 slots; past that it is `STUCK`. |
| Hashes | Keccak-256, SHA-256 and RIPEMD-160 of symbolic input are uninterpreted functions. Assumed: a hash of symbolic input equals a constant only if the run saw an input of that length hash to it, or the code names it; otherwise the test is `BOUNDED` (preimage). `--allow-chosen-preimages` lets the solver pick preimages instead. |
| Signatures | `vm.addr`, `vm.sign` and `ecrecover` are uninterpreted, with exact ranges, rejection rules and high-`s` twins. Assumed: distinct private keys have distinct addresses; a signature's `r` fixes its key and digest; no signature recovers to the zero address; and none recovers to an address that signed nothing in the run, which makes the test `BOUNDED` (signatures) if a query relied on it. The replay uses real secp256k1. |
| Other precompiles | Concrete input runs evm2's precompile exactly. With symbolic input, each output word is an uninterpreted function of the input bytes. The replay pins it to the real value, and a wrong guess is re-solved up to `--refinements` times. Whether the call succeeds is split on first: by input length, `modexp`'s lengths, bn254 points with concrete coordinates, `blake2f`'s final flag, and the point evaluation precompile's versioned hash and field elements. A bn254 point with a symbolic coordinate is left to the function. A `modexp` with a symbolic length that may be within EIP-7823's limit is `STUCK`. |
| Calls to symbolic addresses | Split over every account the run knows, plus the precompiles. An address that is none of them is a fresh, empty account that runs no code. **Arbitrary unknown external code is not modelled**: a call to an address with no code just succeeds. The cheatcode, svm and console addresses are assumed not to be callees. |
| Creates | Concrete initcode is executed. `CREATE`/`CREATE2` addresses are computed, symbolic when the salt or sender is symbolic. Initcode whose control flow depends on symbolic bytes, initcode that returns symbolic code, and a create from an account at a symbolic address are `STUCK`. |
| `SELFDESTRUCT` | Modelled per fork. Before Cancun it deletes the account when the transaction ends. From Cancun (EIP-6780) it deletes only an account created in the same transaction; any other only sends its balance. |
| Call depth | The 1,024-frame limit is modelled: a deeper call fails, as on a node. |
| Isolation | Under forge's `isolate`, each call from a transaction's own frame is its own transaction: its sender's nonce moves, slots start cold and transient storage is cleared. Chimera mode runs without isolation, as the fuzzers do. |
| Cheatcodes | The [table](#cheatcodes) lists what runs. Each of these is `STUCK`: a `Vm` cheat neither in it nor named below it; a symbolic argument where the cheat needs a concrete one; an `expectRevert` whose match depends on undecided revert data; a revert to a state snapshot from a nested frame; and `snapshotStorage` of an account written at a symbolic key. |
| `assert` before solc 0.8.0 | It compiles to `INVALID`, which counts as a revert (as in halmos), so it never fails a test. |
| Fork mode | Storage is fetched on demand. A fetch that fails makes the path `STUCK`. In an invariant search, states that only storage the fork doesn't hold could reach are dropped, and the test is `BOUNDED` (fork storage). |
| Solver time | A final query past `--solver-timeout` gives `UNKNOWN`, never `PASS`. Near the limit, which tests get `UNKNOWN` depends on the machine's load. |
| Run-to-run differences | Verdicts are reproducible with these exceptions. A `--hunt` ends by the clock, so whether it finds a failure, and which, can differ. With racing solvers, and with check tests ending at the first failure confirmed, the counterexample printed can differ between runs (`--deterministic` fixes these two). The invariant search asks the time-limited solvers whether a passing state is reachable, so on a loaded machine `PASS` vs `BOUNDED`, or hitting the state cap, can change. `--early-exit-fastest` and `fuzz --symbolic-worker`/`--domains` depend on timing by design. None of these can turn a `PASS` into a false `FAIL`. |

## Troubleshooting

**`… has no storageLayout: build as ouroboros does …`.** The last build was a plain
`forge build` or `forge test`, and ouroboros ran with `--no-build`. Run it without
`--no-build`. Artifacts left in `out/` by earlier builds are skipped: ouroboros reads only
the ones forge's cache lists for the last build.

**`no test matches --match-test …`.** `--match-test` matches function names. Use
`--contract` for the contract.

**A surprising `PASS`.** Check the line for a `BOUNDED` limit first, then the
[limitations](#evm-semantics-and-known-limitations). An overflow that only a checked
operation reaches reverts rather than failing (see
[Writing symbolic tests](#writing-symbolic-tests)). Raise `--loop`, `--invariant-depth` or
the dynamic lengths one at a time.

**`STUCK` or `UNKNOWN`.** Neither establishes anything. Try a longer `--solver-timeout`, a
larger `--invariant-max-states` or `--width`, or a narrower property. If halmos settles
the same test, please report it.

**`MISMATCH`.** First rule out gas. The symbolic run doesn't model it and the replay counts it
exactly, so a counterexample whose calls run out of gas in the replay mismatches: typically
expensive work such as `console.log` in a callee that gets a fixed amount of gas. When code
runs out of gas in the replay, the reason says so first and names the account:
`0x…'s code runs out of gas in the replay, which the symbolic run doesn't charge; then …`.
The symbolic run never runs out of gas, so that is where the replay left the path. If the
reason doesn't start that way and the code doesn't branch on `gasleft()`, it is a modelling
bug in ouroboros: please report it with the project.
