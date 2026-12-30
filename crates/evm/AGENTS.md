# Symbolic engine

Invariants of the symbolic engine (`crates/evm`, `crates/expr`, `crates/branch`, `crates/arith`,
`crates/smt`). Each one guards a correctness property, so a change that breaks one needs a
reason in its commit.

## Outcomes

- **Halts are data, not errors.** Revert, invalid opcode, invalid jump, stack under- and
  overflow and the memory cap end a path as a `Halt` that the engine explores and reports. A `?`
  on a revert silently drops that path.
- **A path the engine can't handle is stuck, not fatal.** Record it as a stuck path with its
  reason and keep exploring the others. A run with any stuck path is incomplete and is never
  reported as "no bugs found". `Err` is only for failures that stop the whole run (solver crash,
  I/O).
- **`Unknown` is its own result**, never `Sat` or `Unsat`. A final counterexample query that
  returns `Unknown` gives the test its own verdict (`UNKNOWN`, with the saved query and the
  reason), never PASS. A `Sat` on any other path still makes the test FAIL.
- **Gas is not modelled** here (the concrete interpreter counts it): no gas accounting, no
  out-of-gas halt, and `GAS` pushes a fresh symbolic value each time it runs, at most the least gas
  that the calls around it named, stipend included (`Call::most_gas`). Memory growth is bounded by a
  fixed cap instead, and exceeding it is `Halt::MemoryLimit`.
- **Stack before memory.** An opcode with too few items underflows before any operand sizes
  memory, as in evm2, whose instructions take all their stack inputs before the body resizes
  memory (`memory_operands` gives each opcode's input count).

## Values

- **Decode once, match exhaustively.** Bytecode becomes an `Opcode` enum once; every site
  matches on it with no `_` arm, so a new fork's opcodes are compile errors wherever they must be
  handled.
- **Concrete fast path.** A stack value is a concrete `U256` or a symbolic expression, and
  expression constructors fold concrete operands, so concrete execution never builds expressions
  or calls a solver.
- **Offsets and sizes taken from the stack stay stack values** until resolved: they can be
  symbolic.
- **Concrete vs symbolic names.** When both are live, name them apart (`value`, `sym_value`)
  rather than shadowing.

## Memory and storage

- **Memory is concrete bytes, then an overlay, then a write chain.** A plain `Vec<u8>` while
  fully concrete; symbolic values at concrete offsets in a per-offset `imbl::OrdMap<usize,
  ExprId>` overlay, so accesses whose range has no overlay entry stay on the slice; after the
  first symbolic offset or size, a shared chain of write and copy expressions over buffer plus
  overlay (hevm's approach). The `Vec` clone on fork was 16–82 ns at 256 B–4 KB against
  0.6–2.1 µs for `imbl::Vector<u8>` (2026-10-20); re-measure if contracts use memory far beyond
  4 KB.
- **Symbolic offsets and sizes are encoded, never concretized.** Once Solidity allocates anything
  dynamic the free memory pointer is symbolic, so concretizing (halmos) would lose every later
  path. A copy with a symbolic size stays one chain node, expanded per read as
  `ite(dst <= i < dst + size, src[i - dst + src_off], old[i])` (Falke et al., VSTTE 2014): arrays
  and bitvectors only, so every solver takes it. Where a size must be a value (KECCAK, LOG and
  initcode sizes, CALL output), split on values for it (`Config::size_values`) and mark the path
  with any other size stuck. Never pad dynamic inputs to a maximum layout (hevm #1200: a false
  proof for short inputs).
- **A load splits on where symbolic writes landed, and no side is dropped.** At a concrete offset
  that chained writes may cover, the path splits once (`Memory::landing`): every write missed; one
  landed exactly on the word, by write and place; or neither, which keeps the exact `ite` and is a
  late group. A landing pins the pointer, and `Memory::collapse` turns the chain back into bytes.
  Each landing is a `Group` of paths, and the group that has cost the least runs, by a count weighed
  by chain length, never by time. Paths that made a call they don't control to a contract the test
  reads are in groups of their own (`Kind::Aimed`), which share the search equally with the plain
  ones. Any new way to pick places must leave the rest to the last side, or a PASS stops being a
  proof.
- **A likely pointer goes first, the rest last.** `Next::Likely` splits on a condition nearly every
  real input meets: an ABI offset's tail starts right after the offset's own word
  (`Machine::tail_split`), and, where writes at symbolic offsets are chained, an access ends well
  below the memory limit. A product or quotient of an operand past `GUESSED_OPERAND` nodes
  tries the witness's value of it first (`Machine::guess_operand`). The side where the guess fails
  is a late group. The same rule holds: it is a split, never an assumption.
- **Late groups wait, but not forever.** They run after every other group, but for one turn in
  `LATE_SHARE` once the others have cost `LATE_AFTER`: a search that never runs out of paths would
  otherwise never reach them, and an exploit is often what a guess calls unlikely. All of it counts
  cost, never time.
- **Every function has the same share.** A path's first `createCalldata` in its transaction, or the
  called contract's comparison of a symbolic selector (`Machine::picked`), puts each function's
  paths in that function's `Lane`, and the lane that has built the fewest
  expressions goes on, a turn of `LANE_TURN` at a time. One function whose paths don't run out would
  otherwise keep the rest from ever running. Groups, parked paths and late groups wait only for
  their own lane. Later calls on a path, and calls from an aimed or late group, stay where they are:
  a sequence of calls would leave as many paths waiting as it has orders. What `stop` builds isn't
  charged, since it depends on when the solvers answer, nor is the calldata of all the functions a
  path picks from, or those of the contract that comes last would start behind the rest.
- **A hunt can give parked paths turns** (`Config::hunt_unwitnessed`). Paths left without a witness
  wait for every other path of their group, which in a hunt rarely ends, and the path that breaks a
  rule is often one of them. So one start in four takes the path parked longest, which isn't parked
  again. Each costs the exact stage, so only `--hunt`'s long rounds do it.
- **A hunt of one check searches by dives** (`Config::hunt_dives`). Going newest first, one call
  that forks for minutes before a path ends keeps every other side waiting. So several newest-first
  searches (`Dive`) take turns, which end with a path, at `HUNT_TURN` or when the search has no
  path left; a new one starts at the waiting path reached from the root by taking, at each fork,
  the side where fewest began. Parked paths get one turn in `PARKED_SHARE`, and what such a search
  leaves waiting is left to it. A turn's cost counts expressions built and nodes evaluated, never
  time; still, an expression a solver's answer had built first is free, so the order can vary
  between runs. Invariant hunts don't use them: in the long rounds they lost Damn Vulnerable DeFi's Climber, why is not yet known.
- **A picked call is built when its path runs** (`Pick`). A pick can leave thousands of paths
  waiting, so a waiting path holds which call it took, not that call's calldata or frame, and the
  paths of one pick share one state (`Waiting`) in the order they would have waited in.
- **Paths share the calls a host offers.** Paths of one transaction that reach `createCalldata` or
  `executeFromHere` at the same place on their path get the same variables (`Tx::offers`). Never
  keep them past the transaction: a reverted one leaves its constraints but not its `created`, so
  the next one's names start over and would meet variables already constrained. What the other
  `create*` cheats make is shared the same way (`Tx::inputs`).
- **On a fork, a flag at a symbolic key is fetched for what the path knows.** A read of a mapping
  whose one unknown key is an address or a `bytes4` seeds the chain's values for the path's
  accounts, or the selectors the program names (`Machine::fetch_flags`), when all are 0 or 1. A key
  that is itself a hash, such as a pool's ID, is tried as the IDs the run has hashed, whatever their
  values. Every other key still reads `fork_slots`, so nothing real is lost. A test names the
  contracts in scope by touching them in `setUp` (`addr.code.length`).
- **A call back into the test contract is cut.** Code under test that calls one of the test
  contract's own functions (its tests, `setUp`, `target*`) from another contract's frame ends as
  `StuckReason::HarnessReentry`: a finding there would be the harness attacking itself.
- **Storage is a concrete map plus a store chain.** Concrete slots in a per-path
  `imbl::OrdMap`; a symbolic key may alias any slot, so its writes go in a chain of SMT stores
  that reads check before the map.

## Determinism

Same input gives the same paths and solver queries, or bugs won't reproduce. Budgets during
exploration count work (conflicts, propagations), never wall-clock time, which flips `Unknown`
and `Sat` with machine load. Parallel exploration sorts or merges results by a stable key (path
ID) before reporting or caching.

The known exceptions, each of which can change which failure is reported, its counterexample and
the counts beside it, but never turn PASS into FAIL, since every failure is replayed:

- `--hunt` (opt-in) runs rounds that wall-clock time and memory end, on several threads, and says
  NOT_FOUND where a proof would say PASS, BOUNDED, STUCK, REVERT_ALL or VACUOUS. A check test's
  hunt has one round, on one thread, that only time ends.
- A check test ends at the first failure confirmed, whichever path's query is answered first.
  `--deterministic` judges them in search order, and implies `--solver-race-deterministic`.
- `fuzz --domains`, `fuzz --jobs` above 1, `--optimize-time`, and the 10 s `--unchecked-wraps`
  waits for a guard's query depend on timing too.
- `--early-exit-fastest` (opt-in) reports whichever confirmed failure the parallel solvers finish
  first.
- The solver race takes the first `sat` any racing solver gives, because waiting for Bitwuzla's
  model cost seconds where cvc5 answered in milliseconds. `--solver-race-deterministic` makes a
  rival's `sat`, and the Z3 integer race's, wait for Bitwuzla's model; benchmarks that compare counterexamples or counts pass
  it.
- Temporary, on by default: the invariant search's reachability check asks the wall-clock-limited
  final-query solvers whether a passing path's state is reachable, so which states it keeps can
  differ with load. Whether the search closes (PASS vs BOUNDED) or reaches the state limit
  (STUCK) can change. It ends when the check moves to branch-check stage 2.
- The fuzz campaign's symbolic worker (`fuzz --symbolic-worker`) gives each request 2 s and
  each query 1 s of wall-clock time, and each descent 10 s, so which calls it hands the
  campaign can change with load. The campaign runs every one concretely.

Fx is a weak hash: crafted bytecode can collide keys and slow lookups, but results stay correct.
Accepted for a local tool; revisit if ouroboros ever runs as a service on untrusted input.

## Expressions

- **One arena, hash-consed.** Structurally equal expressions get one ID; paths hold IDs, so a
  fork never deep-copies a tree. Keep the arena behind the expression API, so parallel
  exploration can swap in a concurrent interner or per-worker arenas.
- **No recursion over expressions.** Unrolled loops build long `ADD` chains, so simplifiers,
  printers and visitors use an explicit worklist. Traversals memoize on node ID: shared subterms
  make a chain like `x = x + x` exponential otherwise.

## Solving

- **Check cheaply first.** A condition that folds to a constant, or that is on the path already
  (or whose negation is), needs no query.
- **Branch checks see a slice.** Only the constraints that share variables with the condition,
  transitively. A final query sends the whole path. No answer is cached: a cache would need a
  canonical form of the slice (sorted, simplified) as its key, as keyed on the whole path almost
  nothing would match.
- **Branch checks are in-house.** At a symbolic `JUMPI` the engine asks its own checker in place
  of halmos's 1 ms Z3 check (`ouroboros-branch`; no branch check calls Z3). It answers
  `Infeasible` (proved), `Feasible` (with a model it has evaluated) or `Inconclusive`, which means
  explore that side. In order, on the slice of the path that shares variables with the condition:
  the path's witness; stage 1, i.e. constant folding, union-find over expression IDs (congruence
  for keccak and abstracted arithmetic), unsigned ranges and known bits; XOR elimination over
  GF(2) (Unsat only with a cancellation certificate); witness repair; bisection of one term's range into
  pieces stage 1 refutes; enumeration when few values are left, of the variables or, for Unsat only, of the lowest terms above them with few values
  (`x % 5` under a mapping's Keccak), leaving out the conjuncts that read a variable otherwise.
  Stage 2B: the in-house `ouroboros-arith` solver on an integer lifting
  (`ints.rs`, solved in `lift.rs`; exact for MUL/DIV/MOD, and for EXP where the pool expands it,
  while an operation it can't lift is a free value, so a model is checked again) under work limits, skipped above 1,000 nodes. Final
  queries try the witness, enumeration, XOR elimination and stage 2B's Unsat before the race.
  The constant sweep runs once each time a path loses its witness (`Machine::swept`), not at
  every fork below: with no witness it costs seconds a fork, and a failed one seldom succeeds
  later. It leaves alone the variables a signature's signer depends on: a recovery costs over
  100 µs and its result has no order in its inputs.
- **No forged signatures.** A final query assumes `ecrecover` gives no known address unless that
  signer signed in the query, or the run recovered it from a concrete signature
  (`crates/smt/src/crypto.rs`).
- **A wrong `Infeasible` silently drops a real path**, so differential tests check every
  `Infeasible` against Bitwuzla, and the checker never claims one where Bitwuzla finds `Sat`.
- **Final queries are raced** among Bitwuzla, cvc5 (`--solve-bv-as-int=iand`) and Yices, each an
  external SMT-LIB process (logic `QF_AUFBV`). The first `sat` or `unsat` decides. Under
  `--solver-race-deterministic` the model reported is Bitwuzla's unless Bitwuzla reaches its
  limit, and two solvers that disagree give UNKNOWN.
