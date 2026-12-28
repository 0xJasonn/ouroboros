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
  out-of-gas halt, and `GAS` pushes a fresh symbolic value each time it runs. Memory growth is
  bounded by a fixed cap instead, and exceeding it is `Halt::MemoryLimit`.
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
  and bitvectors only, so every solver takes it. Where a size must still be bounded (KECCAK
  input, CALL return size, CODECOPY), use a fixed bound reported as a caveat on that path, or
  mark the path stuck. Never pad dynamic inputs to a maximum layout (hevm #1200: a false proof
  for short inputs).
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
- **Slice, then cache.** Send only the constraints that share variables with the query,
  transitively. Cache on a canonical form of the slice (sorted, simplified); keyed on the whole
  path, almost nothing would match.
- **Branch checks are in-house.** At a symbolic `JUMPI` the engine asks its own checker in place
  of halmos's 1 ms Z3 check (`ouroboros-branch`; no branch check calls Z3). It answers
  `Infeasible` (proved), `Feasible` (with a model it has evaluated) or `Inconclusive`, which means
  explore that side. In order, on the slice of the path that shares variables with the condition:
  the path's witness; stage 1, i.e. constant folding, union-find over expression IDs (congruence
  for keccak and abstracted arithmetic), unsigned ranges and known bits; XOR elimination over
  GF(2) (Unsat only with a cancellation certificate); witness repair; enumeration when few values
  are left, of the variables or, for Unsat only, of the lowest terms above them with few values
  (`x % 5` under a mapping's Keccak), leaving out the conjuncts that read a variable otherwise.
  Stage 2B: the in-house `ouroboros-arith` solver on an exact integer lifting
  (`ints.rs`, solved in `lift.rs`; MUL/DIV/MOD/EXP included) under work limits, skipped above 1,000 nodes. Final
  queries try the witness, enumeration, XOR elimination and stage 2B's Unsat before the race.
- **A wrong `Infeasible` silently drops a real path**, so differential tests check every
  `Infeasible` against Bitwuzla, and the checker never claims one where Bitwuzla finds `Sat`.
- **Final queries are raced** among Bitwuzla, cvc5 (`--solve-bv-as-int=iand`) and Yices, each an
  external SMT-LIB process (logic `QF_AUFBV`). The first `sat` or `unsat` decides. Under
  `--solver-race-deterministic` the model reported is Bitwuzla's unless Bitwuzla reaches its
  limit, and two solvers that disagree give UNKNOWN.
