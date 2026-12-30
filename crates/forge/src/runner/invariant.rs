//! Invariant tests: the test contract's `invariant*` and `statefulFuzz*` functions, and
//! `property*` ones, as Recon names them, which must hold after every sequence of calls to
//! its targets. forge samples sequences; here each depth runs one transaction with
//! symbolic calldata from every state the depth before left, so a PASS covers every sequence
//! up to the depth. Targets follow forge 1.8.5's rules. The sender is one of a few concrete
//! actors, so a counterexample can be sent as shown: `targetSenders()` if the test names
//! any, else Echidna's and Medusa's three, 0x10000, 0x20000 and 0x30000, with the test
//! contract and the addresses `setUp` labelled, less `excludeSenders()`. forge draws its
//! senders at random instead, and a sender left fully symbolic could be an account the setup
//! made privileged without naming it, which fails properties no outsider can. So a PASS covers only
//! these senders: a target that only some other address can use isn't searched through. A payable
//! target is sent from 0 to what its sender holds, which the sender pays; forge caps the value it
//! draws at the sender's balance the same way, but its random senders hold nothing, while the
//! default three are funded as Echidna and Medusa fund theirs. Other targets are sent none. A state
//! that is one already seen, up to its variables' names and the constraints that don't concern it
//! ([`State::identity`]), is dropped, and so is every new one past `--invariant-max-states`, which
//! leaves the invariant STUCK.
//!
//! So is a state no input reaches. The branch checker explores both sides of a branch it
//! can't decide, so a call can pass on a path no input takes, and every state built on it
//! would be searched in turn. A passing path whose witness doesn't satisfy its constraints
//! goes to the solver before its state is kept: `unsat` drops it, a model becomes its
//! witness, and `unknown` keeps it as it is. A query near its time limit can answer `unsat`
//! on one run and `unknown` on another, so which states are kept can differ with machine
//! load. PASS and FAIL don't change into each other, since a dropped state is `unsat` and
//! every failure is replayed, but whether the search closes (PASS or BOUNDED), whether it
//! reaches the state limit (STUCK), and the counts beside a verdict can.
//! `unsat` is under the same assumptions a PASS makes, the Keccak and crypto axioms among
//! them: a state reachable only through a hash those exclude is dropped, as such a PASS
//! would be wrong.
//!
//! A test's `afterInvariant()` runs as forge 1.8.6 runs it, once a run has made all its
//! calls: on the states exactly the invariant's depth of calls reach, where a call that
//! reverts counts and leaves the state as it was. Dropped states don't lose this: each call
//! from a kept state is recorded with the kept state it leads to. Its failure fails only
//! the invariants that deep.
//!
//! As in forge, a target call that reverts still keeps what its cheats set, such as a mock
//! or the block, while its accounts go back; only a `vm.assume` rejecting it drops those
//! too. Unlike forge, it drops the pranks it started, as Echidna does. Such a call leads to a state of its own, and a counterexample through it
//! says the call reverts.
//!
//! An invariant, like a target call, fails only on an assertion, as in halmos and
//! Echidna's and Medusa's assertion modes; forge also fails an invariant that reverts. One
//! that reverts on some states and holds on the others holds, with the states it reverted
//! on counted in its result.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::hash::BuildHasher as _;
use std::rc::Rc;
use std::time::{Duration, Instant};

use alloy_json_abi::{Function, StateMutability};
use alloy_primitives::{Address, B256, U256, U512};
use ouroboros_branch::Budget;
use ouroboros_evm::{
    Access, Branches, Calldata, Clock, Fork, Halt, Host, Input, Outcome, Path, Pc, State, Stuck,
    StuckReason, To, TxInput, Word, explore_tx, explore_tx_until,
};
use ouroboros_expr::{ExprId, ExprPool, Model, Node, Sort, Value, VarId, Width, eval};
use ouroboros_smt::{Solver, SolverError, SolverKind, Ticket, print_terms};

use super::slots::{self, SlotClass};
use ouroboros_evm::forge_env::{CHEATCODES, CONSOLE, CREATE2_DEPLOYER, SVM, TEST_CONTRACT};

use super::{
    Artifacts, Asker, Check, Decision, Ending, Judged, Limit, Options, Reach, Reached, TestResult,
    Verdict, decide, ending, from_sender, genesis, in_calls, judge, judge_by_witness, left_out,
    made, may_differ, ordered, outermost_ending, prefetch, prefetch_ending, real_witness,
    record_inconclusive, replay_inputs, sorted, test_options,
};
use crate::abi::{self, Arg};
use crate::artifacts::{Artifact, Index};
use crate::chimera::{Chimera, DelayLink, Delays};
use crate::harness::{
    self, AddressPool, Filters, Target, Views, chimera_filters, chimera_targets, default_senders,
    is_invariant, read_filters, sender_pool,
};
use crate::natspec::{Dataflow, PanicCodes};
use crate::{diagnose, progress, replay};

/// A depth's delays: `time_{depth}` seconds and `blocks_{depth}` blocks, as the fuzzers, or
/// forge under its delay settings, move the chain on before each call.
struct Delay {
    time: ExprId,
    blocks: ExprId,
    /// Each 0 where its maximum is, else unbounded, linked as the configured fuzzer links
    /// them.
    bounds: ExprId,
    /// No delay, for a witness that hasn't met the variables.
    guesses: [(VarId, Value); 2],
}

fn delays(pool: &mut ExprPool, max: &Delays, depth: usize) -> Delay {
    let mut var = |name: String| {
        let id = pool.fresh_var(&name, Sort::BitVec(Width::WORD));
        let &Node::Var(var) = pool.node(id) else {
            unreachable!("a fresh variable is a variable")
        };
        let none = Value::Bv {
            value: U256::ZERO,
            width: Width::WORD,
        };
        (id, (var, none))
    };
    let (time, time_guess) = var(format!("time_{depth}"));
    let (blocks, blocks_guess) = var(format!("blocks_{depth}"));
    // Uncapped, as halmos, hevm and Certora leave time: a state the delays alone moved
    // then reaches the same times however many delays moved it, so states that differ only
    // in their clock are the same ([`State::with_free_clock`]). A maximum of 0 still
    // keeps the chain where it is.
    let stays_if_unmoving = |pool: &mut ExprPool, word: ExprId, max: u64| {
        if max == 0 {
            let zero = pool.word(U256::ZERO);
            sorted(pool.eq(word, zero))
        } else {
            pool.bool_const(true)
        }
    };
    let time_bound = stays_if_unmoving(pool, time, max.time);
    let blocks_bound = stays_if_unmoving(pool, blocks, max.blocks);
    let link = match max.link {
        DelayLink::BothOrNeither => {
            let zero = pool.word(U256::ZERO);
            let no_time = sorted(pool.eq(time, zero));
            let no_blocks = sorted(pool.eq(blocks, zero));
            let both = sorted(pool.and(no_time, no_blocks));
            let (time_moves, blocks_move) =
                (sorted(pool.not(no_time)), sorted(pool.not(no_blocks)));
            let neither = sorted(pool.and(time_moves, blocks_move));
            sorted(pool.or(both, neither))
        }
        DelayLink::BlockWithinTime => {
            let over = sorted(pool.ult(time, blocks));
            sorted(pool.not(over))
        }
        DelayLink::Independent => pool.bool_const(true),
        DelayLink::BothFuzzers => {
            let zero = pool.word(U256::ZERO);
            let no_time = sorted(pool.eq(time, zero));
            let no_blocks = sorted(pool.eq(blocks, zero));
            let neither = sorted(pool.and(no_time, no_blocks));
            let blocks_over = sorted(pool.ult(time, blocks));
            let within = sorted(pool.not(blocks_over));
            let time_moves = sorted(pool.not(no_time));
            let blocks_move = sorted(pool.not(no_blocks));
            let both = sorted(pool.and(time_moves, blocks_move));
            let both = sorted(pool.and(both, within));
            sorted(pool.or(neither, both))
        }
    };
    let bounds = sorted(pool.and(time_bound, blocks_bound));
    Delay {
        time,
        blocks,
        bounds: sorted(pool.and(bounds, link)),
        guesses: [time_guess, blocks_guess],
    }
}

impl AddressPool {
    /// The pool of the accounts `state` holds.
    pub(super) fn of(state: &State, senders: &[Address]) -> Self {
        let accounts = state
            .accounts()
            .filter(|&(address, _)| !state.at_symbolic_address(address))
            .map(|(address, code)| (address, !code.is_empty()));
        Self::new(senders, accounts, state.labels())
    }

    /// The condition that every address in `args` is a member or fresh, if there are any.
    /// Address 0 is a member, so the zero a witness gives an unassigned argument meets it.
    pub(super) fn condition(&self, pool: &mut ExprPool, args: &[Arg]) -> Option<ExprId> {
        let addresses = abi::addresses(args);
        if addresses.is_empty() {
            return None;
        }
        let mut all = pool.bool_const(true);
        for var in addresses {
            let mut member = pool.bool_const(false);
            let mut fresh = pool.bool_const(true);
            for &address in &self.known {
                let value = U256::from_be_slice(address.as_slice());
                let constant = sorted(pool.bv_const(value, Width::ADDRESS));
                let equal = sorted(pool.eq(var, constant));
                if self.members.contains(&address) {
                    member = sorted(pool.or(member, equal));
                }
                let unequal = sorted(pool.not(equal));
                fresh = sorted(pool.and(fresh, unequal));
            }
            let allowed = sorted(pool.or(member, fresh));
            all = sorted(pool.and(all, allowed));
        }
        Some(all)
    }
}

/// The condition that `sender`, a 160-bit variable, is one of the [`harness::sender_pool`], and a
/// sender that meets it.
fn senders(pool: &mut ExprPool, sender: ExprId, filters: &Filters) -> (ExprId, Address) {
    let senders = sender_pool(filters);
    let mut allowed = pool.bool_const(false);
    for &address in &senders {
        let value = U256::from_be_slice(address.as_slice());
        let constant = sorted(pool.bv_const(value, Width::ADDRESS));
        let equal = sorted(pool.eq(sender, constant));
        allowed = sorted(pool.or(allowed, equal));
    }
    (allowed, senders.first().copied().unwrap_or_default())
}

/// What a call ran and changed: calls alike in both are the same step to a hunt.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Ran<'a> {
    target: Option<(Address, &'a str)>,
    /// Those `createCalldata` and `executeFromHere` picked during it.
    functions: Vec<(&'a str, usize)>,
    /// The accounts whose storage it changed, which tell one contract's function from another's
    /// of the same name.
    changed: Vec<Address>,
}

/// One transaction of a sequence: who sends it, with what value, and the call.
#[derive(Clone)]
struct Step {
    /// The sender as a word.
    sender: ExprId,
    /// The value, for a payable function; others are sent none, as forge sends them.
    value: Option<ExprId>,
    /// The seconds and blocks the chain moves on by first, in Chimera mode or under
    /// [`Options::delays`].
    delay: Option<(ExprId, ExprId)>,
    address: Address,
    contract: String,
    function: Function,
    args: Vec<Arg>,
    calldata: Vec<ouroboros_evm::Byte>,
    /// For a [`harness::RAW`] call, the calldata it sends in place of `calldata`.
    raw: Option<Raw>,
    /// Whether the state it leads to is one a reverted call left.
    reverts: bool,
}

/// The calldata of a [`harness::RAW`] call: a byte array and a size, one of each per depth and
/// contract (and function, for one that keeps a selector) as the arguments of other calls
/// are, and what they must satisfy.
#[derive(Clone)]
struct Raw {
    bytes: ExprId,
    size: ExprId,
    /// At most [`harness::RAW_MAX`] bytes; then a first 4, if there are 4, that are none of
    /// the contract's selectors, or at least 4 for one that keeps a selector.
    condition: ExprId,
    /// The shortest calldata, which satisfies `condition`: empty, or just the selector kept.
    guess: (VarId, Value),
    /// The function whose selector the calldata keeps, if any.
    tail_of: Option<Function>,
}

impl Raw {
    fn new(
        pool: &mut ExprPool,
        prefix: &str,
        abi: &alloy_json_abi::JsonAbi,
        tail_of: Option<&Function>,
    ) -> Self {
        let free = pool.fresh_var(
            &format!("{prefix}data"),
            Sort::Array {
                index: Width::WORD,
                value: Width::BYTE,
            },
        );
        let size = pool.fresh_var(&format!("{prefix}size"), Sort::BitVec(Width::WORD));
        let &Node::Var(size_var) = pool.node(size) else {
            unreachable!("a fresh variable is a variable")
        };
        let max = pool.word(U256::from(harness::RAW_MAX));
        let over = sorted(pool.ult(max, size));
        let mut condition = sorted(pool.not(over));
        let four = pool.word(U256::from(4u8));
        let short = sorted(pool.ult(size, four));
        if let Some(function) = tail_of {
            // The selector is stored over the free bytes rather than assumed of them, so no
            // condition needs solving to send it.
            let mut bytes = free;
            for (at, byte) in abi::real_selector(function).into_iter().enumerate() {
                let at = pool.word(U256::from(at));
                let byte = sorted(pool.bv_const(U256::from(byte), Width::BYTE));
                bytes = sorted(pool.store(bytes, at, byte));
            }
            let long = sorted(pool.not(short));
            condition = sorted(pool.and(condition, long));
            return Self {
                bytes,
                size,
                condition,
                guess: (size_var, Value::word(U256::from(4u8))),
                tail_of: Some(function.clone()),
            };
        }
        let bytes = free;
        let selector: [ExprId; 4] = std::array::from_fn(|at| {
            let at = pool.word(U256::from(at));
            sorted(pool.select(bytes, at))
        });
        let selector = super::concat_bytes(pool, selector);
        let mut other = pool.bool_const(true);
        for function in abi.functions() {
            let known = abi::real_selector(function)
                .map(|byte| sorted(pool.bv_const(U256::from(byte), Width::BYTE)));
            let known = super::concat_bytes(pool, known);
            let same = sorted(pool.eq(selector, known));
            let differs = sorted(pool.not(same));
            other = sorted(pool.and(other, differs));
        }
        let avoids = sorted(pool.or(short, other));
        condition = sorted(pool.and(condition, avoids));
        Self {
            bytes,
            size,
            condition,
            guess: (size_var, Value::word(U256::ZERO)),
            tail_of: None,
        }
    }

    /// The calldata under `model`.
    fn under(&self, pool: &ExprPool, model: &Model) -> Vec<u8> {
        let size = word_value(pool, model, Some(self.size))
            .saturating_to::<usize>()
            .min(harness::RAW_MAX);
        let Value::Array(array) = eval(pool, model, self.bytes) else {
            return vec![0; size];
        };
        (0..size)
            .map(|at| array.get(U256::from(at)).saturating_to::<u8>())
            .collect()
    }
}

impl Step {
    /// `Contract.function`.
    fn name(&self) -> String {
        format!("{}.{}", self.contract, self.function.name)
    }
}

/// A state the search kept, and the transaction that led to it from its parent's.
struct Kept {
    state: State,
    /// What later states are compared with: [`State::identity`].
    identity: State,
    depth: usize,
    parent: Option<usize>,
    step: Option<Rc<Step>>,
    /// [`State::degree`]: under `--concrete-first`, the states with the fewest variables
    /// are extended first.
    degree: usize,
    /// When states are extended one at a time, [`State::content_hash`] of its identity:
    /// ties between states go by it, not by the order they were kept in, which follows
    /// the targets' functions' order and so their names.
    content: u64,
    /// Under `--dataflow`, how many `JUMPI` sides its call's path took first in the search.
    novelty: usize,
    /// Under `--dataflow`, at how many comparisons its call's path came closer than any
    /// path before to an outcome no path has had.
    closer: usize,
    /// Under `--dataflow`, the storage its call's path wrote.
    writes: BTreeSet<(Address, SlotClass)>,
    /// Under `--dataflow value`, its balances, one per [`Ledger::pairs`].
    balances: Vec<Option<U256>>,
    /// Under `--dataflow value`, how many of them its call left below their start and below
    /// its parent's.
    drained: usize,
    /// Whether the states one call deeper have been built from it.
    extended: bool,
}

/// Something a transaction of the search found, which concerns every invariant checked at
/// its depth or deeper.
enum Finding {
    Judged(Judged),
    Stuck(Stuck),
    Bounded(Pc),
}

/// Where the search found something or kept a state: the depth, the state the target
/// call started from, `None` at depth 0, and the selector of the test contract's function
/// that call made, `None` outside target calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct At {
    depth: usize,
    parent: Option<usize>,
    target: Option<[u8; 4]>,
}

/// The steps one sequence may go on with, in the order to try them: what [`Ran`] says of each, and
/// the nodes its paths left.
type Order = Vec<(String, Vec<usize>)>;

/// The states the search kept and what it found.
struct Search {
    nodes: Vec<Kept>,
    /// The delays moving the clock so far, to compare states by with their clock fixed.
    clock: Clock,
    /// Each target call that passed from a kept node, as (that node, the node of the state
    /// it left), whether that state was kept then or was one already kept.
    moves: BTreeSet<(usize, usize)>,
    /// The kept nodes some target call reverts from, which forge counts as a call too.
    reverting: BTreeSet<usize>,
    /// Kept nodes by [`State::fingerprint`].
    buckets: BTreeMap<u64, Vec<usize>>,
    findings: Vec<(At, Finding)>,
    /// Failing target calls left to the solver, in search order.
    deferred: Vec<Deferred>,
    max_states: usize,
    /// Whether states are extended one at a time, so [`Kept::content`] is needed.
    one_at_a_time: bool,
    /// The branch checker's budget for proving a state unchanged from its parent.
    branch_budget: Budget,
    /// What the calls at each depth left out or assumed: lengths of the targets' dynamic
    /// parameters, whether or not any path through them passed, and of `createCalldata`'s
    /// choices, what their paths assumed, and what a hunt or a fork's storage dropped.
    limits: Vec<(usize, Limit)>,
    /// The accounts with code in the genesis state, which aren't targets.
    in_genesis: BTreeSet<Address>,
    /// The lengths the targets' dynamic parameters take.
    lengths: abi::Lengths,
    /// The test contract's name, for `--diagnose`.
    contract: String,
    /// How many paths of target calls passed, by the called function's selector.
    target_passes: BTreeMap<[u8; 4], usize>,
    /// With `--diagnose`, the [`State::shape`]s and [`State::literal_shape`]s of the states
    /// the current target call kept or dropped past the limit.
    shapes: Vec<State>,
    literal_shapes: Vec<State>,
    /// With sibling merging, the states the current target call's paths left, held to be
    /// merged once they are all judged.
    siblings: Option<Vec<Sibling>>,
    /// The identities of the passing paths' states among `siblings`, which a later sibling
    /// equal to one of them is settled by.
    held: Vec<Rc<State>>,
    /// Under `--dataflow`, what the paths of target calls before the current extension did,
    /// which its paths are scored against, so that each of them scores whatever order the
    /// targets run in: that order follows their names.
    seen: Seen,
    /// What the current extension's paths did, added to `seen` once it is done.
    pending: Seen,
    /// Under `--dataflow`, the target functions whose paths read each piece of storage.
    readers: BTreeMap<(Address, SlotClass), BTreeSet<TargetFunction>>,
    /// Under `--dataflow value`, the balances each state is weighed by.
    ledger: Option<Ledger>,
}

/// The token balances `--dataflow value` follows: of every account that answers
/// `balanceOf` at the start, held by every account at the start but the senders, with code
/// or a `vm.label`. A token is found by its interface, not its name, and a balance falling
/// that no sender holds is value leaving an account that signed nothing: one call of a loop
/// that drains it already shows, where the invariant may need the whole loop.
struct Ledger {
    /// Each balance as (token, holder).
    pairs: Vec<(Address, Address)>,
    /// Their values on the first start state.
    start: Vec<Option<U256>>,
}

/// How many paths of one target call end before `--early-exit` first checks the invariants on
/// the states they leave, with the call still being explored; each later check waits for
/// twice as many, or in a hunt for as many again. A call that can reach everything may never be
/// explored whole, while a smaller one has all its states merged and checked at once, as
/// without the flag.
const FIRST_BATCH: usize = 512;

/// How long a hunt's round waits for its queries before it looks whether it is over: it isn't
/// woken when another worker finds a failure.
const ROUND_POLL: Duration = Duration::from_millis(50);

/// `balanceOf(address)`.
const BALANCE_OF: [u8; 4] = [0x70, 0xa0, 0x82, 0x31];

/// What `balanceOf(holder)` on `token` returns on `state`, under the state's witness where
/// it isn't concrete; `None` unless it returns one word on one path.
fn balance_of(
    pool: &mut ExprPool,
    state: &State,
    (token, holder): (Address, Address),
    config: &ouroboros_evm::Config,
    host: &dyn Host,
) -> Option<U256> {
    let mut calldata = BALANCE_OF.to_vec();
    calldata.extend(B256::left_padding_from(holder.as_slice()));
    let tx = from_sender(To::Call {
        address: token,
        calldata: Calldata::Concrete(calldata),
    });
    let exploration = explore_tx(pool, state, &tx, config, host);
    let [path] = &exploration.paths[..] else {
        return None;
    };
    let Outcome::Halted(Halt::Return(data)) = &path.outcome else {
        return None;
    };
    let data = data.bytes()?;
    if data.len() != 32 {
        return None;
    }
    let witness = path.state.witness();
    let bytes = data
        .iter()
        .map(|&byte| match byte {
            ouroboros_evm::Byte::Concrete(value) => Some(value),
            ouroboros_evm::Byte::Symbolic(id) => match eval(pool, witness?, id) {
                Value::Bv { value, width: _ } => Some(value.byte(0)),
                Value::Bool(_) | Value::Array(_) => None,
            },
        })
        .collect::<Option<Vec<u8>>>()?;
    Some(U256::from_be_slice(&bytes))
}

impl Ledger {
    /// The ledger of `state`, the first start state, or `None` if no account there answers
    /// `balanceOf`.
    fn new(
        pool: &mut ExprPool,
        state: &State,
        senders: &[Address],
        config: &ouroboros_evm::Config,
        host: &dyn Host,
    ) -> Option<Self> {
        let excluded = [CHEATCODES, CONSOLE, SVM, CREATE2_DEPLOYER];
        let with_code: BTreeSet<Address> = state
            .accounts()
            .filter(|&(address, code)| {
                !code.is_empty()
                    && !state.at_symbolic_address(address)
                    && !excluded.contains(&address)
            })
            .map(|(address, _)| address)
            .collect();
        let holders: BTreeSet<Address> = with_code
            .iter()
            .copied()
            .chain(state.labels())
            .filter(|holder| !senders.contains(holder) && !excluded.contains(holder))
            .collect();
        let mut pairs = Vec::new();
        let mut start = Vec::new();
        for &token in &with_code {
            if balance_of(pool, state, (token, TEST_CONTRACT), config, host).is_none() {
                continue;
            }
            for &holder in &holders {
                pairs.push((token, holder));
                start.push(balance_of(pool, state, (token, holder), config, host));
            }
        }
        (!pairs.is_empty()).then_some(Self { pairs, start })
    }
}

/// What target calls' paths did, under `--dataflow`.
#[derive(Default)]
struct Seen {
    /// The `JUMPI` sides they took.
    sides: BTreeSet<(Address, Pc, bool)>,
    /// The outcomes their comparisons had.
    outcomes: BTreeSet<(Address, Pc, bool)>,
    /// The closest they came to each comparison outcome.
    closest: BTreeMap<(Address, Pc, bool), U256>,
}

/// What a target call's path did, for ranking the state it leaves: see [`Search::flow`].
struct Flow {
    /// The `JUMPI` sides it took that no earlier extension's paths took.
    novel: BTreeSet<(Address, Pc, bool)>,
    /// The comparison outcomes no path has had that it came closer to than any earlier
    /// extension's paths.
    closer: BTreeSet<(Address, Pc, bool)>,
    writes: BTreeSet<(Address, SlotClass)>,
}

impl Flow {
    /// What either `self`'s path or `other`'s did, for a node merged from both.
    fn union(mut self, other: Self) -> Self {
        self.novel.extend(other.novel);
        self.closer.extend(other.closer);
        self.writes.extend(other.writes);
        self
    }
}

/// A state a target call's path left, held with sibling merging with the step that
/// replays it (one that reverted replays as reverting) and, under `--dataflow`, its path's
/// scores.
struct Sibling {
    state: State,
    step: Rc<Step>,
    flow: Option<Flow>,
}

/// A target function: its contract's address and its selector.
type TargetFunction = (Address, [u8; 4]);

/// What [`Search::keep`] did with a state.
#[derive(Clone, Copy)]
enum Keep {
    /// Kept it as a new node.
    New,
    /// Dropped it as the same as this node.
    Seen(usize),
    /// Dropped it past `--invariant-max-states`.
    Limited,
    /// Dropped it because no input reaches it.
    Unreachable,
    /// Dropped it because only storage the fork doesn't hold reaches it.
    OffChain,
}

impl Search {
    /// Keeps `state` unless a kept state is the same up to its variables' names, it is proved
    /// unchanged from its parent, or the limit is reached. Which constraints the comparison drops
    /// depends only on whether the witness satisfies them all with the real hash functions, never
    /// on a solver, whose time limit could make the states kept differ from run to run.
    fn keep(&mut self, pool: &mut ExprPool, state: State, at: At, step: Option<Rc<Step>>) -> Keep {
        let kept = self.keep_state(pool, state, at, step);
        if let Some(parent) = at.parent {
            match kept {
                Keep::New => {
                    self.moves.insert((parent, self.nodes.len() - 1));
                }
                Keep::Seen(node) => {
                    self.moves.insert((parent, node));
                }
                Keep::Limited | Keep::Unreachable | Keep::OffChain => {}
            }
        }
        kept
    }

    fn keep_state(
        &mut self,
        pool: &mut ExprPool,
        state: State,
        at: At,
        step: Option<Rc<Step>>,
    ) -> Keep {
        #[expect(
            clippy::expect_used,
            reason = "a constant of a variable's sort keeps every expression well sorted"
        )]
        let state = state.pinned(pool).expect("pinning keeps sorts");
        let reachable = reachable(pool, &state);
        let clocked = state.with_free_clock(pool, &self.clock);
        #[expect(
            clippy::expect_used,
            reason = "renaming a variable for one of the same sort keeps every expression well sorted"
        )]
        let identity = clocked
            .identity(pool, reachable)
            .expect("renaming keeps sorts");
        if let Some(seen) = self.same(&identity, at.depth) {
            return Keep::Seen(seen);
        }
        // A call proved to have changed nothing leaves only states the parent holds, as a
        // state equal to a kept one does.
        if let Some(parent) = at.parent
            && let Some(node) = self.nodes.get(parent)
            && let parent_clocked = node.state.with_free_clock(pool, &self.clock)
            && clocked.unchanged_from(pool, &parent_clocked, self.branch_budget)
        {
            return Keep::Seen(parent);
        }
        let fingerprint = identity.fingerprint();
        if diagnose::enabled() {
            #[expect(
                clippy::expect_used,
                reason = "renaming a variable for one of the same sort keeps every expression well sorted"
            )]
            self.shapes
                .push(state.shape(pool).expect("renaming keeps sorts"));
            self.literal_shapes.push(state.literal_shape());
        }
        if self.nodes.len() >= self.max_states {
            let limited = Stuck {
                pc: Pc::START,
                reason: StuckReason::StateLimit,
            };
            if !self
                .findings
                .iter()
                .any(|(_, finding)| matches!(finding, Finding::Stuck(stuck) if *stuck == limited))
            {
                self.findings.push((at, Finding::Stuck(limited)));
            }
            return Keep::Limited;
        }
        self.buckets
            .entry(fingerprint)
            .or_default()
            .push(self.nodes.len());
        let node = self.nodes.len();
        let degree = state.degree(pool);
        let content = if self.one_at_a_time {
            identity.content_hash(pool)
        } else {
            0
        };
        self.nodes.push(Kept {
            state,
            identity,
            depth: at.depth,
            parent: at.parent,
            step,
            degree,
            content,
            novelty: 0,
            closer: 0,
            writes: BTreeSet::new(),
            balances: Vec::new(),
            drained: 0,
            extended: false,
        });
        if diagnose::enabled() {
            self.diagnose(pool, node, reachable);
        }
        Keep::New
    }

    /// A kept node at depth `depth` or less whose identity is `identity`'s. One kept deeper
    /// doesn't count: the search goes on from it only to the depth limit, so a state that
    /// one-at-a-time extension reached deep first, and a shorter sequence reaches later, is
    /// kept again where it is shallower and searched to the full depth from there. A search
    /// by levels keeps every state at its shallowest depth first, so it never sees one.
    fn same(&self, identity: &State, depth: usize) -> Option<usize> {
        self.buckets
            .get(&identity.fingerprint())
            .and_then(|bucket| {
                bucket.iter().copied().find(|&kept| {
                    self.nodes
                        .get(kept)
                        .is_some_and(|node| node.depth <= depth && node.identity.same_as(identity))
                })
            })
    }

    /// The kept node that the state whose identity is `identity`, which a passing call from
    /// `at` left, is the same as up to constraints on variables the state doesn't hold, if
    /// a call from the same parent
    /// already moved there. Its reach query then isn't needed: no input reaches it, or
    /// keeping it finds that node, or, when the witness can't be shown to satisfy those
    /// other constraints, a new node whose states are some of that node's. Dropping it loses
    /// none of their findings. A delegatecall to an arbitrary target can leave hundreds of
    /// paths that end in one state, each with a query of seconds.
    fn settled(&self, identity: &State, at: At) -> Option<usize> {
        let parent = at.parent?;
        self.same(identity, at.depth)
            .filter(|&node| self.moves.contains(&(parent, node)))
    }

    /// The nodes at `depth` a round of a hunt extends, at most `most`, taken from each function
    /// that led to them in turn, from a different one each time `skipped` differs; `None` for all
    /// of them.
    fn chosen(&self, depth: usize, most: usize, skipped: u32) -> Option<BTreeSet<usize>> {
        let mut functions: BTreeMap<Ran<'_>, Vec<usize>> = BTreeMap::new();
        let mut count = 0;
        for (index, node) in self.nodes.iter().enumerate() {
            if node.depth == depth && !node.extended {
                functions.entry(self.ran(node)).or_default().push(index);
                count += 1;
            }
        }
        (count > most).then(|| {
            (0..count)
                .flat_map(|turn| {
                    functions.values().filter_map(move |nodes| {
                        let start =
                            usize::try_from(skipped).unwrap_or(0).wrapping_mul(7) % nodes.len();
                        (turn < nodes.len()).then(|| nodes.get((start + turn) % nodes.len()))?
                    })
                })
                .copied()
                .take(most)
                .collect()
        })
    }

    /// What the last call to `node` ran and changed.
    fn ran<'a>(&'a self, node: &'a Kept) -> Ran<'a> {
        let before = node.parent.and_then(|parent| self.nodes.get(parent));
        let made = before.map_or(0, |before| before.state.created().len());
        let made = node.state.created().get(made..).unwrap_or_default();
        let functions = super::hunt::functions(made);
        // A target that picks a function with `createCalldata` is only the way to it.
        let target = (node.step.as_ref())
            .filter(|_| functions.is_empty())
            .map(|step| (step.address, step.function.name.as_str()));
        Ran {
            target,
            functions,
            changed: (node.state.storages())
                .filter(|&(address, storage)| {
                    before.and_then(|before| before.state.storage(address)) != Some(storage)
                })
                .map(|(address, _)| address)
                .collect(),
        }
    }

    /// Whether the last calls of the node at `index` changed no more storage than the first of
    /// them do alone, in another of `siblings`, the nodes one state's calls left.
    fn idle(&self, index: usize, siblings: &[usize]) -> bool {
        let Some(node) = self.nodes.get(index) else {
            return false;
        };
        let functions = self.ran(node).functions;
        siblings.iter().any(|&other| {
            self.nodes.get(other).is_some_and(|other| {
                let fewer = self.ran(other).functions;
                !fewer.is_empty()
                    && fewer.len() < functions.len()
                    && functions.starts_with(&fewer)
                    && node.state.storages().eq(other.state.storages())
            })
        })
    }

    /// For each sequence of `depth` calls, the steps a growing round of a hunt may go on from, in
    /// the order to try them, each with its nodes; `None` if there are at most `most` nodes.
    ///
    /// By turns the step the hunt was `offered` least comes first, as one that others make
    /// possible is, and the one it followed least, those of fewer calls first: a callback often
    /// does no more than the call it makes would alone. Steps the sequence took already or that
    /// change no storage go last, and ones whose callback did nothing after them. Each round, by
    /// `seed`, orders the rest its own way.
    fn growing(
        &self,
        depth: usize,
        most: usize,
        seed: u32,
        offered: &super::hunt::Offered,
    ) -> Option<Vec<Order>> {
        let mut sequences: BTreeMap<Option<usize>, Vec<usize>> = BTreeMap::new();
        for (index, node) in self.nodes.iter().enumerate() {
            if node.depth == depth && !node.extended {
                sequences.entry(node.parent).or_default().push(index);
            }
        }
        if sequences.values().map(Vec::len).sum::<usize>() <= most {
            return None;
        }
        let rarest = (usize::try_from(seed).unwrap_or(0) + depth).is_multiple_of(2);
        let hasher = rustc_hash::FxBuildHasher;
        let mut orders = Vec::new();
        for (parent, nodes) in sequences {
            let earlier: BTreeSet<Ran<'_>> =
                std::iter::successors(parent.and_then(|parent| self.nodes.get(parent)), |node| {
                    node.parent.and_then(|parent| self.nodes.get(parent))
                })
                .map(|node| self.ran(node))
                .collect();
            let mut steps: BTreeMap<(bool, Ran<'_>), Vec<usize>> = BTreeMap::new();
            for &index in &nodes {
                if let Some(node) = self.nodes.get(index) {
                    let step = (self.idle(index, &nodes), self.ran(node));
                    steps.entry(step).or_default().push(index);
                }
            }
            let mut order: Vec<_> = steps
                .into_iter()
                .map(|((idle, ran), mut nodes)| {
                    nodes.sort_unstable_by_key(|index| hasher.hash_one((seed, parent, index)));
                    let step = format!("{ran:?}");
                    let (seen, followed) = if idle { (0, 0) } else { offered.count(&step) };
                    let calls = u32::try_from(ran.functions.len()).unwrap_or(u32::MAX);
                    let changed = std::cmp::Reverse(ran.changed.len());
                    let rank = if rarest {
                        (seen, changed, calls)
                    } else {
                        (followed.saturating_add(calls), changed, 0)
                    };
                    let last = earlier.contains(&ran) || ran.changed.is_empty();
                    let tie = hasher.hash_one((seed, parent, &ran));
                    ((idle, last, rank, tie), (step, nodes))
                })
                .collect();
            order.sort_unstable();
            orders.push(order.into_iter().map(|(_, step)| step).collect());
        }
        Some(orders)
    }

    /// The nodes of the states some sequence of exactly `calls` calls leaves, as forge
    /// counts them: a call that reverts leaves the state it started from. Only the moves of
    /// nodes extended so far are known, so this grows as the search goes on.
    fn exactly(&self, calls: usize) -> BTreeSet<usize> {
        let mut reached: BTreeSet<usize> = self
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| node.parent.is_none())
            .map(|(index, _)| index)
            .collect();
        for _ in 0..calls {
            let stays = reached.intersection(&self.reverting).copied();
            let moves = self
                .moves
                .iter()
                .filter(|(from, _)| reached.contains(from))
                .map(|&(_, to)| to);
            reached = stays.chain(moves).collect();
        }
        reached
    }

    /// Under `--dataflow`, notes what a path of `step`'s call read, which `JUMPI` sides it
    /// took and how its comparisons came out. Returns, for the state it leaves if that is
    /// kept, the sides no path took before, the comparison outcomes none has had that it
    /// came closer to than any path before, and what it wrote.
    ///
    /// Coming closer counts only if, closing the gap at the rate it just did, `remaining`
    /// more calls would reach the outcome. Every checked `x += 1` compares `x` with the
    /// largest word, and each call comes 1 closer to that out of about 2^256: a counter
    /// that would otherwise score at every call, as a balance worn down by fees does.
    fn flow(&mut self, pool: &ExprPool, access: &Access, step: &Step, remaining: usize) -> Flow {
        let reader = (step.address, step.function.selector().0);
        for &slot in &access.reads {
            self.readers
                .entry(slots::class(pool, slot))
                .or_default()
                .insert(reader);
        }
        let mut novel = BTreeSet::new();
        for branch in &access.branches {
            let side = (branch.account, branch.pc, branch.jumped);
            if !self.seen.sides.contains(&side) {
                novel.insert(side);
            }
            self.pending.sides.insert(side);
        }
        let mut closer = BTreeSet::new();
        for comparison in &access.comparisons {
            let (account, pc) = (comparison.account, comparison.pc);
            self.pending.outcomes.insert((account, pc, comparison.held));
            let other = (account, pc, !comparison.held);
            if self.seen.outcomes.contains(&other) {
                continue;
            }
            let reachable = |closest: U256| {
                // The path measured the gap before its own call closed it once more.
                closest > comparison.distance
                    && comparison.distance.div_ceil(closest - comparison.distance)
                        <= U256::from(remaining).saturating_add(U256::from(1u8))
            };
            if self
                .seen
                .closest
                .get(&other)
                .is_none_or(|&closest| reachable(closest))
            {
                closer.insert(other);
            }
            let pending = self.pending.closest.entry(other).or_insert(U256::MAX);
            *pending = (*pending).min(comparison.distance);
        }
        let writes = access
            .writes
            .iter()
            .map(|&slot| slots::class(pool, slot))
            .collect();
        Flow {
            novel,
            closer,
            writes,
        }
    }

    /// Gives the node kept last the data-flow scores of its call's paths.
    fn score_last(&mut self, flow: Flow) {
        if diagnose::enabled() {
            record_flow(self.nodes.len() - 1, &flow);
        }
        if let Some(node) = self.nodes.last_mut() {
            node.novelty = flow.novel.len();
            node.closer = flow.closer.len();
            node.writes = flow.writes;
        }
    }

    /// Under `--dataflow value`, weighs the node `node`: its balances, and how many of them
    /// its call left below their start and below its parent's.
    fn weigh(
        &mut self,
        pool: &mut ExprPool,
        node: usize,
        config: &ouroboros_evm::Config,
        host: &dyn Host,
    ) {
        let (Some(ledger), Some(kept)) = (&self.ledger, self.nodes.get(node)) else {
            return;
        };
        let balances: Vec<Option<U256>> = ledger
            .pairs
            .iter()
            .map(|&pair| balance_of(pool, &kept.state, pair, config, host))
            .collect();
        let parent = kept
            .parent
            .and_then(|parent| self.nodes.get(parent))
            .map_or(&ledger.start, |parent| &parent.balances);
        let drained: Vec<(Address, Address)> = ledger
            .pairs
            .iter()
            .enumerate()
            .filter(|&(index, _)| {
                let at = |balances: &[Option<U256>]| balances.get(index).copied().flatten();
                matches!(
                    (at(&balances), at(&ledger.start), at(parent)),
                    (Some(now), Some(start), Some(before)) if now < start && now < before
                )
            })
            .map(|(_, &pair)| pair)
            .collect();
        if diagnose::enabled() {
            let named = drained
                .iter()
                .map(|(token, holder)| format!("{token}:{holder}"))
                .collect::<Vec<_>>()
                .join(",");
            let fields: [&dyn std::fmt::Display; 2] = [&node, &named];
            diagnose::event("value", &fields);
        }
        if let Some(kept) = self.nodes.get_mut(node) {
            kept.balances = balances;
            kept.drained = drained.len();
        }
    }

    /// Adds what the extension just done found to what later ones are scored against.
    fn commit(&mut self) {
        let pending = std::mem::take(&mut self.pending);
        self.seen.sides.extend(pending.sides);
        self.seen.outcomes.extend(pending.outcomes);
        for (outcome, distance) in pending.closest {
            let closest = self.seen.closest.entry(outcome).or_insert(U256::MAX);
            *closest = (*closest).min(distance);
        }
    }

    /// How many target functions read storage `node`'s call wrote.
    fn raw(&self, node: &Kept) -> usize {
        node.writes
            .iter()
            .filter_map(|written| self.readers.get(written))
            .flatten()
            .collect::<BTreeSet<_>>()
            .len()
    }

    /// Keeps `state`, which a target call's path left, or holds it with its siblings under
    /// sibling merging, returning `None`.
    fn leave(
        &mut self,
        pool: &mut ExprPool,
        state: State,
        at: At,
        step: &Rc<Step>,
    ) -> Option<Keep> {
        match &mut self.siblings {
            Some(held) => {
                held.push(Sibling {
                    state,
                    step: Rc::clone(step),
                    flow: None,
                });
                None
            }
            None => Some(self.keep(pool, state, at, Some(Rc::clone(step)))),
        }
    }

    /// Records the node `node` for `--diagnose`: a `state` line, and a file with what it is
    /// compared by. `reachable` says the witness satisfies its constraints.
    fn diagnose(&self, pool: &mut ExprPool, node: usize, reachable: bool) {
        let Some(kept) = self.nodes.get(node) else {
            return;
        };
        let parent = kept.parent.and_then(|parent| self.nodes.get(parent));
        let call = kept.step.as_deref().map_or_else(String::new, Step::name);
        let constraints = kept.identity.constraints();
        let mut roots: Vec<(String, ExprId)> = constraints
            .iter()
            .enumerate()
            .map(|(index, &constraint)| (format!("constraint {index}"), constraint))
            .collect();
        let mut writes = 0;
        for (address, storage) in kept.identity.storages() {
            let before = parent
                .and_then(|parent| parent.identity.storage(address))
                .map_or_default(ouroboros_evm::Storage::writes);
            for (index, write) in storage.writes().into_iter().enumerate() {
                if before.contains(&write) {
                    continue;
                }
                writes += 1;
                let (key, value) = write;
                let mut word = |word: Word| match word {
                    Word::Concrete(value) => pool.word(value),
                    Word::Symbolic(id) => id,
                };
                roots.push((format!("{address} write {index} key"), word(key)));
                roots.push((format!("{address} write {index} value"), word(value)));
            }
        }
        let parent_index = kept
            .parent
            .map_or_else(|| "-".to_owned(), |p| p.to_string());
        let mut text = String::new();
        let _ = writeln!(
            text,
            "; node {node} at depth {}, from {parent_index} by {call}",
            kept.depth
        );
        text.push_str(&print_terms(pool, &roots));
        diagnose::state_file(&format!("{}-n{node}.smt2", self.contract), &text);
        let witness = if reachable { "witness" } else { "no-witness" };
        let fields: [&dyn std::fmt::Display; 7] = [
            &node,
            &kept.depth,
            &parent_index,
            &call,
            &constraints.len(),
            &writes,
            &witness,
        ];
        diagnose::event("state", &fields);
    }

    /// How many results of svm cheats there were after each step that leads to the node
    /// `node`, first to last, as [`Search::sequence`] gives the steps.
    fn made_after(&self, node: usize) -> Vec<usize> {
        let mut made = Vec::new();
        let mut at = self.nodes.get(node);
        while let Some(kept) = at {
            if kept.step.is_some() {
                made.push(kept.state.created().len());
            }
            at = kept.parent.and_then(|parent| self.nodes.get(parent));
        }
        made.reverse();
        made
    }

    /// The start state `node` was reached from.
    fn root(&self, node: usize) -> usize {
        let mut root = node;
        while let Some(parent) = self.nodes.get(root).and_then(|kept| kept.parent) {
            root = parent;
        }
        root
    }

    /// The steps that lead to the node `node`, first to last.
    fn sequence(&self, node: usize) -> Vec<&Step> {
        let mut steps = Vec::new();
        let mut at = self.nodes.get(node);
        while let Some(kept) = at {
            steps.extend(kept.step.as_deref());
            at = kept.parent.and_then(|parent| self.nodes.get(parent));
        }
        steps.reverse();
        steps
    }
}

/// The value a word takes under `model`, zero for none.
fn word_value(pool: &ExprPool, model: &Model, word: Option<ExprId>) -> U256 {
    match word.map(|word| eval(pool, model, word)) {
        Some(Value::Bv { value, width: _ }) => value,
        Some(Value::Bool(_) | Value::Array(_)) | None => U256::ZERO,
    }
}

/// The address a sender word takes under `model`.
fn sender_value(pool: &ExprPool, model: &Model, sender: ExprId) -> Address {
    match eval(pool, model, sender) {
        Value::Bv { value, width: _ } => Address::from_word(B256::from(value)),
        Value::Bool(_) | Value::Array(_) => Address::ZERO,
    }
}

/// The sequence under `model`, one entry per call, each followed by what `executeFromHere`
/// did during it, then `then`, what failed, with what it did there, then what the path's
/// other svm cheats made. `made_after` has, for each step, how many results of svm cheats
/// the path had after it.
fn shown_sequence(
    pool: &ExprPool,
    model: &Model,
    (steps, made_after): (&[&Step], &[usize]),
    then: (&str, String),
    path: &Path,
) -> Vec<(String, String)> {
    let mut placed = in_calls(pool, model, path).into_iter().peekable();
    let mut during = |end: usize| {
        let mut entries = Vec::new();
        while let Some((_, entry)) = placed.next_if(|(at, _)| *at < end) {
            entries.push(entry);
        }
        entries
    };
    let mut shown = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        let call = replay_call(pool, model, step);
        let (name, args) = match &step.raw {
            Some(raw) => harness::raw_shown(&call.calldata, raw.tail_of.as_ref()),
            None => (
                step.function.name.as_str(),
                step.args
                    .iter()
                    .map(|arg| abi::show(pool, model, arg))
                    .collect(),
            ),
        };
        shown.push((
            format!("call {index}"),
            harness::call_line(&call, &step.contract, name, &args),
        ));
        shown.extend(during(made_after.get(index).copied().unwrap_or(usize::MAX)));
    }
    shown.push((then.0.to_owned(), then.1));
    shown.extend(during(usize::MAX));
    shown.extend(made(pool, model, path));
    shown
}

/// The seconds and blocks the chain moves on by before `step` under `model`.
fn delay_values(pool: &ExprPool, model: &Model, step: &Step) -> (U256, U256) {
    let (time, blocks) = step.delay.unzip();
    (
        word_value(pool, model, time),
        word_value(pool, model, blocks),
    )
}

/// The sequence under `model` as replay calls.
fn replay_calls(pool: &ExprPool, model: &Model, steps: &[&Step]) -> Vec<replay::Call> {
    steps
        .iter()
        .map(|step| replay_call(pool, model, step))
        .collect()
}

/// `step` under `model` as a replay call.
fn replay_call(pool: &ExprPool, model: &Model, step: &Step) -> replay::Call {
    replay::Call {
        sender: sender_value(pool, model, step.sender),
        value: word_value(pool, model, step.value),
        delay: delay_values(pool, model, step),
        to: Some(step.address),
        calldata: match &step.raw {
            Some(raw) => raw.under(pool, model),
            None => abi::concrete_calldata(pool, model, &step.function, &step.args),
        },
        reverts: step.reverts,
    }
}

/// The context every call of the search shares.
struct Context<'a> {
    artifact: &'a Artifact,
    index: &'a Index,
    options: &'a Options,
    host: &'a Artifacts<'a>,
}

/// What checking one call that must not fail on each node found, with its depth.
#[derive(Default)]
struct Tally {
    passes: usize,
    passing: Reached,
    reverting: Reached,
    /// The nodes some reverting path's witness shows the call reverting on.
    reverted_on: usize,
    /// The nodes some path's witness shows a `vm.assume` in the call excluding.
    assumed_away_on: usize,
    findings: Vec<(At, Finding)>,
    /// Failing paths left to the solver, in check order.
    deferred: Vec<Deferred>,
    /// What these calls left out or assumed, by the depth of the node.
    limits: Vec<(usize, Limit)>,
}

/// Which nodes a check runs on, as states reached in `level` calls. With `defer`, a
/// failing path the witness doesn't show is left to the solver for later.
struct Batch {
    level: usize,
    nodes: Vec<usize>,
    defer: bool,
}

/// Calls the test contract's `function` from forge's sender on every node of `batch`, and
/// judges each path that fails, adding what it found to `tally`.
fn check_calls(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &Search,
    (function, options): (&Function, &Options),
    batch: Batch,
    tally: &mut Tally,
) -> Result<(), SolverError> {
    let Batch {
        level,
        nodes,
        defer,
    } = batch;
    let host = &Artifacts::new(
        context.index,
        &options.solver,
        &options.lengths,
        &options.env,
    )
    .with_fork(options.fork.as_ref());
    // Symbolic arguments, as hevm gives them: the invariant must hold for each. The names
    // are the same each time, so every batch calls with the same variables.
    let Ok(built) = abi::calldata_named(
        pool,
        function,
        &options.lengths,
        &format!("p_{}_", function.name),
    ) else {
        // `run_invariants` reports a function whose calldata can't be built.
        return Ok(());
    };
    let config = ouroboros_evm::Config {
        hunt: (options.round.as_ref())
            .map_or(options.config.hunt, |round| Some(round.check_work())),
        ..options.config
    };
    // Every node's call first, so the solver works on their queries while the rest run.
    let mut called = Vec::new();
    for call in built.calls {
        let args: Rc<[Arg]> = Rc::from(call.args);
        let tx = from_sender(To::Call {
            address: TEST_CONTRACT,
            calldata: Calldata::Bytes(call.calldata),
        });
        for &index in &nodes {
            let Some(node) = search.nodes.get(index) else {
                continue;
            };
            let exploration = explore_tx(pool, &node.state, &tx, &config, host);
            super::coverage::record(pool, &exploration.paths, options.asker())?;
            super::flamegraph::record(
                context.index,
                &format!("{};{}", context.artifact.name, function.name),
                &exploration.paths,
            );
            called.push((
                index,
                node,
                Rc::clone(&args),
                ended(
                    pool,
                    exploration.paths,
                    (options, options.asker()),
                    outermost_ending,
                    false,
                ),
            ));
        }
    }
    for (index, node, args, paths) in called {
        let at = At {
            depth: level,
            parent: node.parent,
            target: None,
        };
        let (mut reverts, mut assumed) = (Reached::default(), Reached::default());
        if diagnose::enabled() {
            let mut tally = CallTally::default();
            for (_, ending, _) in &paths {
                tally.ending(ending);
            }
            let stuck: usize = tally.stuck.values().sum();
            let fields: [&dyn std::fmt::Display; 6] = [
                &function.name,
                &index,
                &tally.passes,
                &tally.reverts,
                &tally.fails,
                &stuck,
            ];
            diagnose::event("check", &fields);
        }
        for (path, ending, ticket) in paths {
            let from = node.state.created().len();
            for limit in left_out(&path, from, options.config.reentry_depth) {
                let cut = (level, limit);
                if !tally.limits.contains(&cut) {
                    tally.limits.push(cut);
                }
            }
            match ending {
                Ending::Passes => {
                    tally.passes += 1;
                    tally.passing.add(pool, &path);
                }
                Ending::Reverts => {
                    reverts.add(pool, &path);
                    tally.reverting.add(pool, &path);
                }
                Ending::AssumedAway => assumed.add(pool, &path),
                Ending::Stuck(stuck) => {
                    if let Some(finding) = stuck_finding(pool, &path, stuck, options.asker())? {
                        tally.findings.push((at, finding));
                    }
                }
                Ending::Fails(condition, check) => {
                    let failed = Deferred {
                        at,
                        node: index,
                        step: None,
                        args: Rc::clone(&args),
                        path,
                        condition,
                        check,
                        ticket,
                    };
                    match judge_check(pool, context, search, (function, options), &failed, defer)? {
                        Some(judged) => tally.findings.push((at, Finding::Judged(judged))),
                        None => tally.deferred.push(failed),
                    }
                }
            }
        }
        tally.reverted_on += usize::from(reverts.found);
        tally.assumed_away_on += usize::from(assumed.found);
    }
    tally
        .limits
        .extend(host.offered().into_iter().map(|limit| (level, limit)));
    Ok(())
}

/// Each path with how it ends by `judge`, and the query judging it needs already
/// prefetched.
/// With `once`, only the first path stuck each way gets a query started: once one is
/// reached the others add nothing (`explored`), and a target call can leave hundreds.
fn ended(
    pool: &mut ExprPool,
    paths: Vec<Path>,
    (options, asker): (&Options, Asker<'_>),
    judge: fn(&mut ExprPool, &Path, &PanicCodes) -> Ending,
    once: bool,
) -> Vec<(Path, Ending, Option<Ticket>)> {
    let mut asked: Vec<Stuck> = Vec::new();
    paths
        .into_iter()
        .map(|path| {
            let ending = judge(pool, &path, &options.panic_codes);
            let ticket = match &ending {
                Ending::Stuck(stuck) if once && asked.contains(stuck) => None,
                Ending::Stuck(stuck) if once => {
                    asked.push(stuck.clone());
                    prefetch_ending(pool, &path, &ending, asker)
                }
                Ending::Stuck(_)
                | Ending::Passes
                | Ending::Reverts
                | Ending::AssumedAway
                | Ending::Fails(_, _) => prefetch_ending(pool, &path, &ending, asker),
            };
            (path, ending, ticket)
        })
        .collect()
}

/// A stuck path's finding: a cut loop, or a stuck path some input reaches.
fn stuck_finding(
    pool: &mut ExprPool,
    path: &Path,
    stuck: Stuck,
    solver: super::Asker<'_>,
) -> Result<Option<Finding>, SolverError> {
    if stuck.reason == StuckReason::LoopBound {
        return Ok(Some(Finding::Bounded(stuck.pc)));
    }
    // A limit of the search rather than a path to look at: see where it is noted.
    if stuck.reason == StuckReason::HarnessReentry {
        return Ok(None);
    }
    let reached = pool.bool_const(true);
    Ok(match decide(pool, path, reached, None, solver)? {
        super::Decision::Holds => None,
        super::Decision::Fails { .. } | super::Decision::Unknown { .. } => {
            Some(Finding::Stuck(stuck))
        }
    })
}

/// The search before any target call: `starts` at depth 0.
fn start(
    pool: &mut ExprPool,
    context: &Context<'_>,
    starts: &[State],
    filters: &Filters,
) -> Result<Search, String> {
    let options = context.options;
    let in_genesis: BTreeSet<Address> =
        genesis(pool, options.chimera.as_ref(), options.fork.as_deref())
            .accounts()
            .filter(|(_, code)| !code.is_empty())
            .map(|(address, _)| address)
            .collect();
    let mut search = Search {
        nodes: Vec::new(),
        clock: Clock::default(),
        buckets: BTreeMap::new(),
        findings: Vec::new(),
        deferred: Vec::new(),
        max_states: options.invariant_max_states,
        one_at_a_time: options.concrete_first || options.dataflow.is_some(),
        branch_budget: options.config.branch_budget,
        limits: Vec::new(),
        in_genesis,
        // The targets' own names needn't be the test's.
        lengths: abi::Lengths {
            required: BTreeSet::new(),
            ..options.lengths.clone()
        },
        contract: context.artifact.name.clone(),
        moves: BTreeSet::new(),
        reverting: BTreeSet::new(),
        target_passes: BTreeMap::new(),
        shapes: Vec::new(),
        literal_shapes: Vec::new(),
        siblings: None,
        held: Vec::new(),
        seen: Seen::default(),
        pending: Seen::default(),
        readers: BTreeMap::new(),
        ledger: None,
    };
    if options.dataflow.is_some_and(|dataflow| dataflow.value)
        && let Some(first) = starts.first()
    {
        search.ledger = Ledger::new(
            pool,
            first,
            &sender_pool(filters),
            &options.config,
            context.host,
        );
    }
    for state in starts {
        let at = At {
            depth: 0,
            parent: None,
            target: None,
        };
        if matches!(search.keep(pool, state.clone(), at, None), Keep::New) {
            search.weigh(pool, search.nodes.len() - 1, &options.config, context.host);
        }
    }
    if let Some(first) = starts.first() {
        on_state(first, filters, context.index, &search.in_genesis)?;
    }
    Ok(search)
}

/// Adds level `depth` to the search: every target call, one at a time, from every state at
/// `depth - 1` not yet extended, from those a hunt's round chooses, or from the node `only`
/// alone. After each call's paths, and under early exit also while a call is explored,
/// `batch` is told, and building stops when it answers false or a hunt's round is over. With
/// `defer`, a failing call the witness doesn't show is left to the solver for later.
/// `Ok(Ok(false))` when that left calls unmade, so the depth is partly built.
fn extend(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &mut Search,
    filters: &Filters,
    (depth, only): (usize, Option<usize>),
    defer: bool,
    batch: &mut impl FnMut(&mut ExprPool, &mut Search) -> Result<bool, SolverError>,
) -> Result<Result<bool, String>, SolverError> {
    let options = context.options;
    let (in_genesis, lengths) = (search.in_genesis.clone(), search.lengths.clone());
    let chosen = (options.round.as_ref().filter(|_| only.is_none())).and_then(|round| {
        if round.grows {
            grown(pool, search, options, round, depth - 1).transpose()
        } else {
            search.chosen(depth - 1, round.states, round.before).map(Ok)
        }
    });
    let chosen = chosen.transpose()?;
    if chosen.is_some() {
        search.limits.push((depth, Limit::Hunt));
    }
    let level: Vec<(usize, State)> = search
        .nodes
        .iter_mut()
        .enumerate()
        .filter(|&(index, ref node)| {
            node.depth == depth - 1
                && !node.extended
                && only.is_none_or(|only| only == index)
                && chosen.as_ref().is_none_or(|chosen| chosen.contains(&index))
        })
        .map(|(index, node)| {
            node.extended = true;
            (index, node.state.clone())
        })
        .collect();
    if level.is_empty() {
        return Ok(Ok(true));
    }
    let offered = context.host.offered.borrow().len();
    // One sender and one set of argument variables per depth, so the same calls from
    // different states can lead to the same state.
    let sender = pool.fresh_var(&format!("sender_{depth}"), Sort::BitVec(Width::ADDRESS));
    let &Node::Var(sender_var) = pool.node(sender) else {
        unreachable!("a fresh variable is a variable")
    };
    let (allowed, guess) = senders(pool, sender, filters);
    let guess = (
        sender_var,
        Value::Bv {
            value: U256::from_be_slice(guess.as_slice()),
            width: Width::ADDRESS,
        },
    );
    let sender = sorted(pool.zero_extend(96, sender));
    // One value per depth too, which a payable target is sent: from 0 to the sender's
    // balance, as forge caps the value it draws.
    let value = pool.fresh_var(&format!("value_{depth}"), Sort::BitVec(Width::WORD));
    let &Node::Var(value_var) = pool.node(value) else {
        unreachable!("a fresh variable is a variable")
    };
    let no_value = [(
        value_var,
        Value::Bv {
            value: U256::ZERO,
            width: Width::WORD,
        },
    )];
    // In Chimera mode a payable call is sent at most the configured value. Every call at a
    // depth waits the depth's delays first, in Chimera mode or under forge's settings.
    let chimera = options.chimera.as_ref();
    let capped = chimera.map(|chimera| {
        let max = pool.word(chimera.max_value);
        let over = sorted(pool.ult(max, value));
        sorted(pool.not(over))
    });
    let delay = chimera
        .map(Chimera::delays)
        .or(options.delays)
        .map(|max| delays(pool, &max, depth));
    if let Some(delay) = &delay {
        let [(time, _), (blocks, _)] = delay.guesses;
        search.clock.delay(pool, time, blocks);
    }
    // By address, selector and whether the call is raw with that selector.
    let mut calls: BTreeMap<(Address, [u8; 4], bool), Vec<Rc<Step>>> = BTreeMap::new();
    let mut complete = true;
    let parents = level.len();
    let sender_pool = sender_pool(filters);
    let config = ouroboros_evm::Config {
        hunt: (options.round.as_ref()).map_or(options.config.hunt, |round| Some(round.work(depth))),
        ..options.config
    };
    'parents: for (built, (parent, mut start)) in level.into_iter().enumerate() {
        start.assume(pool, allowed, std::slice::from_ref(&guess));
        let addresses = AddressPool::of(&start, &sender_pool);
        if let Some(delay) = &delay {
            let fits = start.delay(pool, (delay.time, delay.blocks));
            let bounds = sorted(pool.and(delay.bounds, fits));
            search.clock.bound(bounds);
            start.assume(pool, bounds, &delay.guesses);
        }
        let targets = match on_state(&start, filters, context.index, &in_genesis) {
            Ok(targets) => targets,
            Err(reason) => return Ok(Err(format!("at depth {depth}: {reason}"))),
        };
        let last_target = targets.len().saturating_sub(1);
        let target_count = targets.len();
        for (target_index, target) in targets.into_iter().enumerate() {
            progress::search(progress::Search {
                depth,
                max_depth: options.invariant_depth,
                parent: built + 1,
                parents,
                target: target_index + 1,
                targets: target_count,
                target_name: target.name(),
                states: search.nodes.len(),
            });
            let key = (
                target.address,
                abi::real_selector(target.tail_of.unwrap_or(target.function)),
                target.tail_of.is_some(),
            );
            let steps = if let Some(steps) = calls.get(&key) {
                steps.clone()
            } else if harness::is_raw(target.function) {
                let prefix = match target.tail_of {
                    Some(function) => format!("raw_{depth}_{}_{}_", target.contract, function.name),
                    None => format!("raw_{depth}_{}_", target.contract),
                };
                let payable = target.tail_of.unwrap_or(target.function).state_mutability
                    == StateMutability::Payable;
                let steps = vec![Rc::new(Step {
                    sender,
                    value: payable.then_some(value),
                    delay: delay.as_ref().map(|delay| (delay.time, delay.blocks)),
                    address: target.address,
                    contract: target.contract.to_owned(),
                    function: target.function.clone(),
                    args: Vec::new(),
                    calldata: Vec::new(),
                    raw: Some(Raw::new(pool, &prefix, target.abi, target.tail_of)),
                    reverts: false,
                })];
                calls.insert(key, steps.clone());
                steps
            } else {
                let prefix = format!("p_{depth}_{}_{}_", target.contract, target.function.name);
                let built = match abi::calldata_named(pool, target.function, &lengths, &prefix) {
                    Ok(built) => built,
                    Err(error) => {
                        return Ok(Err(format!(
                            "{}.{}: {error}",
                            target.contract,
                            target.function.signature()
                        )));
                    }
                };
                search
                    .limits
                    .extend(built.lengths.into_iter().map(|(param, candidates)| {
                        let name = format!("{}.{}.{param}", target.contract, target.function.name);
                        (depth, Limit::Lengths(name, candidates))
                    }));
                // A handler on the test contract, Chimera's shape, clamps its arguments in
                // code the engine runs in the transaction's own frame: there a clamp reads as
                // `vm.assume` (see `Machine::modulo`). The protocol's code runs in frames below.
                if target.address == TEST_CONTRACT {
                    for call in &built.calls {
                        abi::mark_numbers(pool, &call.args);
                    }
                }
                let steps: Vec<Rc<Step>> = built
                    .calls
                    .into_iter()
                    .map(|call| {
                        Rc::new(Step {
                            sender,
                            value: (target.function.state_mutability == StateMutability::Payable)
                                .then_some(value),
                            delay: delay.as_ref().map(|delay| (delay.time, delay.blocks)),
                            address: target.address,
                            contract: target.contract.to_owned(),
                            function: target.function.clone(),
                            args: call.args,
                            calldata: call.calldata,
                            raw: None,
                            reverts: false,
                        })
                    })
                    .collect();
                calls.insert(key, steps.clone());
                steps
            };
            let last_step = steps.len().saturating_sub(1);
            for (step_index, step) in steps.into_iter().enumerate() {
                // The parent with what this call assumes, if anything: its addresses, its value.
                let mut prepared = addresses.condition(pool, &step.args).map(|in_pool| {
                    let mut drawn = start.clone();
                    drawn.assume(pool, in_pool, &[]);
                    drawn
                });
                if let Some(raw) = &step.raw {
                    let mut drawn = prepared.take().unwrap_or_else(|| start.clone());
                    drawn.assume(pool, raw.condition, std::slice::from_ref(&raw.guess));
                    prepared = Some(drawn);
                }
                if let Some(value) = step.value {
                    let mut funded = prepared.take().unwrap_or_else(|| start.clone());
                    if let Some(capped) = capped {
                        funded.assume(pool, capped, &no_value);
                    }
                    if funded
                        .send_value(pool, (sender, target.address), value, &no_value)
                        .is_err()
                    {
                        return Ok(Err(format!(
                            "at depth {depth}: the sender's balance is past the storage slot limit"
                        )));
                    }
                    prepared = Some(funded);
                }
                let from = prepared.as_ref().unwrap_or(&start);
                let tx = TxInput {
                    caller: Input::Given(sender),
                    origin: Input::Given(sender),
                    callvalue: step.value.map_or(Input::Concrete(U256::ZERO), Input::Given),
                    gasprice: U256::ZERO,
                    to: To::Call {
                        address: target.address,
                        calldata: match &step.raw {
                            Some(raw) => Calldata::Given {
                                bytes: raw.bytes,
                                size: raw.size,
                            },
                            None => Calldata::Bytes(step.calldata.clone()),
                        },
                    },
                };
                let explored_at = Instant::now();
                let at = At {
                    depth,
                    parent: Some(parent),
                    target: Some(target.function.selector().0),
                };
                let mut tally = CallTally::default();
                search.shapes.clear();
                search.literal_shapes.clear();
                // How many of the call's paths `absorb` has taken in, and at how many it
                // next does.
                let (mut taken, mut due) = (0, FIRST_BATCH);
                let mut stopped = Ok(false);
                let exploration = explore_tx_until(
                    pool,
                    from,
                    &tx,
                    &config,
                    context.host,
                    &mut |pool, paths| {
                        if let Some(round) = &options.round
                            && round.over()
                        {
                            stopped = Ok(!round.full());
                            return true;
                        }
                        if !options.early_exit || paths.len() < due {
                            return false;
                        }
                        let ended = paths.iter().skip(taken).cloned().collect();
                        taken = paths.len();
                        // The search of a hunt's call seldom ends on its own, so what it found
                        // just past one check would wait for as long again.
                        due = if options.round.is_some() {
                            taken + FIRST_BATCH
                        } else {
                            due.saturating_mul(2)
                        };
                        let on = (at, &start, &step);
                        stopped = absorb(pool, context, search, ended, on, defer, &mut tally)
                            .and_then(|()| Ok(!batch(pool, search)?));
                        !matches!(stopped, Ok(false))
                    },
                );
                super::coverage::record(pool, &exploration.paths, options.asker())?;
                super::flamegraph::record(
                    context.index,
                    &format!("{};depth {depth}", context.artifact.name),
                    &exploration.paths,
                );
                if options.hunt.is_some() && exploration.dropped > 0 {
                    search.limits.push((depth, Limit::Hunt));
                }
                // The paths that ended before the round did are taken in all the same, unless
                // another worker's failure is already the hunt's result.
                let round = options.round.as_ref();
                let over = round.is_some_and(super::hunt::Round::over);
                if round.is_some_and(super::hunt::Round::stopped) || (stopped? && !over) {
                    complete = false;
                    break 'parents;
                }
                tally.branches = exploration.branches;
                tally.forks.clone_from(&exploration.forks);
                if diagnose::enabled() {
                    record_access(pool, &exploration.paths, depth, parent, &step);
                }
                let rest = exploration.paths.into_iter().skip(taken).collect();
                absorb(
                    pool,
                    context,
                    search,
                    rest,
                    (at, &start, &step),
                    defer,
                    &mut tally,
                )?;
                let explore_ms = explored_at.elapsed().as_millis();
                if diagnose::enabled() {
                    let target = step.name();
                    record_inconclusive(pool, &exploration.inconclusive, &depth, &parent, &target);
                }
                tally.shapes = distinct(&search.shapes);
                tally.literal_shapes = distinct(&search.literal_shapes);
                if options.verbosity >= 3 {
                    progress::event(&format!(
                        "  depth {depth}, state {}/{parents}: {}",
                        built + 1,
                        tally.line(&step)
                    ));
                }
                tally.diagnose(depth, parent, &step, explore_ms);
                diagnose::cost(depth, parent, &step.name());
                if over {
                    search.limits.push((depth, Limit::Hunt));
                    complete = false;
                    break 'parents;
                }
                if !batch(pool, search)? {
                    complete = built + 1 == parents
                        && target_index == last_target
                        && step_index == last_step;
                    break 'parents;
                }
            }
        }
    }
    let since = context
        .host
        .offered
        .borrow()
        .get(offered..)
        .unwrap_or_default()
        .to_vec();
    search
        .limits
        .extend(since.into_iter().map(|limit| (depth, limit)));
    Ok(Ok(complete))
}

/// Takes in how `paths` of one target call ended: keeps the states they leave and notes what
/// they found and which limits cut them.
fn absorb(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &mut Search,
    paths: Vec<Path>,
    (at, start, step): (At, &State, &Rc<Step>),
    defer: bool,
    tally: &mut CallTally,
) -> Result<(), SolverError> {
    let options = context.options;
    let (depth, parent) = (at.depth, at.parent.unwrap_or_default());
    let mut paths = ended(pool, paths, (options, options.asker()), ending, true);
    // A passing path's state is kept only if some input reaches it, so its
    // query is started with the others: one for each state, as the others that
    // end in it are settled once it is kept (`Search::settled`).
    let reached = pool.bool_const(true);
    // A growing round asks only about the states it goes on from ([`grown`]).
    let asks = !options.round.as_ref().is_some_and(|round| round.grows);
    let mut asked: BTreeMap<u64, Vec<Rc<State>>> = BTreeMap::new();
    // Each passing path's identity, which `Search::settled` compares again.
    let mut identities: Vec<Option<Rc<State>>> = vec![None; paths.len()];
    for ((path, ending, ticket), slot) in paths.iter_mut().zip(&mut identities) {
        if !matches!(ending, Ending::Passes) {
            continue;
        }
        let on_fork = fork_reach(pool, options, &mut path.state);
        let identity = Rc::new(sliced_identity(pool, &path.state, &search.clock));
        *slot = Some(Rc::clone(&identity));
        if search.settled(&identity, at).is_some() {
            continue;
        }
        let bucket = asked.entry(identity.fingerprint()).or_default();
        if bucket.iter().any(|other| other.same_as(&identity)) {
            continue;
        }
        bucket.push(identity);
        if asks && on_fork == ForkReach::NoReads {
            *ticket = prefetch(pool, path, reached, options.asker());
        }
    }
    search.siblings = (options.merge_siblings && asks).then(Vec::new);
    search.held.clear();
    for (path, identity) in paths.into_iter().zip(identities) {
        let mut flow = options.dataflow.and(path.0.access.as_ref()).map(|access| {
            let remaining = options.invariant_depth.saturating_sub(depth);
            search.flow(pool, access, step, remaining)
        });
        let reentered = match &path.1 {
            Ending::Stuck(Stuck {
                pc,
                reason: StuckReason::HarnessReentry,
            }) => Some(Limit::HarnessReentry(*pc)),
            Ending::Stuck(_)
            | Ending::Passes
            | Ending::Reverts
            | Ending::AssumedAway
            | Ending::Fails(_, _) => None,
        };
        let from = start.created().len();
        for limit in left_out(&path.0, from, options.config.reentry_depth).chain(reentered) {
            let cut = (depth, limit);
            if !search.limits.contains(&cut) {
                search.limits.push(cut);
            }
        }
        tally.ending(&path.1);
        if options.verbosity >= 4 {
            progress::event(&format!(
                "    path of {}: {}",
                step.name(),
                ending_name(&path.1)
            ));
        }
        if super::dump::paths_enabled() {
            let name = ending_name(&path.1);
            let header = [format!(
                "a path of {} at depth {depth}, from state {parent}: {name}",
                step.name()
            )];
            super::dump::path(pool, path.0.state.constraints(), &name, &header);
        }
        let (path, ending, ticket) = path;
        let held = search.siblings.as_ref().map_or(0, Vec::len);
        let kept = explored(
            pool,
            context,
            search,
            (path, ending, ticket, identity.as_ref()),
            (at, start),
            step,
            defer,
        )?;
        if let Some(sibling) =
            (search.siblings.as_mut()).and_then(|siblings| siblings.get_mut(held))
        {
            sibling.flow = flow.take();
        }
        if matches!(kept, Some(Keep::New)) {
            let node = search.nodes.len() - 1;
            search.weigh(pool, node, &options.config, context.host);
        }
        if let (Some(Keep::New), Some(flow)) = (kept, flow) {
            search.score_last(flow);
        }
        tally.kept(kept);
    }
    // A reverted call's states replay as reverting, so they merge only with each
    // other, and each merged node is scored for all the paths it stands for.
    let (reverted, passed): (Vec<_>, Vec<_>) = (search.siblings.take())
        .unwrap_or_default()
        .into_iter()
        .partition(|sibling| sibling.step.reverts);
    for siblings in [passed, reverted] {
        let Some(step) = siblings.first().map(|sibling| Rc::clone(&sibling.step)) else {
            continue;
        };
        let siblings = (siblings.into_iter())
            .map(|sibling| (sibling.state, sibling.flow))
            .collect();
        for (state, flows) in merge_siblings(pool, siblings, search.branch_budget) {
            let kept = search.keep(pool, state, at, Some(Rc::clone(&step)));
            if diagnose::enabled() {
                let outcome = keep_name(Some(kept));
                diagnose::event("kept", &[&depth, &outcome, &flows.len()]);
            }
            if matches!(kept, Keep::New) {
                let node = search.nodes.len() - 1;
                search.weigh(pool, node, &options.config, context.host);
                if let Some(flow) = flows.into_iter().flatten().reduce(Flow::union) {
                    search.score_last(flow);
                }
            }
            tally.kept(Some(kept));
        }
    }
    Ok(())
}

/// How a path ended, for `-vvvv` and `--dump-path-conditions`.
pub(super) fn ending_name(ending: &Ending) -> String {
    match ending {
        Ending::Passes => String::from("passes"),
        Ending::Reverts => String::from("reverts"),
        Ending::AssumedAway => String::from("assumed away"),
        Ending::Stuck(stuck) => format!("stuck at pc {}: {:?}", stuck.pc.get(), stuck.reason),
        Ending::Fails(_, _) => String::from("fails"),
    }
}

/// `state`'s identity, pinned, up to constraints on variables it doesn't hold: what a
/// reachable state is compared by.
fn sliced_identity(pool: &mut ExprPool, state: &State, clock: &Clock) -> State {
    let started = diagnose::enabled().then(Instant::now);
    #[expect(
        clippy::expect_used,
        reason = "a constant of a variable's sort keeps every expression well sorted"
    )]
    let state = state.clone().pinned(pool).expect("pinning keeps sorts");
    let state = state.with_free_clock(pool, clock);
    let pinned = started.map(|started| (started.elapsed(), Instant::now()));
    #[expect(
        clippy::expect_used,
        reason = "renaming a variable for one of the same sort keeps every expression well sorted"
    )]
    let identity = state.identity(pool, true).expect("renaming keeps sorts");
    if let Some((pin, renaming)) = pinned {
        diagnose::identity(pin.as_nanos(), renaming.elapsed().as_nanos());
    }
    identity
}

/// Keeps the state `path` leaves if some input reaches it.
fn reached(
    pool: &mut ExprPool,
    options: &Options,
    asker: Asker<'_>,
    search: &mut Search,
    path: Path,
    at: At,
    step: &Rc<Step>,
) -> Result<Option<Keep>, SolverError> {
    let mut path = path;
    match fork_reach(pool, options, &mut path.state) {
        ForkReach::NoReads => {}
        ForkReach::Witnessed => return Ok(search.leave(pool, path.state, at, step)),
        ForkReach::Unwitnessed => {
            let cut = (at.depth, Limit::ForkStorage);
            if !search.limits.contains(&cut) {
                search.limits.push(cut);
            }
            return Ok(Some(Keep::OffChain));
        }
    }
    if options.round.as_ref().is_some_and(|round| round.grows) && !step.reverts {
        return Ok(search.leave(pool, path.state, at, step));
    }
    let reached = pool.bool_const(true);
    let started = diagnose::enabled().then(Instant::now);
    let decision = decide(pool, &path, reached, None, asker)?;
    let verdict = match &decision {
        Decision::Holds => "unsat",
        Decision::Fails {
            model: _,
            abstracted: None,
            rival: _,
        } => "sat",
        Decision::Fails {
            model: _,
            abstracted: Some(_),
            rival: _,
        } => "sat-abstracted",
        Decision::Unknown {
            reason: _,
            query: _,
        } => "unknown",
    };
    let kept = keep_reached(pool, search, path, at, step, decision);
    if let Some(started) = started {
        let outcome = keep_name(kept);
        let ms = started.elapsed().as_millis();
        diagnose::event("reach", &[&at.depth, &verdict, &outcome, &ms]);
    }
    Ok(kept)
}

/// `kept` as `--diagnose` names it: `held` for a state held for sibling merging.
fn keep_name(kept: Option<Keep>) -> &'static str {
    match kept {
        Some(Keep::New) => "new",
        Some(Keep::Seen(_)) => "seen",
        Some(Keep::Limited) => "limited",
        Some(Keep::Unreachable) => "unreachable",
        Some(Keep::OffChain) => "off-chain",
        None => "held",
    }
}

/// What [`reached`] does with `decision`, the reach query's answer.
fn keep_reached(
    pool: &mut ExprPool,
    search: &mut Search,
    path: Path,
    at: At,
    step: &Rc<Step>,
    decision: Decision,
) -> Option<Keep> {
    match decision {
        Decision::Holds => Some(Keep::Unreachable),
        Decision::Fails {
            model,
            abstracted: None,
            rival: _,
        } => {
            let mut state = path.state;
            state.set_witness(model);
            search.leave(pool, state, at, step)
        }
        Decision::Fails {
            model: _,
            abstracted: Some(_),
            rival: _,
        }
        | Decision::Unknown {
            reason: _,
            query: _,
        } => search.leave(pool, path.state, at, step),
    }
}

/// Keeps the state a target call's `path` leaves, or records what it found: an assertion
/// failure inside a target fails every invariant, as in forge.
fn explored(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &mut Search,
    (path, ending, ticket, identity): (Path, Ending, Option<Ticket>, Option<&Rc<State>>),
    (at, start): (At, &State),
    step: &Rc<Step>,
    defer: bool,
) -> Result<Option<Keep>, SolverError> {
    let options = context.options;
    let Some(parent) = at.parent else {
        unreachable!("a target call starts from a kept state")
    };
    let mut kept = None;
    match ending {
        Ending::Passes => {
            if let Some(target) = at.target {
                *search.target_passes.entry(target).or_insert(0) += 1;
            }
            if let Some(node) = identity.and_then(|identity| search.settled(identity, at)) {
                if let Some(ticket) = ticket {
                    options.solver.release(ticket);
                }
                return Ok(Some(Keep::Seen(node)));
            }
            // With sibling merging the call's states are kept only once all its paths are
            // judged, so a sibling held already settles this one as its node would.
            if let Some(identity) = identity
                && search.held.iter().any(|held| held.same_as(identity))
            {
                if let Some(ticket) = ticket {
                    options.solver.release(ticket);
                }
                return Ok(None);
            }
            kept = reached(pool, options, options.asker(), search, path, at, step)?;
            if kept.is_none()
                && search.siblings.is_some()
                && let Some(identity) = identity
            {
                search.held.push(Rc::clone(identity));
            }
        }
        // As in forge, a reverted call keeps what its cheats set but its pranks; one whose cheats set
        // nothing leaves the state it started from.
        Ending::Reverts => {
            let state = path.state.reverted_to(start);
            if state.unchanged_from(pool, start, search.branch_budget) {
                search.reverting.insert(parent);
            } else {
                let path = Path { state, ..path };
                let step = Rc::new(Step {
                    reverts: true,
                    ..(**step).clone()
                });
                kept = reached(pool, options, options.asker(), search, path, at, &step)?;
            }
        }
        // A target call's `vm.assume` narrows its inputs, as it means to.
        Ending::AssumedAway => {}
        // A reachable path stuck the same way no deeper already counts wherever this one
        // would (`concerns`), so this one needs no query.
        Ending::Stuck(stuck) => {
            let known = search.findings.iter().any(|(seen, finding)| {
                seen.depth <= at.depth
                    && matches!(finding, Finding::Stuck(other) if *other == stuck)
            });
            if known {
                if let Some(ticket) = ticket {
                    options.solver.release(ticket);
                }
            } else if let Some(finding) = stuck_finding(pool, &path, stuck, options.asker())? {
                search.findings.push((at, finding));
            }
        }
        Ending::Fails(condition, check) => {
            // Where the ds-test flag stays unset, the call succeeded.
            if matches!(check, Check::DsTest) && pool.bool_value(condition) != Some(true) {
                let mut state = path.state.clone();
                let unset = sorted(pool.not(condition));
                state.assume(pool, unset, &[]);
                kept = search.leave(pool, state, at, step);
            }
            let failed = Deferred {
                at,
                node: parent,
                step: Some(Rc::clone(step)),
                args: Rc::from([]),
                path,
                condition,
                check,
                ticket,
            };
            match judge_target(pool, context, search, &failed, defer)? {
                Some(judged) => search.findings.push((at, Finding::Judged(judged))),
                None => search.deferred.push(failed),
            }
        }
    }
    Ok(kept)
}

/// How one target call's paths ended and what became of the states they left, for a
/// `--diagnose` `call` line.
#[derive(Default)]
struct CallTally {
    branches: Branches,
    forks: BTreeMap<(Address, Pc), Fork>,
    passes: usize,
    reverts: usize,
    stuck: BTreeMap<String, usize>,
    fails: usize,
    new: usize,
    seen: BTreeMap<usize, usize>,
    limited: usize,
    unreachable: usize,
    off_chain: usize,
    /// How many of the new and limited states differ in [`State::shape`]: the rest could be
    /// merged with a sibling.
    shapes: usize,
    /// The same without renaming: [`State::literal_shape`].
    literal_shapes: usize,
}

impl CallTally {
    fn ending(&mut self, ending: &Ending) {
        match ending {
            Ending::Passes => self.passes += 1,
            Ending::Reverts => self.reverts += 1,
            Ending::AssumedAway => *self.stuck.entry(String::from("AssumedAway")).or_insert(0) += 1,
            // A loop bound by its loop head, which tells the loops apart.
            Ending::Stuck(Stuck {
                pc,
                reason: StuckReason::LoopBound,
            }) => {
                *self
                    .stuck
                    .entry(format!("LoopBound@{}", pc.get()))
                    .or_insert(0) += 1;
            }
            Ending::Stuck(stuck) => {
                *self.stuck.entry(format!("{:?}", stuck.reason)).or_insert(0) += 1;
            }
            Ending::Fails(_, _) => self.fails += 1,
        }
    }

    fn kept(&mut self, kept: Option<Keep>) {
        match kept {
            Some(Keep::New) => self.new += 1,
            Some(Keep::Seen(node)) => *self.seen.entry(node).or_insert(0) += 1,
            Some(Keep::Limited) => self.limited += 1,
            Some(Keep::Unreachable) => self.unreachable += 1,
            Some(Keep::OffChain) => self.off_chain += 1,
            None => {}
        }
    }

    /// One call's outcomes, for `-vvv`.
    fn line(&self, step: &Step) -> String {
        let mut line = format!(
            "{}: {} passed, {} reverted",
            step.name(),
            self.passes,
            self.reverts
        );
        if self.fails > 0 {
            let _ = write!(line, ", {} failed", self.fails);
        }
        for (reason, count) in &self.stuck {
            let _ = write!(line, ", {count} {reason}");
        }
        let seen: usize = self.seen.values().sum();
        let _ = write!(line, "; {} new, {seen} seen", self.new);
        if self.limited > 0 {
            let _ = write!(line, ", {} past the state limit", self.limited);
        }
        if self.unreachable > 0 {
            let _ = write!(line, ", {} unreachable", self.unreachable);
        }
        line
    }

    fn diagnose(&self, depth: usize, parent: usize, step: &Step, explore_ms: u128) {
        if !diagnose::enabled() {
            return;
        }
        let (stuck, seen) = (counts(&self.stuck), counts(&self.seen));
        let forks = self
            .forks
            .iter()
            .map(|((account, pc), fork)| {
                format!(
                    "{account}@{}:{}/{}/{}/{}/{}/{}",
                    pc.get(),
                    fork.both,
                    fork.branches.feasible,
                    fork.branches.infeasible,
                    fork.branches.inconclusive,
                    fork.branches.stage2.exact,
                    fork.branches.stage2.exact_unsat
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let stage2 = &self.branches.stage2;
        let stage2 = format!(
            "{}/{}/{}/{}",
            stage2.enumerated, stage2.exact, stage2.exact_unsat, stage2.exact_sat
        );
        let fields: [&dyn std::fmt::Display; 21] = [
            &depth,
            &parent,
            &step.name(),
            &explore_ms,
            &self.passes,
            &self.reverts,
            &self.fails,
            &stuck,
            &self.new,
            &self.seen.values().sum::<usize>(),
            &seen,
            &self.limited,
            &self.unreachable,
            &self.branches.feasible,
            &self.branches.infeasible,
            &self.branches.inconclusive,
            &forks,
            &self.shapes,
            &self.literal_shapes,
            &stage2,
            &self.off_chain,
        ];
        diagnose::event("call", &fields);
    }
}

/// How many paths of a step [`grown`] asks about at most.
const WAYS: usize = 16;

/// The nodes at `depth` a growing round of a hunt extends, `round.states` in all, or `None` for
/// every one: from each sequence, the first of [`Search::growing`]'s steps that some input
/// reaches, its reachable paths merged. Such a round keeps the states of all paths unasked, as
/// it goes on from one: of 1,154 queries in 100 s, 932 were of paths no input reaches.
fn grown(
    pool: &mut ExprPool,
    search: &mut Search,
    options: &Options,
    round: &super::hunt::Round,
    depth: usize,
) -> Result<Option<BTreeSet<usize>>, SolverError> {
    let Some(orders) = search.growing(depth, round.states, round.before, &options.offered) else {
        return Ok(None);
    };
    let each = round.states.div_ceil(orders.len());
    let mut chosen = BTreeSet::new();
    for order in orders {
        let mut left = each;
        for (step, mut nodes) in order {
            if left == 0 || round.over() {
                break;
            }
            nodes.truncate(WAYS);
            let Some(node) = joined(pool, search, options, &nodes)? else {
                continue;
            };
            if options.verbosity >= 2
                && let Some(kept) = search.nodes.get(node)
            {
                let calls: Vec<String> = (search.ran(kept).functions.iter())
                    .map(|(function, size)| format!("{function} ({size} bytes)"))
                    .collect();
                progress::event(&format!(
                    "depth {depth}: goes on from {}",
                    calls.join(" > ")
                ));
            }
            options.offered.follow(step);
            chosen.insert(node);
            left -= 1;
        }
    }
    Ok(Some(chosen))
}

/// The first of `nodes`, one step's, that some input reaches, with the others its state merges
/// with merged into it; `None` if no input reaches any. A query that runs out counts as reached,
/// as elsewhere, if no other is.
fn joined(
    pool: &mut ExprPool,
    search: &mut Search,
    options: &Options,
    nodes: &[usize],
) -> Result<Option<usize>, SolverError> {
    let reached = pool.bool_const(true);
    let mut asked = Vec::new();
    for &index in nodes {
        let Some(node) = search.nodes.get(index) else {
            continue;
        };
        let path = Path {
            outcome: ouroboros_evm::Outcome::Halted(Halt::Stop),
            state: node.state.clone(),
            logs: Vec::new(),
            trail: None,
            access: None,
            wraps: Default::default(),
        };
        // The answer is taken by the `decide` below, so the ticket is never given up.
        prefetch(pool, &path, reached, options.asker());
        asked.push((index, path));
    }
    let (mut known, mut unknown) = (Vec::new(), None);
    for (index, path) in asked {
        match decide(pool, &path, reached, None, options.asker())? {
            Decision::Holds => {}
            Decision::Fails {
                model,
                abstracted: None,
                rival: _,
            } => {
                let mut state = path.state;
                state.set_witness(model);
                known.push((state, index));
            }
            Decision::Fails {
                model: _,
                abstracted: Some(_),
                rival: _,
            }
            | Decision::Unknown {
                reason: _,
                query: _,
            } => unknown = unknown.or(Some(index)),
        }
    }
    let merged = merge_siblings(pool, known, search.branch_budget);
    let Some((state, from)) = merged.into_iter().next() else {
        return Ok(unknown);
    };
    let first = from.first().copied();
    if let Some(node) = first.and_then(|first| search.nodes.get_mut(first)) {
        node.state = state;
    }
    Ok(first)
}

/// Whether `state`'s witness satisfies every one of its constraints with the real hash
/// functions.
fn reachable(pool: &mut ExprPool, state: &State) -> bool {
    let mut all = pool.bool_const(true);
    for &constraint in state.constraints() {
        all = sorted(pool.and(all, constraint));
    }
    state
        .witness()
        .and_then(|witness| real_witness(pool, witness, all))
        .is_some()
}

/// `states`, one target call's, with each group of reachable ones that are
/// [`State::mergeable`] merged into one, in the order of each group's first state. Then a
/// group whose every state is a [`State::instance_of`] another group's first state joins
/// that group, which keeps its first state's expressions. A state not known reachable
/// stays on its own, as without merging, so a merged state's witness always satisfies it.
/// Each merged state comes with the `T`s of the states it was merged from.
fn merge_siblings<T>(
    pool: &mut ExprPool,
    states: Vec<(State, T)>,
    budget: Budget,
) -> Vec<(State, Vec<T>)> {
    let mut groups: Vec<(State, Vec<State>, bool)> = Vec::new();
    let mut payloads: Vec<Vec<T>> = Vec::new();
    let mut buckets: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for (state, payload) in states {
        let known = reachable(pool, &state);
        if known {
            let fingerprint = state.literal_shape().fingerprint();
            let bucket = buckets.entry(fingerprint).or_default();
            let found = bucket.iter().copied().find(|&group| {
                groups
                    .get(group)
                    .is_some_and(|(first, _, _)| first.mergeable(&state))
            });
            if let Some(group) = found
                && let (Some((_, others, _)), Some(merged)) =
                    (groups.get_mut(group), payloads.get_mut(group))
            {
                others.push(state);
                merged.push(payload);
                continue;
            }
            bucket.push(groups.len());
        }
        groups.push((state, Vec::new(), known));
        payloads.push(vec![payload]);
    }
    let mut index = 0;
    while index < groups.len() {
        match general_group(pool, &groups, index, budget) {
            Some(other) => {
                let (first, members, _) = groups.remove(index);
                let payload = payloads.remove(index);
                let other = if other > index { other - 1 } else { other };
                if let (Some((_, others, _)), Some(merged)) =
                    (groups.get_mut(other), payloads.get_mut(other))
                {
                    others.push(first);
                    others.extend(members);
                    merged.extend(payload);
                }
            }
            None => index += 1,
        }
    }
    #[expect(
        clippy::expect_used,
        reason = "the disjunction of boolean constraints is well sorted"
    )]
    groups
        .into_iter()
        .zip(payloads)
        .map(|((first, others, _), payload)| {
            (
                first.merged(pool, &others).expect("boolean constraints"),
                payload,
            )
        })
        .collect()
}

/// The first other group, among `groups` of reachable siblings, whose first state every
/// state of the group at `index` is a [`State::instance_of`].
fn general_group(
    pool: &mut ExprPool,
    groups: &[(State, Vec<State>, bool)],
    index: usize,
    budget: Budget,
) -> Option<usize> {
    let (first, members, known) = groups.get(index)?;
    if !known {
        return None;
    }
    groups
        .iter()
        .enumerate()
        .find(|&(other, (general, _, known))| {
            other != index && *known && std::iter::once(first).chain(members).all(|state| {
                #[expect(
                    clippy::expect_used,
                    reason = "a constant of a variable's sort keeps every expression well sorted"
                )]
                state
                    .instance_of(pool, general, budget)
                    .expect("pinning keeps sorts")
            })
        })
        .map(|(other, _)| other)
}

/// How many of `shapes` differ from every other.
fn distinct(shapes: &[State]) -> usize {
    let mut buckets: BTreeMap<u64, Vec<&State>> = BTreeMap::new();
    for shape in shapes {
        let bucket = buckets.entry(shape.fingerprint()).or_default();
        if !bucket.iter().any(|other| other.same_as(shape)) {
            bucket.push(shape);
        }
    }
    buckets.values().map(Vec::len).sum()
}

/// Where `node` comes in the order states are extended in, the least first. Without a
/// data flow, the states with the fewest variables come first; with one, the states that
/// scored on its parts, in the order value drained, novelty, distance, reads of writes.
/// Then the deepest, so that a chain of calls is followed to its end, then by content, and only for states whose contents hash the same, the state kept
/// first.
fn rank(
    search: &Search,
    dataflow: Option<Dataflow>,
    index: usize,
    node: &Kept,
) -> (usize, usize, usize, usize, usize, u64, usize) {
    let deepest = usize::MAX - node.depth;
    let Some(dataflow) = dataflow else {
        return (0, 0, 0, node.degree, deepest, node.content, index);
    };
    let raw = if dataflow.raw { search.raw(node) } else { 0 };
    (
        usize::from(dataflow.value && node.drained == 0),
        usize::from(dataflow.novelty && node.novelty == 0),
        usize::from(dataflow.distance && node.closer == 0),
        usize::MAX - raw,
        deepest,
        node.content,
        index,
    )
}

/// Records, for `--diagnose`, why the state kept as `node` ranks as it does under
/// `--dataflow`: a `flow` line.
fn record_flow(node: usize, flow: &Flow) {
    let named = |set: &BTreeSet<(Address, Pc, bool)>| {
        set.iter()
            .map(|(account, pc, side)| format!("{account}@{}:{}", pc.get(), u8::from(*side)))
            .collect::<Vec<_>>()
            .join(",")
    };
    let fields: [&dyn std::fmt::Display; 3] = [&node, &named(&flow.novel), &named(&flow.closer)];
    diagnose::event("flow", &fields);
}

/// Records, for `--diagnose`, the storage a target call's paths read and wrote, by
/// [`SlotClass`], and the sides of `JUMPI`s they took: an `access` line.
fn record_access(pool: &ExprPool, paths: &[Path], depth: usize, parent: usize, step: &Step) {
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    let mut sides = BTreeSet::new();
    for access in paths.iter().filter_map(|path| path.access.as_ref()) {
        reads.extend(access.reads.iter().map(|&slot| slots::class(pool, slot)));
        writes.extend(access.writes.iter().map(|&slot| slots::class(pool, slot)));
        sides.extend(
            access
                .branches
                .iter()
                .map(|branch| (branch.account, branch.pc, branch.jumped)),
        );
    }
    let named = |set: &BTreeSet<(Address, SlotClass)>| {
        set.iter()
            .map(|(account, class)| format!("{account}:{class}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let sides = sides
        .iter()
        .map(|(account, pc, jumped)| {
            let side = if *jumped { "J" } else { "F" };
            format!("{account}@{}:{side}", pc.get())
        })
        .collect::<Vec<_>>()
        .join(",");
    let fields: [&dyn std::fmt::Display; 6] = [
        &depth,
        &parent,
        &step.name(),
        &named(&reads),
        &named(&writes),
        &sides,
    ];
    diagnose::event("access", &fields);
}

/// `keyxcount` for each entry, comma-separated.
fn counts<K: std::fmt::Display>(map: &BTreeMap<K, usize>) -> String {
    map.iter()
        .map(|(key, count)| format!("{key}x{count}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// A failing path whose judgment early exit leaves to the solver until its level is
/// checked whole.
struct Deferred {
    at: At,
    /// For a target call, the node it started from; for an invariant or afterInvariant,
    /// the node it ran on.
    node: usize,
    /// The target call, `None` for an invariant or afterInvariant.
    step: Option<Rc<Step>>,
    /// An invariant's arguments, empty for a target call.
    args: Rc<[Arg]>,
    path: Path,
    condition: ExprId,
    check: Check,
    /// The prefetched query that judges it, if it needs one and there are workers.
    ticket: Option<Ticket>,
}

/// Judges a failing target call, by its witness alone when `by_witness`: `None` then if
/// the witness doesn't show the failure.
fn judge_target(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &Search,
    failed: &Deferred,
    by_witness: bool,
) -> Result<Option<Judged>, SolverError> {
    let options = context.options;
    let Some(step) = &failed.step else {
        unreachable!("a target call's failure has its step")
    };
    let mut steps = search.sequence(failed.node);
    steps.push(step);
    let path = &failed.path;
    let mut made_after = search.made_after(failed.node);
    made_after.push(path.state.created().len());
    let counterexample = |pool: &ExprPool, model: &Model| {
        // forge reports a failure inside a target call on its own.
        let shown = format!(
            "in target call {}.{} at depth {}, not in an invariant",
            step.contract,
            step.function.signature(),
            failed.at.depth
        );
        shown_sequence(pool, model, (&steps, &made_after), ("failed", shown), path)
    };
    let replay = |pool: &ExprPool, model: &Model| {
        let calls = replay_calls(pool, model, &steps);
        let mut inputs = replay_inputs(
            pool,
            model,
            path,
            context.artifact,
            context.index,
            &options.env,
            calls,
        );
        super::configure_replay(&mut inputs, context.artifact, context.index, options)
            .map_err(replay::Disagreement::Setup)?;
        super::replay(options, inputs, super::failure(pool, model, &failed.check))
    };
    Ok(if by_witness {
        judge_by_witness(
            pool,
            path,
            (failed.condition, options.verbosity, options.fork.as_deref()),
            counterexample,
            replay,
        )
    } else {
        Some(judge(
            pool,
            path,
            failed.condition,
            options,
            counterexample,
            replay,
        )?)
    })
}

/// Judges a failing call of the test contract's `function`, by its witness alone when
/// `by_witness`: `None` then if the witness doesn't show the failure.
fn judge_check(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &Search,
    (function, options): (&Function, &Options),
    failed: &Deferred,
    by_witness: bool,
) -> Result<Option<Judged>, SolverError> {
    let steps = search.sequence(failed.node);
    let made_after = search.made_after(failed.node);
    let path = &failed.path;
    let counterexample = |pool: &ExprPool, model: &Model| {
        let args: Vec<String> = failed
            .args
            .iter()
            .map(|arg| abi::show(pool, model, arg))
            .collect();
        let mut call = format!("{}({})", function.name, args.join(", "));
        // afterInvariant runs on states exactly the depth of calls reach, which may be
        // reached first in fewer: forge would show the longer sequence.
        if steps.len() < failed.at.depth {
            call = format!(
                "{call}, on a state that {} calls also reach",
                failed.at.depth
            );
        }
        shown_sequence(pool, model, (&steps, &made_after), ("then", call), path)
    };
    let replay = |pool: &ExprPool, model: &Model| {
        let mut calls = replay_calls(pool, model, &steps);
        calls.push(replay::Call::test(abi::concrete_calldata(
            pool,
            model,
            function,
            &failed.args,
        )));
        let mut inputs = replay_inputs(
            pool,
            model,
            path,
            context.artifact,
            context.index,
            &options.env,
            calls,
        );
        super::configure_replay(&mut inputs, context.artifact, context.index, options)
            .map_err(replay::Disagreement::Setup)?;
        super::replay(options, inputs, super::failure(pool, model, &failed.check))
    };
    Ok(if by_witness {
        judge_by_witness(
            pool,
            path,
            (failed.condition, options.verbosity, options.fork.as_deref()),
            counterexample,
            replay,
        )
    } else {
        Some(judge(
            pool,
            path,
            failed.condition,
            options,
            counterexample,
            replay,
        )?)
    })
}

/// One invariant's verdict from what was found at its depth or shallower, and the limits
/// other than loops it held within. For a FAIL or MISMATCH whose model a rival
/// gave, that rival goes in `model_from`.
fn verdict<'a>(
    findings: impl Iterator<Item = &'a Finding>,
    passes: usize,
    unreached: Option<Verdict>,
    limits: impl Iterator<Item = Limit>,
    model_from: &mut Option<SolverKind>,
) -> Verdict {
    let (mut mismatch, mut unknown) = (None, None);
    let mut stuck = Vec::new();
    let mut bounded = BTreeSet::new();
    for finding in findings {
        match finding {
            Finding::Judged(Judged::Fail(verdict, rival)) => {
                *model_from = *rival;
                return verdict.clone();
            }
            Finding::Judged(Judged::Mismatch(verdict, rival)) => {
                mismatch.get_or_insert_with(|| (verdict.clone(), *rival));
            }
            Finding::Judged(Judged::Unknown(verdict)) => {
                unknown.get_or_insert_with(|| verdict.clone());
            }
            Finding::Judged(Judged::Holds) => {}
            Finding::Stuck(at) => stuck.push(at.clone()),
            Finding::Bounded(pc) => {
                bounded.insert(*pc);
            }
        }
    }
    if let Some((mismatch, rival)) = mismatch {
        *model_from = rival;
        mismatch
    } else if let Some(unknown) = unknown {
        unknown
    } else if !stuck.is_empty() {
        Verdict::Stuck(stuck)
    } else {
        let limits = ordered(bounded.into_iter().map(Limit::Loop).chain(limits));
        let cut = limits
            .iter()
            .any(|limit| matches!(limit, Limit::Loop(_) | Limit::HarnessReentry(_)));
        // A passing path the branch checker couldn't rule out may still be one no input
        // reaches. A cut loop or harness re-entry bounds the verdict whatever the paths did.
        if let Some(verdict) = unreached
            && !cut
        {
            return super::limited(verdict, limits);
        }
        if limits.is_empty() {
            Verdict::Pass { paths: passes }
        } else {
            Verdict::Bounded {
                paths: passes,
                limits,
            }
        }
    }
}

/// The verdict when no input reaches a passing path of the invariant: REVERT_ALL if one
/// reaches a reverting path, VACUOUS if none reaches any, or UNKNOWN. `None` when a passing
/// path is reached.
fn unreached(
    pool: &mut ExprPool,
    tally: &mut Tally,
    solver: super::Asker<'_>,
) -> Result<Option<Verdict>, SolverError> {
    let verdict = match std::mem::take(&mut tally.passing).any(pool, solver)? {
        Reach::Yes => return Ok(None),
        Reach::Unknown(verdict) => verdict,
        Reach::No => match std::mem::take(&mut tally.reverting).any(pool, solver)? {
            Reach::Yes => Verdict::RevertAll { limits: Vec::new() },
            Reach::No => Verdict::Vacuous { limits: Vec::new() },
            Reach::Unknown(verdict) => verdict,
        },
    };
    Ok(Some(verdict))
}

/// Runs every invariant of the test contract `artifact` from `starts`, the deployment and
/// setUp's outcome.
pub(super) fn run_invariants(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &Artifact,
    options: &Options,
    starts: &Result<(Address, Vec<State>, Vec<Limit>), String>,
) -> Result<Vec<TestResult>, SolverError> {
    let chimera = options.chimera.as_ref();
    // In Chimera mode a tester's invariants are target functions, as in Echidna's
    // assertion mode.
    let invariants: Vec<&Function> = artifact
        .abi
        .functions()
        .filter(|f| chimera.is_none() && is_invariant(f) && options.selects(f))
        .collect();
    let targets: Vec<&Function> = chimera
        .map_or_default(|chimera| chimera_targets(artifact, chimera))
        .into_iter()
        .filter(|f| options.selects(f))
        .collect();
    let profit_function = Function::parse("profit()").ok();
    let profit = test_options(artifact, options, "setUp()")
        .is_ok_and(|options| options.profit)
        .then_some(profit_function.as_ref())
        .flatten()
        .filter(|f| options.selects(f));
    if invariants.is_empty() && targets.is_empty() && profit.is_none() {
        return Ok(Vec::new());
    }
    progress::test(if chimera.is_some() {
        "targets"
    } else {
        "invariants"
    });
    // The invariants share their queries, so they share what the solvers learn too.
    options
        .solver
        .begin(&format!("{}::invariants", artifact.name));
    let error = |signature: String, reason: String| TestResult {
        signature,
        verdict: Verdict::Error(reason),
        states: Vec::new(),
        reverted_on: 0,
        assumed_away_on: 0,
        partial_depth: None,
        first_to_finish: false,
        model_from: None,
        default_senders: false,
        uncapped: None,
        repro: None,
    };
    let all_errors = |reason: &str| {
        invariants
            .iter()
            .chain(&targets)
            .chain(&profit)
            .map(|function| error(function.signature(), reason.to_owned()))
            .collect()
    };
    if let Some(chimera) = chimera
        && chimera.tester != TEST_CONTRACT
    {
        return Ok(all_errors(&format!(
            "Chimera mode deploys the tester at forge's test-contract address {TEST_CONTRACT}, \
             but the settings put it at {}",
            chimera.tester
        )));
    }
    // Each check's kind and options, if it can run: forge's invariants, or in Chimera mode
    // each target function, whose calls must not fail.
    let checked: Vec<(&Function, Kind, Result<Options, String>)> = invariants
        .iter()
        .map(|&function| {
            let options =
                test_options(artifact, options, &function.signature()).and_then(|options| {
                    abi::calldata(pool, function, &options.lengths)
                        .map(|_| options)
                        .map_err(|error| error.to_string())
                });
            (function, Kind::Invariant, options)
        })
        .chain(targets.iter().map(|&function| {
            let kind = Kind::Assertions(function.selector().0);
            (
                function,
                kind,
                test_options(artifact, options, &function.signature()),
            )
        }))
        .chain(profit.map(|function| {
            (
                function,
                Kind::Profit,
                test_options(artifact, options, "setUp()"),
            )
        }))
        .collect();
    let contract = test_options(artifact, options, "setUp()");
    let (states, set_up_limits, contract) = match (starts, contract) {
        (Ok((_, states, limits)), Ok(contract)) => (states, limits, contract),
        (Err(reason), _) => return Ok(all_errors(reason)),
        (Ok(_), Err(reason)) => return Ok(all_errors(&reason)),
    };
    let runnable = checked
        .iter()
        .filter_map(|(_, _, options)| options.as_ref().ok());
    let explored_options = Options {
        invariant_depth: runnable
            .clone()
            .map(|options| options.invariant_depth)
            .max()
            .unwrap_or(0),
        invariant_max_states: runnable
            .map(|options| options.invariant_max_states)
            .max()
            .unwrap_or(0),
        ..contract.clone()
    };
    let (filters, getter_limits) = if let Some(chimera) = chimera {
        (chimera_filters(artifact, chimera), Vec::new())
    } else {
        let host = &Artifacts::new(index, &contract.solver, &contract.lengths, &contract.env)
            .with_fork(contract.fork.as_ref());
        match filters(pool, states, artifact, &explored_options, host) {
            Ok(read) => read,
            Err(reason) => return Ok(all_errors(&reason)),
        }
    };
    let loaded = with_named_fork_accounts(states, &filters, contract.fork.as_deref());
    let states = loaded.as_ref().unwrap_or(states);
    let recovered = match harness::recovered(
        index,
        states.iter().flat_map(State::accounts),
        &filters,
        &contract,
    ) {
        Ok(recovered) => recovered,
        Err(reason) => return Ok(all_errors(&reason)),
    };
    let index = recovered.as_ref().unwrap_or(index);
    let host = &Artifacts::new(index, &contract.solver, &contract.lengths, &contract.env)
        .with_fork(contract.fork.as_ref())
        .with_harness(TEST_CONTRACT, artifact)
        .with_inner(states, TEST_CONTRACT, &explored_options);
    let context = Context {
        artifact,
        index,
        options: &explored_options,
        host,
    };
    host.draw_addresses(sender_pool(&filters));
    let default_senders = chimera.is_none() && default_senders(&filters);
    let uncapped = chimera
        .map(Chimera::delays)
        .or(options.delays)
        .map(|max| (max.time, max.blocks));
    let mut search = match start(pool, &context, states, &filters) {
        Ok(search) => search,
        Err(reason) => return Ok(all_errors(&reason)),
    };
    search
        .limits
        .extend(getter_limits.into_iter().map(|limit| (0, limit)));
    let after_invariant = artifact
        .abi
        .function("afterInvariant")
        .and_then(|overloads| overloads.first());
    let mut after = Tally::default();
    let mut checks: Vec<Result<Checked<'_>, (String, String)>> = checked
        .into_iter()
        .map(|(function, kind, options)| match options {
            Ok(options) => Ok(Checked {
                function,
                kind,
                options,
                tally: Tally::default(),
                failed_at: None,
                unchecked_from: 0,
                error: None,
                attackers: Vec::new(),
                best: None,
            }),
            Err(reason) => Err((function.signature(), reason)),
        })
        .collect();
    let attackers = profit_attackers(&filters);
    for check in checks.iter_mut().flatten() {
        if check.kind == Kind::Profit {
            check.attackers.clone_from(&attackers);
        }
    }
    // Each level is checked before the next is built, as halmos, Echidna and Medusa check
    // after every call, so a confirmed failure ends its invariant's search at the
    // shallowest level that shows it. Under early exit, each target call's new states are
    // checked as soon as they are kept, and a level stops being built once no invariant
    // needs it: an invariant without early exit still sees every level whole.
    let early_exit = checks
        .iter()
        .flatten()
        .any(|check| check.options.early_exit);
    let fastest = checks
        .iter()
        .flatten()
        .any(|check| check.options.early_exit_fastest);
    let mut after_done = BTreeSet::new();
    let mut partial = None;
    let max_depth = explored_options.invariant_depth;
    // Breadth first, each level is built whole from the one before. With
    // `--concrete-first`, one state at a time is extended instead: of those not yet
    // extended, the one of the fewest variables, then the deepest, then by content.
    // Concrete states are thus followed to every depth before any state with more
    // variables is extended, and every state is extended in the end, so the states
    // reached are the same. Each extension's states are one level deeper, which is
    // checked right after. `--dataflow` extends one state at a time too, ranked by what
    // its call did: see [`rank`].
    let mut last = None;
    loop {
        let (level, only) = match last {
            None => (0, None),
            Some(_) if explored_options.concrete_first || explored_options.dataflow.is_some() => {
                search.commit();
                let next = search
                    .nodes
                    .iter()
                    .enumerate()
                    .filter(|(_, node)| {
                        !node.extended
                            && node.depth < max_depth
                            && checks
                                .iter()
                                .flatten()
                                .any(|check| check.needs(node.depth + 1))
                    })
                    .min_by_key(|&(index, node)| {
                        rank(&search, explored_options.dataflow, index, node)
                    });
                match next {
                    Some((index, node)) => (node.depth + 1, Some(index)),
                    None => break,
                }
            }
            Some(level) => (level + 1, None),
        };
        last = Some(level);
        if level > max_depth || !needed(&checks, level) {
            break;
        }
        let level_started = Instant::now();
        if level > 0 {
            let defer = early_exit && shared_deferred(&checks, level);
            let mut batch = |pool: &mut ExprPool, search: &mut Search| {
                if !early_exit {
                    return Ok(true);
                }
                check_level(
                    pool,
                    &context,
                    search,
                    after_invariant,
                    level,
                    true,
                    &mut checks,
                    (&mut after, &mut after_done),
                )?;
                if fastest {
                    let lists = Lists {
                        search: &mut *search,
                        after: &mut after,
                        checks: &mut checks,
                    };
                    judge_answered(pool, &context, after_invariant, level, lists, false)?;
                }
                Ok(needed(&checks, level))
            };
            // A level that can't be built leaves an ERROR only to the invariants that
            // need it: the others' searches are complete, or ended in a confirmed failure.
            match extend(
                pool,
                &context,
                &mut search,
                &filters,
                (level, only),
                defer,
                &mut batch,
            )? {
                Ok(true) => {}
                Ok(false) => {
                    partial = Some(level);
                    // A hunt's round out of time here has failing paths of its own to judge.
                    if explored_options.round.is_some() && needed(&checks, level) {
                        judge_deferred(
                            pool,
                            &context,
                            &mut search,
                            after_invariant,
                            level,
                            &mut checks,
                            &mut after,
                        )?;
                        check_level(
                            pool,
                            &context,
                            &search,
                            after_invariant,
                            level,
                            false,
                            &mut checks,
                            (&mut after, &mut after_done),
                        )?;
                    }
                    break;
                }
                Err(reason) => {
                    for check in checks.iter_mut().flatten() {
                        if check.needs(level) {
                            check.error = Some(reason.clone());
                        }
                    }
                    break;
                }
            }
        }
        judge_deferred(
            pool,
            &context,
            &mut search,
            after_invariant,
            level,
            &mut checks,
            &mut after,
        )?;
        check_level(
            pool,
            &context,
            &search,
            after_invariant,
            level,
            false,
            &mut checks,
            (&mut after, &mut after_done),
        )?;
        if level > 0 && only.is_none() && explored_options.verbosity >= 1 {
            let at_level = || search.nodes.iter().filter(|node| node.depth == level);
            let reverted = at_level()
                .filter(|node| node.step.as_ref().is_some_and(|step| step.reverts))
                .count();
            progress::event(&format!(
                "depth {level}/{max_depth}: {} new states ({reverted} after a revert), {} in all, \
                 in {:.1} s",
                at_level().count(),
                search.nodes.len(),
                level_started.elapsed().as_secs_f64()
            ));
        }
        // A confirmed failure leaves the queries after it unasked.
        context.options.solver.discard_prefetched();
    }
    diagnose::cost_end();
    let failed = checks
        .iter()
        .flatten()
        .any(|check| check.failed_at.is_some());
    if explored_options.round.is_some() && failed {
        // The round ended there, so the others were searched no deeper.
        search.limits.push((0, Limit::Hunt));
    }
    let mut results = Vec::new();
    for check in checks {
        let Checked {
            function,
            kind,
            options,
            mut tally,
            failed_at,
            unchecked_from: _,
            error: failed_search,
            attackers: _,
            best: _,
        } = match check {
            Ok(check) => check,
            Err((signature, reason)) => {
                results.push(error(signature, reason));
                continue;
            }
        };
        if let Some(reason) = failed_search {
            results.push(error(function.signature(), reason));
            continue;
        }
        let signature = function.signature();
        // A failed invariant's verdict rests on the levels searched until it failed; a
        // deeper level's findings, a reached state limit among them, can't change it.
        let depth = failed_at.unwrap_or(options.invariant_depth);
        // A target function's calls are the search's own, which needn't pass anywhere.
        let (unreached, passes) = if let Kind::Assertions(selector) = kind {
            let passes = search.target_passes.get(&selector).copied();
            (None, passes.unwrap_or(0))
        } else if kind == Kind::Profit || failed_at.is_some() {
            (None, tally.passes)
        } else {
            (unreached(pool, &mut tally, options.asker())?, tally.passes)
        };
        let found = search
            .findings
            .iter()
            .chain(&tally.findings)
            .filter(|item| item.0.depth <= depth && concerns(kind, item, depth))
            .chain(
                after
                    .findings
                    .iter()
                    .filter(|item| item.0.depth == depth && kind != Kind::Profit),
            )
            .map(|(_, finding)| finding);
        let states: Vec<usize> = (0..=depth)
            .map(|at| search.nodes.iter().filter(|node| node.depth == at).count())
            .collect();
        // Closed only by a level the search explored and found nothing new at: then longer
        // sequences reach no state not already checked. States left at `depth` show
        // nothing about the next level, even if it would have been empty.
        // A level early exit left partly built shows nothing either way. It comes with a
        // FAIL, which ignores the depth limit this decides, or is one a hunt's round ended
        // in, which leaves [`Limit::Hunt`].
        let partial_depth = partial.filter(|&level| failed_at == Some(level));
        let closed = states
            .iter()
            .enumerate()
            .skip(1)
            .any(|(level, &count)| count == 0 && partial_depth != Some(level));
        let limits = set_up_limits
            .iter()
            .cloned()
            .chain(
                search
                    .limits
                    .iter()
                    .filter(|(at, _)| *at <= depth)
                    .map(|(_, limit)| limit.clone()),
            )
            .chain(
                tally
                    .limits
                    .iter()
                    .filter(|(at, _)| *at <= depth)
                    .chain(
                        after
                            .limits
                            .iter()
                            .filter(|(at, _)| *at == depth && kind != Kind::Profit),
                    )
                    .map(|(_, limit)| limit.clone()),
            )
            .chain((!closed).then_some(Limit::Depth(depth)));
        let mut model_from = None;
        let verdict = verdict(found, passes, unreached, limits, &mut model_from);
        // A run that gets every answer judges them in search order, and a PASS, BOUNDED or
        // STUCK needs every answer.
        let first_to_finish = (options.early_exit_fastest
            && matches!(
                verdict,
                Verdict::Fail { .. } | Verdict::ReplayMismatch { .. } | Verdict::Unknown { .. }
            ))
            || (options.solver.races_fastest() && may_differ(&verdict));
        results.push(TestResult {
            signature,
            verdict,
            states,
            reverted_on: tally.reverted_on,
            assumed_away_on: tally.assumed_away_on,
            partial_depth,
            first_to_finish,
            model_from,
            default_senders,
            uncapped,
            repro: None,
        });
    }
    context.options.solver.discard_prefetched();
    if super::corpus::enabled() {
        record_corpus(pool, &artifact.name, &search);
    }
    Ok(results)
}

/// Records, for `--corpus`, the sequence each kept state's witness gives.
fn record_corpus(pool: &ExprPool, contract: &str, search: &Search) {
    let mut entries = Vec::new();
    let mut unwitnessed = 0;
    for (node, kept) in search.nodes.iter().enumerate() {
        if kept.depth == 0 {
            continue;
        }
        let Some(witness) = kept.state.witness() else {
            unwitnessed += 1;
            continue;
        };
        let calls = search
            .sequence(node)
            .into_iter()
            .map(|step| super::corpus::Call {
                call: replay_call(pool, witness, step),
                abi: step.raw.is_none().then(|| {
                    (
                        step.function.signature(),
                        step.args
                            .iter()
                            .map(|arg| abi::show(pool, witness, arg))
                            .collect(),
                    )
                }),
            })
            .collect();
        entries.push(super::corpus::Entry {
            state: node,
            worker: None,
            parent: kept.parent,
            depth: kept.depth,
            calls,
            made: None,
        });
    }
    super::corpus::record(contract, entries, unwitnessed);
}

/// An invariant, or a Chimera target function, checked level by level.
struct Checked<'a> {
    function: &'a Function,
    kind: Kind,
    options: Options,
    tally: Tally,
    /// The level at which a confirmed failure closed it.
    failed_at: Option<usize>,
    /// The index of the first node it hasn't been checked on.
    unchecked_from: usize,
    /// Why a level it needs couldn't be built.
    error: Option<String>,
    /// For `profit()`, whose native balances it sums.
    attackers: Vec<Address>,
    /// Under `--profit-max`, the best gain `profit()` has replayed so far.
    best: Option<U512>,
}

/// What fails a check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// A forge invariant: a failing call of it, or any target call failing, as in forge.
    Invariant,
    /// A Chimera tester's target function, by its selector: a call of it failing, as an
    /// assertion test of Echidna's and Medusa's assertion modes.
    Assertions([u8; 4]),
    /// `profit()`: the attackers holding more native value than at the start, by more than
    /// the threshold.
    Profit,
}

/// Whether what the search found at `at` bears on a check of `kind` that runs `last`
/// levels deep. A target call's failure bears on forge's invariants and on the target
/// function's own check. Its stuck paths and cut loops leave the states after it unsearched,
/// so they bear on every check that sees those states: the invariants, which check them,
/// and, short of the last level, every target function, which deeper calls would make.
fn concerns(kind: Kind, (at, finding): &(At, Finding), last: usize) -> bool {
    let Some(target) = at.target else {
        return true;
    };
    let judged = matches!(finding, Finding::Judged(_));
    match kind {
        Kind::Invariant => true,
        Kind::Assertions(selector) => selector == target || (!judged && at.depth < last),
        // A target call's failure isn't a gain; where it got stuck, states went unchecked.
        Kind::Profit => !judged,
    }
}

impl Checked<'_> {
    /// Whether the invariant is still checked at `level`: it runs that deep and hasn't
    /// failed or met an error.
    fn needs(&self, level: usize) -> bool {
        self.failed_at.is_none() && self.error.is_none() && level <= self.options.invariant_depth
    }
}

/// Whether the search goes on to `level` for some invariant. One failure ends a hunt, so none
/// needs its round after that.
fn needed(checks: &[Result<Checked<'_>, (String, String)>], level: usize) -> bool {
    let checks = || checks.iter().flatten();
    let ended = checks().any(|check| check.options.round.is_some() && check.failed_at.is_some());
    !ended && checks().any(|check| check.needs(level))
}

/// Checks the states kept at `level` that each invariant still checked there hasn't been
/// checked on yet, and afterInvariant on the states exactly `level` calls reach that it
/// hasn't run on (`after` holds what it found, `after_done` the levels and nodes it ran
/// on): forge runs it once a run has made all its calls, so only for invariants that
/// many calls deep. With `early`, only the invariants under early exit,
/// while the level is being built: a failing path the witness doesn't show waits for
/// [`judge_deferred`], and afterInvariant's do too while every invariant that needs the
/// level is under early exit.
#[expect(
    clippy::too_many_arguments,
    reason = "the search's parts are borrowed separately while the level is being built"
)]
fn check_level(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &Search,
    after_invariant: Option<&Function>,
    level: usize,
    early: bool,
    checks: &mut [Result<Checked<'_>, (String, String)>],
    (after, after_done): (&mut Tally, &mut BTreeSet<(usize, usize)>),
) -> Result<(), SolverError> {
    if !needed(checks, level) {
        return Ok(());
    }
    let wanted = |check: &Checked<'_>| check.needs(level) && (!early || check.options.early_exit);
    // A target call that failed fails every invariant that runs this deep.
    close_failed(checks, level, &search.findings);
    if let Some(function) = after_invariant
        && checks
            .iter()
            .flatten()
            .any(|check| wanted(check) && check.options.invariant_depth == level)
    {
        let nodes: Vec<usize> = search
            .exactly(level)
            .into_iter()
            .filter(|&node| after_done.insert((level, node)))
            .collect();
        let batch = Batch {
            level,
            nodes,
            defer: early && shared_deferred(checks, level),
        };
        check_calls(
            pool,
            context,
            search,
            (function, context.options),
            batch,
            after,
        )?;
        close_after_failed(checks, level, &after.findings);
    }
    for check in checks.iter_mut().flatten() {
        // A target function is checked by the search's own calls.
        if !wanted(check) || matches!(check.kind, Kind::Assertions(_)) {
            continue;
        }
        if check.kind == Kind::Profit {
            let nodes = (check.unchecked_from..search.nodes.len())
                .filter(|&index| {
                    search
                        .nodes
                        .get(index)
                        .is_some_and(|node| node.depth == level && level > 0)
                })
                .collect();
            let emptied = check_profit(
                pool,
                context,
                search,
                (&check.options, &check.attackers),
                (level, nodes),
                (&mut check.tally, &mut check.best),
            )?;
            check.unchecked_from = search.nodes.len();
            // Under `--profit-max` a FAIL ends the search only once no more can be taken.
            if emptied
                || (!check.options.profit_max && check.tally.findings.iter().any(confirmed_failure))
            {
                check.failed_at = Some(level);
            }
            continue;
        }
        let nodes = (check.unchecked_from..search.nodes.len())
            .filter(|&index| {
                search
                    .nodes
                    .get(index)
                    .is_some_and(|node| node.depth == level)
            })
            .collect();
        let batch = Batch {
            level,
            nodes,
            defer: early,
        };
        check_calls(
            pool,
            context,
            search,
            (check.function, &check.options),
            batch,
            &mut check.tally,
        )?;
        check.unchecked_from = search.nodes.len();
        if check.tally.findings.iter().any(confirmed_failure) {
            check.failed_at = Some(level);
        }
    }
    Ok(())
}

/// Whether the paths every invariant shares, of target calls and afterInvariant, may wait
/// for the solver: only while every invariant that needs `level` is under early exit, so
/// one without it is judged exactly as in a run without the flag.
fn shared_deferred(checks: &[Result<Checked<'_>, (String, String)>], level: usize) -> bool {
    checks
        .iter()
        .flatten()
        .filter(|check| check.needs(level))
        .all(|check| check.options.early_exit)
}

/// Judges with the solver, in check order, the failing paths early exit left at `level`:
/// target calls' first, then afterInvariant's, then each invariant's own, closing what a
/// confirmed failure fails as it goes.
fn judge_deferred(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &mut Search,
    after_invariant: Option<&Function>,
    level: usize,
    checks: &mut [Result<Checked<'_>, (String, String)>],
    after: &mut Tally,
) -> Result<(), SolverError> {
    if checks
        .iter()
        .flatten()
        .any(|check| check.options.early_exit_fastest)
    {
        let lists = Lists {
            search: &mut *search,
            after: &mut *after,
            checks: &mut *checks,
        };
        judge_answered(pool, context, after_invariant, level, lists, true)?;
    }
    for failed in std::mem::take(&mut search.deferred) {
        if !needed(checks, level) {
            return Ok(());
        }
        if let Some(judged) = judge_target(pool, context, search, &failed, false)? {
            search.findings.push((failed.at, Finding::Judged(judged)));
        }
        close_failed(checks, level, &search.findings);
    }
    if let Some(function) = after_invariant {
        for failed in std::mem::take(&mut after.deferred) {
            if !needed(checks, level) {
                return Ok(());
            }
            let checked = (function, context.options);
            if let Some(judged) = judge_check(pool, context, search, checked, &failed, false)? {
                after.findings.push((failed.at, Finding::Judged(judged)));
            }
            close_after_failed(checks, level, &after.findings);
        }
    }
    if !needed(checks, level) {
        return Ok(());
    }
    for check in checks.iter_mut().flatten() {
        for failed in std::mem::take(&mut check.tally.deferred) {
            if !check.needs(level) {
                break;
            }
            let checked = (check.function, &check.options);
            if let Some(judged) = judge_check(pool, context, search, checked, &failed, false)? {
                check
                    .tally
                    .findings
                    .push((failed.at, Finding::Judged(judged)));
            }
            if check.tally.findings.iter().any(confirmed_failure) {
                check.failed_at = Some(level);
            }
        }
    }
    Ok(())
}

/// The failing paths early exit leaves to the solver: target calls', afterInvariant's and
/// each invariant's own, with where their judgments go.
struct Lists<'s, 'c, 'f> {
    search: &'s mut Search,
    after: &'s mut Tally,
    checks: &'c mut [Result<Checked<'f>, (String, String)>],
}

/// Whether the paths every invariant shares are judged as their answers come in: only
/// while every invariant that needs `level` is under `--early-exit-fastest`.
fn shared_fastest(checks: &[Result<Checked<'_>, (String, String)>], level: usize) -> bool {
    checks
        .iter()
        .flatten()
        .filter(|check| check.needs(level))
        .all(|check| check.options.early_exit_fastest)
}

/// Takes out of `deferred` the paths whose answers are in, in order. With `all`, also those
/// no worker is on, which the solver then answers here.
fn take_answered(solver: &Solver, deferred: &mut Vec<Deferred>, all: bool) -> Vec<Deferred> {
    let (now, later): (Vec<Deferred>, Vec<Deferred>) = std::mem::take(deferred)
        .into_iter()
        .partition(|failed| match &failed.ticket {
            Some(ticket) => solver.answered(ticket) || (all && !solver.pending(ticket)),
            None => all,
        });
    *deferred = later;
    now
}

/// Under `--early-exit-fastest`, judges the failing paths early exit left at `level` as the
/// solver's answers come in rather than in search order, closing what a confirmed failure
/// fails as it goes. Without `block`, only those answered already, while the level is
/// being built; with it, until none is left. The others' are left to [`judge_deferred`].
fn judge_answered(
    pool: &mut ExprPool,
    context: &Context<'_>,
    after_invariant: Option<&Function>,
    level: usize,
    lists: Lists<'_, '_, '_>,
    block: bool,
) -> Result<(), SolverError> {
    let Lists {
        search,
        after,
        checks,
    } = lists;
    // Every clone of the solver shares its workers.
    let solver = &context.options.solver;
    loop {
        let shared = shared_fastest(checks, level);
        if shared {
            for failed in take_answered(solver, &mut search.deferred, block) {
                if !needed(checks, level) {
                    break;
                }
                if let Some(judged) = judge_target(pool, context, search, &failed, false)? {
                    search.findings.push((failed.at, Finding::Judged(judged)));
                }
                close_failed(checks, level, &search.findings);
            }
            if let Some(function) = after_invariant {
                for failed in take_answered(solver, &mut after.deferred, block) {
                    if !needed(checks, level) {
                        break;
                    }
                    let checked = (function, context.options);
                    if let Some(judged) =
                        judge_check(pool, context, search, checked, &failed, false)?
                    {
                        after.findings.push((failed.at, Finding::Judged(judged)));
                    }
                    close_after_failed(checks, level, &after.findings);
                }
            }
            if !needed(checks, level) {
                search.deferred.clear();
                after.deferred.clear();
            }
        }
        for check in checks
            .iter_mut()
            .flatten()
            .filter(|check| check.options.early_exit_fastest)
        {
            for failed in take_answered(solver, &mut check.tally.deferred, block) {
                if !check.needs(level) {
                    break;
                }
                let checked = (check.function, &check.options);
                if let Some(judged) = judge_check(pool, context, search, checked, &failed, false)? {
                    check
                        .tally
                        .findings
                        .push((failed.at, Finding::Judged(judged)));
                }
                if check.tally.findings.iter().any(confirmed_failure) {
                    check.failed_at = Some(level);
                }
            }
            if !check.needs(level) {
                check.tally.deferred.clear();
            }
        }
        if !block || !needed(checks, level) {
            return Ok(());
        }
        // Each one left has a worker on it.
        let mut left: Vec<&Ticket> = Vec::new();
        if shared {
            left.extend(
                search
                    .deferred
                    .iter()
                    .chain(&after.deferred)
                    .filter_map(|failed| failed.ticket.as_ref()),
            );
        }
        for check in checks
            .iter()
            .flatten()
            .filter(|check| check.options.early_exit_fastest)
        {
            left.extend(
                check
                    .tally
                    .deferred
                    .iter()
                    .filter_map(|failed| failed.ticket.as_ref()),
            );
        }
        if left.is_empty() {
            return Ok(());
        }
        let Some(round) = &context.options.round else {
            solver.wait_any(&left);
            continue;
        };
        // Those left are then judged as out of time, which no answer changes.
        if round.too_late() {
            return Ok(());
        }
        solver.wait_any_for(&left, ROUND_POLL);
    }
}

/// Whether `finding` is a failure the replay confirmed.
fn confirmed_failure((_, finding): &(At, Finding)) -> bool {
    matches!(finding, Finding::Judged(Judged::Fail(..)))
}

/// Closes every check still checked at `level` that a confirmed failure in `findings`
/// concerns.
fn close_failed(
    checks: &mut [Result<Checked<'_>, (String, String)>],
    level: usize,
    findings: &[(At, Finding)],
) {
    for check in checks.iter_mut().flatten() {
        if check.needs(level)
            && findings.iter().any(|item| {
                confirmed_failure(item) && concerns(check.kind, item, check.options.invariant_depth)
            })
        {
            check.failed_at = Some(level);
        }
    }
}

/// [`close_failed`] for afterInvariant's findings at `level`, which concern only the
/// invariants exactly that deep.
fn close_after_failed(
    checks: &mut [Result<Checked<'_>, (String, String)>],
    level: usize,
    findings: &[(At, Finding)],
) {
    for check in checks.iter_mut().flatten() {
        if check.needs(level)
            && check.kind != Kind::Profit
            && check.options.invariant_depth == level
            && findings
                .iter()
                .any(|item| item.0.depth == level && confirmed_failure(item))
        {
            check.failed_at = Some(level);
        }
    }
}

/// The getters on one of setUp's states, which the engine runs.
struct StateViews<'a, 'h> {
    pool: &'a mut ExprPool,
    state: &'a State,
    options: &'a Options,
    host: &'a Artifacts<'h>,
    /// What the getters called so far left out.
    limits: Vec<Limit>,
}

impl Views for StateViews<'_, '_> {
    fn call(&mut self, name: &str, selector: [u8; 4]) -> Result<Vec<u8>, String> {
        let tx = from_sender(To::Call {
            address: TEST_CONTRACT,
            calldata: Calldata::Concrete(selector.to_vec()),
        });
        let exploration = explore_tx(self.pool, self.state, &tx, &self.options.config, self.host);
        let from = self.state.created().len();
        for path in &exploration.paths {
            for limit in left_out(path, from, self.options.config.reentry_depth) {
                if !self.limits.contains(&limit) {
                    self.limits.push(limit);
                }
            }
        }
        let data = match &exploration.paths[..] {
            [path] => match &path.outcome {
                Outcome::Halted(Halt::Return(data)) => data,
                Outcome::Halted(_)
                | Outcome::Stuck(_)
                | Outcome::AssertionFailed { .. }
                | Outcome::AssumedAway => {
                    return Err(format!("{name}() doesn't return"));
                }
            },
            _ => return Err(format!("{name}() doesn't return on exactly one path")),
        };
        data.bytes()
            .ok_or_else(|| format!("{name}() returns data of symbolic size"))?
            .iter()
            .map(|byte| match byte {
                ouroboros_evm::Byte::Concrete(value) => Some(*value),
                ouroboros_evm::Byte::Symbolic(_) => None,
            })
            .collect::<Option<Vec<u8>>>()
            .ok_or_else(|| format!("{name}() returns symbolic data"))
    }

    fn labels(&self) -> Vec<Address> {
        self.state.labels().collect()
    }
}

/// setUp's `states` with each address `targetContracts()` or `targetSelectors()` names that a
/// state lacks loaded from `fork`, so it is a target though setUp never touched it; `None`
/// when no state lacks one, or there is no fork. A name with no code on the fork stays out.
fn with_named_fork_accounts(
    states: &[State],
    filters: &Filters,
    fork: Option<&ouroboros_fork::Fork>,
) -> Option<Vec<State>> {
    let fork = fork?;
    let named = harness::named_targets(filters);
    let lacks = |state: &State, address: &Address| {
        !state.accounts().any(|(account, _)| account == *address)
    };
    if !states
        .iter()
        .any(|state| named.iter().any(|address| lacks(state, address)))
    {
        return None;
    }
    Some(
        states
            .iter()
            .map(|state| {
                let mut state = state.clone();
                for address in &named {
                    if lacks(&state, address) {
                        state.load_fork_account(fork, *address);
                    }
                }
                state
            })
            .collect(),
    )
}

/// The targets on `state`, by [`harness::targets`].
fn on_state<'a>(
    state: &State,
    filters: &Filters,
    index: &'a Index,
    in_genesis: &BTreeSet<Address>,
) -> Result<Vec<Target<'a>>, String> {
    harness::targets(
        state.accounts(),
        |address| state.at_symbolic_address(address),
        filters,
        index,
        in_genesis,
    )
}

/// The filters on setUp's states, which must agree, and what the getters left out.
fn filters(
    pool: &mut ExprPool,
    states: &[State],
    artifact: &Artifact,
    options: &Options,
    host: &Artifacts<'_>,
) -> Result<(Filters, Vec<Limit>), String> {
    let mut agreed: Option<Filters> = None;
    let mut limits = Vec::new();
    for state in states {
        let mut views = StateViews {
            pool,
            state,
            options,
            host,
            limits,
        };
        let read = read_filters(&mut views, artifact)?;
        limits = views.limits;
        match &agreed {
            Some(earlier) if *earlier != read => {
                return Err(String::from(
                    "setUp() leaves states whose target or exclude getters disagree",
                ));
            }
            Some(_) => {}
            None => agreed = Some(read),
        }
    }
    Ok((agreed.unwrap_or_default(), limits))
}

/// The targets and senders on the first of setUp's `states`, as [`run_invariants`] takes
/// them.
pub(super) fn plan(
    pool: &mut ExprPool,
    index: &Index,
    artifact: &Artifact,
    options: &Options,
    states: &[State],
) -> Result<harness::Plan, String> {
    let chimera = options.chimera.as_ref();
    let filters = if let Some(chimera) = chimera {
        chimera_filters(artifact, chimera)
    } else {
        let host = &Artifacts::new(index, &options.solver, &options.lengths, &options.env);
        filters(pool, states, artifact, options, host)?.0
    };
    let loaded = with_named_fork_accounts(states, &filters, options.fork.as_deref());
    let states = loaded.as_deref().unwrap_or(states);
    let recovered = harness::recovered(
        index,
        states.iter().flat_map(State::accounts),
        &filters,
        options,
    )?;
    let index = recovered.as_ref().unwrap_or(index);
    let in_genesis: BTreeSet<Address> = genesis(pool, chimera, options.fork.as_deref())
        .accounts()
        .filter(|(_, code)| !code.is_empty())
        .map(|(address, _)| address)
        .collect();
    let first = states
        .first()
        .ok_or_else(|| String::from("setUp() leaves no state"))?;
    let targets = on_state(first, &filters, index, &in_genesis)?;
    Ok(harness::Plan::new(&targets, &filters))
}

/// The attackers `profit()` sums the balances of: the sender pool less the test contract and
/// the addresses setUp labelled, which may be the protocol's own actors, such as an owner.
fn profit_attackers(filters: &Filters) -> Vec<Address> {
    sender_pool(filters)
        .into_iter()
        .filter(|sender| *sender != TEST_CONTRACT && !filters.named().contains(sender))
        .collect()
}

/// The attackers' balances on a start state and on a state reached from it, and the
/// condition that the second sum is above the first by more than a threshold, with every
/// call of the sequence sent by an attacker and none waiting a delay. A gain the owner or the test
/// contract hands out is theirs to give: only the attackers act.
struct Gain {
    starts: Vec<ExprId>,
    ends: Vec<ExprId>,
    above: ExprId,
}

impl Gain {
    /// `None` if a balance can't be read.
    fn new(
        pool: &mut ExprPool,
        (start, end): (&State, &State),
        (attackers, steps): (&[Address], &[&Step]),
        threshold: U256,
    ) -> Option<Self> {
        let starts: Vec<ExprId> = attackers
            .iter()
            .map(|&attacker| start.balance(pool, attacker))
            .collect::<Option<_>>()?;
        let ends: Vec<ExprId> = attackers
            .iter()
            .map(|&attacker| end.balance(pool, attacker))
            .collect::<Option<_>>()?;
        let (start_high, start_low) = halves_sum(pool, &starts, threshold);
        let (end_high, end_low) = halves_sum(pool, &ends, U256::ZERO);
        let higher = sorted(pool.ult(start_high, end_high));
        let level = sorted(pool.eq(start_high, end_high));
        let lower = sorted(pool.ult(start_low, end_low));
        let then_lower = sorted(pool.and(level, lower));
        let mut above = sorted(pool.or(higher, then_lower));
        for step in steps {
            let mut acting = pool.bool_const(false);
            for attacker in attackers {
                let address = pool.word(U256::from_be_slice(attacker.as_slice()));
                let sent = sorted(pool.eq(step.sender, address));
                acting = sorted(pool.or(acting, sent));
            }
            above = sorted(pool.and(above, acting));
            // A gain that needs the chain to move on is one no single block delivers.
            if let Some((time, blocks)) = step.delay {
                let zero = pool.word(U256::ZERO);
                let no_time = sorted(pool.eq(time, zero));
                let no_blocks = sorted(pool.eq(blocks, zero));
                above = sorted(pool.and(above, no_time));
                above = sorted(pool.and(above, no_blocks));
            }
        }
        Some(Self {
            starts,
            ends,
            above,
        })
    }

    /// The attackers' start sum and end sum under `model`; the gain, the second less the
    /// first, may be negative.
    fn under(&self, pool: &ExprPool, model: &Model) -> (U512, U512) {
        let sum = |words: &[ExprId]| {
            words
                .iter()
                .map(|&word| match eval(pool, model, word) {
                    Value::Bv { value, width: _ } => U512::from(value),
                    Value::Bool(_) | Value::Array(_) => U512::ZERO,
                })
                .fold(U512::ZERO, |sum, value| sum + value)
        };
        (sum(&self.starts), sum(&self.ends))
    }
}

/// `words` and `extra` summed without wrapping: the sum of their high 128-bit halves and
/// the sum of their low ones, carried, each in a word. Below 2^127 words neither half
/// wraps, and the pair compares as the sum does: high half first.
fn halves_sum(pool: &mut ExprPool, words: &[ExprId], extra: U256) -> (ExprId, ExprId) {
    let low_mask = (U256::from(1u8) << 128) - U256::from(1u8);
    let mut high = pool.word(extra >> 128);
    let mut low = pool.word(extra & low_mask);
    for &word in words {
        let word_high = sorted(pool.extract(255, 128, word));
        let word_high = sorted(pool.zero_extend(128, word_high));
        let word_low = sorted(pool.extract(127, 0, word));
        let word_low = sorted(pool.zero_extend(128, word_low));
        high = sorted(pool.bin(ouroboros_expr::BinOp::Add, high, word_high));
        low = sorted(pool.bin(ouroboros_expr::BinOp::Add, low, word_low));
    }
    let carry = sorted(pool.extract(255, 128, low));
    let carry = sorted(pool.zero_extend(128, carry));
    let low = sorted(pool.extract(127, 0, low));
    let low = sorted(pool.zero_extend(128, low));
    (
        sorted(pool.bin(ouroboros_expr::BinOp::Add, high, carry)),
        low,
    )
}

/// Checks `profit()` on the states at `level` among `nodes`: whether some input leaves the
/// attackers holding more than at their start state by more than the threshold. A state
/// whose witness shows it is judged by it; the others go to the solver. Each model is
/// replayed, and its gain must hold there too. A FAIL's gain is then raised toward the most
/// its calls can make ([`maximize`]), and the check stops at the first.
///
/// Under `--profit-max` it goes on, the states whose witnesses gain most first, each asked
/// to beat `best`, the best gain so far, which a FAIL replaces. `true` once a gain takes
/// all the native value the other contracts held ([`ceiling`]): no sequence can take more.
fn check_profit(
    pool: &mut ExprPool,
    context: &Context<'_>,
    search: &Search,
    (options, attackers): (&Options, &[Address]),
    (level, nodes): (usize, Vec<usize>),
    (tally, best): (&mut Tally, &mut Option<U512>),
) -> Result<bool, SolverError> {
    // Every state's query is prefetched before any is judged, as the solvers' workers
    // expect of each consumer. Under `--profit-max` a state's query waits for the best
    // gain before it, so each is prefetched just before it is judged.
    let mut candidates = Vec::new();
    for index in nodes {
        let Some(node) = search.nodes.get(index) else {
            continue;
        };
        let at = At {
            depth: level,
            parent: node.parent,
            target: None,
        };
        let steps = search.sequence(index);
        let Some(start) = search.nodes.get(search.root(index)).map(|root| &root.state) else {
            continue;
        };
        let threshold = best.map_or(options.profit_threshold, |best| {
            best.saturating_to::<U256>().max(options.profit_threshold)
        });
        let Some(gain) = Gain::new(pool, (start, &node.state), (attackers, &steps), threshold)
        else {
            let unknown = Verdict::Unknown {
                reason: String::from("a sender's balance is behind too many symbolic writes"),
                query: String::new(),
            };
            tally
                .findings
                .push((at, Finding::Judged(Judged::Unknown(unknown))));
            continue;
        };
        if pool.bool_value(gain.above) == Some(false) {
            tally.passes += 1;
            continue;
        }
        let path = Path {
            outcome: Outcome::Halted(Halt::Stop),
            state: node.state.clone(),
            logs: Vec::new(),
            trail: None,
            access: None,
            wraps: Default::default(),
        };
        let (ticket, likely) = if options.profit_max {
            let likely = node.state.witness().map_or(U512::ZERO, |witness| {
                let (before, after) = gain.under(pool, &witness.with_real_functions(pool));
                after.saturating_sub(before)
            });
            (None, likely)
        } else {
            let asked = prefetch(pool, &path, gain.above, options.asker());
            (asked, U512::ZERO)
        };
        candidates.push((index, at, steps, (start, gain), path, (ticket, likely)));
    }
    if options.profit_max {
        candidates.sort_by_key(|candidate| std::cmp::Reverse(candidate.5.1));
    }
    let mut candidates = candidates.into_iter();
    while let Some((index, at, steps, (start, gain), path, (ticket, _))) = candidates.next() {
        let Some(end) = search.nodes.get(index).map(|node| &node.state) else {
            continue;
        };
        // A FAIL before this state, at this level, raised the gain to beat.
        let (gain, ticket, threshold) = match *best {
            Some(best) if options.profit_max => {
                let threshold = best.saturating_to::<U256>().max(options.profit_threshold);
                let Some(gain) = Gain::new(pool, (start, end), (attackers, &steps), threshold)
                else {
                    continue;
                };
                if pool.bool_value(gain.above) == Some(false) {
                    tally.passes += 1;
                    continue;
                }
                let asked = prefetch(pool, &path, gain.above, options.asker());
                (gain, asked, threshold)
            }
            Some(_) | None => {
                let asked = match ticket {
                    Some(ticket) => Some(ticket),
                    None if options.profit_max => {
                        prefetch(pool, &path, gain.above, options.asker())
                    }
                    None => None,
                };
                (gain, asked, options.profit_threshold)
            }
        };
        let made_after = search.made_after(index);
        let calls = (steps.as_slice(), made_after.as_slice(), &path);
        let (judged, gained) = judge_gain(
            pool,
            context,
            (options, attackers),
            calls,
            (&gain, threshold),
            ticket,
        )?;
        let all = ceiling(pool, options, start, attackers);
        let (judged, gained) = match (judged, gained) {
            (judged @ Judged::Fail(..), Some(gained)) => maximize(
                pool,
                context,
                (options, attackers),
                calls,
                (start, end),
                (judged, gained, all),
            )?,
            (judged, _) => (judged, None),
        };
        let Some(gained) = gained else {
            match judged {
                Judged::Holds => tally.passes += 1,
                judged @ (Judged::Fail(..) | Judged::Mismatch(..) | Judged::Unknown(_)) => {
                    tally.findings.push((at, Finding::Judged(judged)));
                }
            }
            continue;
        };
        if !options.profit_max {
            tally.findings.push((at, Finding::Judged(judged)));
            for ticket in candidates.filter_map(|candidate| candidate.5.0) {
                options.solver.release(ticket);
            }
            return Ok(false);
        }
        // The best so far replaces the one before it.
        tally.findings.retain(|item| !confirmed_failure(item));
        let mut judged = judged;
        let emptied = all.is_some_and(|all| gained >= all);
        if emptied
            && let Judged::Fail(Verdict::Fail { counterexample }, _) = &mut judged
            && let Some((_, then)) = counterexample.iter_mut().find(|(name, _)| name == "then")
        {
            then.push_str(", all the native value the other contracts held");
        }
        tally.findings.push((at, Finding::Judged(judged)));
        *best = Some(gained);
        if emptied {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The most `attackers` can gain from `start`: the native value the contracts other than
/// the test contract hold there, as no call makes any. An account without code spends
/// only by its own transactions, and only attackers send any; the test contract's ether
/// is the harness's, as its address is no attacker's. `None` on a fork, whose untouched
/// accounts hold value too, or where an account's address or balance is symbolic.
fn ceiling(
    pool: &mut ExprPool,
    options: &Options,
    start: &State,
    attackers: &[Address],
) -> Option<U512> {
    if options.fork.is_some() {
        return None;
    }
    let mut held = U512::ZERO;
    for account in start.balance_accounts()? {
        let has_code = start.code(account).is_some_and(|code| !code.is_empty());
        if attackers.contains(&account) || account == TEST_CONTRACT || !has_code {
            continue;
        }
        let balance = start.balance(pool, account)?;
        held += U512::from(pool.const_value(balance)?);
    }
    Some(held)
}

/// A state's calls for judging its gain: the steps, how many results of svm cheats there were
/// after each ([`Search::made_after`]), and the path standing for the state.
type ProfitCalls<'a> = (&'a [&'a Step], &'a [usize], &'a Path);

/// Judges whether some input to `calls` gains the attackers more than `threshold`, by the
/// witness first, then by the solver with `ticket`. On a FAIL, also the gain its replay
/// made.
fn judge_gain(
    pool: &mut ExprPool,
    context: &Context<'_>,
    (options, attackers): (&Options, &[Address]),
    (steps, made_after, path): ProfitCalls<'_>,
    (gain, threshold): (&Gain, U256),
    ticket: Option<Ticket>,
) -> Result<(Judged, Option<U512>), SolverError> {
    let replayed = Cell::new(None);
    let counterexample = |pool: &ExprPool, model: &Model| {
        let (before, after) = gain.under(pool, model);
        let shown = format!(
            "profit(): the senders gain {} wei",
            after.saturating_sub(before)
        );
        shown_sequence(pool, model, (steps, made_after), ("then", shown), path)
    };
    let replay = |pool: &ExprPool, model: &Model| {
        let calls = replay_calls(pool, model, steps);
        let mut inputs = replay_inputs(
            pool,
            model,
            path,
            context.artifact,
            context.index,
            &options.env,
            calls,
        );
        super::configure_replay(&mut inputs, context.artifact, context.index, options)
            .map_err(replay::Disagreement::Setup)?;
        let traced = (options.verbosity >= 2).then(|| inputs.clone());
        let gained = replay::replay_profit(inputs, attackers)?;
        replayed.set(Some(gained));
        if gained > U512::from(threshold) {
            Ok(super::traces(options, traced))
        } else {
            Err(replay::Disagreement::NoFailure(format!(
                "the senders gain {gained} wei, not more than {threshold}"
            )))
        }
    };
    let judged = match judge_by_witness(
        pool,
        path,
        (gain.above, options.verbosity, options.fork.as_deref()),
        counterexample,
        replay,
    ) {
        Some(judged) => {
            if let Some(ticket) = ticket {
                options.solver.release(ticket);
            }
            judged
        }
        None => judge(pool, path, gain.above, options, counterexample, replay)?,
    };
    Ok((judged, replayed.get()))
}

/// The most solver questions [`maximize`] asks for one sequence.
const MAXIMIZE_PROBES: usize = 48;

/// Raises a FAIL's gain, `found` with its replayed `gained`, toward the most the same calls
/// can make, which `all` (the [`ceiling`]) bounds if known: it asks whether some input gains
/// more than a threshold, raising the threshold sixteenfold while one does, then halving
/// the gap between the best gain replayed and the least threshold none
/// passes. It stops within 0.1% of the most, after [`MAXIMIZE_PROBES`] questions, out of
/// time, or at an answer that isn't a replayed FAIL. The FAIL returned is the best one,
/// its gain marked with what is known of the most, with that gain.
fn maximize(
    pool: &mut ExprPool,
    context: &Context<'_>,
    (options, attackers): (&Options, &[Address]),
    calls: ProfitCalls<'_>,
    (start, end): (&State, &State),
    (found, gained, all): (Judged, U512, Option<U512>),
) -> Result<(Judged, Option<U512>), SolverError> {
    let (mut best, mut low) = (found, gained);
    // The least threshold no input's gain passes, once a probe shows one.
    let mut high: Option<U512> = None;
    // What the gain is known to stay within: that threshold, else all there is to take.
    let bound = |high: Option<U512>| high.or(all);
    let cap = U512::from(U256::MAX);
    let two = U512::from(2u8);
    for _ in 0..MAXIMIZE_PROBES {
        if bound(high).is_some_and(|bound| bound.saturating_sub(low) <= low / U512::from(1000u16))
            || low >= cap
        {
            break;
        }
        // Up sixteenfold until a probe holds, but within the ceiling; then halving the gap.
        let probe = match (high, all) {
            (Some(high), _) => low + (high - low) / two,
            (None, all) => {
                let up = low
                    .saturating_mul(U512::from(16u8))
                    .saturating_add(U512::from(1u8));
                match all {
                    Some(all) if up >= all => low + (all - low) / two,
                    Some(_) | None => up,
                }
            }
        }
        .min(cap);
        let threshold = probe.saturating_to::<U256>();
        let Some(gain) = Gain::new(pool, (start, end), (attackers, calls.0), threshold) else {
            break;
        };
        let ticket = prefetch(pool, calls.2, gain.above, options.asker());
        let (judged, gained) = judge_gain(
            pool,
            context,
            (options, attackers),
            calls,
            (&gain, threshold),
            ticket,
        )?;
        match (judged, gained) {
            (Judged::Holds, _) => high = Some(probe),
            (judged @ Judged::Fail(..), Some(gained)) if gained > probe => {
                best = judged;
                low = gained;
            }
            (Judged::Fail(..) | Judged::Mismatch(..) | Judged::Unknown(_), _) => break,
        }
    }
    let known = match bound(high) {
        Some(high) if high <= low => String::from(", the most these calls can gain"),
        Some(high) => format!(", and these calls gain at most {high} wei"),
        None => String::from(", and these calls may gain more"),
    };
    if let Judged::Fail(Verdict::Fail { counterexample }, _) = &mut best
        && let Some((_, then)) = counterexample.iter_mut().find(|(name, _)| name == "then")
    {
        then.push_str(&known);
    }
    Ok((best, Some(low)))
}

/// Whether `state`'s constraints read a fork's unfetched slots, and if so whether an input
/// reaches it on the chain's storage. The inputs of its witness, with each such read given
/// the slot's value on the fork at the key they give, become its witness when they satisfy
/// its constraints. A witness or a solver's model is free to
/// make those values up: on INUMI, `transferFrom` from any address with an allowance it
/// doesn't have left 101 states after one call, 23 with real values, and searching from the
/// made-up ones ran past 5 minutes at depth 2, where hevm stops such paths. So a state with
/// no such witness is dropped, and the search reports `Limit::ForkStorage`; one with it
/// needs no solver to be known reachable.
fn fork_reach(pool: &mut ExprPool, options: &Options, state: &mut State) -> ForkReach {
    // Only a fork makes such reads; without one, conjoining and walking every constraint
    // of every state would be spent for nothing.
    if options.fork.is_none() {
        return ForkReach::NoReads;
    }
    let mut all = pool.bool_const(true);
    for &constraint in state.constraints() {
        all = sorted(pool.and(all, constraint));
    }
    let mut reads: Vec<ExprId> = pool
        .reachable(all)
        .into_iter()
        .filter(|&term| {
            matches!(pool.node(term), &Node::Apply { fun, args: _ }
                if ouroboros_evm::fork_slots_account(pool, fun).is_some())
        })
        .collect();
    if reads.is_empty() {
        return ForkReach::NoReads;
    }
    // Hash-consing gives children smaller IDs than their parents, so a read inside another's
    // key is given its value first.
    reads.sort_unstable();
    let witness = options
        .fork
        .as_deref()
        .and_then(|fork| chain_witness(pool, state, fork, &reads, all));
    match witness {
        Some(witness) => {
            state.set_witness(witness);
            ForkReach::Witnessed
        }
        None => ForkReach::Unwitnessed,
    }
}

/// [`fork_reach`]'s answer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ForkReach {
    /// The constraints read no fork's unfetched slots.
    NoReads,
    /// An input reaches the state on the chain's storage, now its witness.
    Witnessed,
    /// No input is known to.
    Unwitnessed,
}

/// `state`'s witness with each of `reads`, applications of a fork's unfetched slots, given
/// its value on `fork`, if that satisfies `all`, the state's constraints.
fn chain_witness(
    pool: &ExprPool,
    state: &State,
    fork: &ouroboros_fork::Fork,
    reads: &[ExprId],
    all: ExprId,
) -> Option<Model> {
    let mut model = state.witness()?.with_real_functions(pool);
    for &read in reads {
        let &Node::Apply { fun, args } = pool.node(read) else {
            continue;
        };
        let account = ouroboros_evm::fork_slots_account(pool, fun)?;
        let &[key] = pool.args(args) else {
            return None;
        };
        let Value::Bv {
            value: key,
            width: _,
        } = eval(pool, &model, key)
        else {
            return None;
        };
        let value = fork.slot(account, key).ok()?;
        model
            .define(pool, fun, vec![Value::word(key)], Value::word(value))
            .ok()?;
    }
    (eval(pool, &model, all) == Value::Bool(true)).then_some(model)
}

#[cfg(test)]
mod tests {
    use alloy_primitives::address;
    use ouroboros_evm::{Account, Env, InitialStorage, Program};

    use super::*;

    #[test]
    fn halves_sum_carries_past_a_word() {
        let mut pool = ExprPool::new();
        let word = pool.fresh_var("w", Sort::BitVec(Width::WORD));
        let &Node::Var(var) = pool.node(word) else {
            unreachable!("a fresh variable is a variable")
        };
        let mut model = Model::new();
        let max = Value::Bv {
            value: U256::MAX,
            width: Width::WORD,
        };
        model.assign(&pool, var, max).unwrap();
        // 2 (2^256 - 1) + 1 = 2^257 - 1: high half 2^129 - 1, low half 2^128 - 1.
        let (high, low) = halves_sum(&mut pool, &[word, word], U256::from(1u8));
        let one = U256::from(1u8);
        let value = |pool: &ExprPool, id| match eval(pool, &model, id) {
            Value::Bv { value, width: _ } => value,
            Value::Bool(_) | Value::Array(_) => panic!("not a word"),
        };
        assert_eq!(value(&pool, high), (one << 129) - one);
        assert_eq!(value(&pool, low), (one << 128) - one);
    }

    #[test]
    fn a_loop_bound_is_counted_by_its_loop_head() {
        // PUSH1 0 JUMPDEST STOP: the JUMPDEST is at pc 2.
        let program = Program::decode(&[0x60, 0x00, 0x5b, 0x00]);
        let head = program.instrs()[1].pc;
        let mut tally = CallTally::default();
        for reason in [
            StuckReason::LoopBound,
            StuckReason::LoopBound,
            StuckReason::PathLimit,
        ] {
            tally.ending(&Ending::Stuck(Stuck { pc: head, reason }));
        }
        let counted: Vec<(&str, usize)> = tally
            .stuck
            .iter()
            .map(|(key, &count)| (key.as_str(), count))
            .collect();
        assert_eq!(counted, [("LoopBound@2", 2), ("PathLimit", 1)]);
    }

    #[test]
    fn equal_shapes_count_once() {
        let mut pool = ExprPool::new();
        let mut with_balance = |balance: u64| {
            let env = Env {
                accounts: BTreeMap::from([(
                    address!("0x00000000000000000000000000000000000000cc"),
                    Account {
                        code: Vec::new(),
                        storage: InitialStorage::Concrete(BTreeMap::new()),
                        balance: Input::Concrete(U256::from(balance)),
                        nonce: 1,
                    },
                )]),
                ..Env::default()
            };
            State::new(&mut pool, &Program::decode(&[]), &env)
        };
        let states = [with_balance(1), with_balance(1), with_balance(2)];
        let shapes: Vec<State> = states
            .iter()
            .map(|state| state.shape(&mut pool).unwrap())
            .collect();
        assert_eq!(distinct(&shapes), 2);
    }

    #[test]
    fn only_siblings_known_reachable_merge() {
        let mut pool = ExprPool::new();
        let start = State::new(&mut pool, &Program::decode(&[]), &Env::default());
        let x = pool.fresh_var("x", Sort::BitVec(Width::WORD));
        let zero = pool.word(U256::ZERO);
        let five = pool.word(U256::from(5));
        let [is_zero, is_five] = [zero, five].map(|value| pool.eq(x, value).unwrap());
        let mut reached = start.clone();
        reached.assume(&pool, is_zero, &[]);
        let mut unknown = start.clone();
        unknown.assume(&pool, is_five, &[]);
        assert!(reached.witness().is_some() && unknown.witness().is_none());
        assert_eq!(
            merge_siblings(
                &mut pool,
                vec![(start.clone(), 0), (reached, 1)],
                Budget::default()
            )
            .into_iter()
            .map(|(_, merged)| merged)
            .collect::<Vec<_>>(),
            [[0, 1]]
        );
        assert_eq!(
            merge_siblings(
                &mut pool,
                vec![(start, ()), (unknown, ())],
                Budget::default()
            )
            .len(),
            2
        );
    }
}
