//! Input domains: from a snapshot, one
//! handler explored with only its inputs symbolic, its arguments, sender and value, and for
//! each path that returns, a box per input, an interval with known bits, or two where the
//! values it allows wrap or have both signs. Storage, balances, code and the block are the
//! snapshot's, concrete, so a path's condition mentions the inputs alone.
//!
//! A path counts only if it halts with `STOP` or `RETURN` at the top frame: a path cut short
//! by a bound or the work budget is no success, and marks the request's domains [`Label::Hint`]
//! with the reason, as the values it would have allowed or refused are unknown. Echidna's
//! constraint discovery counts such paths as successes. A domain is [`Label::Exact`] once one
//! query shows no point of the product of its boxes leaves the path; else a hint, which
//! ignores relations between inputs. The work budget counts paths, machines and queries, and
//! limits the time too, so a request the time cuts may answer differently on another run.
//!
//! A request with a [`Goal`] instead stops at the first path that gets there, which may end
//! another way.

use std::time::{Duration, Instant};

use alloy_json_abi::{Function, StateMutability};
use alloy_primitives::{Address, U256, keccak256};
use ouroboros_branch::{Abs, Bounds, Budget as BranchBudget, Feasibility};
use ouroboros_concrete::Novelty;
use ouroboros_evm::abi::{ArgValue, Scalar};
use ouroboros_evm::{
    Byte, Calldata, Config, Env, Halt, InitialStorage, Input, Opcode, Outcome, Path, Program,
    State, To, TxInput, Word, explore_tx_until,
};
use ouroboros_expr::{
    BinOp, ExprId, ExprPool, Interpretation, Model, Node, Sort, Value, VarId, Width, eval,
};
use ouroboros_smt::{
    Solver, SolverError, Verdict as SolverVerdict, crypto_axioms, keccak_axioms, print,
};
use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    Artifacts, Asker, Decision, Options, checked_with_cuts, conjuncts, decide, seed_preimages,
    sorted,
};
use crate::abi::{self, Arg};
use crate::artifacts::{Artifact, Index};
use crate::harness::AddressPool;

/// What one request may spend: the paths its exploration keeps, the machines (fork sides
/// followed) it runs to find them, the solver queries its boxes and witnesses ask, if
/// it may ask the solver at all (without it, the branch checker alone decides whether a box
/// is exact, and a path its checker found no witness for gives no domain), and the time it
/// may take in all; a query gets at most `query_time` of what is left.
///
/// The time limit trades repeatability for speed: a request cut by it may cut elsewhere on
/// a rerun from the same seed. Proving a path can't run took the solvers 30 s on Aave's
/// handlers, time the campaign spends waiting; Echidna's requests stop after 1 to 2 s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    pub paths: usize,
    pub machines: usize,
    pub queries: usize,
    pub solver: bool,
    pub time: Duration,
    pub query_time: Duration,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            paths: 64,
            machines: 1024,
            queries: 16,
            solver: true,
            time: Duration::from_secs(2),
            query_time: Duration::from_secs(1),
        }
    }
}

/// A handler to find domains for, from a snapshot: the test contract's environment, its code
/// and the hash inputs known, then the handler, its senders and, for a payable one, the most
/// value it may be sent, and the arguments of a call of it that reverted, if any.
pub struct Request<'a> {
    pub env: &'a Env,
    pub code: &'a [u8],
    pub preimages: &'a [Vec<u8>],
    pub target: Address,
    pub function: &'a Function,
    pub senders: &'a [Address],
    pub max_value: U256,
    pub budget: Budget,
    /// A scalar argument a storage key is made of, such as the reserve a `between` clamp picks
    /// keying every mapping read, is fixed ([`Keyed`] says at what) once a path shows one: a
    /// symbolic key aliases every slot it may hit, which took Aave's Spoke handlers past their
    /// time, where with the reserve fixed they answered in milliseconds (input-domains design,
    /// 16). The other arguments stay symbolic, so a domain is one argument's range at the
    /// others' values, and its box of a fixed argument is that one value.
    pub args: Option<&'a [ArgValue<U256>]>,
    /// The sender and value of the call the request was asked at. With them, and `args`,
    /// the request keeps only the call's numbers symbolic: the sender is this one, each
    /// top-level scalar that isn't an integer is fixed at its value in `args` (an address
    /// only if it is in the address pool: else it stays a pool member or a fresh one, as in
    /// a raw handler the fuzzer's own address is rarely the account the call needs, such as
    /// Aave's `onBehalfOf`, which must be the actor), and a payable
    /// handler's value is the `uint` argument it equalled, as the fuzzer couples them, or else
    /// a number of its own. A symbolic sender or address keys each mapping read it reaches with
    /// a hash of a variable, compared with every slot of the mapping: on AlkemiEarn's `borrow`,
    /// with one sender in the pool, 120 s without finishing, against 18 ms with it fixed.
    /// So a domain is the range of the call's numbers for this caller and these accounts.
    pub caller: Option<(Address, U256)>,
    /// The top-level scalar arguments earlier requests for the handler found a storage key
    /// made of ([`Answer::keyed`]): fixed before exploring ([`Keyed`] says at what), which
    /// spares the exploration that would find them again. On Aave's
    /// `updateDynamicReserveConfig`, whose two clamped ids key every read, that was the first
    /// of two explorations of each request.
    pub keyed: &'a [Keyed],
    /// What to reach, if anything: the exploration stops at the first path that gets there,
    /// which is the answer's one domain. For a gap's branch its outcome doesn't matter, as a
    /// gap may end in a revert.
    pub goal: Option<&'a Goal>,
}

/// What a request's exploration stops at: the first path that gets there is the answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Goal {
    /// A gap's branch: the `JUMPI` at `pc` in the code of one of `accounts`, run in its own
    /// account or another's (a proxy's), jumping or falling through as `jumped` says.
    Branch {
        accounts: Vec<Address>,
        pc: usize,
        jumped: bool,
    },
    /// Anything the campaign's coverage lacks, as told before solving: a relevant side no
    /// kept path takes, or a write to a slot with a concrete key no kept call changed, on a
    /// path that returns or fails an assertion. The campaign keeps no state a reverting call
    /// made, so a side only such a path takes is no answer: in a Chimera harness most new
    /// sides are a handler's failed `require`.
    Novel(Novelty),
}

impl Goal {
    /// Whether `path` got where the goal points.
    fn reached(&self, path: &Path) -> bool {
        let Some(access) = &path.access else {
            return false;
        };
        match self {
            Self::Branch {
                accounts,
                pc,
                jumped,
            } => access.branches.iter().any(|branch| {
                branch.jumped == *jumped && branch.pc.get() == *pc && accounts.contains(&branch.code)
            }),
            Self::Novel(novelty) => {
                matches!(
                    path.outcome,
                    Outcome::Halted(Halt::Stop | Halt::Return(_)) | Outcome::AssertionFailed { .. }
                ) && access
                    .branches
                    .iter()
                    .any(|branch| novelty.side(branch.code, branch.pc.get(), branch.jumped))
                    || access.writes.iter().any(|write| {
                            matches!(write.key, Word::Concrete(key) if novelty.slot(write.account, key))
                        })
            }
        }
    }
}

/// The values one input may take on a path: one box, or two when they wrap or have both
/// signs.
pub type Pieces = Vec<Abs>;

/// What a domain's boxes mean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Label {
    /// Every point of the product of the boxes takes the path.
    Exact,
    /// The boxes hold every input that takes the path, but some points of their product
    /// don't take it, or the query couldn't tell: `why`.
    Hint(String),
}

/// One path's inputs: a box per argument leaf, in [`ArgValue::map`]'s order, one for the
/// sender and one for the value, and the inputs of a run that took the path.
#[derive(Clone, Debug)]
pub struct Found {
    pub leaves: Vec<Pieces>,
    pub sender: Pieces,
    pub value: Pieces,
    pub label: Label,
    pub witness: Witness,
    /// The top-level argument the value is ([`Request::caller`]): a call drawn from the
    /// domain sends that argument's value.
    pub value_arg: Option<usize>,
}

/// A run's inputs, concrete.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub args: Vec<ArgValue<U256>>,
    pub sender: Address,
    pub value: U256,
}

/// A request's answer: a domain per path that returned, and why every domain is only a hint
/// if the exploration was cut short.
#[derive(Debug, Default)]
pub struct Answer {
    pub found: Vec<Found>,
    pub cut: Option<String>,
    /// Whether its budget of paths or machines stopped an exploration: the costliest
    /// answer, which the campaign doesn't ask again for when it is empty.
    pub exhausted: bool,
    /// Whether every input the request covers reverts or runs the path of one of `found`:
    /// nothing cut it, every path that returned has a witness, no input was fixed at a value,
    /// and its arguments have one shape, not a sample of lengths. Only then does
    /// a path no witness runs have no input from this state (input-domains design, section
    /// 13: refuted).
    pub complete: bool,
    /// Whether a novelty request's answer is a path that changes storage, none being novel.
    pub fallback: bool,
    /// Whether a goal request's answer is a path that fails an assertion.
    pub failure: bool,
    /// Whether the request's time stopped its exploration or left a path undecided.
    pub timed_out: bool,
    pub spent: Spent,
    /// The top-level arguments fixed because a storage key was made of them, found by
    /// watching or given ([`Request::keyed`]).
    pub keyed: Vec<Keyed>,
}

/// A top-level scalar argument a storage key was made of, and, when the key was a mapping's
/// key and the argument itself, the account and slot of that mapping. Such an argument is
/// fixed at its value in the call unless the mapping lists other keys and not that one:
/// then at one of those. In a raw handler the fuzzer's id is rarely a listed one, so every
/// path of a request fixed at it reverts: on the unclamped Aave suite, `supply`, `borrow`,
/// `withdraw`, `repay` and `liquidationCall` found no domain in 300 s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Keyed {
    pub at: usize,
    pub mapping: Option<(Address, U256)>,
}

/// How a goal request ended, for the symbolic worker's tally: answered with a path that
/// reached the goal, the new-state fallback or a failed assertion; else why not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ending {
    Reached,
    Fallback,
    Failure,
    /// No path reaches the goal: the exploration ran every path to its end within the
    /// request's bounds (its senders, value and argument shape).
    Complete,
    /// The request's time ran out.
    Time,
    /// Its budget of paths or machines ran out.
    Size,
    /// A path reached the goal, but no witness of it was had: the solver's `unknown` or
    /// `unsat`, or its queries ran out.
    Unsolved,
    /// Nothing ran out, but the exploration doesn't show that no call reaches the goal: a
    /// path stuck, an input fixed at a value, or lengths sampled.
    Partial,
}

impl Answer {
    /// How the request ended.
    pub const fn ending(&self) -> Ending {
        if !self.found.is_empty() {
            return if self.fallback {
                Ending::Fallback
            } else if self.failure {
                Ending::Failure
            } else {
                Ending::Reached
            };
        }
        if self.timed_out {
            Ending::Time
        } else if self.exhausted {
            Ending::Size
        } else if self.spent.returned > 0 {
            Ending::Unsolved
        } else if self.complete && self.spent.unfinished == 0 {
            Ending::Complete
        } else {
            Ending::Partial
        }
    }
}

/// What a request cost, for `--diagnose`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Spent {
    /// Exploring the handler.
    pub explore: Duration,
    /// Finding witnesses and deciding exactness.
    pub solve: Duration,
    /// Of `solve`: finding witnesses, the boxes' bounds and deciding exactness. Each path's
    /// decision runs to its end whatever the time, so these name the part that overran.
    pub witness: Duration,
    pub bounds: Duration,
    pub exact: Duration,
    /// Fork sides the branch checker decided.
    pub sides: u64,
    /// Machines followed.
    pub machines: usize,
    /// Arguments fixed because a storage key was made of them.
    pub fixed: usize,
    /// Paths explored, those that returned and those stuck.
    pub paths: usize,
    pub returned: usize,
    pub stuck: usize,
    /// Of the paths explored, those stuck, whichever the answer kept.
    pub unfinished: usize,
    /// Returned paths left undecided because the request's time ran out.
    pub late: usize,
    /// Solver queries asked.
    pub queries: usize,
    /// Boxes the branch checker proved exact, found a point of that leaves the path, and
    /// couldn't decide.
    pub branch_exact: usize,
    pub branch_left: usize,
    pub branch_undecided: usize,
}

/// The domains of `request`'s handler.
///
/// # Errors
///
/// When the solver fails, as opposed to answering `unknown`.
pub fn request(
    index: &Index,
    artifact: &Artifact,
    options: &Options,
    request: &Request<'_>,
) -> Result<Answer, SolverError> {
    let mut pool = ExprPool::new();
    seed_preimages(&mut pool, index, artifact);
    for preimage in request.preimages {
        pool.keccak_bytes(preimage);
    }
    let program = Program::decode(request.code);
    let mut start = State::new(&mut pool, &program, request.env);
    start.set_witness(Model::new());
    // The model the engine asks its host for, a guess at a value to try first, took the
    // solvers seconds on Aave's handlers in the middle of a machine, past the request's time:
    // it gets a query's time at most.
    let guessing = options.solver.clone().with_time_limit_ms(
        u64::try_from(request.budget.query_time.as_millis()).unwrap_or(u64::MAX),
    );
    let host = Artifacts::new(index, &guessing, &options.lengths, &options.env)
        .with_fork(options.fork.as_ref());
    let (calls, one_shape) =
        match abi::calldata_named(&mut pool, request.function, &options.lengths, "domain_") {
            Ok(calls) => (calls.calls, calls.lengths.is_empty()),
            Err(error) => {
                return Ok(Answer {
                    cut: Some(error.to_string()),
                    ..Answer::default()
                });
            }
        };
    let sender_var = pool.fresh_var("domain_sender", Sort::BitVec(Width::ADDRESS));
    let (sender, allowed) = match request.caller {
        Some((from, _)) => (
            pool.word(U256::from_be_bytes(from.into_word().0)),
            one_of(&mut pool, sender_var, &[from]),
        ),
        None => (
            sorted(pool.zero_extend(96, sender_var)),
            one_of(&mut pool, sender_var, request.senders),
        ),
    };
    start.assume(&pool, allowed, &[]);
    let free_value = pool.fresh_var("domain_value", Sort::BitVec(Width::WORD));
    let payable = request.function.state_mutability == StateMutability::Payable;
    let deadline = Instant::now() + request.budget.time;
    let mut answer = Answer::default();
    let mut queries = request.budget.queries;
    // An address argument is a known account or a fresh one, as in the invariant search: an
    // unconstrained one aliases every account its mapping reads could hit.
    let addresses = AddressPool::of(&start, request.senders);
    // Whether the request fixed an input the handler takes from its caller: then a path no
    // input runs here may have inputs with another sender or account. The sender counts only
    // for code that can read it.
    let mut narrowed =
        request.caller.is_some() && request.senders.len() > 1 && reads_sender(request.code);
    let most = request.budget.paths;
    let machines = request.budget.machines;
    'calls: for symbolic in calls {
        // The addresses fixed at the call's values given back to the pool, once no path
        // returned with them: the fuzzer's address may be a member but the wrong one, as
        // Aave's `onBehalfOf`, which must be the actor or a manager the actor approved, else
        // every path reverts with `Unauthorized()`.
        let mut released: Vec<usize> = Vec::new();
        let (call, mut exploration, over, late, hit, value_arg) = loop {
            let mut call = symbolic.clone();
            let others: Vec<usize> = match (request.caller, request.args) {
                (Some(_), Some(values)) => taken(&call.args, values, &addresses)
                    .into_iter()
                    .filter(|at| !released.contains(at))
                    .collect(),
                (Some(_) | None, _) => Vec::new(),
            };
            if let Some(values) = request.args {
                narrowed |= !others.is_empty();
                call = fix(&mut pool, call, &others, values);
            }
            if let Some(values) = request.args {
                let known: Vec<Keyed> = unfixed(&pool, &call.args, request.keyed)
                    .into_iter()
                    .filter(|keyed| !released.contains(&keyed.at))
                    .collect();
                answer.spent.fixed += known.len();
                answer.keyed.extend(&known);
                let at: Vec<usize> = known.iter().map(|keyed| keyed.at).collect();
                call = fix(
                    &mut pool,
                    call,
                    &at,
                    &listed_values(request, &known, values),
                );
            }
            let value_arg = match (request.caller, request.args) {
                (Some((_, value)), Some(values)) if payable && !value.is_zero() => {
                    equal_uint(&call.args, values, value)
                }
                _ => None,
            };
            // The scalar arguments a storage key may be made of: each top-level one the request
            // has a value for, with its variable.
            let mut watched = request
                .args
                .map_or_else(Vec::new, |values| fixable(&pool, &call.args, values));
            watched.retain(|(at, _)| !released.contains(at));
            let (exploration, over, late, hit) = loop {
                let value = sent(&mut pool, &call, value_arg, free_value);
                let mut from = start.clone();
                if let Some(in_pool) = addresses.condition(&mut pool, &call.args) {
                    from.assume(&pool, in_pool, &[]);
                }
                if payable {
                    let max = pool.word(request.max_value);
                    let over = sorted(pool.ult(max, value));
                    let within = sorted(pool.not(over));
                    from.assume(&pool, within, &[]);
                    if from
                        .send_value(&mut pool, (sender, request.target), value, &[])
                        .is_err()
                    {
                        answer.cut =
                            Some("the sender's balance is past the storage slot limit".into());
                        continue 'calls;
                    }
                }
                let tx = TxInput {
                    caller: Input::Given(sender),
                    origin: Input::Given(sender),
                    callvalue: if payable {
                        Input::Given(value)
                    } else {
                        Input::Concrete(U256::ZERO)
                    },
                    gasprice: U256::ZERO,
                    to: To::Call {
                        address: request.target,
                        calldata: Calldata::Bytes(call.calldata.clone()),
                    },
                };
                let mut followed = 0;
                let (mut over, mut late) = (false, false);
                // Watching for a key made of an argument needs each path's storage reads. The
                // campaign wants one input per side, and an answer it can call complete, so
                // diamonds fork here whatever the proofs do. A novel side is often the one only
                // the exact stage or a solver opens: waiting it behind witnessed paths would
                // answer with an easier, staler one.
                let config = Config {
                    access: options.config.access || !watched.is_empty() || request.goal.is_some(),
                    merge_diamonds: false,
                    defer_unwitnessed: false,
                    ..options.config
                };
                let (mut seen, mut keyed) = (0, Vec::new());
                let (mut looked, mut hit) = (0, None);
                let started = Instant::now();
                let exploration = explore_tx_until(
                    &mut pool,
                    &from,
                    &tx,
                    &config,
                    &host,
                    // Asked before each machine runs; the first always does.
                    &mut |pool, paths| {
                        // A path that reached the goal is the answer, whatever else it read.
                        if let Some(goal) = request.goal {
                            hit = reached(goal, paths, looked);
                            looked = paths.len();
                            if hit.is_some() {
                                return true;
                            }
                        }
                        if !watched.is_empty() {
                            keyed = keyed_by(pool, paths.get(seen..).unwrap_or_default(), &watched);
                            seen = paths.len();
                            if !keyed.is_empty() {
                                return true;
                            }
                        }
                        over = followed >= machines;
                        late = followed > 0 && Instant::now() >= deadline;
                        let stop = paths.len() >= most || over || late;
                        if !stop {
                            followed += 1;
                        }
                        stop
                    },
                );
                answer.spent.explore += started.elapsed();
                answer.spent.machines += followed;
                // The last path ends after the last time the exploration asks.
                let hit = match request.goal {
                    Some(goal) if hit.is_none() => reached(goal, &exploration.paths, looked),
                    Some(_) | None => hit,
                };
                if keyed.is_empty() || hit.is_some() {
                    break (exploration, over, late, hit);
                }
                // Once: the arguments fixed, no other is watched.
                let values = request.args.unwrap_or_default();
                answer.spent.fixed += keyed.len();
                answer.keyed.extend(&keyed);
                let at: Vec<usize> = keyed.iter().map(|keyed| keyed.at).collect();
                call = fix(
                    &mut pool,
                    call,
                    &at,
                    &listed_values(request, &keyed, values),
                );
                watched.clear();
            };
            let returned = exploration
                .paths
                .iter()
                .any(|path| matches!(path.outcome, Outcome::Halted(Halt::Stop | Halt::Return(_))));
            let accounts: Vec<usize> = others
                .into_iter()
                .filter(|&at| {
                    call.args.get(at).is_some_and(|arg| {
                        matches!(arg.value, ArgValue::Scalar(Scalar::Address, _))
                    })
                })
                .collect();
            if returned || hit.is_some() || !released.is_empty() || accounts.is_empty() {
                break (call, exploration, over, late, hit, value_arg);
            }
            released = accounts;
        };
        let full = exploration.paths.len() >= most;
        answer.exhausted |= over || full;
        if over {
            answer.cut = Some(format!("the budget of {machines} machines"));
        } else if full {
            answer.cut = Some(format!("the budget of {most} paths"));
        } else if late {
            answer.cut = Some(format!("the time limit of {:?}", request.budget.time));
        }
        answer.timed_out |= late;
        answer.spent.unfinished += exploration
            .paths
            .iter()
            .filter(|path| matches!(path.outcome, Outcome::Stuck(_)))
            .count();
        let branches = &exploration.branches;
        answer.spent.sides += branches.feasible + branches.infeasible + branches.inconclusive;
        answer.spent.paths += exploration.paths.len();
        let started = Instant::now();
        // With no path novel, a novelty request answers with the first that changes storage:
        // a state the campaign may keep for its own reasons, as when a shared gate solved
        // again from new storage runs only sides and slots already covered.
        let hit = match (request.goal, hit) {
            (Some(Goal::Novel(_)), None) if !answer.fallback => {
                let at = exploration.paths.iter().position(changes_storage);
                answer.fallback = at.is_some();
                at
            }
            (_, hit) => hit,
        };
        // A goal request answers with the path that reached its goal, if one did, alone.
        let paths = match (request.goal, hit) {
            (None, _) => exploration.paths,
            (Some(_), Some(at)) if at < exploration.paths.len() => {
                let path = exploration.paths.swap_remove(at);
                answer.failure = matches!(path.outcome, Outcome::AssertionFailed { .. });
                vec![path]
            }
            (Some(_), _) => Vec::new(),
        };
        for path in paths {
            match &path.outcome {
                Outcome::Halted(Halt::Stop | Halt::Return(_)) => answer.spent.returned += 1,
                Outcome::Halted(_) | Outcome::AssertionFailed { pc: _ }
                    if request.goal.is_some() =>
                {
                    answer.spent.returned += 1;
                }
                Outcome::Stuck(stuck) => {
                    answer.spent.stuck += 1;
                    answer
                        .cut
                        .get_or_insert_with(|| format!("a path stuck: {stuck:?}"));
                    continue;
                }
                Outcome::Halted(_) | Outcome::AssertionFailed { pc: _ } | Outcome::AssumedAway => {
                    continue;
                }
            }
            // A path's decision runs the branch checker once per condition, whose arithmetic is
            // bounded by counts, not time: on Aave's `supply` the paths after the time limit
            // took 11 to 16 s. The time is checked between paths, so a request overruns it by
            // one path's decision at most.
            if Instant::now() >= deadline {
                answer.spent.late += 1;
                answer.timed_out = true;
                continue;
            }
            let value = sent(&mut pool, &call, value_arg, free_value);
            let inputs = Inputs {
                args: &call.args,
                sender: sender_var,
                allowed,
                value: payable.then_some(value),
            };
            let asking = Asking {
                queries: &mut queries,
                solver: request.budget.solver,
                deadline,
                query_time: request.budget.query_time,
                spent: &mut answer.spent,
            };
            if let Some(found) = found(&mut pool, options, &path, &inputs, asking)? {
                answer.found.push(Found { value_arg, ..found });
            }
        }
        answer.spent.solve += started.elapsed();
    }
    answer.spent.queries = request.budget.queries - queries;
    answer.keyed.sort_unstable_by_key(|keyed| keyed.at);
    answer.keyed.dedup();
    // With an input fixed, a path no input runs may have one at another value.
    answer.complete = answer.cut.is_none()
        && !narrowed
        && answer.spent.fixed == 0
        && answer.found.len() == answer.spent.returned
        && one_shape;
    if let Some(why) = &answer.cut {
        for found in &mut answer.found {
            found.label = Label::Hint(why.clone());
        }
    }
    Ok(answer)
}

/// Whether `code` may see its caller: it reads `CALLER` or `ORIGIN`, or runs other code in
/// its own frame, where `CALLER` is its caller still. The compiler's metadata at the end, a
/// CBOR map whose length the last two bytes give, isn't code and is left out.
fn reads_sender(code: &[u8]) -> bool {
    let code = match code {
        [.., high, low] => {
            let trailer = usize::from(u16::from_be_bytes([*high, *low])) + 2;
            code.len()
                .checked_sub(trailer)
                .filter(|&end| matches!(code.get(end), Some(0xa1..=0xa4)))
                .and_then(|end| code.get(..end))
                .unwrap_or(code)
        }
        _ => code,
    };
    Program::decode(code).instrs().iter().any(|instr| {
        matches!(
            instr.op,
            Opcode::Caller | Opcode::Origin | Opcode::DelegateCall | Opcode::CallCode
        )
    })
}

/// The top-level scalar arguments of `args` a request asked at a call fixes at their
/// `values`: booleans, fixed bytes, and addresses whose value is a member of `addresses`.
fn taken(args: &[Arg], values: &[ArgValue<U256>], addresses: &AddressPool) -> Vec<usize> {
    args.iter()
        .zip(values)
        .enumerate()
        .filter(|(_, (arg, value))| match arg.value {
            ArgValue::Scalar(Scalar::Address, _) => match **value {
                ArgValue::Scalar(_, word) => {
                    addresses.members.contains(&Address::from_word(word.into()))
                }
                ArgValue::Bytes { .. } | ArgValue::Array { .. } | ArgValue::Tuple(_) => false,
            },
            ArgValue::Scalar(Scalar::Bool | Scalar::FixedBytes(_), _) => true,
            ArgValue::Scalar(Scalar::Uint(_) | Scalar::Int(_), _)
            | ArgValue::Bytes { .. }
            | ArgValue::Array { .. }
            | ArgValue::Tuple(_) => false,
        })
        .map(|(at, _)| at)
        .collect()
}

/// Of `keyed`, those whose argument in `args` is a scalar still symbolic.
fn unfixed(pool: &ExprPool, args: &[Arg], keyed: &[Keyed]) -> Vec<Keyed> {
    keyed
        .iter()
        .copied()
        .filter(|keyed| {
            args.get(keyed.at).is_some_and(|arg| {
                matches!(arg.value, ArgValue::Scalar(_, leaf) if matches!(pool.node(leaf), Node::Var(_)))
            })
        })
        .collect()
}

/// `values` with each argument of `keyed` whose mapping lists keys, none of them its value,
/// at one of those keys: the one its value picks, so calls at different values spread over
/// them.
fn listed_values(
    request: &Request<'_>,
    keyed: &[Keyed],
    values: &[ArgValue<U256>],
) -> Vec<ArgValue<U256>> {
    let mut values = values.to_vec();
    for keyed in keyed {
        let Some((account, base)) = keyed.mapping else {
            continue;
        };
        let Some(ArgValue::Scalar(_, value)) = values.get_mut(keyed.at) else {
            continue;
        };
        let listed = listed(request, account, base);
        if listed.is_empty() || listed.contains(value) {
            continue;
        }
        let pick = *value % U256::from(listed.len());
        if let Some(&key) = usize::try_from(pick).ok().and_then(|at| listed.get(at)) {
            *value = key;
        }
    }
    values
}

/// The keys the mapping at slot `base` of `account` holds a value for, as far as its storage
/// before the request shows: those of the keys below 256 and of the keys the campaign hashed
/// with `base` whose value, or a field of it, isn't zero. A fork account's slots no call has
/// fetched aren't known, so its keys may be missing.
fn listed(request: &Request<'_>, account: Address, base: U256) -> Vec<U256> {
    /// Fields of a mapping's value looked at, as a struct's.
    const FIELDS: u8 = 16;
    let storage = if account == request.env.address {
        Some(&request.env.storage)
    } else {
        request
            .env
            .accounts
            .get(&account)
            .map(|account| &account.storage)
    };
    let slots = match storage {
        Some(InitialStorage::Concrete(slots) | InitialStorage::Fork(slots)) => slots,
        Some(InitialStorage::Symbolic) | None => return Vec::new(),
    };
    let hashed = request.preimages.iter().filter_map(|preimage| {
        let (key, slot) = preimage.split_at_checked(32)?;
        (slot.len() == 32 && U256::from_be_slice(slot) == base).then(|| U256::from_be_slice(key))
    });
    let mut keys: Vec<U256> = (0..256u64).map(U256::from).chain(hashed).collect();
    keys.sort_unstable();
    keys.dedup();
    keys.retain(|key| {
        let mut bytes = key.to_be_bytes::<32>().to_vec();
        bytes.extend(base.to_be_bytes::<32>());
        let slot = U256::from_be_bytes(keccak256(bytes).0);
        let last = slot.saturating_add(U256::from(FIELDS - 1));
        slots.range(slot..=last).any(|(_, value)| !value.is_zero())
    });
    keys
}

/// The slot of the mapping `key` reads an entry of, when its key is `var` itself (or `var`
/// widened to a word): `key` is `keccak256(var . slot)`, plus a field's offset perhaps.
fn mapping_of(pool: &ExprPool, key: ExprId, var: VarId) -> Option<U256> {
    let mut entry = key;
    if let &Node::Bin(BinOp::Add, a, b) = pool.node(key) {
        if pool.const_value(a).is_some() {
            entry = b;
        } else if pool.const_value(b).is_some() {
            entry = a;
        }
    }
    let &Node::Apply { fun, args } = pool.node(entry) else {
        return None;
    };
    if pool.fun(fun).interpretation != Some(Interpretation::Keccak) {
        return None;
    }
    let &[mut word, slot] = pool.args(args) else {
        return None;
    };
    if let &Node::ZeroExtend { by: _, arg } = pool.node(word) {
        word = arg;
    }
    (*pool.node(word) == Node::Var(var))
        .then(|| pool.const_value(slot))
        .flatten()
}

/// The first top-level `uint` argument whose value in `values` is `value`.
fn equal_uint(args: &[Arg], values: &[ArgValue<U256>], value: U256) -> Option<usize> {
    args.iter().zip(values).position(|(arg, given)| {
        matches!(arg.value, ArgValue::Scalar(Scalar::Uint(_), _))
            && matches!(*given, ArgValue::Scalar(Scalar::Uint(_), word) if word == value)
    })
}

/// The value a call sends: argument `value_arg` of `call`, as a word, if the value is tied to
/// it; else `free`, a variable.
fn sent(pool: &mut ExprPool, call: &abi::Call, value_arg: Option<usize>, free: ExprId) -> ExprId {
    let tied = value_arg
        .and_then(|at| call.args.get(at))
        .and_then(|arg| match arg.value {
            ArgValue::Scalar(Scalar::Uint(width), leaf) => Some((width, leaf)),
            ArgValue::Scalar(
                Scalar::Int(_) | Scalar::Address | Scalar::Bool | Scalar::FixedBytes(_),
                _,
            )
            | ArgValue::Bytes { .. }
            | ArgValue::Array { .. }
            | ArgValue::Tuple(_) => None,
        });
    tied.map_or(free, |(width, leaf)| {
        sorted(pool.zero_extend(256 - width.bits(), leaf))
    })
}

/// The top-level scalar arguments of `args` that `values` has a scalar for, by index, with
/// their variables.
fn fixable(pool: &ExprPool, args: &[Arg], values: &[ArgValue<U256>]) -> Vec<(usize, VarId)> {
    args.iter()
        .zip(values)
        .enumerate()
        .filter_map(|(at, (arg, value))| {
            if let (&ArgValue::Scalar(_, leaf), ArgValue::Scalar(..)) = (&arg.value, value)
                && let &Node::Var(var) = pool.node(leaf)
            {
                Some((at, var))
            } else {
                None
            }
        })
        .collect()
}

/// The arguments of `watched` a storage key one of `paths` read is made of, each with the
/// mapping of the first such key, if it was one keyed by the argument itself.
fn keyed_by(pool: &ExprPool, paths: &[Path], watched: &[(usize, VarId)]) -> Vec<Keyed> {
    let mut keyed: Vec<Keyed> = Vec::new();
    let mut keys = FxHashSet::default();
    for path in paths {
        let Some(access) = &path.access else {
            continue;
        };
        for read in &access.reads {
            let Word::Symbolic(key) = read.key else {
                continue;
            };
            if !keys.insert(key) {
                continue;
            }
            let vars = pool.free_vars(key);
            for &(at, var) in watched {
                if vars.contains(&var) && keyed.iter().all(|keyed| keyed.at != at) {
                    let mapping = mapping_of(pool, key, var).map(|base| (read.account, base));
                    keyed.push(Keyed { at, mapping });
                }
            }
        }
    }
    keyed.sort_unstable_by_key(|keyed| keyed.at);
    keyed
}

/// Whether `path` changes storage: a failed transaction lists no writes.
fn changes_storage(path: &Path) -> bool {
    path.access
        .as_ref()
        .is_some_and(|access| !access.writes.is_empty())
}

/// The index of the first of `paths` past the first `from` that reached `goal`.
fn reached(goal: &Goal, paths: &[Path], from: usize) -> Option<usize> {
    paths
        .iter()
        .skip(from)
        .position(|path| goal.reached(path))
        .map(|at| at + from)
}

/// `call` with each argument at `fixed` set to its value in `values`.
#[expect(
    clippy::expect_used,
    reason = "each variable is replaced by a constant of its own width"
)]
pub(super) fn fix(
    pool: &mut ExprPool,
    mut call: abi::Call,
    fixed: &[usize],
    values: &[ArgValue<U256>],
) -> abi::Call {
    let mut images = FxHashMap::default();
    for &at in fixed {
        let (Some(arg), Some(&ArgValue::Scalar(_, value))) =
            (call.args.get_mut(at), values.get(at))
        else {
            continue;
        };
        let ArgValue::Scalar(scalar, leaf) = arg.value else {
            continue;
        };
        let &Node::Var(var) = pool.node(leaf) else {
            continue;
        };
        let Sort::BitVec(width) = pool.sort(leaf) else {
            continue;
        };
        let constant = sorted(pool.bv_const(value & width.mask(), width));
        images.insert(var, constant);
        arg.value = ArgValue::Scalar(scalar, constant);
    }
    let roots: Vec<ExprId> = call
        .calldata
        .iter()
        .filter_map(|byte| match *byte {
            Byte::Symbolic(id) => Some(id),
            Byte::Concrete(_) => None,
        })
        .collect();
    let rebuilt = pool
        .substitute(&roots, &images)
        .expect("a constant of its variable's width");
    for byte in &mut call.calldata {
        if let Byte::Symbolic(id) = *byte {
            let image = rebuilt.get(&id).copied().unwrap_or(id);
            *byte = match pool.const_value(image) {
                Some(value) => Byte::Concrete(value.to::<u8>()),
                None => Byte::Symbolic(image),
            };
        }
    }
    call
}

/// What deciding one path's domain may spend, and where it counts what it did.
struct Asking<'a> {
    queries: &'a mut usize,
    solver: bool,
    deadline: Instant,
    query_time: Duration,
    spent: &'a mut Spent,
}

impl Asking<'_> {
    /// A solver given what is left of the request's time, at most a query's, `None` if
    /// nothing is.
    fn timed(&self, options: &Options) -> Option<Solver> {
        let ms = query_ms(self.deadline, self.query_time, Instant::now())?;
        Some(options.solver.clone().with_time_limit_ms(ms))
    }
}

/// The milliseconds a query asked at `now` may take: what is left before `deadline`, at
/// most `query_time`, `None` if not a whole one is.
fn query_ms(deadline: Instant, query_time: Duration, now: Instant) -> Option<u64> {
    let left = deadline.checked_duration_since(now)?.min(query_time);
    let ms = u64::try_from(left.as_millis()).unwrap_or(u64::MAX);
    (ms > 0).then_some(ms)
}

/// A request's inputs as the engine named them.
struct Inputs<'a> {
    args: &'a [Arg],
    sender: ExprId,
    /// That the sender is one of the request's.
    allowed: ExprId,
    value: Option<ExprId>,
}

/// `path`'s domain, `None` if no witness of it could be had.
fn found(
    pool: &mut ExprPool,
    options: &Options,
    path: &Path,
    inputs: &Inputs<'_>,
    mut asking: Asking<'_>,
) -> Result<Option<Found>, SolverError> {
    let started = Instant::now();
    let model = witness(pool, options, path, &mut asking);
    asking.spent.witness += started.elapsed();
    let Some(model) = model? else {
        return Ok(None);
    };
    let started = Instant::now();
    let constraints = path.state.constraints().to_vec();
    let mut bounds = Bounds::new(pool, &constraints);
    let mut pieces = |pool: &ExprPool, id: ExprId| -> Pieces {
        bounds
            .pieces(pool, id)
            .map_or_else(Vec::new, |pieces| pieces.into_iter().collect())
    };
    let mut leaves = Vec::new();
    for arg in inputs.args {
        arg.value.map(&mut |leaf| leaves.push(pieces(pool, leaf)));
    }
    let sender = pieces(pool, inputs.sender);
    // A function that isn't payable is sent none, so its value has no box.
    let value = inputs
        .value
        .map_or_else(Vec::new, |value| pieces(pool, value));
    let witness = Witness {
        args: inputs
            .args
            .iter()
            .map(|arg| arg.value.map(&mut |leaf| bv(pool, &model, leaf)))
            .collect(),
        sender: Address::from_word(bv(pool, &model, inputs.sender).into()),
        value: inputs
            .value
            .map_or(U256::ZERO, |value| bv(pool, &model, value)),
    };
    let mut boxes: Vec<(ExprId, &Pieces)> = Vec::new();
    let mut leaf_ids = Vec::new();
    for arg in inputs.args {
        arg.value.map(&mut |leaf| leaf_ids.push(leaf));
    }
    boxes.extend(leaf_ids.iter().copied().zip(&leaves));
    boxes.push((inputs.sender, &sender));
    if let Some(id) = inputs.value {
        boxes.push((id, &value));
    }
    asking.spent.bounds += started.elapsed();
    let started = Instant::now();
    let label = exact(
        pool,
        options,
        (&constraints, inputs.allowed, &boxes, &model),
        &mut asking,
    );
    asking.spent.exact += started.elapsed();
    let label = label?;
    Ok(Some(Found {
        leaves,
        sender,
        value,
        label,
        witness,
        value_arg: None,
    }))
}

/// A model of `path`: its witness, or the solver's while queries remain and the solver may
/// be asked.
fn witness(
    pool: &mut ExprPool,
    options: &Options,
    path: &Path,
    asking: &mut Asking<'_>,
) -> Result<Option<Model>, SolverError> {
    if let Some(witness) = path.state.witness() {
        let mut all = pool.bool_const(true);
        for &constraint in path.state.constraints() {
            all = sorted(pool.and(all, constraint));
        }
        if let Some(real) = super::real_witness(pool, witness, all) {
            return Ok(Some(real));
        }
    }
    if *asking.queries == 0 || !asking.solver {
        return Ok(None);
    }
    let Some(solver) = asking.timed(options) else {
        return Ok(None);
    };
    *asking.queries -= 1;
    let always = pool.bool_const(true);
    let asker = Asker {
        solver: &solver,
        ..options.asker()
    };
    Ok(match decide(pool, path, always, None, asker)? {
        Decision::Fails { model, .. } => Some(model),
        Decision::Holds | Decision::Unknown { .. } => None,
    })
}

/// Whether every point of the product of `boxes` from an `allowed` sender satisfies
/// `constraints`, `model` one such point. First the branch checker, a condition at a time:
/// the boxes imply the path when each condition's negation is infeasible inside them. What
/// it can't decide goes to the solver as one query for a point that leaves the path, while
/// queries remain and the solver may be asked. The senders are a list, which no box holds
/// exactly.
fn exact(
    pool: &mut ExprPool,
    options: &Options,
    (constraints, allowed, boxes, model): (&[ExprId], ExprId, &[(ExprId, &Pieces)], &Model),
    asking: &mut Asking<'_>,
) -> Result<Label, SolverError> {
    let mut inside = allowed;
    for &(id, pieces) in boxes {
        let within = in_pieces(pool, id, pieces);
        inside = sorted(pool.and(inside, within));
    }
    let mut undecided = false;
    for &constraint in constraints {
        let leaves = sorted(pool.not(constraint));
        match ouroboros_branch::check(pool, &[inside], model, leaves, BranchBudget::default()) {
            Feasibility::Infeasible => {}
            Feasibility::Feasible(_) => {
                asking.spent.branch_left += 1;
                return Ok(Label::Hint(
                    "some point of the boxes leaves the path".into(),
                ));
            }
            Feasibility::Inconclusive => undecided = true,
        }
    }
    if !undecided {
        asking.spent.branch_exact += 1;
        return Ok(Label::Exact);
    }
    asking.spent.branch_undecided += 1;
    if !asking.solver {
        return Ok(Label::Hint("the branch checker couldn't decide".into()));
    }
    if *asking.queries == 0 {
        return Ok(Label::Hint("out of queries".into()));
    }
    let Some(solver) = asking.timed(options) else {
        return Ok(Label::Hint("out of time".into()));
    };
    *asking.queries -= 1;
    let mut path = pool.bool_const(true);
    for &constraint in constraints {
        path = sorted(pool.and(path, constraint));
    }
    let leaves = sorted(pool.not(path));
    let query = sorted(pool.and(inside, leaves));
    let axioms = sorted(keccak_axioms(pool, query));
    let query = sorted(pool.and(query, axioms));
    let axioms = sorted(crypto_axioms(pool, query));
    let query = sorted(pool.and(query, axioms));
    let Ok(script) = print(pool, query) else {
        return Ok(Label::Hint("the query couldn't be printed".into()));
    };
    let conjuncts = conjuncts(pool, query);
    let asker = Asker {
        solver: &solver,
        ..options.asker()
    };
    let (checked, _, _) = checked_with_cuts(pool, &script, &conjuncts, asker, false);
    Ok(match checked?.verdict {
        SolverVerdict::Unsat => Label::Exact,
        SolverVerdict::Sat(_) | SolverVerdict::SatAbstracted(_) => {
            Label::Hint("some point of the boxes leaves the path".into())
        }
        SolverVerdict::Unknown { reason } => Label::Hint(format!("the query: {reason}")),
    })
}

/// `id` lies in one of `pieces`: within its range with its known bits. No pieces is no bound.
fn in_pieces(pool: &mut ExprPool, id: ExprId, pieces: &[Abs]) -> ExprId {
    let Some(width) = width_of(pool, id) else {
        return pool.bool_const(true);
    };
    if pieces.is_empty() {
        return pool.bool_const(true);
    }
    let mut any = pool.bool_const(false);
    for piece in pieces {
        let lo = sorted(pool.bv_const(piece.lo(), width));
        let hi = sorted(pool.bv_const(piece.hi(), width));
        let below = sorted(pool.ult(id, lo));
        let above = sorted(pool.ult(hi, id));
        let outside = sorted(pool.or(below, above));
        let mut within = sorted(pool.not(outside));
        let known = piece.ones() | piece.zeros();
        if !known.is_zero() {
            let mask = sorted(pool.bv_const(known, width));
            let masked = sorted(pool.bin(ouroboros_expr::BinOp::And, id, mask));
            let ones = sorted(pool.bv_const(piece.ones(), width));
            let bits = sorted(pool.eq(masked, ones));
            within = sorted(pool.and(within, bits));
        }
        any = sorted(pool.or(any, within));
    }
    any
}

/// The bitvector `id`'s width.
fn width_of(pool: &ExprPool, id: ExprId) -> Option<Width> {
    match pool.sort(id) {
        Sort::BitVec(width) => Some(width),
        Sort::Bool | Sort::Array { .. } => None,
    }
}

/// `var`, a 160-bit variable, is one of `senders`.
fn one_of(pool: &mut ExprPool, var: ExprId, senders: &[Address]) -> ExprId {
    let mut any = pool.bool_const(false);
    for sender in senders {
        let constant =
            sorted(pool.bv_const(U256::from_be_slice(sender.as_slice()), Width::ADDRESS));
        let equal = sorted(pool.eq(var, constant));
        any = sorted(pool.or(any, equal));
    }
    any
}

/// The bitvector `id`'s value under `model`, zero for one it leaves out.
pub(super) fn bv(pool: &ExprPool, model: &Model, id: ExprId) -> U256 {
    match eval(pool, model, id) {
        Value::Bv { value, width: _ } => value,
        Value::Bool(_) | Value::Array(_) => U256::ZERO,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_query_gets_the_requests_time_left_up_to_its_own_limit() {
        let now = Instant::now();
        let second = Duration::from_secs(1);
        assert_eq!(query_ms(now + 2 * second, second, now), Some(1000));
        assert_eq!(
            query_ms(now + Duration::from_millis(300), second, now),
            Some(300)
        );
        assert_eq!(
            query_ms(now + Duration::from_micros(500), second, now),
            None
        );
        assert_eq!(query_ms(now, second, now + second), None);
    }
}
