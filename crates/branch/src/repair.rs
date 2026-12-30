//! Witness repair: when the path's witness falsifies the condition, try small changes to
//! one variable, or one entry of an unknown function's table, at a time until every
//! conjunct holds.
//!
//! Candidates come from the conjuncts the model falsifies, in a fixed order: values that
//! make a compared term hit its target, worked back to a variable through invertible
//! operators (a product only by an odd factor, which has an inverse); values that bring a
//! compared term into the range that flips its comparison; then the constants
//! of those conjuncts (and their neighbours) for each variable; then a few standard values
//! for each (1, 2, powers of two, the signed extremes, all ones); then flipped Bool
//! variables. A candidate is kept if it makes more conjuncts hold. When none does alone,
//! each is tried again with every equality it leaves failing solved for another variable:
//! one level of follow-up, so `i := 30` can bring `f == i + a * t` along by changing `f`.
//! Conditions over several variables are fixed one change at a time, with one exception: a
//! product whose factors are both zero, as in the witness most paths start with, moves with
//! neither alone, so one becomes 1 and the other takes the product's value.
//!
//! A remainder is hit by solving the congruence for a factor of its dividend, through the
//! other factor's inverse modulo the divisor.
//!
//! Inversion keeps the model's value in bits an operator drops (outside a mask, shifted
//! out), so it is exact only when those operators sit outside any addition: under one,
//! the kept bits can carry into bits an inner shift needs, and the candidate misses.
//!
//! An application of an unknown function, such as a fork's unfetched slots, is a value of
//! its own at its arguments' values: inversion that reaches one sets that table entry.
//! Without it a side that needs such a value other than the witness's could only come
//! back inconclusive, and the path then lost its witness for every check after. A change
//! that moves an application's arguments, such as a new address under a mapping key's
//! hash, carries its value along where the table has none at the new arguments: else
//! every balance read there would turn zero and the change would break the conjuncts
//! those reads keep.

use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;

use alloy_primitives::U256;
use fixedbitset::FixedBitSet;
use ouroboros_expr::{
    BinOp, Evaluator, ExprId, ExprPool, FunId, Interpretation, Model, Node, Sort, SortError, Value,
    Values, VarId, Width,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::knowledge::width_of;

/// How many nodes [`repair`] may evaluate again in all. A path that reads calldata at unknown
/// offsets has conjuncts of 50,000 nodes, most of them under every candidate's change, and
/// repair fails on 98 in 100 of its sides (UniswapV4Router04): 64 candidates took 0.1 s each
/// time.
const REPAIR_NODES: usize = 1 << 19;

/// A model that satisfies every conjunct, found within `budget` candidate evaluations and
/// [`REPAIR_NODES`].
///
/// Every candidate is tried in place on one [`Trial`]: only the nodes that read what it
/// changes are evaluated again, and a rejected one is undone. A fresh evaluation per
/// candidate was 9% of Test116's instructions, and on a fork, where an unfetched slot is an
/// unknown function's application, a fresh model and evaluator per candidate and
/// application was 91% of a run of UniswapV4Router04.
pub(crate) fn repair(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    witness: &Model,
    budget: u32,
) -> Option<Model> {
    let conjuncts = flatten(pool, conjuncts);
    let mut trial = Trial::new(pool, &conjuncts, witness)?;
    let mut holds = FixedBitSet::with_capacity(conjuncts.len());
    trial.evaluate(|evaluator| {
        for (i, &conjunct) in conjuncts.iter().enumerate() {
            holds.set(i, is_true(evaluator, conjunct));
        }
    });
    let mut failing = falsified(&conjuncts, &holds);
    let mut tried = FxHashSet::default();
    let mut left = budget;
    while !failing.is_empty() {
        let mut improved = None;
        let mut unhelpful = Vec::new();
        let wanted = usize::try_from(left).map_or(usize::MAX, |left| left.saturating_add(1));
        let changes =
            trial.evaluate(|evaluator| candidates(pool, evaluator, &failing, &tried, wanted));
        for change in changes {
            tried.insert(change.clone());
            left = left.checked_sub(1)?;
            if trial.apply(change.clone()).is_err() {
                trial.undo_to(0);
                continue;
            }
            if trial.work > REPAIR_NODES {
                return None;
            }
            improved = trial.improves(&conjuncts, &holds);
            if improved.is_some() {
                break;
            }
            trial.undo_to(0);
            unhelpful.push(change);
        }
        // No change helps alone: each again, with what it breaks solved for.
        if improved.is_none() {
            for change in unhelpful {
                let made = followed(&mut trial, &conjuncts, change);
                if trial.work > REPAIR_NODES {
                    return None;
                }
                if !made {
                    trial.undo_to(0);
                    continue;
                }
                left = left.checked_sub(1)?;
                improved = trial.improves(&conjuncts, &holds);
                if improved.is_some() {
                    break;
                }
                trial.undo_to(0);
            }
        }
        holds = improved?;
        failing = falsified(&conjuncts, &holds);
        trial.undo.clear();
    }
    Some(trial.model)
}

/// The model repair is changing, with its nodes' values and how to undo the changes that
/// aren't accepted yet.
///
/// The model's tables have an entry for every application of an unknown function at its
/// arguments' values, so an entry added where a change moves one never gives another
/// application a new value.
struct Trial<'a> {
    pool: &'a ExprPool,
    readers: Readers<'a>,
    model: Model,
    values: Values,
    undo: Vec<Undo>,
    /// Nodes forgotten so far, each evaluated again if it is read, with signatures and stores
    /// weighted by their cost.
    work: usize,
}

/// One step back to the model before a change.
struct Undo {
    before: Before,
    /// The nodes whose values the step changes; none for an entry carried along, whose
    /// application is among those of the change that moved it.
    reads: Option<Rc<Reads>>,
}

enum Before {
    Var(VarId, Option<Value>),
    Entry {
        fun: FunId,
        args: Vec<Value>,
        value: Option<Value>,
    },
}

impl<'a> Trial<'a> {
    /// `None` if a table of `witness` doesn't fit its function's sorts.
    fn new(pool: &'a ExprPool, conjuncts: &[ExprId], witness: &Model) -> Option<Self> {
        let readers = Readers::new(pool, conjuncts);
        let mut trial = Self {
            pool,
            readers,
            model: witness.clone(),
            values: Values::new(),
            undo: Vec::new(),
            work: 0,
        };
        let applications = unknown_applications(pool, conjuncts);
        let values = trial.evaluate(|evaluator| {
            applications
                .iter()
                .map(|&id| evaluator.eval(id))
                .collect::<Vec<Value>>()
        });
        trial.carry(&applications, values).ok()?;
        trial.undo.clear();
        Some(trial)
    }

    fn evaluate<T>(&mut self, with: impl FnOnce(&mut Evaluator<'_>) -> T) -> T {
        let values = std::mem::take(&mut self.values);
        let mut evaluator = Evaluator::with_values(self.pool, &self.model, values);
        let out = with(&mut evaluator);
        self.values = evaluator.into_values();
        out
    }

    fn improves(&mut self, conjuncts: &[ExprId], holds: &FixedBitSet) -> Option<FixedBitSet> {
        let now = self.evaluate(|evaluator| improves(evaluator, conjuncts, holds));
        #[cfg(debug_assertions)]
        assert_eq!(
            now,
            improves(
                &mut Evaluator::new(self.pool, &self.model),
                conjuncts,
                holds
            ),
            "repair's kept values went stale"
        );
        now
    }

    /// Makes `change`, carrying along the values of the applications whose arguments it
    /// moves. On an error, some of it may be made: undo it.
    fn apply(&mut self, change: Change) -> Result<(), SortError> {
        match change {
            Change::Var(var, value) => self.assign(var, value),
            Change::Pair((a, x), (b, y)) => {
                self.assign(a, x)?;
                self.assign(b, y)
            }
            Change::Entry { fun, args, value } => {
                let reads = self.readers.of(Input::Fun(fun));
                let moved = self.moved(&reads);
                self.define(fun, args, value, Some(Rc::clone(&reads)))?;
                self.carry(&reads.moved, moved)
            }
        }
    }

    fn assign(&mut self, var: VarId, value: Value) -> Result<(), SortError> {
        let reads = self.readers.of(Input::Var(var));
        let moved = self.moved(&reads);
        let before = self.model.var(var).cloned();
        self.model.assign(self.pool, var, value)?;
        self.forget(&reads);
        self.undo.push(Undo {
            before: Before::Var(var, before),
            reads: Some(Rc::clone(&reads)),
        });
        self.carry(&reads.moved, moved)
    }

    fn define(
        &mut self,
        fun: FunId,
        args: Vec<Value>,
        value: Value,
        reads: Option<Rc<Reads>>,
    ) -> Result<(), SortError> {
        let before = self.model.entry(fun, &args).cloned();
        self.model.define(self.pool, fun, args.clone(), value)?;
        if let Some(reads) = &reads {
            self.forget(reads);
        }
        self.undo.push(Undo {
            before: Before::Entry {
                fun,
                args,
                value: before,
            },
            reads,
        });
        Ok(())
    }

    fn forget(&mut self, reads: &Reads) {
        self.values.forget(&reads.nodes);
        self.work = self.work.saturating_add(reads.cost());
    }

    /// The values the applications `reads` moves have before it does.
    fn moved(&mut self, reads: &Reads) -> Vec<Value> {
        self.evaluate(|evaluator| reads.moved.iter().map(|&id| evaluator.eval(id)).collect())
    }

    /// Gives each of `applications`, children first, its value in `values` where its table
    /// has no entry at its arguments' values now.
    fn carry(&mut self, applications: &[ExprId], values: Vec<Value>) -> Result<(), SortError> {
        for (&id, value) in applications.iter().zip(values) {
            let &Node::Apply { fun, args } = self.pool.node(id) else {
                continue;
            };
            let args: Vec<Value> = {
                let args = self.pool.args(args);
                self.evaluate(|evaluator| args.iter().map(|&arg| evaluator.eval(arg)).collect())
            };
            if self.model.entry(fun, &args).is_none() {
                self.define(fun, args, value, None)?;
            }
        }
        Ok(())
    }

    /// Undoes the changes made after the first `len` steps.
    fn undo_to(&mut self, len: usize) {
        for Undo { before, reads } in self.undo.drain(len..).rev() {
            #[expect(
                clippy::expect_used,
                reason = "the model held this value of its own sort a moment ago"
            )]
            match before {
                Before::Var(var, Some(value)) => self
                    .model
                    .assign(self.pool, var, value)
                    .expect("a variable's old value fits its sort"),
                Before::Var(var, None) => self.model.unassign(var),
                Before::Entry {
                    fun,
                    args,
                    value: Some(value),
                } => self
                    .model
                    .define(self.pool, fun, args, value)
                    .expect("an entry's old value fits its sort"),
                Before::Entry {
                    fun,
                    args,
                    value: None,
                } => self.model.undefine(fun, &args),
            }
            if let Some(reads) = reads {
                self.values.forget(&reads.nodes);
            }
        }
    }
}

/// What a change sets.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Input {
    Var(VarId),
    /// An entry of an unknown function's table.
    Fun(FunId),
}

/// The nodes that read an input, children before parents.
struct Reads {
    nodes: Vec<ExprId>,
    /// Those of them that are applications of unknown functions whose arguments read it.
    moved: Vec<ExprId>,
    /// How many of them are an operation on secp256k1.
    signatures: usize,
    /// How many of them are a store.
    stores: usize,
}

impl Reads {
    /// What evaluating them costs, in nodes of ordinary arithmetic.
    fn cost(&self) -> usize {
        self.nodes
            .len()
            .saturating_add(self.signatures.saturating_mul(SIGNATURE_COST))
            .saturating_add(self.stores.saturating_mul(STORE_COST))
    }
}

/// What one store costs, in nodes: about 1 µs, as the array before it is kept and each store
/// copies a path of its tree. Counted as one node, the sweeps of ButterSwap's router over a
/// fork's storage took 85% of the run. [`repair`] pays it too: it evaluates the same stores.
const STORE_COST: usize = 64;

/// What one operation on secp256k1 costs, in nodes: over 100 µs. Counted as one node each,
/// the recoveries of OpenZeppelin's `delegateBySig` kept one branch busy for minutes.
const SIGNATURE_COST: usize = 1 << 14;

fn is_signature(pool: &ExprPool, id: ExprId) -> bool {
    let &Node::Apply { fun, args: _ } = pool.node(id) else {
        return false;
    };
    match pool.fun(fun).interpretation {
        Some(
            Interpretation::VmAddr
            | Interpretation::SignV
            | Interpretation::SignR
            | Interpretation::SignS
            | Interpretation::EcRecover,
        ) => true,
        Some(
            Interpretation::Keccak
            | Interpretation::Precompile {
                address: _,
                part: _,
            },
        )
        | None => false,
    }
}

/// For each input a candidate changes, the nodes under the conjuncts that read it, found on
/// its first change.
struct Readers<'a> {
    pool: &'a ExprPool,
    /// The conjuncts' nodes in ID order, so children come before the nodes that read them.
    nodes: Vec<ExprId>,
    of: FxHashMap<Input, Rc<Reads>>,
}

impl<'a> Readers<'a> {
    fn new(pool: &'a ExprPool, conjuncts: &[ExprId]) -> Self {
        let mut nodes = pool.reachable_all(conjuncts);
        nodes.sort_unstable();
        Self {
            pool,
            nodes,
            of: FxHashMap::default(),
        }
    }

    fn of(&mut self, input: Input) -> Rc<Reads> {
        let (pool, nodes) = (self.pool, &self.nodes);
        let reads = self.of.entry(input).or_insert_with(|| {
            let mut read = FixedBitSet::with_capacity(nodes.len());
            let mut out = Reads {
                nodes: Vec::new(),
                moved: Vec::new(),
                signatures: 0,
                stores: 0,
            };
            for (i, &id) in nodes.iter().enumerate() {
                let is_input = match (input, pool.node(id)) {
                    (Input::Var(var), Node::Var(v)) => *v == var,
                    (Input::Fun(fun), Node::Apply { fun: f, args: _ }) => *f == fun,
                    (Input::Var(_) | Input::Fun(_), _) => false,
                };
                let mut below = false;
                pool.for_each_child(id, |child| {
                    below |= nodes
                        .binary_search(&child)
                        .is_ok_and(|position| read.contains(position));
                });
                if is_input || below {
                    read.insert(i);
                    out.nodes.push(id);
                    out.signatures += usize::from(is_signature(pool, id));
                    out.stores += usize::from(matches!(pool.node(id), Node::Store { .. }));
                }
                if below && is_unknown_application(pool, id) {
                    out.moved.push(id);
                }
            }
            Rc::new(out)
        });
        Rc::clone(reads)
    }
}

fn is_unknown_application(pool: &ExprPool, id: ExprId) -> bool {
    matches!(pool.node(id), &Node::Apply { fun, args: _ }
        if pool.fun(fun).interpretation.is_none())
}

/// The applications of unknown functions in `conjuncts`, children before parents.
fn unknown_applications(pool: &ExprPool, conjuncts: &[ExprId]) -> Vec<ExprId> {
    let mut found: Vec<ExprId> = pool
        .reachable_all(conjuncts)
        .into_iter()
        .filter(|&id| is_unknown_application(pool, id))
        .collect();
    // Hash-consing gives children smaller IDs than their parents.
    found.sort_unstable();
    found
}

/// Which conjuncts hold under the evaluator's model, if fewer fail than in `holds`. Stops
/// as soon as that is ruled out: when no failing conjunct holds, or when as many holding
/// ones break as failing ones hold.
fn improves(
    evaluator: &mut Evaluator<'_>,
    conjuncts: &[ExprId],
    holds: &FixedBitSet,
) -> Option<FixedBitSet> {
    let mut now = holds.clone();
    let mut fixed = 0usize;
    for (i, &conjunct) in conjuncts.iter().enumerate() {
        if !holds.contains(i) && is_true(evaluator, conjunct) {
            now.insert(i);
            fixed += 1;
        }
    }
    let mut broken = 0usize;
    for (i, &conjunct) in conjuncts.iter().enumerate() {
        if fixed == 0 || broken >= fixed {
            return None;
        }
        if holds.contains(i) && !is_true(evaluator, conjunct) {
            now.set(i, false);
            broken += 1;
        }
    }
    (broken < fixed).then_some(now)
}

/// Makes `first`, then for each equality that fails after it, a change that solves it, of a
/// variable not changed before or an unknown function's entry, in conjunct order: one level of
/// follow-up changes. False if none of them can be solved that way.
fn followed(trial: &mut Trial<'_>, conjuncts: &[ExprId], first: Change) -> bool {
    let pool = trial.pool;
    let mut changed = Vec::new();
    match &first {
        Change::Var(var, _) => changed.push(*var),
        Change::Pair((a, _), (b, _)) => changed.extend([*a, *b]),
        Change::Entry { .. } => {}
    }
    if trial.apply(first).is_err() {
        return false;
    }
    let mut followed = false;
    for &conjunct in conjuncts {
        let &Node::Eq(a, b) = pool.node(conjunct) else {
            continue;
        };
        let solved = trial.evaluate(|evaluator| {
            if is_true(evaluator, conjunct) {
                return None;
            }
            // Solving for a variable already changed would undo that change.
            [(a, b), (b, a)].into_iter().find_map(|(term, other)| {
                let target = bv_value(evaluator, other)?;
                invert(pool, evaluator, term, target).filter(
                    |change| !matches!(change, Change::Var(var, _) if changed.contains(var)),
                )
            })
        });
        let Some(change) = solved else {
            continue;
        };
        let var = match &change {
            Change::Var(var, _) => Some(*var),
            Change::Pair(_, _) | Change::Entry { .. } => None,
        };
        let made = trial.undo.len();
        if trial.apply(change).is_err() {
            trial.undo_to(made);
            continue;
        }
        changed.extend(var);
        followed = true;
    }
    followed
}

fn is_true(evaluator: &mut Evaluator<'_>, id: ExprId) -> bool {
    evaluator.eval(id) == Value::Bool(true)
}

/// The conjuncts that don't hold, in order.
fn falsified(conjuncts: &[ExprId], holds: &FixedBitSet) -> Vec<ExprId> {
    holds
        .zeroes()
        .filter_map(|i| conjuncts.get(i).copied())
        .collect()
}

/// Top-level `And`s split into their parts, so progress on one part counts.
pub(crate) fn flatten(pool: &ExprPool, conjuncts: &[ExprId]) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut work: Vec<ExprId> = conjuncts.iter().rev().copied().collect();
    while let Some(id) = work.pop() {
        if let Node::And(a, b) = pool.node(id) {
            work.push(*b);
            work.push(*a);
        } else {
            out.push(id);
        }
    }
    out
}

fn bv_value(evaluator: &mut Evaluator<'_>, id: ExprId) -> Option<U256> {
    match evaluator.eval(id) {
        Value::Bv { value, width: _ } => Some(value),
        Value::Bool(_) | Value::Array(_) => None,
    }
}

/// One change to a model that repair tries.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Change {
    /// A variable's value.
    Var(VarId, Value),
    /// Two variables' values, where neither helps alone.
    Pair((VarId, Value), (VarId, Value)),
    /// An unknown function's value at the arguments' values.
    Entry {
        fun: FunId,
        args: Vec<Value>,
        value: Value,
    },
}

/// How many comparisons are tried before the rest. A power such as `10 ** decimals` is an
/// `ite` for each exponent, whose comparisons would take the whole budget before the one the
/// condition makes of its quotient. Each gives up to 10 exact targets, so 4 leave a default
/// budget room for their ranges.
const NEAREST: usize = 4;

/// The [`NEAREST`] nodes of `failing` closest to its roots that `compares`, breadth first.
fn nearest(pool: &ExprPool, failing: &[ExprId], compares: impl Fn(&ExprId) -> bool) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut seen: FxHashSet<ExprId> = failing.iter().copied().collect();
    let mut queue: VecDeque<ExprId> = failing.iter().copied().collect();
    while let Some(id) = queue.pop_front() {
        if compares(&id) {
            found.push(id);
            if found.len() == NEAREST {
                break;
            }
        }
        pool.for_each_child(id, |child| {
            if seen.insert(child) {
                queue.push_back(child);
            }
        });
    }
    found
}

/// The changes [`candidates`] collects: in the order they are found, each once, without those
/// tried before, and no more than are wanted.
struct Candidates<'a> {
    changes: Vec<Change>,
    seen: FxHashSet<Change>,
    tried: &'a FxHashSet<Change>,
    wanted: usize,
}

impl Candidates<'_> {
    fn push(&mut self, change: Change) {
        if !self.full() && !self.tried.contains(&change) && self.seen.insert(change.clone()) {
            self.changes.push(change);
        }
    }

    fn full(&self) -> bool {
        self.changes.len() >= self.wanted
    }
}

/// Makes each side of a comparison hit the other side's value, or just miss it, or take 0 or
/// its largest value.
fn hit_targets(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    comparisons: &[ExprId],
    out: &mut Candidates<'_>,
) {
    let one = U256::from(1u8);
    for &id in comparisons {
        if out.full() {
            return;
        }
        let (a, b) = match pool.node(id) {
            Node::Eq(a, b) | Node::Ult(a, b) | Node::Slt(a, b) => (*a, *b),
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => continue,
        };
        let Some(width) = width_of(pool, a) else {
            continue;
        };
        for (term, other) in [(a, b), (b, a)] {
            let Some(target) = bv_value(evaluator, other) else {
                continue;
            };
            let mask = width.mask();
            for target in [
                target,
                target.wrapping_add(one) & mask,
                target.wrapping_sub(one) & mask,
                U256::ZERO,
                mask,
            ] {
                if let Some(change) = invert(pool, evaluator, term, target) {
                    out.push(change);
                }
            }
        }
    }
}

/// Brings each side of a comparison into the range that flips it, through operators that
/// are monotone in one operand: a ratio held to a narrow window, such as
/// `1e18 * debt / deposits` within a billionth of one, has no exact target to invert.
fn reach_ranges(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    comparisons: &[ExprId],
    out: &mut Candidates<'_>,
) {
    let one = U256::from(1u8);
    for &id in comparisons {
        if out.full() {
            return;
        }
        let (a, b, equal) = match pool.node(id) {
            Node::Ult(a, b) => (*a, *b, false),
            Node::Eq(a, b) => (*a, *b, true),
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => continue,
        };
        let (Some(width), Some(va), Some(vb)) = (
            width_of(pool, a),
            bv_value(evaluator, a),
            bv_value(evaluator, b),
        ) else {
            continue;
        };
        let mask = width.mask();
        let mut goals = Vec::new();
        if equal {
            for (term, value) in [(a, vb), (b, va)] {
                if va == vb {
                    if value < mask {
                        goals.push((term, value + one, mask));
                    }
                    if value > U256::ZERO {
                        goals.push((term, U256::ZERO, value - one));
                    }
                } else {
                    goals.push((term, value, value));
                }
            }
        } else if va < vb {
            goals.push((a, vb, mask));
            goals.push((b, U256::ZERO, va));
        } else {
            if vb > U256::ZERO {
                goals.push((a, U256::ZERO, vb - one));
            }
            if va < mask {
                goals.push((b, va + one, mask));
            }
        }
        for (term, lo, hi) in goals {
            invert_range(pool, evaluator, term, lo, hi, out);
        }
    }
}

/// Up to `wanted` candidate changes that aren't among those `tried`, in a fixed order, from
/// the conjuncts the model falsifies. A deep term, such as a word read from calldata at an
/// unknown offset, has far more of them than a budget tries.
fn candidates(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    failing: &[ExprId],
    tried: &FxHashSet<Change>,
    wanted: usize,
) -> Vec<Change> {
    let mut out = Candidates {
        changes: Vec::new(),
        seen: FxHashSet::default(),
        tried,
        wanted,
    };
    let nodes = pool.reachable_all(failing);
    let one = U256::from(1u8);
    let compares = |&id: &ExprId| {
        matches!(
            pool.node(id),
            Node::Eq(_, _) | Node::Ult(_, _) | Node::Slt(_, _)
        )
    };
    let near = nearest(pool, failing, compares);
    let (near, far): (Vec<ExprId>, Vec<ExprId>) = nodes
        .iter()
        .copied()
        .filter(compares)
        .partition(|id| near.contains(id));
    for group in [near, far] {
        hit_targets(pool, evaluator, &group, &mut out);
        reach_ranges(pool, evaluator, &group, &mut out);
    }
    if out.full() {
        return out.changes;
    }
    // Every constant of the failing conjuncts, and its neighbours, for every variable.
    let mut constants = BTreeSet::new();
    let mut vars = Vec::new();
    for &id in &nodes {
        match pool.node(id) {
            Node::Const { value, width: _ } => {
                constants.insert(pool.constant(*value));
            }
            Node::Var(var) => vars.push((*var, id)),
            Node::Bool(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => {}
        }
    }
    for &(var, _) in &vars {
        let Sort::BitVec(width) = pool.var_sort(var) else {
            continue;
        };
        let mask = width.mask();
        for &c in &constants {
            if out.full() {
                return out.changes;
            }
            for value in [c, c.wrapping_add(one), c.wrapping_sub(one)] {
                if value <= mask {
                    out.push(Change::Var(var, Value::Bv { value, width }));
                }
            }
        }
    }
    // Values that often satisfy a condition the constants don't reach: a small even
    // number, a bit above the low byte, the middle bit, the signed extremes.
    for &(var, _) in &vars {
        let Sort::BitVec(width) = pool.var_sort(var) else {
            continue;
        };
        let bits = usize::from(width.bits());
        let top = one << (bits - 1);
        for value in [
            one,
            U256::from(2u8),
            one << 8usize.min(bits - 1),
            one << (bits / 2),
            top,
            top - one,
            width.mask(),
        ] {
            out.push(Change::Var(var, Value::Bv { value, width }));
        }
    }
    for &(var, id) in &vars {
        if let Value::Bool(b) = evaluator.eval(id) {
            out.push(Change::Var(var, Value::Bool(!b)));
        }
    }
    out.changes
}

/// A value for one variable that makes `term` evaluate to `target`, keeping the model's
/// value in bits the operators ignore. `None` if the term doesn't lead, through invertible
/// operators, to one variable, to entries of one array variable or to one entry of an
/// unknown function, or `target` is out of its reach. A concatenation splits its target between its halves, so a word read from
/// calldata changes the bytes it is made of; a constant half must already match.
fn invert(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    term: ExprId,
    target: U256,
) -> Option<Change> {
    let mut change: Option<Change> = None;
    let mut goals = vec![(term, target)];
    while let Some((mut term, mut target)) = goals.pop() {
        loop {
            let width = width_of(pool, term)?;
            let mask = width.mask();
            if target > mask {
                return None;
            }
            match pool.node(term) {
                Node::Var(var) => {
                    let value = Value::Bv {
                        value: target,
                        width,
                    };
                    match &change {
                        None => change = Some(Change::Var(*var, value)),
                        Some(Change::Var(changed, old)) if changed == var && *old == value => {}
                        Some(Change::Var(_, _) | Change::Pair(_, _) | Change::Entry { .. }) => {
                            return None;
                        }
                    }
                    break;
                }
                Node::Apply { fun, args } if pool.fun(*fun).interpretation.is_none() => {
                    let args = pool
                        .args(*args)
                        .iter()
                        .map(|&arg| evaluator.eval(arg))
                        .collect::<Vec<_>>();
                    let entry = Change::Entry {
                        fun: *fun,
                        args,
                        value: Value::Bv {
                            value: target,
                            width,
                        },
                    };
                    match &change {
                        None => change = Some(entry),
                        Some(old) if *old == entry => {}
                        Some(Change::Var(_, _) | Change::Pair(_, _) | Change::Entry { .. }) => {
                            return None;
                        }
                    }
                    break;
                }
                Node::Select { array, index } => {
                    let Node::Var(var) = pool.node(*array) else {
                        return None;
                    };
                    let key = bv_value(evaluator, *index)?;
                    let mut entries = match change.take() {
                        None => evaluator.eval(*array),
                        Some(Change::Var(changed, entries)) if changed == *var => entries,
                        Some(Change::Var(_, _) | Change::Pair(_, _) | Change::Entry { .. }) => {
                            return None;
                        }
                    };
                    let Value::Array(stored) = &mut entries else {
                        return None;
                    };
                    stored.set(key, target);
                    change = Some(Change::Var(*var, entries));
                    break;
                }
                Node::Concat(hi, lo) => {
                    let low = width_of(pool, *lo)?;
                    goals.push((*hi, target >> usize::from(low.bits())));
                    term = *lo;
                    target &= low.mask();
                }
                Node::BvNot(a) => {
                    target = !target & mask;
                    term = *a;
                }
                Node::ZeroExtend { by: _, arg } => term = *arg,
                Node::Extract { hi: _, lo, arg } => {
                    let s = usize::from(*lo);
                    target = (bv_value(evaluator, *arg)? & !(mask << s)) | (target << s);
                    term = *arg;
                }
                Node::Ite(c, a, b) => {
                    term = if is_true(evaluator, *c) { *a } else { *b };
                }
                Node::Bin(op, a, b) => {
                    let (k, operand, const_left) =
                        match (pool.const_value(*a), pool.const_value(*b)) {
                            (Some(k), None) => (k, *b, true),
                            (None, Some(k)) => (k, *a, false),
                            // `x ^ y` is invertible in `x` at `y`'s value, which is how
                            // `x[i] ^ x[i + 1] == k` gets repaired.
                            (None, None) if *op == BinOp::Xor => {
                                (bv_value(evaluator, *b)?, *a, false)
                            }
                            // `x * y` is invertible in `x` when `y`'s value is odd.
                            (None, None) if *op == BinOp::Mul => {
                                (bv_value(evaluator, *b)?, *a, false)
                            }
                            (Some(_), Some(_)) | (None, None) => return None,
                        };
                    target = match op {
                        BinOp::Add => target.wrapping_sub(k) & mask,
                        BinOp::Sub if const_left => k.wrapping_sub(target) & mask,
                        BinOp::Sub => target.wrapping_add(k) & mask,
                        BinOp::Xor => target ^ k,
                        BinOp::Mul => target.wrapping_mul(odd_inverse(k)?) & mask,
                        BinOp::And if target & !k == U256::ZERO => {
                            (bv_value(evaluator, operand)? & !k) | target
                        }
                        BinOp::Or if target & k == k => {
                            (bv_value(evaluator, operand)? & k) | (target & !k)
                        }
                        BinOp::Shr if const_left => {
                            let shift = usize::try_from(k).ok().filter(|&shift| shift < 256)?;
                            if (target << shift) >> shift != target {
                                return None;
                            }
                            (target << shift)
                                | (bv_value(evaluator, operand)? & !(U256::MAX << shift))
                        }
                        BinOp::Shl if const_left => {
                            let shift = usize::try_from(k).ok().filter(|&shift| shift < 256)?;
                            if (target >> shift) << shift != target {
                                return None;
                            }
                            (target >> shift) | (bv_value(evaluator, operand)? & !(mask >> shift))
                        }
                        BinOp::And
                        | BinOp::Or
                        | BinOp::Shr
                        | BinOp::Shl
                        | BinOp::Div
                        | BinOp::SDiv
                        | BinOp::Mod
                        | BinOp::SMod
                        | BinOp::Exp
                        | BinOp::Sar
                        | BinOp::Byte
                        | BinOp::SignExtend => return None,
                    };
                    term = operand;
                }
                Node::Const { value, width: _ } => {
                    if pool.constant(*value) != target {
                        return None;
                    }
                    break;
                }
                Node::Bool(_)
                | Node::Not(_)
                | Node::And(_, _)
                | Node::Or(_, _)
                | Node::Eq(_, _)
                | Node::Ult(_, _)
                | Node::Slt(_, _)
                | Node::Clz(_)
                | Node::AddMod(_, _, _)
                | Node::MulMod(_, _, _)
                | Node::MulHigh(_, _)
                | Node::MulDiv(_, _, _)
                | Node::ConstArray { index: _, value: _ }
                | Node::Store {
                    array: _,
                    index: _,
                    value: _,
                }
                | Node::Apply { fun: _, args: _ } => return None,
            }
        }
    }
    change
}

/// How many goals one range inversion works through: an operator with two unknown operands
/// tries each, so a deep tree of them would branch without end.
const RANGE_GOALS: usize = 32;

/// Changes to one variable each that bring `term` into `[lo, hi]`, appended to `out`. A goal
/// goes down through operators monotone in one operand while the others keep the model's
/// values: an addition or a subtraction that doesn't wrap, a product that doesn't overflow,
/// a quotient's dividend and its divisor (the quotient falls as the divisor grows), zero
/// extensions and low extracts. A variable gets the value of its range nearest its own and
/// the range's middle, which keeps clear of a strict bound on the same ratio elsewhere. Any
/// other operator takes the point of the range nearest its value, inverted exactly.
///
/// Under a product, a factor of zero is set to 1 ([`Goal::lifted`]) for the other to reach the
/// range, and a remainder's dividend is solved for modulo its divisor ([`congruent`]).
fn invert_range(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    term: ExprId,
    lo: U256,
    hi: U256,
    out: &mut Candidates<'_>,
) {
    let one = U256::from(1u8);
    let mut goals = vec![Goal {
        term,
        lo,
        hi,
        lifted: None,
    }];
    let mut worked = 0usize;
    while let Some(Goal {
        term,
        lo,
        hi,
        lifted,
    }) = goals.pop()
    {
        worked += 1;
        if worked > RANGE_GOALS || out.full() {
            return;
        }
        let (Some(width), Some(now)) = (width_of(pool, term), bv_value(evaluator, term)) else {
            continue;
        };
        let mask = width.mask();
        let hi = hi.min(mask);
        if lo > hi || (lo <= now && now <= hi) {
            continue;
        }
        let nearest = now.clamp(lo, hi);
        let goal = |term, lo, hi| Goal {
            term,
            lo,
            hi,
            lifted: lifted.clone(),
        };
        if lifted.is_none()
            && let Some((dividend, divisor)) = remainder(pool, term)
            && let Some(modulus) = bv_value(evaluator, divisor)
            && lo < modulus
        {
            let target = now.clamp(lo, hi.min(modulus - one));
            congruent(pool, evaluator, dividend, (target, modulus), &mut goals);
        }
        match pool.node(term) {
            Node::Var(var) => {
                let middle = lo + (hi - lo) / U256::from(2u8);
                for value in [nearest, middle] {
                    let value = Value::Bv { value, width };
                    let change = match &lifted {
                        None => Change::Var(*var, value),
                        Some((factor, _)) if factor == var => continue,
                        Some(factor) => Change::Pair(factor.clone(), (*var, value)),
                    };
                    out.push(change);
                }
            }
            Node::ZeroExtend { by: _, arg } => {
                if let Some(inner) = width_of(pool, *arg)
                    && lo <= inner.mask()
                {
                    goals.push(goal(*arg, lo, hi.min(inner.mask())));
                }
            }
            Node::Extract { hi: _, lo: 0, arg } => {
                if let Some(whole) = bv_value(evaluator, *arg) {
                    let kept = whole & !mask;
                    goals.push(goal(*arg, kept | lo, kept | hi));
                }
            }
            Node::Ite(c, a, b) => {
                let taken = if is_true(evaluator, *c) { *a } else { *b };
                goals.push(goal(taken, lo, hi));
            }
            Node::BvNot(a) => goals.push(goal(*a, !hi & mask, !lo & mask)),
            Node::Bin(op, a, b) => {
                let (a, b) = (*a, *b);
                for (operand, other, left) in [(a, b, true), (b, a, false)] {
                    if pool.const_value(operand).is_some() {
                        continue;
                    }
                    let Some(k) = bv_value(evaluator, other) else {
                        continue;
                    };
                    let range = match op {
                        BinOp::Add => hi.checked_sub(k).map(|top| (lo.saturating_sub(k), top)),
                        BinOp::Sub if left => lo
                            .checked_add(k)
                            .filter(|&bottom| bottom <= mask)
                            .map(|bottom| (bottom, hi.saturating_add(k).min(mask))),
                        BinOp::Sub => (lo <= k).then(|| (k - hi.min(k), k - lo)),
                        BinOp::Mul if k > U256::ZERO => Some((lo.div_ceil(k), hi / k)),
                        BinOp::Div if left && k > U256::ZERO => lo
                            .checked_mul(k)
                            .filter(|&bottom| bottom <= mask)
                            .map(|bottom| {
                                let top = hi
                                    .checked_mul(k)
                                    .and_then(|top| top.checked_add(k - one))
                                    .map_or(mask, |top| top.min(mask));
                                (bottom, top)
                            }),
                        // `k / x` lies in `[lo, hi]` for `x` from `k / (hi + 1) + 1` to `k / lo`.
                        BinOp::Div if !left => {
                            let bottom = if hi >= k { one } else { k / (hi + one) + one };
                            let top = if lo == U256::ZERO { mask } else { k / lo };
                            Some((bottom, top))
                        }
                        BinOp::Mul
                        | BinOp::Div
                        | BinOp::SDiv
                        | BinOp::Mod
                        | BinOp::SMod
                        | BinOp::Exp
                        | BinOp::And
                        | BinOp::Or
                        | BinOp::Xor
                        | BinOp::Shl
                        | BinOp::Shr
                        | BinOp::Sar
                        | BinOp::Byte
                        | BinOp::SignExtend => None,
                    };
                    if let Some((bottom, top)) = range
                        && bottom <= top
                    {
                        goals.push(goal(operand, bottom, top));
                    } else if *op == BinOp::Mul
                        && k == U256::ZERO
                        && lifted.is_none()
                        && let Some(factor) = to_one(pool, evaluator, other)
                    {
                        goals.push(Goal {
                            term: operand,
                            lo,
                            hi,
                            lifted: Some(factor),
                        });
                    } else if let Some(change) = invert(pool, evaluator, term, nearest) {
                        out.push(change);
                    }
                }
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => {
                if let Some(change) = invert(pool, evaluator, term, nearest) {
                    out.push(change);
                }
            }
        }
    }
}

/// A range [`invert_range`] brings a term into.
struct Goal {
    term: ExprId,
    lo: U256,
    hi: U256,
    /// The variable that takes a zero factor above `term` to 1, and its value there: `term`
    /// is then the whole product.
    lifted: Option<(VarId, Value)>,
}

/// The change of one variable that makes `factor` 1.
fn to_one(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    factor: ExprId,
) -> Option<(VarId, Value)> {
    match invert(pool, evaluator, factor, U256::from(1u8))? {
        Change::Var(var, value) => Some((var, value)),
        Change::Pair(_, _) | Change::Entry { .. } => None,
    }
}

/// `p` and `d` of a term that is `p mod d`, also written `p - p / d * d`.
fn remainder(pool: &ExprPool, term: ExprId) -> Option<(ExprId, ExprId)> {
    let &Node::Bin(op, p, subtracted) = pool.node(term) else {
        return None;
    };
    if op == BinOp::Mod {
        return Some((p, subtracted));
    }
    let &Node::Bin(BinOp::Mul, a, b) = pool.node(subtracted) else {
        return None;
    };
    let quotient_by = |quotient, divisor| {
        matches!(*pool.node(quotient), Node::Bin(BinOp::Div, dividend, by)
            if dividend == p && by == divisor)
    };
    let divisor = [(a, b), (b, a)]
        .into_iter()
        .find_map(|(quotient, divisor)| quotient_by(quotient, divisor).then_some(divisor))?;
    (op == BinOp::Sub).then_some((p, divisor))
}

/// Goals that make `dividend` congruent to `target` modulo `modulus`, one factor at a time
/// where it is a product: `x * k = target` has the solution `target * k^-1`, once their
/// common divisor with the modulus is divided out. Of the solutions, the next two at the
/// factor's own value keep the bounds it already meets, and are tried first.
fn congruent(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    dividend: ExprId,
    (target, modulus): (U256, U256),
    goals: &mut Vec<Goal>,
) {
    let one = U256::from(1u8);
    let factors = if let &Node::Bin(BinOp::Mul, a, b) = pool.node(dividend) {
        vec![(a, Some(b)), (b, Some(a))]
    } else {
        vec![(dividend, None)]
    };
    for (factor, other) in factors {
        if pool.const_value(factor).is_some() {
            continue;
        }
        let Some(now) = bv_value(evaluator, factor) else {
            continue;
        };
        let (k, lifted) = match other {
            None => (one, None),
            Some(other) => match bv_value(evaluator, other) {
                None => continue,
                Some(U256::ZERO) => match to_one(pool, evaluator, other) {
                    None => continue,
                    lifted => (one, lifted),
                },
                Some(k) => (k, None),
            },
        };
        let common = k.gcd(modulus);
        if target % common != U256::ZERO {
            continue;
        }
        let period = modulus / common;
        let solution = if period == one {
            U256::ZERO
        } else {
            let Some(inverse) = (k / common).inv_mod(period) else {
                continue;
            };
            (target / common).mul_mod(inverse, period)
        };
        let below = (now - now % period).checked_add(solution);
        let above = below.and_then(|below| below.checked_add(period));
        // The last goal pushed is worked first.
        for value in [Some(solution), above, below].into_iter().flatten() {
            goals.push(Goal {
                term: factor,
                lo: value,
                hi: value,
                lifted: lifted.clone(),
            });
        }
    }
}

/// The inverse of `k` modulo 2^256, which exists only for odd `k`; it is also the inverse
/// modulo every smaller power of two. Each Newton step `x (2 - k x)` doubles the correct
/// low bits, from the 3 that `x = k` gets right.
fn odd_inverse(k: U256) -> Option<U256> {
    if !k.bit(0) {
        return None;
    }
    let two = U256::from(2u8);
    let mut x = k;
    for _ in 0..7 {
        x = x.wrapping_mul(two.wrapping_sub(k.wrapping_mul(x)));
    }
    Some(x)
}

/// How many nodes each of [`sweep`]'s budgets allows, a few milliseconds' work.
const SWEEP_NODES: usize = 1 << 22;

/// A model that satisfies every conjunct, found by moving one variable at a time, the
/// others at `witness`'s values, to the points where some conjunct's truth changes.
///
/// First the constants of the conjuncts, with 0, the largest value and the witness's: where
/// a comparison with a constant flips. Repair takes its constants only
/// from the conjuncts the witness falsifies and keeps a change only when more conjuncts
/// hold, so a bound the witness already meets, such as an assumed window around a known
/// value, is never tried; it is often where every conjunct holds, as at Curve's `get_y`
/// balance where the cross term wraps.
///
/// Then, between each two neighbouring points whose conjuncts' truths differ, each
/// conjunct that flips is bisected on its own truth down to two adjacent values: a strict
/// comparison's `c + 1`, and the edge of a checked operation's guard, which no constant
/// names, where a nonlinear term crosses its bound. Both values are tried. Bisection finds one
/// flip per pair of points, wherever the conjunct flips more often between them.
///
/// Before that bisection, the points no constant names: where a divisor changes sign or a
/// product starts to wrap ([`Singular`]). Between neighbouring points where one does, it is
/// bisected to its edge, and points at growing distances on both sides of the edge join the
/// others: arithmetic is worst conditioned there, so an answer that is wrong only in a
/// sliver of the inputs most often sits beside one. Each term is then bisected again
/// between the new neighbours ([`Probe::bands`]), and the conjuncts last, the pairs nearest
/// an edge first. Only for a variable where some signed division's divisor changes sign between
/// the constants: a product's wrap alone is what checked arithmetic guards, and an unsigned
/// divisor has no sign. Read as signed, any input an unsigned division divides by changes it
/// somewhere, which cost Uniswap's `mulDiv` checks 80% of their time for no model. A model
/// found here gives the path a witness at its branch, so the path runs before the unwitnessed
/// ones (the engine's `defer_unwitnessed`): only at the final query would the path come too
/// late. The points near the edges and the bands each have a budget of [`SWEEP_NODES`] for
/// each variable; the constants and the conjuncts' bisection share one across all of them.
///
/// `None` where the conjuncts apply an unknown function, whose table a change would have
/// to carry ([`Trial::carry`]), or once that shared budget is spent. It never proves anything
/// unsatisfiable.
pub(crate) fn sweep(pool: &ExprPool, conjuncts: &[ExprId], witness: &Model) -> Option<Model> {
    let conjuncts = flatten(pool, conjuncts);
    if !unknown_applications(pool, &conjuncts).is_empty() {
        return None;
    }
    let readers = Readers::new(pool, &conjuncts);
    let mut constants = Vec::new();
    let mut vars = Vec::new();
    let mut singular = Vec::new();
    for &id in &readers.nodes {
        singular.extend(Singular::of(pool, id));
        match *pool.node(id) {
            Node::Const { value: _, width: _ } => constants.extend(pool.const_value(id)),
            Node::Var(var) => vars.push(var),
            Node::Bool(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => {}
        }
    }
    constants.sort_unstable();
    constants.dedup();
    let mut probe = Probe {
        pool,
        conjuncts: &conjuncts,
        readers,
        model: witness.clone(),
        values: Values::new(),
        left: SWEEP_NODES,
    };
    for var in vars {
        let Sort::BitVec(width) = pool.var_sort(var) else {
            continue;
        };
        // A signature's signer changes without order in its inputs, so no point is likelier
        // than another. Repair still tries their constants.
        if probe.readers.of(Input::Var(var)).signatures > 0 {
            continue;
        }
        let mask = width.mask();
        let before = probe.model.var(var).cloned();
        let mut points: Vec<U256> = constants
            .iter()
            .copied()
            .chain([U256::ZERO, mask])
            .chain(match &before {
                Some(Value::Bv { value, width: _ }) => Some(*value),
                Some(Value::Bool(_) | Value::Array(_)) | None => None,
            })
            .filter(|&value| value <= mask)
            .collect();
        points.sort_unstable();
        points.dedup();
        let mut truths = Vec::with_capacity(points.len());
        for &point in &points {
            let truth = probe.truths(var, width, point)?;
            if truth.is_full() {
                return Some(probe.model);
            }
            truths.push(truth);
        }
        // The singular points between the others, with their neighbourhoods.
        // A budget of their own, as for the bands: a quarter of one already misses Curve's.
        let flips_left = probe.left;
        probe.left = SWEEP_NODES;
        let reads: FxHashSet<ExprId> = probe
            .readers
            .of(Input::Var(var))
            .nodes
            .iter()
            .copied()
            .collect();
        let terms: Vec<Singular> = (singular.iter())
            .filter(|term| reads.contains(&term.node()))
            .copied()
            .collect();
        let mut near = Vec::new();
        let kinds: Option<Vec<Vec<u8>>> = if terms.is_empty() {
            None
        } else {
            points
                .iter()
                .map(|&point| probe.kinds(var, width, point, &terms))
                .collect()
        };
        // Only where a divisor changes sign: a product's wrap alone is what checked
        // arithmetic guards and the bisection below already reaches.
        let divides = kinds.as_ref().is_some_and(|kinds| {
            kinds.windows(2).any(|pair| {
                let [below, above] = pair else {
                    return false;
                };
                (terms.iter().zip(below).zip(above))
                    .any(|((term, from), to)| matches!(term, Singular::Divisor(_)) && from != to)
            })
        });
        let terms = if divides { terms } else { Vec::new() };
        if let Some(kinds) = kinds.filter(|_| divides) {
            for (pair, kind) in points.windows(2).zip(kinds.windows(2)) {
                let (&[low, high], [below, above]) = (pair, kind) else {
                    continue;
                };
                for ((term, &from), &to) in terms.iter().zip(below).zip(above) {
                    // A term whose edge can't be found, or the budget spent finding it,
                    // leaves the sweep its bands and bisections below, which have budgets
                    // of their own: yETH's unbacked first deposit is found there. Balancer's
                    // pinned swap pays for them, 45 s to 80 s.
                    if from != to
                        && let Some((edge_low, edge_high)) =
                            probe.singular_edge(var, width, *term, (low, from), high)
                    {
                        near.extend(around(edge_low, edge_high, mask));
                    }
                }
            }
        }
        // Nearest first, over every edge: the budget may not reach the far ones.
        near.sort_unstable();
        let mut seen = FxHashSet::default();
        near.retain(|&(_, point)| points.binary_search(&point).is_err() && seen.insert(point));
        // Each point with its distance's rank from the nearest singular edge; the
        // constants' is past every rank.
        let mut all: Vec<(U256, FixedBitSet, usize)> = (points.into_iter().zip(truths))
            .map(|(point, truth)| (point, truth, usize::MAX))
            .collect();
        for (rank, point) in near {
            let Some(truth) = probe.truths(var, width, point) else {
                break;
            };
            if truth.is_full() {
                return Some(probe.model);
            }
            all.push((point, truth, rank));
        }
        all.sort_unstable_by_key(|&(point, ..)| point);
        // Again between every neighbour: a product that wraps in a band near a divisor's zero,
        // as Curve's `get_y` cross term does, shows its band only at the points around that
        // zero, and the band's edges are where an answer turns wrong.
        probe.left = SWEEP_NODES;
        if !terms.is_empty() && probe.bands(var, width, &all, &terms, mask) {
            return Some(probe.model);
        }
        probe.left = flips_left;
        // The pairs beside a singular edge first: they are narrow, so cheap to bisect, and
        // where a sliver of wrong answers sits.
        let mut order: Vec<usize> = (0..all.len().saturating_sub(1)).collect();
        order.sort_by_key(|&at| {
            let rank = |at: usize| all.get(at).map_or(usize::MAX, |&(.., rank)| rank);
            rank(at).min(rank(at + 1))
        });
        let (points, truths): (Vec<U256>, Vec<FixedBitSet>) = all
            .into_iter()
            .map(|(point, truth, _)| (point, truth))
            .unzip();
        if probe.flips(var, width, &points, &truths, &order)? {
            return Some(probe.model);
        }
        // Put the variable back for the next one's points.
        match before {
            Some(value) => probe.model.assign(pool, var, value).ok()?,
            None => probe.model.unassign(var),
        }
        let changed = probe.readers.of(Input::Var(var));
        probe.values.forget(&changed.nodes);
    }
    None
}

/// A term whose behaviour changes at a point no constant names: a signed division's divisor, changing
/// sign, or a product `a * b` (node, operands), starting to wrap as unsigned or signed words.
#[derive(Clone, Copy, Debug)]
enum Singular {
    Divisor(ExprId),
    Product(ExprId, ExprId, ExprId),
}

impl Singular {
    /// The term `id` makes, if it makes one.
    fn of(pool: &ExprPool, id: ExprId) -> Option<Self> {
        let Node::Bin(op, a, b) = *pool.node(id) else {
            return None;
        };
        match op {
            BinOp::SDiv | BinOp::SMod => Some(Self::Divisor(b)),
            BinOp::Mul => Some(Self::Product(id, a, b)),
            BinOp::Add
            | BinOp::Sub
            | BinOp::And
            | BinOp::Or
            | BinOp::Xor
            | BinOp::Div
            | BinOp::Mod
            | BinOp::Exp
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend => None,
        }
    }

    /// The node whose value the term reads.
    fn node(self) -> ExprId {
        match self {
            Self::Divisor(divisor) => divisor,
            Self::Product(product, _, _) => product,
        }
    }
}

/// How many of [`around`]'s points [`Probe::bands`] tries beside each edge it finds: the
/// edge and up to `2^14` on each side.
const BAND_POINTS: usize = 18;

/// How far from a singular edge [`sweep`] looks: the edge itself, then `2^k` on each side
/// for every second `k`, as far as the variable's range goes; each point with its `k + 1`
/// (0 for the edge), its distance's rank.
fn around(low: U256, high: U256, mask: U256) -> impl Iterator<Item = (usize, U256)> {
    [(0, low), (0, high)]
        .into_iter()
        .chain((0..256).step_by(2).flat_map(move |k: usize| {
            let step = U256::from(1u8) << k;
            let below = low.checked_sub(step);
            let above = high.checked_add(step).filter(|&value| value <= mask);
            below
                .into_iter()
                .chain(above)
                .map(move |value| (k + 1, value))
        }))
}

/// The two's-complement magnitude of `value` at `width`, and whether it is negative.
fn signed(value: U256, width: Width) -> (U256, bool) {
    let negative = value.bit(usize::from(width.bits()) - 1);
    if negative {
        ((!value).wrapping_add(U256::from(1u8)) & width.mask(), true)
    } else {
        (value, false)
    }
}

/// [`sweep`]'s evaluation of one variable's values, the others fixed, within its budget.
struct Probe<'a> {
    pool: &'a ExprPool,
    conjuncts: &'a [ExprId],
    readers: Readers<'a>,
    model: Model,
    values: Values,
    left: usize,
}

impl Probe<'_> {
    /// Sets `var` to `value`, forgetting what read it; `None` once the budget is spent.
    fn set(&mut self, var: VarId, width: Width, value: U256) -> Option<()> {
        let changed = self.readers.of(Input::Var(var));
        self.left = self.left.checked_sub(changed.cost().max(1))?;
        self.model
            .assign(self.pool, var, Value::Bv { value, width })
            .ok()?;
        self.values.forget(&changed.nodes);
        Some(())
    }

    /// Which conjuncts hold with `var` at `value`.
    fn truths(&mut self, var: VarId, width: Width, value: U256) -> Option<FixedBitSet> {
        self.set(var, width, value)?;
        let mut evaluator =
            Evaluator::with_values(self.pool, &self.model, std::mem::take(&mut self.values));
        let mut holds = FixedBitSet::with_capacity(self.conjuncts.len());
        for (i, &conjunct) in self.conjuncts.iter().enumerate() {
            holds.set(i, is_true(&mut evaluator, conjunct));
        }
        self.values = evaluator.into_values();
        Some(holds)
    }

    /// Bisects each conjunct that flips between neighbouring `points`, the pairs taken in
    /// `order` (by the index of the lower point), trying both values at its edge; whether
    /// one satisfies every conjunct, the model then holding it.
    fn flips(
        &mut self,
        var: VarId,
        width: Width,
        points: &[U256],
        truths: &[FixedBitSet],
        order: &[usize],
    ) -> Option<bool> {
        for &at in order {
            let (Some(&[low, high]), Some([below, above])) =
                (points.get(at..at + 2), truths.get(at..at + 2))
            else {
                continue;
            };
            let mut flips = below.clone();
            flips.symmetric_difference_with(above);
            for conjunct in flips.ones() {
                let (edge_low, edge_high) =
                    self.edge(var, width, conjunct, (low, below.contains(conjunct)), high)?;
                for value in [edge_low, edge_high] {
                    if self.truths(var, width, value)?.is_full() {
                        return Some(true);
                    }
                }
            }
        }
        Some(false)
    }

    /// The value of the word `id` with `var` at its current value.
    fn word(&mut self, id: ExprId) -> Option<(U256, Width)> {
        let mut evaluator =
            Evaluator::with_values(self.pool, &self.model, std::mem::take(&mut self.values));
        let value = bv_value(&mut evaluator, id);
        self.values = evaluator.into_values();
        Some((value?, width_of(self.pool, id)?))
    }

    /// Which side of its edge `term` is on with `var` at its current value: a divisor's
    /// sign (0 negative, 1 zero, 2 positive), or a product's wraps (1 unsigned, 2 signed).
    fn kind(&mut self, term: Singular) -> Option<u8> {
        match term {
            Singular::Divisor(divisor) => {
                let (value, width) = self.word(divisor)?;
                Some(match signed(value, width) {
                    (magnitude, _) if magnitude.is_zero() => 1,
                    (_, true) => 0,
                    (_, false) => 2,
                })
            }
            Singular::Product(_, a, b) => {
                let (a, width) = self.word(a)?;
                let (b, _) = self.word(b)?;
                let unsigned = ouroboros_expr::evm::mul_high(a, b) != U256::ZERO
                    || a.wrapping_mul(b) > width.mask();
                let ((a, a_negative), (b, b_negative)) = (signed(a, width), signed(b, width));
                let high = ouroboros_expr::evm::mul_high(a, b);
                let low = a.wrapping_mul(b);
                let half = U256::from(1u8) << (usize::from(width.bits()) - 1);
                let limit = if a_negative == b_negative {
                    half - U256::from(1u8)
                } else {
                    half
                };
                let signed = high != U256::ZERO || low > limit;
                Some(u8::from(unsigned) | (u8::from(signed) << 1))
            }
        }
    }

    /// [`Probe::kind`] of each of `terms`, with `var` at `value`.
    fn kinds(
        &mut self,
        var: VarId,
        width: Width,
        value: U256,
        terms: &[Singular],
    ) -> Option<Vec<u8>> {
        self.set(var, width, value)?;
        terms.iter().map(|&term| self.kind(term)).collect()
    }

    /// Bisects each of `terms` whose [`Probe::kind`] differs between neighbouring points of
    /// `all` to its edge and tries the values beside it; whether one satisfies every
    /// conjunct, the model then holding it. A spent budget, or a value the model can't take,
    /// ends the search with `false`.
    fn bands(
        &mut self,
        var: VarId,
        width: Width,
        all: &[(U256, FixedBitSet, usize)],
        terms: &[Singular],
        mask: U256,
    ) -> bool {
        let mut kinds = Vec::with_capacity(all.len());
        for &(point, ..) in all {
            let Some(kind) = self.kinds(var, width, point, terms) else {
                break;
            };
            kinds.push(kind);
        }
        for (span, kind) in all.windows(2).zip(kinds.windows(2)) {
            let ([(low, ..), (high, ..)], [below, above]) = (span, kind) else {
                continue;
            };
            for ((term, &from), &to) in terms.iter().zip(below).zip(above) {
                if from == to {
                    continue;
                }
                let Some((edge_low, edge_high)) =
                    self.singular_edge(var, width, *term, (*low, from), *high)
                else {
                    return false;
                };
                for (_, value) in around(edge_low, edge_high, mask).take(BAND_POINTS) {
                    let Some(truth) = self.truths(var, width, value) else {
                        return false;
                    };
                    if truth.is_full() {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Two adjacent values between `low` and `high` where `term`'s [`Probe::kind`] leaves
    /// `low_kind`, its kind at `low`.
    fn singular_edge(
        &mut self,
        var: VarId,
        width: Width,
        term: Singular,
        (mut low, low_kind): (U256, u8),
        mut high: U256,
    ) -> Option<(U256, U256)> {
        let one = U256::from(1u8);
        while high - low > one {
            let middle = low + ((high - low) >> 1);
            self.set(var, width, middle)?;
            if self.kind(term)? == low_kind {
                low = middle;
            } else {
                high = middle;
            }
        }
        Some((low, high))
    }

    /// Two adjacent values between `low` and `high` where conjunct `at` flips, given its
    /// truth `low_truth` at `low` and the other at `high`.
    fn edge(
        &mut self,
        var: VarId,
        width: Width,
        at: usize,
        (mut low, low_truth): (U256, bool),
        mut high: U256,
    ) -> Option<(U256, U256)> {
        let conjunct = *self.conjuncts.get(at)?;
        let one = U256::from(1u8);
        while high - low > one {
            let middle = low + ((high - low) >> 1);
            self.set(var, width, middle)?;
            let mut evaluator =
                Evaluator::with_values(self.pool, &self.model, std::mem::take(&mut self.values));
            let truth = is_true(&mut evaluator, conjunct);
            self.values = evaluator.into_values();
            if truth == low_truth {
                low = middle;
            } else {
                high = middle;
            }
        }
        Some((low, high))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An unsigned divisor has no sign to change.
    #[test]
    fn only_a_signed_divisions_divisor_is_singular() {
        let mut pool = ExprPool::new();
        let [x, y] = ["x", "y"].map(|name| pool.var(name, Sort::BitVec(Width::WORD)).unwrap());
        for (op, singular) in [
            (BinOp::SDiv, true),
            (BinOp::SMod, true),
            (BinOp::Div, false),
            (BinOp::Mod, false),
        ] {
            let term = pool.bin(op, x, y).unwrap();
            let found = Singular::of(&pool, term);
            let divisor = matches!(found, Some(Singular::Divisor(d)) if d == y);
            assert_eq!(divisor, singular, "{op:?}: {found:?}");
        }
    }

    /// The variable that decides is found past a signature whose sweep alone would spend the
    /// whole budget.
    #[test]
    fn a_sweep_passes_over_a_signatures_inputs() {
        let mut pool = ExprPool::new();
        let word = Sort::BitVec(Width::WORD);
        let [digest, r, s, x] = ["digest", "r", "s", "x"].map(|name| pool.var(name, word).unwrap());
        let v = pool.word(U256::from(27u8));
        let signer = pool.ecrecover(digest, v, r, s).unwrap();
        let mut conjuncts = Vec::new();
        for value in 0..2 * SWEEP_NODES / SIGNATURE_COST {
            let value = pool.word(U256::from(value + 1000));
            let equal = pool.eq(digest, value).unwrap();
            conjuncts.push(pool.not(equal).unwrap());
        }
        let Sort::BitVec(width) = pool.sort(signer) else {
            panic!("a signer is a bit vector");
        };
        let one = pool.bv_const(U256::from(1u8), width).unwrap();
        let equal = pool.eq(signer, one).unwrap();
        conjuncts.push(pool.not(equal).unwrap());
        let five = pool.word(U256::from(5u8));
        conjuncts.push(pool.eq(x, five).unwrap());
        let model = sweep(&pool, &conjuncts, &Model::new()).unwrap();
        let mut evaluator = Evaluator::new(&pool, &model);
        assert!(crate::holds(&mut evaluator, &conjuncts));
    }

    #[test]
    fn each_store_that_reads_an_input_counts_against_a_sweeps_budget() {
        let mut pool = ExprPool::new();
        let word = Sort::BitVec(Width::WORD);
        let [x, y] = ["x", "y"].map(|name| pool.var(name, word).unwrap());
        let zero = pool.word(U256::ZERO);
        let mut array = pool.const_array(Width::WORD, zero).unwrap();
        for i in 0..8u8 {
            let index = pool.word(U256::from(i));
            let value = if i < 4 { y } else { x };
            array = pool.store(array, index, value).unwrap();
        }
        let read = pool.select(array, x).unwrap();
        let conjunct = pool.eq(read, zero).unwrap();
        let mut readers = Readers::new(&pool, &[conjunct]);
        for (input, stores) in [(x, 4), (y, 8)] {
            let &Node::Var(var) = pool.node(input) else {
                panic!("an input is a variable");
            };
            let reads = readers.of(Input::Var(var));
            assert_eq!(reads.stores, stores);
            assert_eq!(reads.cost(), reads.nodes.len() + stores * STORE_COST);
        }
    }

    #[test]
    fn odd_numbers_have_inverses_and_even_ones_none() {
        for k in [
            U256::from(1u8),
            U256::from(3u8),
            U256::from(0x1234_5679u64),
            U256::MAX,
        ] {
            let inverse = odd_inverse(k).unwrap();
            assert_eq!(k.wrapping_mul(inverse), U256::from(1u8), "{k}");
        }
        for k in [U256::ZERO, U256::from(2u8), U256::from(1u8) << 255usize] {
            assert_eq!(odd_inverse(k), None, "{k}");
        }
    }
}
