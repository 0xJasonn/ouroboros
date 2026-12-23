//! Witness repair: when the path's witness falsifies the condition, try small changes to
//! one variable, or one entry of an unknown function's table, at a time until every
//! conjunct holds.
//!
//! Candidates come from the conjuncts the model falsifies, in a fixed order: values that
//! make a compared term hit its target, worked back to a variable through invertible
//! operators (a product only by an odd factor, which has an inverse); then the constants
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

use alloy_primitives::U256;
use fixedbitset::FixedBitSet;
use ouroboros_expr::{
    BinOp, Evaluator, ExprId, ExprPool, FunId, Model, Node, Sort, Value, Values, VarId,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::knowledge::width_of;

/// A model that satisfies every conjunct, found within `budget` candidate evaluations.
///
/// One set of values serves every candidate: trying one changes a single variable, so only
/// the nodes that read it are evaluated again, and a rejected candidate puts the variable
/// back and forgets them once more. A fresh evaluation per candidate was 9% of Test116's
/// instructions.
pub(crate) fn repair(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    witness: &Model,
    budget: u32,
) -> Option<Model> {
    let conjuncts = flatten(pool, conjuncts);
    let unknown = unknown_applications(pool, &conjuncts);
    let mut model = witness.clone();
    let mut values = Values::new();
    let mut holds = FixedBitSet::with_capacity(conjuncts.len());
    for (i, &conjunct) in conjuncts.iter().enumerate() {
        holds.set(i, values.eval(pool, &model, conjunct) == Value::Bool(true));
    }
    let mut failing = falsified(&conjuncts, &holds);
    let mut tried = BTreeSet::new();
    let mut readers = Readers::new(pool, &conjuncts);
    let mut left = budget;
    while !failing.is_empty() {
        let mut improved = false;
        let mut unhelpful = Vec::new();
        let mut evaluator = Evaluator::with_values(pool, &model, values);
        let candidates = candidates(pool, &mut evaluator, &failing);
        values = evaluator.into_values();
        for change in candidates {
            if !tried.insert(change.clone()) {
                continue;
            }
            left = left.checked_sub(1)?;
            // A variable's change, where no unknown function's entries must move with it, is
            // tried in place on the kept values; a table entry's, or one whose applications
            // carry their values along, on a copy of the model.
            let (var, value) = match change {
                Change::Var(var, value) if unknown.is_empty() => (var, value),
                change @ (Change::Var(_, _) | Change::Pair(_, _) | Change::Entry { .. }) => {
                    let mut next = model.clone();
                    if change.clone().apply(pool, &mut next).is_err()
                        || carry(pool, &unknown, &model, &mut next).is_err()
                    {
                        continue;
                    }
                    if let Some(now) =
                        improves(&mut Evaluator::new(pool, &next), &conjuncts, &holds)
                    {
                        model = next;
                        values = Values::new();
                        holds = now;
                        failing = falsified(&conjuncts, &holds);
                        improved = true;
                        break;
                    }
                    unhelpful.push(change);
                    continue;
                }
            };
            let before = model.var(var).cloned();
            #[cfg(debug_assertions)]
            let unchanged = model.clone();
            if model.assign(pool, var, value.clone()).is_err() {
                continue;
            }
            let changed = readers.of(var);
            values.forget(changed);
            let mut evaluator = Evaluator::with_values(pool, &model, values);
            let now = improves(&mut evaluator, &conjuncts, &holds);
            values = evaluator.into_values();
            #[cfg(debug_assertions)]
            {
                let fresh = improves(&mut Evaluator::new(pool, &model), &conjuncts, &holds);
                assert_eq!(now, fresh, "repair's kept values went stale");
            }
            if let Some(now) = now {
                holds = now;
                failing = falsified(&conjuncts, &holds);
                improved = true;
                break;
            }
            match before {
                Some(value) => {
                    #[expect(
                        clippy::expect_used,
                        reason = "the variable held this value of its own sort a moment ago"
                    )]
                    model
                        .assign(pool, var, value)
                        .expect("a variable's old value fits its sort");
                }
                None => model.unassign(var),
            }
            #[cfg(debug_assertions)]
            debug_assert_eq!(
                model, unchanged,
                "a rejected candidate left the model changed"
            );
            values.forget(changed);
            unhelpful.push(Change::Var(var, value));
        }
        // No change helps alone: each again, with what it breaks solved for.
        if !improved {
            for change in unhelpful {
                let Some(next) = followed(pool, &conjuncts, &unknown, &model, change) else {
                    continue;
                };
                left = left.checked_sub(1)?;
                if let Some(now) = improves(&mut Evaluator::new(pool, &next), &conjuncts, &holds) {
                    model = next;
                    values = Values::new();
                    holds = now;
                    failing = falsified(&conjuncts, &holds);
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            return None;
        }
    }
    Some(model)
}

/// For each variable a candidate changes, the nodes under the conjuncts that read it, found
/// on its first change.
struct Readers<'a> {
    pool: &'a ExprPool,
    /// The conjuncts' nodes in ID order, so children come before the nodes that read them.
    nodes: Vec<ExprId>,
    of: FxHashMap<VarId, Vec<ExprId>>,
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

    fn of(&mut self, var: VarId) -> &[ExprId] {
        let (pool, nodes) = (self.pool, &self.nodes);
        self.of.entry(var).or_insert_with(|| {
            let mut reads = FixedBitSet::with_capacity(nodes.len());
            let mut out = Vec::new();
            for (i, &id) in nodes.iter().enumerate() {
                let mut hit = matches!(pool.node(id), Node::Var(v) if *v == var);
                if !hit {
                    pool.for_each_child(id, |child| {
                        hit |= nodes
                            .binary_search(&child)
                            .is_ok_and(|position| reads.contains(position));
                    });
                }
                if hit {
                    reads.insert(i);
                    out.push(id);
                }
            }
            out
        })
    }
}

/// The applications of unknown functions in `conjuncts`, children before parents.
fn unknown_applications(pool: &ExprPool, conjuncts: &[ExprId]) -> Vec<ExprId> {
    let mut found: Vec<ExprId> = pool
        .reachable_all(conjuncts)
        .into_iter()
        .filter(|&id| {
            matches!(pool.node(id), &Node::Apply { fun, args: _ }
                if pool.fun(fun).interpretation.is_none())
        })
        .collect();
    // Hash-consing gives children smaller IDs than their parents.
    found.sort_unstable();
    found
}

/// Gives each of `applications` under `next` its value under `before` where `next`'s table
/// has no entry at its arguments' values there.
fn carry(
    pool: &ExprPool,
    applications: &[ExprId],
    before: &Model,
    next: &mut Model,
) -> Result<(), ouroboros_expr::SortError> {
    if applications.is_empty() {
        return Ok(());
    }
    let mut old = Evaluator::new(pool, before);
    for &id in applications {
        let &Node::Apply { fun, args } = pool.node(id) else {
            continue;
        };
        let args: Vec<Value> = {
            let mut new = Evaluator::new(pool, next);
            pool.args(args).iter().map(|&arg| new.eval(arg)).collect()
        };
        if next.entry(fun, &args).is_some() {
            continue;
        }
        next.define(pool, fun, args, old.eval(id))?;
    }
    Ok(())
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

/// `model` with `first` applied, then each equality that fails under it solved for a
/// variable not changed before, in conjunct order: one level of follow-up changes. `None`
/// if none of them can be solved that way.
fn followed(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    unknown: &[ExprId],
    model: &Model,
    first: Change,
) -> Option<Model> {
    let mut changed = Vec::new();
    match &first {
        Change::Var(var, _) => changed.push(*var),
        Change::Pair((a, _), (b, _)) => changed.extend([*a, *b]),
        Change::Entry { .. } => {}
    }
    let mut model = {
        let mut next = model.clone();
        first.apply(pool, &mut next).ok()?;
        carry(pool, unknown, model, &mut next).ok()?;
        next
    };
    let mut followed = false;
    for &conjunct in conjuncts {
        let &Node::Eq(a, b) = pool.node(conjunct) else {
            continue;
        };
        let mut evaluator = Evaluator::new(pool, &model);
        if is_true(&mut evaluator, conjunct) {
            continue;
        }
        // Solving for a variable already changed would undo that change.
        let solved = [(a, b), (b, a)].into_iter().find_map(|(term, other)| {
            let target = bv_value(&mut evaluator, other)?;
            invert(pool, &mut evaluator, term, target)
                .filter(|change| !matches!(change, Change::Var(var, _) if changed.contains(var)))
        });
        let Some(change) = solved else {
            continue;
        };
        let var = match &change {
            Change::Var(var, _) => Some(*var),
            Change::Pair(_, _) | Change::Entry { .. } => None,
        };
        let mut next = model.clone();
        if change.apply(pool, &mut next).is_err()
            || carry(pool, unknown, &model, &mut next).is_err()
        {
            continue;
        }
        model = next;
        changed.extend(var);
        followed = true;
    }
    followed.then_some(model)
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
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

impl Change {
    fn apply(self, pool: &ExprPool, model: &mut Model) -> Result<(), ouroboros_expr::SortError> {
        match self {
            Self::Var(var, value) => model.assign(pool, var, value),
            Self::Pair((a, x), (b, y)) => {
                model.assign(pool, a, x)?;
                model.assign(pool, b, y)
            }
            Self::Entry { fun, args, value } => model.define(pool, fun, args, value),
        }
    }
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

/// Makes each side of a comparison hit the other side's value, or just miss it.
fn hit_targets(
    pool: &ExprPool,
    evaluator: &mut Evaluator<'_>,
    comparisons: &[ExprId],
    out: &mut Vec<Change>,
) {
    let one = U256::from(1u8);
    for &id in comparisons {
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
    out: &mut Vec<Change>,
) {
    let one = U256::from(1u8);
    for &id in comparisons {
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

/// Candidate changes, in a fixed order, from the conjuncts the model falsifies.
fn candidates(pool: &ExprPool, evaluator: &mut Evaluator<'_>, failing: &[ExprId]) -> Vec<Change> {
    let mut out = Vec::new();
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
    out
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
    out: &mut Vec<Change>,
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
        if worked > RANGE_GOALS {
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
                    if !out.contains(&change) {
                        out.push(change);
                    }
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
                    } else if let Some(change) = invert(pool, evaluator, term, nearest)
                        && !out.contains(&change)
                    {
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
                if let Some(change) = invert(pool, evaluator, term, nearest)
                    && !out.contains(&change)
                {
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

#[cfg(test)]
mod tests {
    use super::*;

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
