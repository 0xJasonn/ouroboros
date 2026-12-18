//! The branch checker: decides whether a branch condition can hold on a path.
//!
//! [`check`] answers `Infeasible` only with a proof, `Feasible` only with a model it has
//! evaluated, and `Inconclusive` otherwise, which means the engine explores that side.
//! Stage 1 needs no solver: constant folding, equality and congruence closure, ranges and
//! known bits, and repairing the path's witness. A query whose variables have few values
//! left within its bounds is then decided by evaluating it at each ([`enumerate`]). Stage 2
//! (stage 2B in [`Stage2`] and the corpus), for a side still `Inconclusive`, asks the
//! in-house solver on the integer lifting of [`lift`] ([`Budget::exact`]): Unsat drops the side, a model that holds becomes its
//! witness, and anything else leaves the side `Inconclusive`. No branch check calls Z3.
//! In stage 1, after the closure and before repair, [`xor`] eliminates the slice's XOR
//! relations: a checked contradiction drops the side, and a model that holds on the whole
//! path becomes its witness.
//!
//! ```
//! use alloy_primitives::U256;
//! use ouroboros_branch::{Budget, Feasibility, check};
//! use ouroboros_expr::{ExprPool, Model, Node, Sort, Value, Width};
//!
//! let mut pool = ExprPool::new();
//! let x = pool.var("x", Sort::BitVec(Width::WORD))?;
//! let ten = pool.word(U256::from(10));
//! let path = [pool.ult(x, ten)?];
//! let &Node::Var(var) = pool.node(x) else { unreachable!("var builds a variable") };
//! let mut witness = Model::new();
//! witness.assign(&pool, var, Value::word(U256::from(3)))?;
//!
//! // x < 10 rules out x == 20 without a solver.
//! let twenty = pool.word(U256::from(20));
//! let unreachable = pool.eq(x, twenty)?;
//! let answer = check(&pool, &path, &witness, unreachable, Budget::default());
//! assert!(matches!(answer, Feasibility::Infeasible));
//!
//! // x == 7 can hold, and the answer carries a model where it does.
//! let seven = pool.word(U256::from(7));
//! let reachable = pool.eq(x, seven)?;
//! let Feasibility::Feasible(model) = check(&pool, &path, &witness, reachable, Budget::default())
//! else {
//!     panic!("x == 7 holds on x < 10");
//! };
//! assert_eq!(model.var(var), Some(&Value::word(U256::from(7))));
//! # Ok::<(), ouroboros_expr::SortError>(())
//! ```

mod corpus;
pub mod cost;
pub mod cuts;
mod domain;
pub mod enumerate;
mod ints;
mod knowledge;
pub mod lift;
pub mod nia;
mod path_index;
mod repair;
mod snapshots;
pub mod xor;

use alloy_primitives::U256;
use fixedbitset::FixedBitSet;
use ouroboros_arith::Limits;
use ouroboros_expr::{Evaluator, ExprId, ExprPool, FunId, Model, Node, Positions, Sort, Value};
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use smallvec::{SmallVec, smallvec};

use crate::cost::Site;
use crate::domain::Truth;
use crate::enumerate::{BRANCH_WORK, Enumerated};
use crate::knowledge::{Knowledge, UnionFind, width_of};
use crate::lift::Lifted;
use crate::xor::Solved;

pub use crate::domain::Abs;
pub use crate::path_index::PathIndex;

#[derive(Clone, Debug)]
pub enum Feasibility {
    /// The path implies the condition is false.
    Infeasible,
    /// The model satisfies the path and the condition.
    Feasible(Model),
    Inconclusive,
}

/// Work limits for one check. They count work, never time, so the answer for the same
/// input doesn't depend on machine load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    /// Candidate models tried when the witness doesn't satisfy the condition.
    pub repairs: u32,
    /// Whether stage 2B, the in-house solver, runs.
    pub exact: bool,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            repairs: 64,
            exact: true,
        }
    }
}

/// The largest query stage 2B tries, in nodes. Of PopcountStorageTest's 517 queries above
/// 1,000 nodes, it refuted 514 without changing a verdict, and the other 3 took 15 s each.
const EXACT_NODES: usize = 1_000;

/// The in-house solver's limits in stage 2B.
const EXACT_LIMITS: Limits = Limits {
    conflicts: 10_000,
    pivots: 200_000,
    branches: 2_000,
    lemmas: 16,
};

/// The in-house solver's lemma rounds on a query past Z3's caps ([`cuts::beyond_caps`]).
/// Replayed on the 2026-10-30 corpus, it decided 25 of 424 such queries, none after round
/// 5, and spent 19.7 s giving up on the other 399 (UniswapTickMath's squarings,
/// InvMod65537's chains of multiplications) at [`EXACT_LIMITS`]' 16.
const CAPPED_LEMMAS: u64 = 6;

/// The in-house solver's limits for `query` in stage 2B: `EXACT_LIMITS`, with
/// `CAPPED_LEMMAS` rounds past Z3's caps.
pub fn exact_limits(pool: &ExprPool, query: &[ExprId]) -> Limits {
    if cuts::beyond_caps(pool, query) {
        Limits {
            lemmas: CAPPED_LEMMAS,
            ..EXACT_LIMITS
        }
    } else {
        EXACT_LIMITS
    }
}

/// What enumeration and stage 2B decided.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stage2 {
    /// Sides decided by enumeration, of the variables or of the small terms above them
    /// ([`enumerate::refuted_by_cuts`]), before stage 2B.
    pub enumerated: u64,
    /// Stage 2B's queries.
    pub exact: u64,
    /// Stage 2B's Unsat answers: the side is infeasible.
    pub exact_unsat: u64,
    /// Stage 2B's models that hold: the side is feasible.
    pub exact_sat: u64,
}

impl std::ops::AddAssign for Stage2 {
    fn add_assign(&mut self, other: Self) {
        self.enumerated += other.enumerated;
        self.exact += other.exact;
        self.exact_unsat += other.exact_unsat;
        self.exact_sat += other.exact_sat;
    }
}

/// Can `cond` hold on a path whose constraints are `path`? `witness` must satisfy `path`,
/// usually the model that reached this branch; it is the starting point for a `Feasible`
/// answer. A witness that doesn't satisfy `path` keeps every answer sound but turns most
/// of them `Inconclusive`, since repair changes only the variables `cond` is linked to.
pub fn check(
    pool: &ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    budget: Budget,
) -> Feasibility {
    check_counting(pool, path, witness, cond, budget, &mut Stage2::default())
}

/// [`check`], adding what stage 2 did to `stage2`.
pub fn check_counting(
    pool: &ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    budget: Budget,
    stage2: &mut Stage2,
) -> Feasibility {
    let answer = decide(pool, path, witness, cond, budget, stage2, || {
        slice(pool, path, cond)
    });
    snapshots::record(pool, path, witness, cond, &answer);
    answer
}

/// [`check_counting`] on the path `index` holds, caught up to it, with the variables its
/// constraints pin to constants replaced in the path and in `cond`
/// ([`ExprPool::with_constants`]), so terms that are equal once pinned are one term to the
/// checker as well.
pub fn check_indexed(
    pool: &mut ExprPool,
    index: &PathIndex,
    witness: &Model,
    cond: ExprId,
    budget: Budget,
    stage2: &mut Stage2,
) -> Feasibility {
    let Some(checked) = index.image_of(pool, cond) else {
        let path = index.originals();
        let substituted = pool.with_constants(path, &[cond]).ok().flatten();
        let (path, checked): (&[ExprId], ExprId) = match &substituted {
            Some((path, terms)) => (path, terms.first().copied().unwrap_or(cond)),
            None => (path, cond),
        };
        return check_counting(pool, path, witness, checked, budget, stage2);
    };
    #[cfg(debug_assertions)]
    agrees_with_whole_path(pool, index, cond, checked);
    let pool: &ExprPool = pool;
    let path = index.images();
    let answer = decide(pool, path, witness, checked, budget, stage2, || {
        index.partition(pool, checked)
    });
    snapshots::record(pool, path, witness, checked, &answer);
    answer
}

/// Checks the index against substituting and slicing the whole path afresh.
#[cfg(debug_assertions)]
fn agrees_with_whole_path(pool: &mut ExprPool, index: &PathIndex, cond: ExprId, checked: ExprId) {
    let whole = pool.with_constants(index.originals(), &[cond]);
    assert!(
        whole.is_ok(),
        "the index substituted a path that fails whole"
    );
    let (path, term) = match whole.ok().flatten() {
        Some((path, terms)) => (path, terms.first().copied().unwrap_or(cond)),
        None => (index.originals().to_vec(), cond),
    };
    assert_eq!(
        index.images(),
        path.as_slice(),
        "the index's substituted path"
    );
    assert_eq!(checked, term, "the index's substituted condition");
    assert_eq!(
        index.partition(pool, checked),
        slice(pool, &path, term),
        "the index's slice"
    );
}

/// `partition` splits `path` into the slice linked to `cond` and the rest, as [`slice`]
/// does.
fn decide(
    pool: &ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    budget: Budget,
    stage2: &mut Stage2,
    partition: impl FnOnce() -> (Vec<ExprId>, Vec<ExprId>),
) -> Feasibility {
    if pool.bool_value(cond) == Some(false) {
        return Feasibility::Infeasible;
    }
    // `cond` first: on the side the witness doesn't take it fails at once, and when it
    // holds with the path, the slice below is never built.
    let mut evaluator = Evaluator::new(pool, witness);
    if holds(&mut evaluator, &[cond]) && holds(&mut evaluator, path) {
        return Feasibility::Feasible(witness.clone());
    }
    let (mut slice, rest) = partition();
    slice.push(cond);
    // Repair only changes symbols the slice mentions, which `rest` doesn't, so a model
    // comes out of repair only if the witness already satisfies `rest`.
    let rest_holds = holds(&mut evaluator, &rest);
    let knowledge = Knowledge::build(pool, &slice, Site::Check);
    if !consistent(pool, knowledge.as_ref()) {
        return Feasibility::Infeasible;
    }
    match xor::solve(pool, &slice, &[path, &[cond]], witness) {
        Solved::Unsat => return Feasibility::Infeasible,
        Solved::Sat(model) => return Feasibility::Feasible(model),
        Solved::NotApplicable(_) => {}
    }
    let (query, knowledge) = if rest_holds {
        if let Some(model) = repair::repair(pool, &slice, witness, budget.repairs) {
            return Feasibility::Feasible(model);
        }
        (slice, knowledge)
    } else {
        // A model of the slice alone would leave the rest broken.
        let mut all = path.to_vec();
        all.push(cond);
        (all, None)
    };
    // One `Bounds` per check: enumeration warms it and stage 2B reads it, where each built
    // its own from the same knowledge.
    let mut knowledge = knowledge;
    let built = if enumerate::evaluable(pool, &query) {
        let mut bounds = match knowledge.take() {
            Some(knowledge) => Bounds::from_knowledge(pool, Some(knowledge)),
            None => Bounds::new(pool, &query),
        };
        if let Some(decided) = enumerate::decide_bounded(pool, &query, BRANCH_WORK, &mut bounds) {
            stage2.enumerated += 1;
            return match decided {
                Enumerated::Unsat => Feasibility::Infeasible,
                Enumerated::Sat(found) => witnessed(pool, path, witness, cond, found),
            };
        }
        if enumerate::refuted_by_cuts(pool, &query, BRANCH_WORK, &mut bounds) {
            stage2.enumerated += 1;
            return Feasibility::Infeasible;
        }
        Some(bounds)
    } else {
        None
    };
    let bounds = || {
        built.unwrap_or_else(|| match knowledge {
            Some(knowledge) => Bounds::from_knowledge(pool, Some(knowledge)),
            None => Bounds::new(pool, &query),
        })
    };
    exact(pool, &query, path, witness, cond, budget, stage2, bounds)
}

/// `Feasible` with `found` over the witness if the path and condition hold under it, with
/// the real Keccak and EXP, else `Inconclusive`.
fn witnessed(
    pool: &ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    found: Model,
) -> Feasibility {
    let mut model = witness.clone();
    model.overlay(found);
    let mut evaluator = Evaluator::new(pool, &model);
    if holds(&mut evaluator, path) && holds(&mut evaluator, &[cond]) {
        Feasibility::Feasible(model)
    } else {
        Feasibility::Inconclusive
    }
}

/// Stage 2B, if `query` has at most [`EXACT_NODES`] nodes: the in-house solver, over the
/// query's bounds as `bounds` builds them.
#[expect(
    clippy::too_many_arguments,
    reason = "the check's state, passed down once"
)]
fn exact(
    pool: &ExprPool,
    query: &[ExprId],
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    budget: Budget,
    stage2: &mut Stage2,
    bounds: impl FnOnce() -> Bounds,
) -> Feasibility {
    if !budget.exact {
        return Feasibility::Inconclusive;
    }
    if pool.reachable_all(query).len() > EXACT_NODES {
        return Feasibility::Inconclusive;
    }
    corpus::record(pool, query);
    stage2.exact += 1;
    match lift::check_with(pool, query, exact_limits(pool, query), bounds()).0 {
        Lifted::Unsat => {
            stage2.exact_unsat += 1;
            Feasibility::Infeasible
        }
        Lifted::Sat(found) => {
            let decided = witnessed(pool, path, witness, cond, found);
            if matches!(decided, Feasibility::Feasible(_)) {
                stage2.exact_sat += 1;
            }
            decided
        }
        Lifted::Spurious | Lifted::Unknown => Feasibility::Inconclusive,
    }
}

/// Unsigned upper bounds on terms wherever a path's constraints hold, from their ranges
/// and known bits.
///
/// ```
/// use alloy_primitives::U256;
/// use ouroboros_branch::Bounds;
/// use ouroboros_expr::{BinOp, ExprPool, Sort, Width};
///
/// let mut pool = ExprPool::new();
/// let x = pool.var("x", Sort::BitVec(Width::WORD))?;
/// let (ten, two) = (pool.word(U256::from(10)), pool.word(U256::from(2)));
/// let below = pool.ult(x, ten)?;
/// let above = pool.ult(two, x)?;
/// let mut bounds = Bounds::new(&pool, &[below, above]);
/// assert_eq!(bounds.upper(&pool, x), Some(U256::from(9)));
/// assert_eq!(bounds.lower(&pool, x), Some(U256::from(3)));
/// // The bound follows x through the arithmetic: x + 5 is at most 14.
/// let five = pool.word(U256::from(5));
/// let sum = pool.bin(BinOp::Add, x, five)?;
/// assert_eq!(bounds.upper(&pool, sum), Some(U256::from(14)));
/// let big = pool.word(U256::from(100));
/// let fits = pool.ult(x, big)?;
/// assert_eq!(bounds.truth(&pool, fits), Some(true));
/// # Ok::<(), ouroboros_expr::SortError>(())
/// ```
pub struct Bounds {
    /// `None` if the constraints' facts contradict: no bound is then claimed.
    knowledge: Option<Knowledge>,
    memo: FxHashMap<ExprId, AbsValue>,
    /// Scratch for [`Self::value`]'s walk, kept so that each call reuses its capacity: the
    /// interpreter asks once per byte of a memory region, and a fresh set each time spent
    /// a few percent of a run growing it.
    walk: Walk,
}

#[derive(Default)]
struct Walk {
    seen: FxHashSet<ExprId>,
    stack: Vec<ExprId>,
    pending: Vec<ExprId>,
}

impl Bounds {
    pub fn new(pool: &ExprPool, path: &[ExprId]) -> Self {
        Self::from_knowledge(pool, Knowledge::build(pool, path, Site::Bounds))
    }

    /// [`Self::new`] for the constraints `knowledge` was built from.
    fn from_knowledge(pool: &ExprPool, knowledge: Option<Knowledge>) -> Self {
        let nodes = knowledge.as_ref().map_or(0, |k| k.nodes().len());
        let mut bounds = Self {
            knowledge,
            memo: FxHashMap::with_capacity_and_hasher(nodes, FxBuildHasher),
            walk: Walk::default(),
        };
        bounds.follow_orders(pool);
        bounds
    }

    /// Bounds each lesser side of an ordering by its greater side's upper bound, as `n < i`
    /// with `i < 307` bounds `n`, and each greater side by its lesser side's lower bound, as
    /// `5 < a` with `a < b` gives `7 <= b`, until no bound narrows: each pass narrows some
    /// bound or ends, and the passes are capped in case a chain keeps narrowing one step at
    /// a time.
    ///
    /// The memo is cleared once after a pass that narrowed, not after each narrowing.
    /// Within a pass, a bound read from the memo may predate a narrowing earlier in the
    /// same pass; it is then wider than it could be, which is still sound, and the next
    /// pass reads the narrowed one. Clearing after each narrowing recomputed every node's
    /// value once per ordering, which dominated paths with hundreds of orderings.
    fn follow_orders(&mut self, pool: &ExprPool) {
        let Some(orders) = self.knowledge.as_ref().map(|k| k.orders().to_vec()) else {
            return;
        };
        for _ in 0..=orders.len() {
            let mut narrowed = false;
            for &(lesser, greater, strict) in &orders {
                let Some(width) = width_of(pool, lesser) else {
                    continue;
                };
                let gap = U256::from(u8::from(strict));
                let (Some(hi), Some(lo)) = (self.upper(pool, greater), self.lower(pool, lesser))
                else {
                    continue;
                };
                let below = hi.checked_sub(gap).and_then(|hi| {
                    self.knowledge
                        .as_mut()?
                        .tighten(lesser, U256::ZERO, hi, width)
                });
                let above = lo.checked_add(gap).and_then(|lo| {
                    self.knowledge
                        .as_mut()?
                        .tighten(greater, lo, width.mask(), width)
                });
                match (below, above) {
                    // The orders contradict the bounds, so the path can't hold.
                    (None, _) | (_, None) => {
                        self.knowledge = None;
                        return;
                    }
                    (Some(lower), Some(upper)) => narrowed |= lower || upper,
                }
            }
            if !narrowed {
                return;
            }
            self.memo.clear();
        }
    }

    /// Panics unless these are `path`'s bounds at every node it reaches: for callers that
    /// pass bounds along instead of building them.
    #[cfg(debug_assertions)]
    pub(crate) fn assert_built_from(&mut self, pool: &ExprPool, path: &[ExprId]) {
        let mut fresh = Self::new(pool, path);
        for &id in &pool.reachable_all(path) {
            assert_eq!(
                self.value(pool, id),
                fresh.value(pool, id),
                "bounds passed along differ from the conjuncts' own"
            );
        }
    }

    /// An upper bound on the bitvector `id`'s unsigned value on the path, if one is
    /// known.
    pub fn upper(&mut self, pool: &ExprPool, id: ExprId) -> Option<U256> {
        match self.value(pool, id)? {
            AbsValue::Bv(abs) => Some(abs.hi),
            AbsValue::Bool(_) | AbsValue::Array => None,
        }
    }

    /// A lower bound on the bitvector `id`'s unsigned value on the path, if one is known.
    pub fn lower(&mut self, pool: &ExprPool, id: ExprId) -> Option<U256> {
        match self.value(pool, id)? {
            AbsValue::Bv(abs) => Some(abs.lo),
            AbsValue::Bool(_) | AbsValue::Array => None,
        }
    }

    /// The range and known bits of the bitvector `id` on the path, `None` if the path's
    /// facts contradict or `id` is no bitvector.
    pub fn abs(&mut self, pool: &ExprPool, id: ExprId) -> Option<Abs> {
        match self.value(pool, id)? {
            AbsValue::Bv(abs) => Some(abs),
            AbsValue::Bool(_) | AbsValue::Array => None,
        }
    }

    /// The ranges the bitvector `id` lies in on the path: two where its facts are two
    /// disjoint ranges, as a signed bound that allows both signs is, else the one of
    /// [`Self::abs`].
    pub fn pieces(&mut self, pool: &ExprPool, id: ExprId) -> Option<SmallVec<[Abs; 2]>> {
        let abs = self.abs(pool, id)?;
        let pieces: SmallVec<[Abs; 2]> = self
            .knowledge
            .as_ref()?
            .pieces(id)
            .into_iter()
            .flatten()
            .filter_map(|piece| piece.meet(abs))
            .collect();
        Some(if pieces.is_empty() {
            smallvec![abs]
        } else {
            pieces
        })
    }

    /// The Bool `id`'s value wherever the path's constraints hold, if their ranges and
    /// known bits decide it.
    pub fn truth(&mut self, pool: &ExprPool, id: ExprId) -> Option<bool> {
        match self.value(pool, id)? {
            AbsValue::Bool(Truth::True) => Some(true),
            AbsValue::Bool(Truth::False) => Some(false),
            AbsValue::Bool(Truth::Unknown) | AbsValue::Bv(_) | AbsValue::Array => None,
        }
    }

    fn value(&mut self, pool: &ExprPool, id: ExprId) -> Option<AbsValue> {
        let knowledge = self.knowledge.as_ref()?;
        if let Some(&value) = self.memo.get(&id) {
            return Some(value);
        }
        // Only the nodes no earlier call reached, children first (a child's ID is below its
        // parent's): a memory read asks about each byte of one region, and walking all of
        // an offset's nodes each time made such reads quadratic.
        let Walk {
            seen,
            stack,
            pending,
        } = &mut self.walk;
        seen.clear();
        pending.clear();
        stack.push(id);
        while let Some(node) = stack.pop() {
            if !self.memo.contains_key(&node) && seen.insert(node) {
                pending.push(node);
                pool.for_each_child(node, |child| stack.push(child));
            }
        }
        pending.sort_unstable();
        for &node in pending.iter() {
            let memo = &self.memo;
            let computed = step(pool, node, |child| memo.get(&child).copied());
            let computed = by_pieces(pool, knowledge, node, memo, computed);
            // A contradiction means the path can't hold, and the computed value, which
            // ignores the facts, is a bound regardless.
            let known = (knowledge.truth(node), knowledge.facts(node));
            let value = refine(known, computed).unwrap_or(computed);
            self.memo.insert(node, value);
        }
        self.memo.get(&id).copied()
    }
}

/// A comparison's truth decided piece by piece where its operand's class lies in two
/// ranges and the hull leaves it open: `-100 <=s x <=s 100` decides `x == 0x80` false on 8
/// bits, though the hull `[0, 0xff]` contains 0x80.
fn by_pieces(
    pool: &ExprPool,
    knowledge: &Knowledge,
    node: ExprId,
    memo: &FxHashMap<ExprId, AbsValue>,
    computed: AbsValue,
) -> AbsValue {
    let (AbsValue::Bool(Truth::Unknown), Node::Eq(a, b) | Node::Ult(a, b) | Node::Slt(a, b)) =
        (computed, pool.node(node))
    else {
        return computed;
    };
    for operand in [*a, *b] {
        let (Some(pieces), Some(&AbsValue::Bv(abs))) =
            (knowledge.pieces(operand), memo.get(&operand))
        else {
            continue;
        };
        let mut decided: Option<Truth> = None;
        for piece in pieces.iter().filter_map(|piece| piece.meet(abs)) {
            let value = step(pool, node, |child| {
                if child == operand {
                    Some(AbsValue::Bv(piece))
                } else {
                    memo.get(&child).copied()
                }
            });
            let AbsValue::Bool(truth) = value else {
                return computed;
            };
            decided = Some(decided.map_or(truth, |known| known.join(truth)));
        }
        if let Some(truth @ (Truth::True | Truth::False)) = decided {
            return AbsValue::Bool(truth);
        }
    }
    computed
}

fn holds(evaluator: &mut Evaluator<'_>, conjuncts: &[ExprId]) -> bool {
    conjuncts
        .iter()
        .all(|&conjunct| evaluator.eval(conjunct) == Value::Bool(true))
}

/// Splits `path` into the conjuncts that share symbols (variables or functions) with
/// `cond`, transitively, and the rest. Symbol-free conjuncts go in the slice: they are
/// cheap and may be `false`. One pass over the shared graph: every node that depends on
/// a symbol joins the class of its symbolic children, and applications of one function
/// share a class, so two conjuncts share a class exactly when they are linked.
fn slice(pool: &ExprPool, path: &[ExprId], cond: ExprId) -> (Vec<ExprId>, Vec<ExprId>) {
    let mut roots = Vec::with_capacity(path.len() + 1);
    roots.extend_from_slice(path);
    roots.push(cond);
    let nodes = pool.reachable_all(&roots);
    let index = Positions::new(pool, &nodes);
    let mut uf = UnionFind::new(nodes.len());
    let mut symbolic = FixedBitSet::with_capacity(nodes.len());
    let mut funs: FxHashMap<FunId, usize> = FxHashMap::default();
    for (i, &id) in nodes.iter().enumerate() {
        let node = pool.node(id);
        match node {
            Node::Var(_) => {
                symbolic.insert(i);
            }
            Node::Apply { fun, args: _ } => {
                symbolic.insert(i);
                let first = *funs.entry(*fun).or_insert(i);
                uf.union(first, i);
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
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
            } => {}
        }
        pool.for_each_child(id, |child| {
            let Some(child) = index.get(child) else {
                return;
            };
            if symbolic.contains(child) {
                symbolic.insert(i);
                uf.union(child, i);
            }
        });
    }
    let mut class = |id: ExprId| {
        let i = index.get(id)?;
        symbolic.contains(i).then(|| uf.find(i))
    };
    let cond_class = class(cond);
    // Room for `cond`, which the caller adds to the slice.
    let mut sliced = Vec::with_capacity(path.len() + 1);
    let mut rest = Vec::with_capacity(path.len());
    for &conjunct in path {
        match class(conjunct) {
            None => sliced.push(conjunct),
            Some(c) if Some(c) == cond_class => sliced.push(conjunct),
            Some(_) => rest.push(conjunct),
        }
    }
    (sliced, rest)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AbsValue {
    Bool(Truth),
    Bv(Abs),
    Array,
}

/// `false` if the conjuncts provably can't all hold: their facts contradict (`knowledge` is
/// `None`), or some node's computed value is incompatible with what the facts say about it.
fn consistent(pool: &ExprPool, knowledge: Option<&Knowledge>) -> bool {
    let Some(knowledge) = knowledge else {
        return false;
    };
    let ids = knowledge.nodes();
    let positions = Positions::new(pool, ids);
    // By position in `ids`, which is ascending, so children come first.
    let mut memo: Vec<AbsValue> = Vec::with_capacity(ids.len());
    for (position, &id) in ids.iter().enumerate() {
        let computed = step(pool, id, |child| {
            positions
                .get(child)
                .and_then(|position| memo.get(position))
                .copied()
        });
        let Some(value) = refine(knowledge.known_at(position), computed) else {
            return false;
        };
        memo.push(value);
    }
    true
}

/// Meets a node's computed value with what the facts say about its class: its truth and
/// its range and bits.
fn refine((known, facts): (Truth, Option<Abs>), computed: AbsValue) -> Option<AbsValue> {
    match computed {
        AbsValue::Bool(truth) => match (truth, known) {
            (Truth::True, Truth::False) | (Truth::False, Truth::True) => None,
            (Truth::Unknown, known) => Some(AbsValue::Bool(known)),
            (truth @ (Truth::True | Truth::False), Truth::Unknown | Truth::True | Truth::False) => {
                Some(AbsValue::Bool(truth))
            }
        },
        AbsValue::Bv(abs) => match facts {
            Some(facts) => abs.meet(facts).map(AbsValue::Bv),
            None => Some(AbsValue::Bv(abs)),
        },
        AbsValue::Array => Some(AbsValue::Array),
    }
}

/// `id`'s abstract value from its children's, which `computed` gives.
fn step(pool: &ExprPool, id: ExprId, computed: impl Fn(ExprId) -> Option<AbsValue>) -> AbsValue {
    let get = |child: ExprId| {
        #[expect(
            clippy::expect_used,
            reason = "children have smaller IDs, so ascending order computes them first"
        )]
        computed(child).expect("child computed before parent")
    };
    let truth = |child: ExprId| match get(child) {
        AbsValue::Bool(truth) => truth,
        AbsValue::Bv(_) | AbsValue::Array => Truth::Unknown,
    };
    let top = |node: ExprId| match pool.sort(node) {
        Sort::Bool => AbsValue::Bool(Truth::Unknown),
        Sort::BitVec(width) => AbsValue::Bv(Abs::top(width)),
        Sort::Array { index: _, value: _ } => AbsValue::Array,
    };
    let width = width_of(pool, id);
    let bv = |child: ExprId| match (get(child), width_of(pool, child)) {
        (AbsValue::Bv(abs), Some(_)) => Some(abs),
        (AbsValue::Bv(_), None) | (AbsValue::Bool(_) | AbsValue::Array, Some(_) | None) => None,
    };
    let lift = |abs: Option<Abs>| abs.map_or_else(|| top(id), AbsValue::Bv);
    match pool.node(id) {
        Node::Bool(b) => AbsValue::Bool(Truth::from_bool(*b)),
        Node::Const { value, width } => AbsValue::Bv(Abs::exact(pool.constant(*value), *width)),
        Node::Var(_)
        | Node::MulHigh(_, _)
        | Node::MulDiv(_, _, _)
        | Node::Select { array: _, index: _ }
        | Node::Apply { fun: _, args: _ }
        | Node::ConstArray { index: _, value: _ }
        | Node::Store {
            array: _,
            index: _,
            value: _,
        } => top(id),
        Node::Not(a) => AbsValue::Bool(truth(*a).not()),
        Node::And(a, b) => AbsValue::Bool(truth(*a).and(truth(*b))),
        Node::Or(a, b) => AbsValue::Bool(truth(*a).or(truth(*b))),
        Node::Ite(c, then, other) => match (truth(*c), get(*then), get(*other)) {
            (Truth::True, then, _) => then,
            (Truth::False, _, other) => other,
            (Truth::Unknown, AbsValue::Bool(t), AbsValue::Bool(e)) => AbsValue::Bool(t.join(e)),
            (Truth::Unknown, AbsValue::Bv(t), AbsValue::Bv(e)) => AbsValue::Bv(t.join(e)),
            (Truth::Unknown, AbsValue::Bool(_) | AbsValue::Bv(_) | AbsValue::Array, _) => top(id),
        },
        // Whether the facts put both sides in one class is in `knowledge`, which `refine`
        // meets this with.
        Node::Eq(a, b) => AbsValue::Bool(match (get(*a), get(*b)) {
            (AbsValue::Bv(x), AbsValue::Bv(y)) => domain::eq(x, y),
            (AbsValue::Bool(x), AbsValue::Bool(y)) => match (x, y) {
                (Truth::Unknown, _) | (_, Truth::Unknown) => Truth::Unknown,
                (Truth::True | Truth::False, Truth::True | Truth::False) => {
                    Truth::from_bool(x == y)
                }
            },
            (AbsValue::Bool(_) | AbsValue::Bv(_) | AbsValue::Array, _) => Truth::Unknown,
        }),
        Node::Ult(a, b) => match (bv(*a), bv(*b)) {
            (Some(x), Some(y)) => AbsValue::Bool(domain::ult(x, y)),
            (Some(_) | None, Some(_) | None) => top(id),
        },
        Node::Slt(a, b) => match (bv(*a), bv(*b), width_of(pool, *a)) {
            (Some(x), Some(y), Some(operand_width)) => {
                AbsValue::Bool(domain::slt(x, y, operand_width))
            }
            (Some(_) | None, Some(_) | None, Some(_) | None) => top(id),
        },
        Node::BvNot(a) => lift(bv(*a).zip(width).map(|(x, w)| domain::not(x, w))),
        Node::Clz(a) => lift(bv(*a).map(domain::clz)),
        Node::Bin(op, a, b) => lift(
            bv(*a)
                .zip(bv(*b))
                .zip(width)
                .map(|((x, y), w)| domain::bin(*op, x, y, w)),
        ),
        Node::AddMod(_, _, n) | Node::MulMod(_, _, n) => lift(bv(*n).map(domain::modular)),
        Node::Concat(hi, lo) => lift(
            bv(*hi)
                .zip(bv(*lo))
                .zip(width_of(pool, *lo).zip(width))
                .map(|((h, l), (lw, w))| domain::concat(h, l, lw, w)),
        ),
        Node::Extract { hi: _, lo, arg } => {
            lift(bv(*arg).zip(width).map(|(x, w)| domain::extract(x, *lo, w)))
        }
        Node::ZeroExtend { by: _, arg } => {
            lift(bv(*arg).zip(width).map(|(x, w)| domain::zero_extend(x, w)))
        }
    }
}
