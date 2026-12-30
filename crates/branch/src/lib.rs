//! The branch checker: decides whether a branch condition can hold on a path.
//!
//! [`check`] answers `Infeasible` only with a proof, `Feasible` only with a model it has
//! evaluated, and `Inconclusive` otherwise, which means the engine explores that side.
//! Stage 1 needs no solver: constant folding, equality and congruence closure, ranges and
//! known bits, repairing the path's witness, and splitting one term's range into pieces. A
//! query whose variables have few values left within its bounds is then decided by evaluating
//! it at each ([`enumerate`]). Stage 2 (stage 2B in [`Stage2`] and the corpus), for a side
//! still `Inconclusive`, asks the in-house solver on the integer lifting of [`lift`]
//! ([`Budget::exact`]): Unsat drops the side, and a model that holds becomes its witness. A
//! side nothing decided is swept last for a model at its constants ([`Budget::sweeps`]), and
//! stays `Inconclusive` without one. No branch check calls Z3.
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
use ouroboros_expr::{
    BinOp, Evaluator, ExprId, ExprPool, FunId, Interpretation, Model, Node, Positions, Sort, Value,
};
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
    /// Candidate models tried when the witness doesn't satisfy the condition. With none,
    /// the constant sweep (`repair::sweep`) is off too.
    pub repairs: u32,
    /// Whether stage 2B, the in-house solver, runs.
    pub exact: bool,
    /// Whether the constant sweep runs where nothing else decides.
    pub sweeps: bool,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            repairs: 64,
            exact: true,
            sweeps: true,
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
    // Of the Cardano rung's stage-2B queries (`check_cardano_1e12`), those decided needed at
    // most 1.67M words and those left undecided up to 3.9M; the shadow and profile corpora's
    // decided queries at most 76k. A cap that keeps every decided one cuts 12% of the work.
    arith: 2_000_000,
};

/// The in-house solver's lemma rounds on a query past Z3's caps ([`cuts::beyond_caps`]).
/// Replayed on the 2026-10-30 corpus, it decided 25 of 424 such queries, none after round
/// 5, and spent 19.7 s giving up on the other 399 (UniswapTickMath's squarings,
/// InvMod65537's chains of multiplications) at [`EXACT_LIMITS`]' 16.
const CAPPED_LEMMAS: u64 = 6;

/// How many of stage 1's passes [`bisect`] may run on pieces of one term's range. Uniswap
/// TickMath's lower bound over every tick takes about 60.
const BISECT_PASSES: usize = 256;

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
    /// Sides stage 1 proved infeasible on every piece of one term's range, by bisection.
    pub bisected: u64,
    /// Sides decided by enumeration, of the variables or of the small terms above them
    /// ([`enumerate::refuted_by_cuts`]), before stage 2B.
    pub enumerated: u64,
    /// Stage 2B's queries.
    pub exact: u64,
    /// Stage 2B's Unsat answers: the side is infeasible.
    pub exact_unsat: u64,
    /// Stage 2B's models that hold: the side is feasible.
    pub exact_sat: u64,
    /// Sides the constant sweep (`repair::sweep`) searched: those no stage before it
    /// decided.
    pub sweeps: u64,
}

impl std::ops::AddAssign for Stage2 {
    fn add_assign(&mut self, other: Self) {
        self.bisected += other.bisected;
        self.enumerated += other.enumerated;
        self.exact += other.exact;
        self.exact_unsat += other.exact_unsat;
        self.exact_sat += other.exact_sat;
        self.sweeps += other.sweeps;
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
    let answer = match decide(pool, path, witness, cond, budget, stage2, || {
        slice(pool, path, cond)
    }) {
        Early::Decided(answer) => answer,
        Early::Large(query, sweeps) => {
            let answer = Feasibility::Inconclusive;
            or_swept(pool, answer, &query, witness, sweeps, stage2)
        }
        Early::Left(query, bounds, sweeps) => {
            let answer = exact(pool, (&query, *bounds), path, witness, cond, stage2);
            or_swept(pool, answer, &query, witness, sweeps, stage2)
        }
    };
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
    let path = index.images();
    let hashed = index.applying();
    // The checker itself follows a value through everything but a hash and a mask.
    let valued = if masks(pool, checked) { path } else { &hashed };
    if !valued.is_empty()
        && (refuted_by_value(pool, valued, checked)
            || refuted_by_elimination(pool, path, valued, checked))
    {
        return Feasibility::Infeasible;
    }
    let answer = match decide(pool, path, witness, checked, budget, stage2, || {
        index.partition(pool, checked)
    }) {
        Early::Decided(answer) => answer,
        Early::Large(query, sweeps) => {
            let answer = Feasibility::Inconclusive;
            or_swept(pool, answer, &query, witness, sweeps, stage2)
        }
        Early::Left(query, bounds, sweeps) => {
            let (query, bounds) = match lawful(pool, &query) {
                Some(query) => {
                    let bounds = Bounds::new(pool, &query);
                    (query, bounds)
                }
                None => (query, *bounds),
            };
            let answer = exact(pool, (&query, bounds), path, witness, checked, stage2);
            or_swept(pool, answer, &query, witness, sweeps, stage2)
        }
    };
    snapshots::record(pool, path, witness, checked, &answer);
    answer
}

/// Whether one of `conjuncts` folds to false once the term
/// `cond` equates with a constant is that constant. A mapping's slot is the hash of its key, so where a path has found the entry
/// set, a key that isn't one of the entries makes the hash a constant that is none of
/// theirs. Stage 2B spent its whole budget on the hash as a function it knows nothing of.
fn refuted_by_value(pool: &mut ExprPool, conjuncts: &[ExprId], cond: ExprId) -> bool {
    let Node::Eq(a, b) = *pool.node(cond) else {
        return false;
    };
    let (term, constant) = match (pool.const_value(a), pool.const_value(b)) {
        (Some(_), None) => (b, a),
        (None, Some(_)) => (a, b),
        (Some(_), Some(_)) | (None, None) => return false,
    };
    let mut terms = FxHashMap::from_iter([(term, constant)]);
    terms.extend(masked_bits(pool, term, constant));
    folds_to_false(pool, conjuncts, &terms)
}

/// Whether one of `conjuncts` folds to false once every value `path` says a term doesn't have is taken
/// out of it, a hash equal to a known one read as its input being that hash's. A path
/// that found a mapping's entry set has its key among the entries' keys, so ruling the last
/// of them out ends it. Only where `cond` rules a value out: nothing else is new.
fn refuted_by_elimination(
    pool: &mut ExprPool,
    path: &[ExprId],
    conjuncts: &[ExprId],
    cond: ExprId,
) -> bool {
    if !matches!(pool.node(cond), Node::Not(_)) {
        return false;
    }
    let bool_false = pool.bool_const(false);
    let mut terms = FxHashMap::default();
    for &conjunct in path.iter().chain([&cond]) {
        let Node::Not(equality) = *pool.node(conjunct) else {
            continue;
        };
        let Node::Eq(a, b) = *pool.node(equality) else {
            continue;
        };
        let (term, constant) = match (pool.const_value(a), pool.const_value(b)) {
            (Some(_), None) => (b, a),
            (None, Some(_)) => (a, b),
            (Some(_), Some(_)) | (None, None) => continue,
        };
        terms.insert(equality, bool_false);
        if let Some((low, value)) = masked_bits(pool, term, constant)
            && let Ok(low) = pool.eq(low, value)
        {
            terms.insert(low, bool_false);
        }
    }
    for id in pool.reachable_all(conjuncts) {
        if let Some(input) = input_equality(pool, id) {
            let input = terms.get(&input).copied().unwrap_or(input);
            terms.insert(id, input);
        }
    }
    folds_to_false(pool, conjuncts, &terms)
}

/// Where `id` equates a Keccak-256 hash with one whose input the pool knows, that the inputs
/// are equal: hashes don't collide.
fn input_equality(pool: &mut ExprPool, id: ExprId) -> Option<ExprId> {
    let Node::Eq(a, b) = *pool.node(id) else {
        return None;
    };
    let (hash, value) = match (pool.const_value(a), pool.const_value(b)) {
        (Some(value), None) => (b, value),
        (None, Some(value)) => (a, value),
        (Some(_), Some(_)) | (None, None) => return None,
    };
    let Node::Apply { fun, args } = *pool.node(hash) else {
        return None;
    };
    if !matches!(pool.fun(fun).interpretation, Some(Interpretation::Keccak)) {
        return None;
    }
    let args = pool.args(args).to_vec();
    let input = pool.keccak_preimage(value)?.to_vec();
    // Words only: what a mapping hashes.
    if input.len() != args.len() * 32 {
        return None;
    }
    let mut all = pool.bool_const(true);
    for (arg, word) in args.into_iter().zip(input.chunks(32)) {
        let word = pool.word(U256::from_be_slice(word));
        let equal = pool.eq(arg, word).ok()?;
        all = pool.and(all, equal).ok()?;
    }
    Some(all)
}

/// Whether one of `conjuncts` is false with `terms` replaced.
fn folds_to_false(
    pool: &mut ExprPool,
    conjuncts: &[ExprId],
    terms: &FxHashMap<ExprId, ExprId>,
) -> bool {
    let Ok(image) = pool.replace(conjuncts, terms) else {
        return false;
    };
    conjuncts
        .iter()
        .filter_map(|conjunct| image.get(conjunct))
        .any(|&replaced| pool.bool_value(replaced) == Some(false))
}

/// Whether `cond` says a masked word equals something, or doesn't.
fn masks(pool: &ExprPool, cond: ExprId) -> bool {
    let equality = if let Node::Not(equality) = *pool.node(cond) {
        equality
    } else {
        cond
    };
    let Node::Eq(a, b) = *pool.node(equality) else {
        return false;
    };
    [a, b]
        .iter()
        .any(|&side| matches!(pool.node(side), Node::Bin(BinOp::And, _, _)))
}

/// Where `term` is a word masked to its low bits, as Solidity cleans an address, those bits
/// taken as they are and what `constant` makes them: a masked word that went through memory
/// is read back as its bytes, without the mask.
fn masked_bits(pool: &mut ExprPool, term: ExprId, constant: ExprId) -> Option<(ExprId, ExprId)> {
    let Node::Bin(BinOp::And, a, b) = *pool.node(term) else {
        return None;
    };
    let (word, mask) = match (pool.const_value(a), pool.const_value(b)) {
        (Some(mask), None) => (b, mask),
        (None, Some(mask)) => (a, mask),
        (Some(_), Some(_)) | (None, None) => return None,
    };
    let bits = mask.trailing_ones();
    if bits == 0 || bits % 8 != 0 || mask.count_ones() != bits {
        return None;
    }
    let bits = u16::try_from(bits).ok()?;
    // Byte by byte, highest first, as a load joins them.
    let mut low = pool.extract(bits - 1, bits - 8, word).ok()?;
    for lo in (0..bits - 8).step_by(8).rev() {
        let byte = pool.extract(lo + 7, lo, word).ok()?;
        low = pool.concat(low, byte).ok()?;
    }
    let width = width_of(pool, term)?.bits();
    let low = pool.zero_extend(width - bits, low).ok()?;
    Some((low, constant))
}

/// `query` with the idioms of full-precision arithmetic replaced by what they compute
/// ([`ExprPool::unoptimize`]), as final queries have them. Only for a query with a `mulmod`:
/// every such idiom has one, except a high word built from halves. Left as written, OpenZeppelin's
/// and Uniswap's `mulDiv` used up stage 2B's whole budget at every branch after them. The laws
/// are identities, so the models are the same.
fn lawful(pool: &mut ExprPool, query: &[ExprId]) -> Option<Vec<ExprId>> {
    if !pool
        .reachable_all(query)
        .iter()
        .any(|&id| matches!(pool.node(id), Node::MulMod(..)))
    {
        return None;
    }
    let rewritten: Vec<ExprId> = query
        .iter()
        .map(|&conjunct| pool.unoptimize(conjunct).unwrap_or(conjunct))
        .collect();
    (rewritten != query).then_some(rewritten)
}

/// What the stages before 2B made of a check.
enum Early {
    Decided(Feasibility),
    /// Undecided: the query stage 2B takes, of at most [`EXACT_NODES`] nodes, its bounds, and
    /// whether [`or_swept`] may sweep it.
    Left(Vec<ExprId>, Box<Bounds>, bool),
    /// Undecided, and not for stage 2B: more nodes than it takes, or no budget for it. What
    /// is left is whether to sweep.
    Large(Vec<ExprId>, bool),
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
) -> Early {
    if pool.bool_value(cond) == Some(false) {
        return Early::Decided(Feasibility::Infeasible);
    }
    // `cond` first: on the side the witness doesn't take it fails at once, and when it
    // holds with the path, the slice below is never built.
    let mut evaluator = Evaluator::new(pool, witness);
    if holds(&mut evaluator, &[cond]) && holds(&mut evaluator, path) {
        return Early::Decided(Feasibility::Feasible(witness.clone()));
    }
    let (mut slice, rest) = partition();
    slice.push(cond);
    // Repair only changes symbols the slice mentions, which `rest` doesn't, so a model
    // comes out of repair only if the witness already satisfies `rest`.
    let rest_holds = holds(&mut evaluator, &rest);
    let knowledge = Knowledge::build(pool, &slice, Site::Check);
    if !consistent(pool, knowledge.as_ref()) {
        return Early::Decided(Feasibility::Infeasible);
    }
    match xor::solve(pool, &slice, &[path, &[cond]], witness) {
        Solved::Unsat => return Early::Decided(Feasibility::Infeasible),
        Solved::Sat(model) => return Early::Decided(Feasibility::Feasible(model)),
        Solved::NotApplicable(_) => {}
    }
    let (query, knowledge) = if rest_holds {
        if let Some(model) = repair::repair(pool, &slice, witness, budget.repairs) {
            return Early::Decided(Feasibility::Feasible(model));
        }
        if knowledge.as_ref().is_some_and(|knowledge| {
            matches!(bisect(pool, knowledge, BISECT_PASSES), Bisection::Refuted)
        }) {
            stage2.bisected += 1;
            return Early::Decided(Feasibility::Infeasible);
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
            return Early::Decided(match decided {
                Enumerated::Unsat => Feasibility::Infeasible,
                Enumerated::Sat(found) => witnessed(pool, path, witness, cond, found),
            });
        }
        if enumerate::refuted_by_cuts(pool, &query, BRANCH_WORK, &mut bounds) {
            stage2.enumerated += 1;
            return Early::Decided(Feasibility::Infeasible);
        }
        Some(bounds)
    } else {
        None
    };
    // A model of the query alone says nothing of `rest` where the witness breaks it.
    let sweeps = rest_holds && budget.sweeps && budget.repairs > 0;
    if !budget.exact || pool.reachable_all(&query).len() > EXACT_NODES {
        return Early::Large(query, sweeps);
    }
    let bounds = built.unwrap_or_else(|| match knowledge {
        Some(knowledge) => Bounds::from_knowledge(pool, Some(knowledge)),
        None => Bounds::new(pool, &query),
    });
    Early::Left(query, Box::new(bounds), sweeps)
}

/// `answer`, or where it is inconclusive and `sweeps` is set, the model the constant sweep
/// ([`repair::sweep`]) finds. It comes after every stage that can refute the side, stage 2B
/// included: on a side they rule out, such as the revert of a checked operation that can't
/// overflow, the sweep would spend its whole budget finding nothing. On yETH's pool in Vyper,
/// which checks every operation with a branch, the sweep before bisection took 96% of the run,
/// and before stage 2B it took 90% of Uniswap's `check_uni_mulDiv`.
fn or_swept(
    pool: &ExprPool,
    answer: Feasibility,
    query: &[ExprId],
    witness: &Model,
    sweeps: bool,
    stage2: &mut Stage2,
) -> Feasibility {
    if !sweeps || !matches!(answer, Feasibility::Inconclusive) {
        return answer;
    }
    stage2.sweeps += 1;
    repair::sweep(pool, query, witness).map_or(answer, Feasibility::Feasible)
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

/// Stage 2B: the in-house solver on `query`, over its `bounds`.
fn exact(
    pool: &ExprPool,
    (query, bounds): (&[ExprId], Bounds),
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    stage2: &mut Stage2,
) -> Feasibility {
    corpus::record(pool, query);
    stage2.exact += 1;
    match lift::check_with(pool, query, exact_limits(pool, query), bounds).0 {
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

/// Unsigned bounds on terms wherever a path's constraints hold, from their ranges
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
    knowledge.is_some_and(|knowledge| forward(pool, knowledge).is_some())
}

/// Each node's abstract value from its children's and the facts; `None` if some node can take
/// no value.
fn forward(pool: &ExprPool, knowledge: &Knowledge) -> Option<Vec<AbsValue>> {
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
        memo.push(refine(knowledge.known_at(position), computed)?);
    }
    Some(memo)
}

/// The positions in `knowledge`'s nodes whose values depend on the one at `at`, ascending,
/// `at` first: what narrowing that one value can change.
fn cone(
    pool: &ExprPool,
    knowledge: &Knowledge,
    positions: &Positions<'_>,
    at: usize,
) -> Vec<usize> {
    let ids = knowledge.nodes();
    let mut inside = vec![0u64; ids.len().div_ceil(64)];
    mark(&mut inside, at);
    let mut cone = vec![at];
    for (position, &id) in ids.iter().enumerate().skip(at + 1) {
        let mut depends = false;
        pool.for_each_child(id, |child| {
            depends |= positions
                .get(child)
                .is_some_and(|child| marked(&inside, child));
        });
        if depends {
            mark(&mut inside, position);
            cone.push(position);
        }
    }
    cone
}

fn mark(bits: &mut [u64], at: usize) {
    if let Some(word) = bits.get_mut(at / 64) {
        *word |= 1 << (at % 64);
    }
}

fn marked(bits: &[u64], at: usize) -> bool {
    bits.get(at / 64)
        .is_some_and(|word| word & (1 << (at % 64)) != 0)
}

/// [`forward`]'s values, `memo`, with the one at `cone[0]` narrowed to `piece`: whether none
/// is empty. Only the positions in `cone` ([`cone`]) can change, so only they are computed
/// again, and `memo` gets `base`'s values back at them before this returns.
fn narrowed(
    pool: &ExprPool,
    knowledge: &Knowledge,
    positions: &Positions<'_>,
    cone: &[usize],
    base: &[AbsValue],
    memo: &mut [AbsValue],
    piece: Abs,
) -> bool {
    let ids = knowledge.nodes();
    let mut consistent = true;
    for (nth, &position) in cone.iter().enumerate() {
        let Some(&id) = ids.get(position) else {
            break;
        };
        let computed = step(pool, id, |child| {
            positions
                .get(child)
                .and_then(|position| memo.get(position))
                .copied()
        });
        let value = refine(knowledge.known_at(position), computed).and_then(|value| match value {
            // `bisect` splits only a bitvector term.
            AbsValue::Bv(abs) if nth == 0 => abs.meet(piece).map(AbsValue::Bv),
            AbsValue::Bv(_) | AbsValue::Bool(_) | AbsValue::Array => Some(value),
        });
        if let (Some(value), Some(slot)) = (value, memo.get_mut(position)) {
            *slot = value;
        } else {
            consistent = false;
            break;
        }
    }
    for &position in cone {
        if let (Some(slot), Some(&value)) = (memo.get_mut(position), base.get(position)) {
            *slot = value;
        }
    }
    consistent
}

/// What [`bisect`] found for the term it split.
enum Bisection {
    /// Every piece contradicts the facts: the conjuncts can't all hold.
    Refuted,
    /// The term at this one value, in the first piece the facts don't contradict.
    Candidate(ExprId, U256),
    /// No term to split, or the passes ran out.
    Open,
}

/// A value for one term at which stage 1 can't rule `conjuncts` out, when bisection gets
/// down to one: the term most tested bit by bit, at the first such value the search meets. A hint
/// for a solver, not a model: pinning the term to it may leave a query the solver finds
/// easy where the facts alone allowed too many values, but the pinned query may be unsat.
pub fn bisection_candidate(pool: &ExprPool, conjuncts: &[ExprId]) -> Option<(ExprId, U256)> {
    let knowledge = Knowledge::build(pool, conjuncts, Site::Check)?;
    match bisect(pool, &knowledge, BISECT_PASSES) {
        Bisection::Candidate(term, value) => Some((term, value)),
        Bisection::Refuted | Bisection::Open => None,
    }
}

/// Splits one term's range into pieces until stage 1 rules out each: the term most often
/// tested bit by bit (`term & 2^k`), whose bits the conjuncts relate through branches merged
/// into `ite`s, as Uniswap TickMath's `absTick` is. A range alone loses which bits go
/// together: `absTick <= 887272` allows every one of the low 19 bits set, but not together
/// with bit 19. Each split at the highest bit where the piece's ends differ fixes that bit,
/// so the bit tests above it are decided within the piece. A piece that is already every
/// combination of its low bits splits on its lowest free bit that is tested instead: a term
/// with two values, such as TickMath v4's first factor, `1 << 128` or a constant by bit 0,
/// has no range or bits that keep its lower bound. At most `passes` pieces; a piece of one
/// value stage 1 still allows ends the search with that value, which may be feasible.
///
/// With no term tested bit by bit, a variable that a divisor reaching zero depends on is split
/// by range instead ([`divided_variable`]).
fn bisect(pool: &ExprPool, knowledge: &Knowledge, passes: usize) -> Bisection {
    let ids = knowledge.nodes();
    let bits = bit_tested(pool, ids);
    // Most checks have neither, and the forward pass would be spent for nothing.
    let divides = || {
        ids.iter().any(|&id| {
            matches!(
                pool.node(id),
                Node::Bin(BinOp::Div | BinOp::Mod | BinOp::SDiv | BinOp::SMod, _, _)
            )
        })
    };
    if bits.is_none() && !divides() {
        return Bisection::Open;
    }
    let Some(base) = forward(pool, knowledge) else {
        return Bisection::Refuted;
    };
    let Some((term, tested)) =
        bits.or_else(|| divided_variable(pool, ids, &base).map(|term| (term, None)))
    else {
        return Bisection::Open;
    };
    let (Ok(at), Some(width)) = (ids.binary_search(&term), width_of(pool, term)) else {
        return Bisection::Open;
    };
    let Some(AbsValue::Bv(range)) = base.get(at).copied() else {
        return Bisection::Open;
    };
    // Each piece changes only the values that depend on the term: on WidthTest, computing
    // every value again for each piece took 24 of its 28.5 s.
    let positions = Positions::new(pool, ids);
    let cone = cone(pool, knowledge, &positions, at);
    let mut memo = base.clone();
    let mut work = vec![range];
    let mut left = passes;
    while let Some(piece) = work.pop() {
        let Some(next) = left.checked_sub(1) else {
            return Bisection::Open;
        };
        left = next;
        if !narrowed(pool, knowledge, &positions, &cone, &base, &mut memo, piece) {
            continue;
        }
        let (lo, hi) = (piece.lo, piece.hi);
        if lo == hi {
            return Bisection::Candidate(term, lo);
        }
        let tested = tested.unwrap_or(U256::ZERO);
        // Every bit test of the term is decided in this piece and none contradicts: splitting
        // the bits nothing tests rarely changes that, and on WidthTest's 256-bit terms it took
        // all 256 passes on each of 12,261 checks, finding nothing. A divided variable has no
        // bit tests, and splits until the passes run out.
        if tested != U256::ZERO && tested & !(piece.ones | piece.zeros) == U256::ZERO {
            return Bisection::Open;
        }
        // `lo` has a 0 and `hi` a 1 at the highest bit where they differ.
        let below = U256::MAX >> (lo ^ hi).leading_zeros() >> 1;
        // Bits a split already fixed don't count against alignment, or after the first split
        // on a tested bit every piece would be split by range.
        let open = below & !(piece.ones | piece.zeros);
        let free: U256 = tested & open;
        let halves = if lo & open == U256::ZERO && hi & open == open && free != U256::ZERO {
            let bit = free & free.wrapping_neg();
            (
                Abs::bits(U256::ZERO, bit, width).and_then(|half| piece.meet(half)),
                Abs::bits(bit, U256::ZERO, width).and_then(|half| piece.meet(half)),
            )
        } else {
            // The first ends with every bit below the highest differing one set.
            let middle = lo | below;
            (
                Abs::range(lo, middle, width).and_then(|half| piece.meet(half)),
                Abs::range(middle + U256::from(1u8), hi, width).and_then(|half| piece.meet(half)),
            )
        };
        work.extend([halves.1, halves.0].into_iter().flatten());
    }
    Bisection::Refuted
}

/// The term most often tested bit by bit, at least twice, and the bits tested: the most tests,
/// then the smallest ID, so the same query picks the same term.
fn bit_tested(pool: &ExprPool, ids: &[ExprId]) -> Option<(ExprId, Option<U256>)> {
    let mut tests: FxHashMap<ExprId, (usize, U256)> = FxHashMap::default();
    for &id in ids {
        if let Node::Bin(BinOp::And, a, b) = *pool.node(id) {
            let (term, mask) = match (pool.const_value(a), pool.const_value(b)) {
                (Some(mask), None) => (b, mask),
                (None, Some(mask)) => (a, mask),
                (Some(_), Some(_)) | (None, None) => continue,
            };
            if mask.count_ones() == 1 {
                let (count, bits) = tests.entry(term).or_default();
                *count += 1;
                *bits |= mask;
            }
        }
    }
    tests
        .into_iter()
        .filter(|&(_, (count, _))| count >= 2)
        .min_by_key(|&(term, (count, _))| (std::cmp::Reverse(count), term))
        .map(|(term, (_, tested))| (term, Some(tested)))
}

/// A variable that the divisor of a division depends on, where stage 1 lets that divisor be
/// zero: the first such division's variable with the smallest ID. A quotient by a divisor
/// that can be zero, or that crosses zero for a signed division, can be anything, and a
/// signed divisor that crosses zero has 0 in its unsigned hull. Split by range, each piece of
/// the variable away from the divisor's roots leaves the divisor one sign, where the quotient
/// keeps a tight range: `get_y`'s `b = K / x - c` crosses zero at one balance.
fn divided_variable(pool: &ExprPool, ids: &[ExprId], base: &[AbsValue]) -> Option<ExprId> {
    ids.iter().find_map(|&id| {
        let Node::Bin(BinOp::Div | BinOp::Mod | BinOp::SDiv | BinOp::SMod, _, divisor) =
            *pool.node(id)
        else {
            return None;
        };
        let at = ids.binary_search(&divisor).ok()?;
        let Some(AbsValue::Bv(range)) = base.get(at) else {
            return None;
        };
        if range.lo != U256::ZERO || range.singleton().is_some() {
            return None;
        }
        pool.reachable_all(&[divisor])
            .into_iter()
            .filter(|&leaf| {
                matches!(pool.node(leaf), Node::Var(_)) && ids.binary_search(&leaf).is_ok()
            })
            .min()
    })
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
        // `x * y / x` is `y` when the product can't wrap and `x` isn't 0: Solidity's checked
        // multiplication tests exactly this for overflow.
        Node::Bin(BinOp::Div, a, b)
            if let Node::Bin(BinOp::Mul, p, q) = *pool.node(*a)
                && let Some(other) = (p == *b).then_some(q).or_else(|| (q == *b).then_some(p))
                && let (Some(x), Some(y), Some(w)) = (bv(*b), bv(other), width)
                && x.lo > U256::ZERO
                && x.hi.checked_mul(y.hi).is_some_and(|hi| hi <= w.mask()) =>
        {
            AbsValue::Bv(y)
        }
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
