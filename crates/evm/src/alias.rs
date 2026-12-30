//! Comparing two storage keys under the assumptions final queries make about Keccak-256
//! (`ouroboros_smt::keccak`): hashes of distinct inputs differ, lie in
//! `[HASH_FLOOR, 2^256 - 2^192]` and are at least `2^64` apart.
//!
//! Solidity's slots are a hash plus an offset (a mapping value, an array element, a
//! struct field), or a small constant. [`slot_eq`] turns `a = b` into a formula on the
//! hashes' inputs and the offsets wherever both keys are of these forms with offsets below
//! `2^64`, so a final query never compares hashes for them:
//!
//! - the same hash: equal exactly when the offsets are, with no assumption;
//! - different hashes: equal exactly when the inputs have the same length, every pair of
//!   input words is equal and the offsets are, since equal inputs give equal hashes and
//!   different ones give hashes at least `2^64` apart;
//! - a hash slot against a constant below [`HASH_FLOOR`], `2^128`: different, such as
//!   Solady's `_TOTAL_SUPPLY_SLOT` against its balances.
//!
//! A pair of input words that are slots themselves (a mapping of mappings) is compared the
//! same way, with a worklist, never by recursion. Any other key keeps the equality of the
//! words, and its hashes keep their axioms in the query. A constant that is a hash the pool
//! knows plus an offset below `2^64`, as concrete execution folds a struct field of a
//! mapping entry, counts as that hash plus the offset.
//!
//! An offset counts by what its hash's input leaves free, not by its size. A term that is a
//! function of the input's own bits alone, such as Solady's `id + id` beside the hash of
//! `id`'s high 224 bits, adds nothing to the bound, and a variable times a constant whose
//! bits the input holds in part adds only its other bits: under the assumption that
//! `ouroboros_smt::keccak` states, a hash plus such an offset is a hash like any other.
//! A term with a bit the input doesn't hold, such as an array index or a raw slot, can
//! take any value once the hash is known, and only the path's bound on it counts.
//!
//! The offsets' bounds come from the path's constraints ([`PathFacts`]), never from a
//! witness or an assumed bound: an offset whose free part isn't provably below `2^64` keeps
//! the equality of the words. So a formula is equivalent to `a = b` under the Keccak axioms and the constraints
//! of the path it was built on. A path's constraints only grow, so the formula stays exact in
//! every later query on that path, including a later transaction that reads the value it
//! guarded. A bound on an offset variable stays tied to the formula through the offset
//! equality, which matters to anything that slices constraints apart from a query.

use alloy_primitives::U256;
use ouroboros_expr::{
    BinOp, ExprId, ExprPool, HASH_FLOOR, Interpretation, Node, Sort, SortError, Width,
};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;

/// Upper bounds on terms, from what the path knows.
pub trait Bounds {
    fn upper(&mut self, pool: &ExprPool, id: ExprId) -> Option<U256>;

    /// Whether the path already holds the Bool `cond` or its negation, as a split on it
    /// leaves them.
    fn decided(&self, pool: &ExprPool, cond: ExprId) -> Option<bool>;

    /// The Bool `cond`'s value wherever the path holds, if it is decided or its ranges and
    /// known bits decide it.
    fn truth(&mut self, pool: &ExprPool, cond: ExprId) -> Option<bool>;
}

/// Bounds from a path's constraints, worked out on the first question.
pub struct PathFacts<'a> {
    constraints: &'a [ExprId],
    bounds: Held<'a>,
}

enum Held<'a> {
    /// Built for this question alone; boxed as [`PathBounds`] is, so the two are the same
    /// size.
    Own(Option<Box<ouroboros_branch::Bounds>>),
    /// The path's, shared by every question until its constraints change.
    Path(&'a PathBounds),
}

/// One path's [`ouroboros_branch::Bounds`], built on the first question and shared by the
/// questions after it. Building them walks every constraint, and a path asks at each
/// memory read with a symbolic offset, mostly with no constraint added in between. A clone
/// starts empty, since a fork's clone takes another constraint; within a transaction, only
/// the bound on what `GAS` reads is added in place, and that empties it. Boxed: every fork
/// copies the machine that holds this, and most forks never build bounds.
#[derive(Default)]
pub struct PathBounds(RefCell<Option<Box<ouroboros_branch::Bounds>>>);

impl PathBounds {
    /// What `ask` gets from the bounds of `constraints`, which must be the path's.
    pub fn ask<T>(
        &self,
        pool: &ExprPool,
        constraints: &[ExprId],
        ask: impl FnOnce(&mut ouroboros_branch::Bounds) -> T,
    ) -> T {
        ask(self
            .0
            .borrow_mut()
            .get_or_insert_with(|| Box::new(ouroboros_branch::Bounds::new(pool, constraints))))
    }
}

impl Clone for PathBounds {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl<'a> PathFacts<'a> {
    pub fn new(constraints: &'a [ExprId]) -> Self {
        Self {
            constraints,
            bounds: Held::Own(None),
        }
    }

    /// Facts from `constraints`, with `bounds` built from them, or empty.
    pub fn shared(constraints: &'a [ExprId], bounds: &'a PathBounds) -> Self {
        Self {
            constraints,
            bounds: Held::Path(bounds),
        }
    }

    fn with_bounds<T>(
        &mut self,
        pool: &ExprPool,
        ask: impl FnOnce(&mut ouroboros_branch::Bounds) -> T,
    ) -> T {
        let constraints = self.constraints;
        match &mut self.bounds {
            Held::Own(own) => ask(own
                .get_or_insert_with(|| Box::new(ouroboros_branch::Bounds::new(pool, constraints)))),
            Held::Path(path) => path.ask(pool, constraints, ask),
        }
    }
}

impl Bounds for PathFacts<'_> {
    fn upper(&mut self, pool: &ExprPool, id: ExprId) -> Option<U256> {
        self.with_bounds(pool, |bounds| bounds.upper(pool, id))
    }

    fn truth(&mut self, pool: &ExprPool, cond: ExprId) -> Option<bool> {
        self.decided(pool, cond)
            .or_else(|| self.with_bounds(pool, |bounds| bounds.truth(pool, cond)))
    }

    fn decided(&self, pool: &ExprPool, cond: ExprId) -> Option<bool> {
        decided(pool, self.constraints, cond)
    }
}

/// Whether `constraints` hold `cond` or its negation, whole or as one of the conjuncts a
/// constraint is made of: where a merged `a && b` holds, so do `a` and `b`, as on the
/// forks the merge saved.
pub fn decided(pool: &ExprPool, constraints: &[ExprId], cond: ExprId) -> Option<bool> {
    let negated = if let &Node::Not(inner) = pool.node(cond) {
        Some(inner)
    } else {
        None
    };
    let mut work: Vec<(ExprId, bool)> = Vec::new();
    for &constraint in constraints {
        work.push((constraint, true));
        while let Some((id, holds)) = work.pop() {
            if id == cond {
                return Some(holds);
            }
            if Some(id) == negated {
                return Some(!holds);
            }
            if let &Node::Not(inner) = pool.node(id) {
                work.push((inner, !holds));
            } else if let &Node::And(a, b) = pool.node(id)
                && holds
            {
                work.extend([(a, true), (b, true)]);
            } else if let &Node::Or(a, b) = pool.node(id)
                && !holds
            {
                work.extend([(a, false), (b, false)]);
            }
        }
    }
    None
}

/// Bounds from nothing but the terms themselves.
pub struct NoFacts;

impl Bounds for NoFacts {
    fn upper(&mut self, pool: &ExprPool, id: ExprId) -> Option<U256> {
        ouroboros_branch::Bounds::new(pool, &[]).upper(pool, id)
    }

    fn decided(&self, _pool: &ExprPool, _cond: ExprId) -> Option<bool> {
        None
    }

    fn truth(&mut self, pool: &ExprPool, cond: ExprId) -> Option<bool> {
        ouroboros_branch::Bounds::new(pool, &[]).truth(pool, cond)
    }
}

/// The offset every decided slot stays below.
fn limit() -> U256 {
    U256::from(1u8) << 64usize
}

/// Which hash a slot is based on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum HashKey {
    Term(ExprId),
    Known(U256),
}

/// One word of a hash's input: the last one of an input whose length isn't a multiple
/// of 32 bytes is narrower.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Input {
    Const(U256, Width),
    Term(ExprId),
}

/// A hash plus an offset whose free part is below `2^64`: `constant` plus the symbolic
/// `terms`.
struct Slot {
    key: HashKey,
    len: usize,
    words: Vec<Input>,
    constant: U256,
    terms: Vec<ExprId>,
}

/// What a key is, for deciding aliasing.
enum Form {
    /// A constant that isn't a hash the pool knows.
    Plain(U256),
    Slot(Slot),
    Other,
}

/// A constant: a known hash plus an offset below `2^64` if the pool knows a hash that
/// close below it, else plain.
fn const_form(pool: &ExprPool, value: U256) -> Form {
    match known_base(pool, value) {
        Some((key, len, words, offset)) => Form::Slot(Slot {
            key,
            len,
            words,
            constant: offset,
            terms: Vec::new(),
        }),
        None => Form::Plain(value),
    }
}

/// The known hash `value` is an offset below `2^64` from, with its input and the offset.
fn known_base(pool: &ExprPool, value: U256) -> Option<(HashKey, usize, Vec<Input>, U256)> {
    let (hash, preimage) = pool.keccak_base(value)?;
    let words = preimage
        .chunks(32)
        .map(|chunk| Input::Const(U256::from_be_slice(chunk), chunk_width(chunk.len())))
        .collect();
    Some((HashKey::Known(hash), preimage.len(), words, value - hash))
}

#[expect(clippy::expect_used, reason = "1 to 32 bytes is 8 to 256 bits")]
fn chunk_width(bytes: usize) -> Width {
    Width::new(u16::try_from(bytes * 8).expect("at most 256")).expect("a width")
}

fn form(pool: &ExprPool, id: ExprId, bounds: &mut dyn Bounds) -> Form {
    if let Some(value) = pool.const_value(id) {
        return const_form(pool, value);
    }
    // The addends of a sum tree, by a worklist.
    let mut leaves = Vec::new();
    let mut pending = vec![id];
    while let Some(next) = pending.pop() {
        match pool.node(next) {
            Node::Bin(BinOp::Add, a, b) => pending.extend([*a, *b]),
            Node::Bool(_)
            | Node::Const { .. }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Ite(..)
            | Node::Eq(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(..)
            | Node::AddMod(..)
            | Node::MulMod(..)
            | Node::MulHigh(..)
            | Node::MulDiv(..)
            | Node::Concat(..)
            | Node::Extract { .. }
            | Node::ZeroExtend { .. }
            | Node::ConstArray { .. }
            | Node::Select { .. }
            | Node::Store { .. }
            | Node::Apply { .. } => leaves.push(next),
        }
    }
    let mut hash = None;
    let mut rest = Vec::new();
    for leaf in leaves {
        match hash_of(pool, leaf) {
            Some(_) if hash.is_some() => return Form::Other,
            Some(found) => hash = Some(found),
            None => rest.push(leaf),
        }
    }
    let exposed = match &hash {
        Some((HashKey::Term(_), _, words)) => exposed(pool, words),
        Some((HashKey::Known(_), _, _)) | None => FxHashMap::default(),
    };
    let mut constant = U256::ZERO;
    let mut bound = U256::ZERO;
    let mut terms = Vec::new();
    for leaf in rest {
        if let Some(value) = pool.const_value(leaf) {
            let (Some(sum), Some(total)) = (constant.checked_add(value), bound.checked_add(value))
            else {
                return Form::Other;
            };
            (constant, bound) = (sum, total);
            continue;
        }
        // What the leaf adds beyond a function of the hash's input.
        let free = if determined(pool, leaf, &exposed) {
            Some(U256::ZERO)
        } else {
            let partly = partly_determined(pool, leaf, &exposed);
            match (partly, bounds.upper(pool, leaf)) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            }
        };
        let Some(total) = free.and_then(|free| bound.checked_add(free)) else {
            return Form::Other;
        };
        bound = total;
        terms.push(leaf);
    }
    // A sum with no hash term may still be one: a constant a known hash plus an offset
    // folded into, plus symbolic terms.
    if hash.is_none()
        && let Some((key, len, words, offset)) = known_base(pool, constant)
    {
        let base = constant - offset;
        hash = Some((key, len, words));
        constant = offset;
        bound -= base;
    }
    match hash {
        Some((key, len, words)) if bound < limit() => {
            terms.sort_unstable();
            Form::Slot(Slot {
                key,
                len,
                words,
                constant,
                terms,
            })
        }
        Some(_) | None => Form::Other,
    }
}

/// The bits of each bitvector variable, by its node, that a hash's input `words` hold
/// as they are: through `Concat`, `Extract` and `ZeroExtend`, as memory spells a word
/// from bytes. Anything else, even a function that determines a variable, exposes nothing.
fn exposed(pool: &ExprPool, words: &[Input]) -> FxHashMap<ExprId, U256> {
    let mut bits: FxHashMap<ExprId, U256> = FxHashMap::default();
    // A node and the range of its bits, inclusive, that the input holds.
    let mut pending: Vec<(ExprId, u16, u16)> = words
        .iter()
        .filter_map(|word| match *word {
            Input::Term(id) => Some((id, 0, width_of(pool, id)?.bits() - 1)),
            Input::Const(..) => None,
        })
        .collect();
    while let Some((id, lo, hi)) = pending.pop() {
        match pool.node(id) {
            Node::Var(_) => {
                let Some(width) = width_of(pool, id) else {
                    continue;
                };
                let top = hi.min(width.bits() - 1);
                if lo <= top {
                    let ones = U256::MAX >> (255 - usize::from(top - lo));
                    *bits.entry(id).or_default() |= ones << usize::from(lo);
                }
            }
            &Node::Extract { lo: from, arg, .. } => pending.push((arg, from + lo, from + hi)),
            &Node::Concat(high, low) => {
                let Some(below) = width_of(pool, low).map(Width::bits) else {
                    continue;
                };
                if lo < below {
                    pending.push((low, lo, hi.min(below - 1)));
                }
                if hi >= below {
                    pending.push((high, lo.max(below) - below, hi - below));
                }
            }
            &Node::ZeroExtend { arg, .. } => {
                if let Some(inner) = width_of(pool, arg).map(Width::bits)
                    && lo < inner
                {
                    pending.push((arg, lo, hi.min(inner - 1)));
                }
            }
            Node::Bool(_)
            | Node::Const { .. }
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Ite(..)
            | Node::Eq(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(..)
            | Node::AddMod(..)
            | Node::MulMod(..)
            | Node::MulHigh(..)
            | Node::MulDiv(..)
            | Node::ConstArray { .. }
            | Node::Select { .. }
            | Node::Store { .. }
            | Node::Apply { .. } => {}
        }
    }
    bits
}

fn width_of(pool: &ExprPool, id: ExprId) -> Option<Width> {
    match pool.sort(id) {
        Sort::BitVec(width) => Some(width),
        Sort::Bool | Sort::Array { .. } => None,
    }
}

/// Whether `leaf` is a function of the hash input's `exposed` bits alone: every variable
/// it reads exposed whole, and no hash, function application or array in it, so it is
/// also independent of the hash itself.
fn determined(pool: &ExprPool, leaf: ExprId, exposed: &FxHashMap<ExprId, U256>) -> bool {
    pool.reachable(leaf)
        .into_iter()
        .all(|id| match pool.node(id) {
            Node::Var(_) => width_of(pool, id).is_some_and(|width| {
                exposed
                    .get(&id)
                    .is_some_and(|&bits| bits & width.mask() == width.mask())
            }),
            Node::Apply { .. }
            | Node::ConstArray { .. }
            | Node::Select { .. }
            | Node::Store { .. } => false,
            Node::Bool(_)
            | Node::Const { .. }
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Ite(..)
            | Node::Eq(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(..)
            | Node::AddMod(..)
            | Node::MulMod(..)
            | Node::MulHigh(..)
            | Node::MulDiv(..)
            | Node::Concat(..)
            | Node::Extract { .. }
            | Node::ZeroExtend { .. } => true,
        })
}

/// For a leaf `c * v`, with `v` a variable (or one zero-extended) whose bits the hash's
/// input exposes in part, a bound on `c` times `v`'s other bits: the leaf is that plus a
/// function of the input. `None` for any other leaf, or if the bound overflows.
fn partly_determined(
    pool: &ExprPool,
    leaf: ExprId,
    exposed: &FxHashMap<ExprId, U256>,
) -> Option<U256> {
    let (factor, var) = match pool.node(leaf) {
        &Node::Bin(BinOp::Mul, a, b) => match (pool.const_value(a), pool.const_value(b)) {
            (Some(factor), None) => (factor, b),
            (None, Some(factor)) => (factor, a),
            (Some(_) | None, _) => return None,
        },
        Node::Var(_) | Node::ZeroExtend { .. } => (U256::from(1u8), leaf),
        Node::Bool(_)
        | Node::Const { .. }
        | Node::Not(_)
        | Node::And(..)
        | Node::Or(..)
        | Node::Ite(..)
        | Node::Eq(..)
        | Node::Ult(..)
        | Node::Slt(..)
        | Node::BvNot(_)
        | Node::Clz(_)
        | Node::Bin(..)
        | Node::AddMod(..)
        | Node::MulMod(..)
        | Node::MulHigh(..)
        | Node::MulDiv(..)
        | Node::Concat(..)
        | Node::Extract { .. }
        | Node::ConstArray { .. }
        | Node::Select { .. }
        | Node::Store { .. }
        | Node::Apply { .. } => return None,
    };
    let var = match pool.node(var) {
        &Node::ZeroExtend { arg, .. } => arg,
        Node::Var(_) => var,
        Node::Bool(_)
        | Node::Const { .. }
        | Node::Not(_)
        | Node::And(..)
        | Node::Or(..)
        | Node::Ite(..)
        | Node::Eq(..)
        | Node::Ult(..)
        | Node::Slt(..)
        | Node::BvNot(_)
        | Node::Clz(_)
        | Node::Bin(..)
        | Node::AddMod(..)
        | Node::MulMod(..)
        | Node::MulHigh(..)
        | Node::MulDiv(..)
        | Node::Concat(..)
        | Node::Extract { .. }
        | Node::ConstArray { .. }
        | Node::Select { .. }
        | Node::Store { .. }
        | Node::Apply { .. } => return None,
    };
    if !matches!(pool.node(var), Node::Var(_)) {
        return None;
    }
    let width = width_of(pool, var)?;
    let bits = *exposed.get(&var)?;
    factor.checked_mul(width.mask() & !bits)
}

/// The hash `id` is, with its input's length and words: an application of a Keccak
/// function, or a constant whose input the pool knows.
fn hash_of(pool: &ExprPool, id: ExprId) -> Option<(HashKey, usize, Vec<Input>)> {
    match pool.node(id) {
        Node::Apply { fun, args }
            if pool.fun(*fun).interpretation == Some(Interpretation::Keccak) =>
        {
            let mut len = 0;
            let words = pool
                .args(*args)
                .iter()
                .map(|&arg| {
                    if let Sort::BitVec(width) = pool.sort(arg) {
                        len += usize::from(width.bits() / 8);
                    }
                    match (pool.const_value(arg), pool.sort(arg)) {
                        (Some(value), Sort::BitVec(width)) => Input::Const(value, width),
                        (Some(_) | None, _) => Input::Term(arg),
                    }
                })
                .collect();
            Some((HashKey::Term(id), len, words))
        }
        &Node::Const { value, width } if width == Width::WORD => {
            known_base(pool, pool.constant(value))
                .filter(|&(_, _, _, offset)| offset.is_zero())
                .map(|(key, len, words, _)| (key, len, words))
        }
        Node::Bool(_)
        | Node::Const { .. }
        | Node::Var(_)
        | Node::Not(_)
        | Node::And(..)
        | Node::Or(..)
        | Node::Ite(..)
        | Node::Eq(..)
        | Node::Ult(..)
        | Node::Slt(..)
        | Node::BvNot(_)
        | Node::Clz(_)
        | Node::Bin(..)
        | Node::AddMod(..)
        | Node::MulMod(..)
        | Node::MulHigh(..)
        | Node::MulDiv(..)
        | Node::Concat(..)
        | Node::Extract { .. }
        | Node::ZeroExtend { .. }
        | Node::ConstArray { .. }
        | Node::Select { .. }
        | Node::Store { .. }
        | Node::Apply { .. } => None,
    }
}

/// One side of a comparison: a key, or a word of a hash's input.
#[derive(Clone, Copy)]
enum Side {
    Term(ExprId),
    Input(Input),
}

/// What `a = b` comes to, before any of it is built.
enum Conjunct {
    /// The two words are equal: the equality of the words themselves.
    Words(Side, Side),
    /// The offsets are equal: `constant + Σ terms` on each side.
    Offsets((U256, Vec<ExprId>), (U256, Vec<ExprId>)),
}

/// `a = b` as a Bool, exact under the Keccak axioms and the path's constraints `bounds`
/// come from: constant when decided, else equalities of inputs and offsets where both keys
/// decode, else the equality of the words.
pub fn slot_eq(
    pool: &mut ExprPool,
    a: ExprId,
    b: ExprId,
    bounds: &mut dyn Bounds,
) -> Result<ExprId, SortError> {
    let Some(conjuncts) = conjuncts(pool, a, b, bounds) else {
        return Ok(pool.bool_const(false));
    };
    let mut all = pool.bool_const(true);
    for conjunct in conjuncts {
        let equal = match conjunct {
            Conjunct::Words(x, y) => {
                let (x, y) = (side(pool, x)?, side(pool, y)?);
                pool.eq(x, y)?
            }
            Conjunct::Offsets(x, y) => {
                let (x, y) = (offset(pool, x)?, offset(pool, y)?);
                pool.eq(x, y)?
            }
        };
        all = pool.and(all, equal)?;
    }
    Ok(all)
}

/// The slots the storage key `key` could be if it is an entry of a mapping, nested or not,
/// under constant keys but for one, for each value `values` gives that one.
pub(crate) fn guessed_slots(
    pool: &mut ExprPool,
    key: ExprId,
    bounds: &mut dyn Bounds,
    values: &dyn Fn(&ExprPool, ExprId) -> Vec<U256>,
) -> Vec<U256> {
    let Form::Slot(Slot {
        key: HashKey::Term(_),
        len: 64,
        words,
        constant,
        terms,
    }) = form(pool, key, bounds)
    else {
        return Vec::new();
    };
    if !terms.is_empty() {
        return Vec::new();
    }
    let inputs: Vec<(U256, U256)> = match *words.as_slice() {
        [Input::Term(entry), Input::Const(parent, _)] => values(pool, entry)
            .into_iter()
            .map(|entry| (entry, parent))
            .collect(),
        [Input::Const(entry, _), Input::Term(parent)] => {
            guessed_slots(pool, parent, bounds, values)
                .into_iter()
                .map(|parent| (entry, parent))
                .collect()
        }
        _ => return Vec::new(),
    };
    inputs
        .into_iter()
        .map(|(entry, parent)| {
            let mut input = entry.to_be_bytes::<32>().to_vec();
            input.extend(parent.to_be_bytes::<32>());
            pool.guess_keccak(&input).wrapping_add(constant)
        })
        .collect()
}

/// The input's length in bytes, where `id` is a hash the path doesn't know.
pub(crate) fn unknown_hash_len(pool: &ExprPool, id: ExprId) -> Option<usize> {
    match form(pool, id, &mut NoFacts) {
        Form::Slot(Slot {
            key: HashKey::Term(_),
            len,
            words: _,
            constant,
            terms,
        }) if constant.is_zero() && terms.is_empty() => Some(len),
        Form::Slot(_) | Form::Plain(_) | Form::Other => None,
    }
}

fn side(pool: &mut ExprPool, side: Side) -> Result<ExprId, SortError> {
    match side {
        Side::Term(id) | Side::Input(Input::Term(id)) => Ok(id),
        Side::Input(Input::Const(value, width)) => pool.bv_const(value, width),
    }
}

fn offset(
    pool: &mut ExprPool,
    (constant, terms): (U256, Vec<ExprId>),
) -> Result<ExprId, SortError> {
    let mut sum = pool.word(constant);
    for term in terms {
        sum = pool.bin(BinOp::Add, sum, term)?;
    }
    Ok(sum)
}

/// The conjuncts of `a = b`, or `None` when it is decided false. Each pair of hashes is
/// looked at once.
fn conjuncts(
    pool: &ExprPool,
    a: ExprId,
    b: ExprId,
    bounds: &mut dyn Bounds,
) -> Option<Vec<Conjunct>> {
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    let mut pending = vec![(Side::Term(a), Side::Term(b))];
    while let Some((x, y)) = pending.pop() {
        if same_side(x, y) {
            continue;
        }
        match (side_form(pool, x, bounds), side_form(pool, y, bounds)) {
            (Form::Plain(p), Form::Plain(q)) => {
                if p != q {
                    return None;
                }
            }
            (Form::Plain(k), Form::Slot(_)) | (Form::Slot(_), Form::Plain(k)) => {
                if k < HASH_FLOOR {
                    return None;
                }
                out.push(Conjunct::Words(x, y));
            }
            (Form::Slot(p), Form::Slot(q)) => {
                if p.key != q.key {
                    if p.len != q.len {
                        return None;
                    }
                    if seen.insert((p.key, q.key)) {
                        pending.extend(
                            p.words
                                .iter()
                                .zip(&q.words)
                                .map(|(&u, &v)| (Side::Input(u), Side::Input(v))),
                        );
                    }
                }
                if p.terms == q.terms {
                    if p.constant != q.constant {
                        return None;
                    }
                } else {
                    out.push(Conjunct::Offsets(
                        (p.constant, p.terms),
                        (q.constant, q.terms),
                    ));
                }
            }
            (Form::Other, _) | (_, Form::Other) => out.push(Conjunct::Words(x, y)),
        }
    }
    Some(out)
}

/// Whether two sides are the same word, needing no conjunct.
fn same_side(first: Side, second: Side) -> bool {
    match (first, second) {
        (
            Side::Term(a) | Side::Input(Input::Term(a)),
            Side::Term(b) | Side::Input(Input::Term(b)),
        ) => a == b,
        (Side::Input(Input::Const(a, a_width)), Side::Input(Input::Const(b, b_width))) => {
            a == b && a_width == b_width
        }
        (Side::Term(_) | Side::Input(_), _) => false,
    }
}

fn side_form(pool: &ExprPool, side: Side, bounds: &mut dyn Bounds) -> Form {
    match side {
        Side::Term(id) | Side::Input(Input::Term(id)) => form(pool, id, bounds),
        // A narrower word is never a slot.
        Side::Input(Input::Const(value, width)) if width == Width::WORD => const_form(pool, value),
        Side::Input(Input::Const(value, _)) => Form::Plain(value),
    }
}
