//! Facts a set of conjuncts implies: which terms are equal (union-find with congruence
//! closure), which Bools are known, and per-class ranges and known bits. A known
//! disequality needs no separate record: its `Eq` is in the FALSE class, and congruence
//! puts every `Eq` over the same two classes there too. A disjunction the conjuncts assert
//! is read once all of its disjuncts but one are known false: that one holds (unit
//! propagation), as solc's `x == 0 || x * c / x == c` gives `x`'s bound on a path where `x`
//! isn't zero.

use std::collections::hash_map::Entry;

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, FunId, Node, Positions, Sort, Width};
use rustc_hash::FxHashMap;
use smallvec::{SmallVec, smallvec};

use crate::cost::{self, Site};
use crate::domain::{Abs, Truth};

/// Virtual classes for the Bool constants, so "this conjunct holds" is a merge.
const TRUE: usize = 0;
const FALSE: usize = 1;
/// How many `Not`, `And` and `Or` below a clause's literal [`Reading::literal`] looks
/// through for its value.
const CONNECTIVE_DEPTH: usize = 8;

pub(crate) struct Knowledge {
    /// The nodes the conjuncts reach, in ascending order; node `i` is class index `i + 2`.
    ids: Vec<ExprId>,
    /// Every entry points straight at its class root.
    root: Vec<usize>,
    /// What each class allows, by its root.
    facts: Vec<Option<Abs>>,
    /// For a class whose values lie in one of two ranges, both within its facts, the two: a
    /// signed bound that allows both signs, an unsigned one whose preimage wraps past zero, or
    /// the values on either side of an excluded one, among others.
    /// `facts` holds their hull, which keeps every other use as it was.
    pieces: Vec<Option<[Abs; 2]>>,
    /// `(lesser, greater, strict)`: comparisons between two non-constant terms, which bound
    /// the lesser by the greater once the greater's bound is known.
    orders: Vec<(ExprId, ExprId, bool)>,
}

/// A fact found while reading the conjuncts, before classes are known.
#[derive(Clone, Copy)]
enum Fact {
    Merge(ExprId, ExprId),
    Holds(ExprId, bool),
    /// The term's value satisfies the range and bits, or nothing does (`None`).
    Within(ExprId, Option<Abs>),
    /// The term's value is in one of the two, `None` being empty: a signed bound, whose
    /// values are two unsigned ranges when it allows both signs, or a preimage that wraps.
    WithinEither(ExprId, Option<Abs>, Option<Abs>),
    /// `lesser < greater`, or `lesser <= greater` if not `strict`.
    Order {
        lesser: ExprId,
        greater: ExprId,
        strict: bool,
    },
    /// `a` or `b` is `holds`: an `Or` that holds, or an `And` that doesn't.
    Clause(ExprId, ExprId, bool),
}

/// The facts [`Knowledge::classes`] reads, as they are used: merges and known Bools join
/// classes at once, and the rest wait for the classes to be final.
struct Reading {
    uf: UnionFind,
    within: Vec<(ExprId, Abs)>,
    either: Vec<(ExprId, Option<Abs>, Option<Abs>)>,
    orders: Vec<(ExprId, ExprId, bool)>,
    clauses: Vec<(ExprId, ExprId, bool)>,
    empty: bool,
}

impl Reading {
    fn take(&mut self, fact: &Fact, at: &impl Fn(ExprId) -> usize) {
        match *fact {
            Fact::Merge(a, b) => {
                self.uf.union(at(a), at(b));
            }
            Fact::Holds(id, b) => {
                self.uf.union(at(id), if b { TRUE } else { FALSE });
            }
            Fact::Within(id, Some(abs)) => self.within.push((id, abs)),
            Fact::Within(_, None) => self.empty = true,
            Fact::WithinEither(id, first, second) => self.either.push((id, first, second)),
            Fact::Order {
                lesser,
                greater,
                strict,
            } => self.orders.push((lesser, greater, strict)),
            Fact::Clause(a, b, holds) => self.clauses.push((a, b, holds)),
        }
    }

    /// Whether `id` is `holds`, if the classes so far decide it.
    fn literal(
        &mut self,
        pool: &ExprPool,
        at: &impl Fn(ExprId) -> usize,
        id: ExprId,
        holds: bool,
    ) -> Option<bool> {
        self.value(pool, at, id, CONNECTIVE_DEPTH)
            .map(|value| value == holds)
    }

    /// The Bool `id`'s value, from its class or else from its operands through `Not`, `And`
    /// and `Or`, `depth` connectives down: an `Or` nested in a clause is false once its
    /// disjuncts are, though no fact names the `Or` itself.
    fn value(
        &mut self,
        pool: &ExprPool,
        at: &impl Fn(ExprId) -> usize,
        id: ExprId,
        depth: usize,
    ) -> Option<bool> {
        let class = self.uf.find(at(id));
        if class == self.uf.find(TRUE) {
            return Some(true);
        }
        if class == self.uf.find(FALSE) {
            return Some(false);
        }
        let depth = depth.checked_sub(1)?;
        match *pool.node(id) {
            Node::Not(a) => self.value(pool, at, a, depth).map(|value| !value),
            Node::And(a, b) | Node::Or(a, b) => {
                // The value that decides the connective alone: false for `And`.
                let absorbing = matches!(pool.node(id), Node::Or(_, _));
                let first = self.value(pool, at, a, depth);
                if first == Some(absorbing) {
                    return first;
                }
                let second = self.value(pool, at, b, depth);
                match (first, second) {
                    (_, Some(value)) if value == absorbing => second,
                    (Some(_), Some(_)) => Some(!absorbing),
                    (Some(_) | None, None) | (None, Some(_)) => None,
                }
            }
            Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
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
            | Node::Apply { fun: _, args: _ } => None,
        }
    }

    /// Reads each clause one of whose literals the classes refute as its other literal,
    /// to a fixpoint, closing the classes again after each round that read one; `None` if
    /// a clause has both refuted, or closing them merges TRUE with FALSE.
    fn propagate(
        &mut self,
        pool: &ExprPool,
        ids: &[ExprId],
        at: &impl Fn(ExprId) -> usize,
    ) -> Option<()> {
        loop {
            let mut open = std::mem::take(&mut self.clauses);
            let mut read = false;
            let mut kept = 0;
            for index in 0..open.len() {
                let Some(&(a, b, holds)) = open.get(index) else {
                    break;
                };
                let unit = match (
                    self.literal(pool, at, a, holds),
                    self.literal(pool, at, b, holds),
                ) {
                    (Some(false), Some(false)) => return None,
                    (Some(true), _) | (_, Some(true)) => None,
                    (Some(false), None) => Some(b),
                    (None, Some(false)) => Some(a),
                    (None, None) => {
                        open.swap(kept, index);
                        kept += 1;
                        continue;
                    }
                };
                if let Some(unit) = unit {
                    read_literal(pool, unit, holds, &mut |fact| self.take(&fact, at));
                    read = true;
                }
            }
            open.truncate(kept);
            // Clauses found while reading the units join the open ones.
            open.append(&mut self.clauses);
            self.clauses = open;
            if !read {
                return Some(());
            }
            congruence(pool, ids, at, &mut self.uf);
            if self.uf.find(TRUE) == self.uf.find(FALSE) {
                return None;
            }
        }
    }
}

pub(crate) struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    pub(crate) fn new(len: usize) -> Self {
        Self {
            parent: (0..len).collect(),
        }
    }

    pub(crate) fn find(&mut self, mut i: usize) -> usize {
        let mut root = i;
        while let Some(&parent) = self.parent.get(root) {
            if parent == root {
                break;
            }
            root = parent;
        }
        while let Some(parent) = self.parent.get_mut(i) {
            if *parent == root {
                break;
            }
            let next = *parent;
            *parent = root;
            i = next;
        }
        root
    }

    /// Joins two classes, keeping the smaller root so the Bool classes stay roots.
    pub(crate) fn union(&mut self, a: usize, b: usize) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return false;
        }
        if let Some(parent) = self.parent.get_mut(a.max(b)) {
            *parent = a.min(b);
        }
        true
    }
}

pub(crate) fn width_of(pool: &ExprPool, id: ExprId) -> Option<Width> {
    match pool.sort(id) {
        Sort::BitVec(width) => Some(width),
        Sort::Bool | Sort::Array { index: _, value: _ } => None,
    }
}

impl Knowledge {
    /// What `conjuncts` imply about every node they contain, or `None` if they contradict
    /// each other.
    pub(crate) fn build(pool: &ExprPool, conjuncts: &[ExprId], site: Site) -> Option<Self> {
        let started = cost::start();
        let ids = pool.reachable_all(conjuncts);
        let nodes = ids.len();
        let knowledge = Self::from_nodes(pool, conjuncts, ids);
        cost::record(site, started, nodes);
        knowledge
    }

    /// [`Self::build`] once `ids`, the nodes reachable from `conjuncts`, are known.
    fn from_nodes(pool: &ExprPool, conjuncts: &[ExprId], ids: Vec<ExprId>) -> Option<Self> {
        let (root, facts, pieces, orders) = Self::classes(pool, conjuncts, &ids)?;
        let mut knowledge = Self {
            ids,
            root,
            facts,
            pieces,
            orders,
        };
        knowledge.exclude(pool)?;
        knowledge.sign_extended(pool)?;
        knowledge.low_bits(pool)?;
        Some(knowledge)
    }

    /// Narrows each class by the constants it is known to differ from, at the ends of its
    /// range: `x != 0` with `x < 10` gives `1 <= x`. Each pass moves an end past one excluded
    /// value or ends, so as many passes as there are exclusions reach the fixpoint. Then a
    /// class still in one range splits in two around a value it excludes inside it. A value
    /// excluded from `zero_extend(x)` that fits `x` is excluded from `x` too. `None` if a
    /// class is left with no value.
    fn exclude(&mut self, pool: &ExprPool) -> Option<()> {
        let false_root = self.root.get(FALSE).copied()?;
        let mut excluded: Vec<(usize, U256, Width)> = Vec::new();
        for (position, &id) in self.ids.iter().enumerate() {
            if self.root.get(position + 2) != Some(&false_root) {
                continue;
            }
            let &Node::Eq(a, b) = pool.node(id) else {
                continue;
            };
            let (term, value) = match (pool.const_value(a), pool.const_value(b)) {
                (None, Some(value)) => (a, value),
                (Some(value), None) => (b, value),
                (None, None) | (Some(_), Some(_)) => continue,
            };
            let mut term = term;
            while let (Some(rep), Some(width)) = (self.class(term), width_of(pool, term)) {
                excluded.push((rep, value, width));
                let &Node::ZeroExtend { by: _, arg } = pool.node(term) else {
                    break;
                };
                if width_of(pool, arg).is_none_or(|inner| value > inner.mask()) {
                    break;
                }
                term = arg;
            }
        }
        for _ in 0..excluded.len() {
            let mut narrowed = false;
            for &(rep, value, width) in &excluded {
                narrowed |= self.restrict(rep, width, |abs| without_end(abs, value, width))?;
            }
            if !narrowed {
                break;
            }
        }
        for &(rep, value, width) in &excluded {
            self.split(rep, width, value);
        }
        Some(())
    }

    /// Narrows `x` by what is known of `signextend(k, zero_extend(x))` where `x` is the `k + 1`
    /// bytes extended, the shape of a signed argument's cleanup: each half of the extension's
    /// image, the values below `2^(w-1)` and those from `2^256 - 2^(w-1)`, maps to `x` by
    /// truncation, in order, so each of the extension's ranges gives a range of `x` per half.
    /// `-5 <= signextend(0, zero_extend(x)) < 7` gives `x` in `[0, 6]` or `[251, 255]`.
    /// `None` if `x` is left with no value.
    fn sign_extended(&mut self, pool: &ExprPool) -> Option<()> {
        for position in 0..self.ids.len() {
            let Some(&id) = self.ids.get(position) else {
                continue;
            };
            let &Node::Bin(BinOp::SignExtend, byte, extended) = pool.node(id) else {
                continue;
            };
            let (Some(byte), &Node::ZeroExtend { by: _, arg: x }) =
                (pool.const_value(byte), pool.node(extended))
            else {
                continue;
            };
            let (Some(outer), Some(inner)) = (width_of(pool, id), width_of(pool, x)) else {
                continue;
            };
            if byte >= U256::from(31u8)
                || U256::from(inner.bits()) != (byte + U256::from(1u8)) * U256::from(8u8)
            {
                continue;
            }
            let Some(rep) = self.class(id) else {
                continue;
            };
            let Some(hull) = self.class_facts(rep) else {
                continue;
            };
            let ranges = self.pieces.get(rep).copied().flatten().map_or_else(
                || vec![hull],
                |pieces| {
                    pieces
                        .into_iter()
                        .filter_map(|piece| piece.meet(hull))
                        .collect()
                },
            );
            let half = U256::from(1u8) << usize::from(inner.bits() - 1);
            let low = Abs::range(U256::ZERO, half - U256::from(1u8), outer)?;
            let high = Abs::range(half.wrapping_neg() & outer.mask(), outer.mask(), outer)?;
            let truncated = |of: Abs| Abs::range(of.lo & inner.mask(), of.hi & inner.mask(), inner);
            let mut halves: [Option<Abs>; 2] = [None, None];
            for range in ranges {
                for (at, image) in [low, high].into_iter().enumerate() {
                    if let Some(part) = range.meet(image).and_then(truncated)
                        && let Some(slot) = halves.get_mut(at)
                    {
                        *slot = Some(slot.map_or(part, |known| known.join(part)));
                    }
                }
            }
            self.narrow_to(pool, x, &halves)?;
        }
        Some(())
    }

    /// Narrows `x` by what is known of `t & (2^w - 1)`, where `t` is `zero_extend(x)` plus or
    /// minus constants and `x` at most `w` bits wide: the shape of an unchecked narrow sum.
    /// The sums are taken back modulo `2^w`, a range that wraps becoming two. `(zero_extend(x)
    /// + 100) & 0xff < 50` gives `x` in `[156, 205]`. `None` if `x` is left with no value.
    fn low_bits(&mut self, pool: &ExprPool) -> Option<()> {
        for position in 0..self.ids.len() {
            let Some(&id) = self.ids.get(position) else {
                continue;
            };
            let &Node::Bin(BinOp::And, a, b) = pool.node(id) else {
                continue;
            };
            let (mask, mut term) = match (pool.const_value(a), pool.const_value(b)) {
                (Some(mask), None) => (mask, b),
                (None, Some(mask)) => (mask, a),
                (None, None) | (Some(_), Some(_)) => continue,
            };
            let bits = 256 - mask.leading_zeros();
            let Ok(bits) = u16::try_from(bits) else {
                continue;
            };
            let (Some(width), Some(rep)) = (Width::new(bits), self.class(id)) else {
                continue;
            };
            if mask != width.mask() || bits >= 256 {
                continue;
            }
            let Some(hull) = self.class_facts(rep) else {
                continue;
            };
            let mut ranges: Vec<(U256, U256)> = match self.pieces.get(rep).copied().flatten() {
                Some(pieces) => pieces
                    .into_iter()
                    .filter_map(|piece| piece.meet(hull))
                    .map(|piece| (piece.lo, piece.hi.min(mask)))
                    .collect(),
                None => vec![(hull.lo, hull.hi.min(mask))],
            };
            ranges.retain(|&(lo, hi)| lo <= hi);
            let x = loop {
                if let Node::ZeroExtend { by: _, arg } = *pool.node(term) {
                    break width_of(pool, arg)
                        .is_some_and(|inner| inner.bits() <= bits)
                        .then_some(arg);
                }
                let Some((shift, inner)) = constant_shift(pool, term) else {
                    break None;
                };
                let mut moved = Vec::new();
                for (lo, hi) in ranges {
                    let (lo, hi) = (lo.wrapping_add(shift) & mask, hi.wrapping_add(shift) & mask);
                    if lo <= hi {
                        moved.push((lo, hi));
                    } else {
                        moved.extend([(lo, mask), (U256::ZERO, hi)]);
                    }
                }
                ranges = moved;
                term = inner;
            };
            let Some(x) = x else {
                continue;
            };
            let Some(inner) = width_of(pool, x) else {
                continue;
            };
            ranges.sort_unstable();
            let mut merged: Vec<(U256, U256)> = Vec::new();
            for (lo, hi) in ranges {
                if lo > inner.mask() {
                    continue;
                }
                let hi = hi.min(inner.mask());
                match merged.last_mut() {
                    Some(last) if lo <= last.1.saturating_add(U256::from(1u8)) => {
                        last.1 = last.1.max(hi);
                    }
                    Some(_) | None => merged.push((lo, hi)),
                }
            }
            let halves = match merged.as_slice() {
                [] => return None,
                [only] => [Abs::range(only.0, only.1, inner), None],
                [first, second] => [
                    Abs::range(first.0, first.1, inner),
                    Abs::range(second.0, second.1, inner),
                ],
                [first, .., last] => [Abs::range(first.0, last.1, inner), None],
            };
            self.narrow_to(pool, x, &halves)?;
        }
        Some(())
    }

    /// Narrows `x`'s class to the ranges `parts` gives, one or two, keeping two as its
    /// pieces when they are apart and it has none. `None` if no value is left.
    fn narrow_to(&mut self, pool: &ExprPool, x: ExprId, parts: &[Option<Abs>; 2]) -> Option<()> {
        let (Some(rep), Some(width)) = (self.class(x), width_of(pool, x)) else {
            return Some(());
        };
        match *parts {
            [None, None] => return None,
            [Some(only), None] | [None, Some(only)] => {
                self.restrict(rep, width, |abs| abs.meet(only))?;
            }
            [Some(below), Some(above)] => {
                self.restrict(rep, width, |abs| abs.meet(below.join(above)))?;
                let apart = below
                    .hi
                    .checked_add(U256::from(1u8))
                    .is_some_and(|next| next < above.lo);
                if apart && self.pieces.get(rep).copied().flatten().is_none() {
                    let hull = self.class_facts(rep).unwrap_or_else(|| Abs::top(width));
                    if let (Some(below), Some(above)) = (below.meet(hull), above.meet(hull))
                        && let Some(pieces) = self.pieces.get_mut(rep)
                    {
                        *pieces = Some([below, above]);
                    }
                }
            }
        }
        Some(())
    }

    /// Splits the class `rep`, if its facts are one range, into the two on either side of
    /// `value`, which it excludes, when `value` lies strictly inside it.
    fn split(&mut self, rep: usize, width: Width, value: U256) {
        if self.pieces.get(rep).copied().flatten().is_some() {
            return;
        }
        let hull = self.class_facts(rep).unwrap_or_else(|| Abs::top(width));
        if value <= hull.lo || value >= hull.hi {
            return;
        }
        let one = U256::from(1u8);
        let below = Abs::range(hull.lo, value - one, width).and_then(|range| range.meet(hull));
        let above = Abs::range(value + one, hull.hi, width).and_then(|range| range.meet(hull));
        if let (Some(below), Some(above)) = (below, above)
            && let Some(pieces) = self.pieces.get_mut(rep)
        {
            *pieces = Some([below, above]);
        }
    }

    /// Applies `narrow`, which must only remove values, to the class `rep`'s facts and to each
    /// of its pieces: `Some(true)` if that narrowed the class, `None` if no value is left.
    fn restrict(
        &mut self,
        rep: usize,
        width: Width,
        narrow: impl Fn(Abs) -> Option<Abs>,
    ) -> Option<bool> {
        let known = self.class_facts(rep);
        let pieces = self.pieces.get(rep).copied().flatten();
        let hull = narrow(known.unwrap_or_else(|| Abs::top(width)))?;
        let (merged, kept) = match pieces {
            None => (hull, None),
            Some([first, second]) => match (narrow(first), narrow(second)) {
                (None, None) => return None,
                (Some(only), None) | (None, Some(only)) => (hull.meet(only)?, None),
                (Some(first), Some(second)) => {
                    (hull.meet(first.join(second))?, Some([first, second]))
                }
            },
        };
        *self.facts.get_mut(rep)? = Some(merged);
        *self.pieces.get_mut(rep)? = kept;
        Some(known != Some(merged) || pieces != kept)
    }

    /// The two ranges the class of `id` lies in, if its facts are two.
    pub(crate) fn pieces(&self, id: ExprId) -> Option<[Abs; 2]> {
        let rep = self.class(id)?;
        self.pieces.get(rep).copied().flatten()
    }

    /// Each class index's root, each root's facts and pieces, and the orders, for
    /// [`Self::from_nodes`].
    #[expect(
        clippy::type_complexity,
        reason = "the parts of a Knowledge, built while its node list is borrowed"
    )]
    fn classes(
        pool: &ExprPool,
        conjuncts: &[ExprId],
        ids: &[ExprId],
    ) -> Option<(
        Vec<usize>,
        Vec<Option<Abs>>,
        Vec<Option<[Abs; 2]>>,
        Vec<(ExprId, ExprId, bool)>,
    )> {
        let positions = Positions::new(pool, ids);
        let at = |id: ExprId| -> usize {
            #[expect(
                clippy::expect_used,
                reason = "facts only name nodes reachable from the conjuncts, which are all listed"
            )]
            let position = positions.get(id).expect("listed node");
            position + 2
        };
        let mut reading = Reading {
            uf: UnionFind::new(ids.len() + 2),
            // About one range per conjunct: an `Abs` is 160 bytes, so doubling from empty
            // copies.
            within: Vec::with_capacity(conjuncts.len()),
            either: Vec::new(),
            orders: Vec::new(),
            clauses: Vec::new(),
            empty: false,
        };
        for &id in ids {
            if let Some(b) = pool.bool_value(id) {
                reading.uf.union(at(id), if b { TRUE } else { FALSE });
            }
        }
        for &conjunct in conjuncts {
            read_literal(pool, conjunct, true, &mut |fact| reading.take(&fact, &at));
        }
        congruence(pool, ids, &at, &mut reading.uf);
        if reading.uf.find(TRUE) == reading.uf.find(FALSE) {
            return None;
        }
        if !reading.clauses.is_empty() {
            reading.propagate(pool, ids, &at)?;
        }
        let Reading {
            mut uf,
            within,
            either,
            orders,
            clauses: _,
            empty,
        } = reading;
        if empty {
            return None;
        }

        let root: Vec<usize> = (0..ids.len() + 2).map(|i| uf.find(i)).collect();
        let class = |id: ExprId| {
            #[expect(
                clippy::expect_used,
                reason = "root has an entry for every index at() returns"
            )]
            root.get(at(id)).copied().expect("indexed node has a root")
        };
        let mut class_facts: Vec<Option<Abs>> = vec![None; ids.len() + 2];
        let mut add = |rep: usize, abs: Abs| -> Option<()> {
            let slot = class_facts.get_mut(rep)?;
            *slot = Some(match *slot {
                Some(known) => known.meet(abs)?,
                None => abs,
            });
            Some(())
        };
        for &id in ids {
            if let (Some(value), Some(width)) = (pool.const_value(id), width_of(pool, id)) {
                add(class(id), Abs::exact(value, width))?;
            }
        }
        for (id, abs) in within {
            add(class(id), abs)?;
        }
        // After the single ranges, which may rule one of the two out: each range the class
        // allows meets each of the two, and what survives is the class's pieces, at most two
        // (the last ones joined if more survive), with their hull as its facts.
        let mut class_pieces: Vec<Option<[Abs; 2]>> = vec![None; ids.len() + 2];
        for (id, first, second) in either {
            let rep = class(id);
            let known = class_facts.get(rep).copied().flatten();
            let current: SmallVec<[Abs; 2]> = match class_pieces.get(rep).copied().flatten() {
                Some(pieces) => SmallVec::from(pieces),
                None => known.into_iter().collect(),
            };
            let mut survived: SmallVec<[Abs; 4]> = SmallVec::new();
            for piece in [first, second].into_iter().flatten() {
                if current.is_empty() {
                    survived.push(piece);
                }
                survived.extend(current.iter().filter_map(|known| known.meet(piece)));
            }
            survived.sort_unstable_by_key(|abs| abs.lo);
            while survived.len() > 2 {
                let last = survived.pop()?;
                let before = survived.last_mut()?;
                *before = before.join(last);
            }
            let (merged, pieces) = match (survived.first(), survived.get(1)) {
                (None, _) => return None,
                (Some(&only), None) => (only, None),
                (Some(&first), Some(&second)) => (first.join(second), Some([first, second])),
            };
            *class_facts.get_mut(rep)? = Some(merged);
            *class_pieces.get_mut(rep)? = pieces;
        }
        Some((root, class_facts, class_pieces, orders))
    }

    /// The nodes the conjuncts reach, in ascending order.
    pub(crate) fn nodes(&self) -> &[ExprId] {
        &self.ids
    }

    fn class(&self, id: ExprId) -> Option<usize> {
        self.class_at(self.ids.binary_search(&id).ok()?)
    }

    /// The class of the node at `position` in [`Self::nodes`].
    fn class_at(&self, position: usize) -> Option<usize> {
        self.root.get(position + 2).copied()
    }

    pub(crate) fn truth(&self, id: ExprId) -> Truth {
        class_truth(self.class(id))
    }

    pub(crate) fn facts(&self, id: ExprId) -> Option<Abs> {
        self.class(id).and_then(|rep| self.class_facts(rep))
    }

    /// [`Self::truth`] and [`Self::facts`] of the node at `position` in [`Self::nodes`].
    pub(crate) fn known_at(&self, position: usize) -> (Truth, Option<Abs>) {
        let class = self.class_at(position);
        (
            class_truth(class),
            class.and_then(|rep| self.class_facts(rep)),
        )
    }

    fn class_facts(&self, rep: usize) -> Option<Abs> {
        self.facts.get(rep).copied().flatten()
    }

    pub(crate) fn orders(&self) -> &[(ExprId, ExprId, bool)] {
        &self.orders
    }

    /// Adds `lo <= id <= hi` to its class: `Some(true)` if that narrowed the class, `None`
    /// if it contradicts what the class already allows.
    pub(crate) fn tighten(&mut self, id: ExprId, lo: U256, hi: U256, width: Width) -> Option<bool> {
        let Some(rep) = self.class(id) else {
            return Some(false);
        };
        let within = Abs::range(lo, hi, width)?;
        self.restrict(rep, width, |abs| abs.meet(within))
    }
}

/// `abs` without `value` if `value` is one of its ends, which removes it exactly; a value
/// inside the range stays, as one range can't leave it out.
fn without_end(abs: Abs, value: U256, width: Width) -> Option<Abs> {
    if abs.lo == value {
        abs.meet(Abs::range(
            value.checked_add(U256::from(1u8))?,
            width.mask(),
            width,
        )?)
    } else if abs.hi == value {
        abs.meet(Abs::range(
            U256::ZERO,
            value.checked_sub(U256::from(1u8))?,
            width,
        )?)
    } else {
        Some(abs)
    }
}

fn class_truth(class: Option<usize>) -> Truth {
    match class {
        Some(TRUE) => Truth::True,
        Some(FALSE) => Truth::False,
        Some(_) | None => Truth::Unknown,
    }
}

/// `a = b`, and the equalities of parts it implies: zero extensions by the same amount are equal
/// exactly when their arguments are, and concatenations of the same shape part by part. The
/// closure only goes upward, from equal children to equal parents; Solady's ERC721 needs this way
/// down too, where `zero_extend(from) = zero_extend(to)` makes the two accounts' balance keys,
/// `concat(from, …)` and `concat(to, …)`, equal (corpus 10e378dc, refuted by Z3 alone before).
fn merge(pool: &ExprPool, a: ExprId, b: ExprId, facts: &mut impl FnMut(Fact)) {
    let mut work: SmallVec<[(ExprId, ExprId); 8]> = smallvec![(a, b)];
    while let Some((a, b)) = work.pop() {
        facts(Fact::Merge(a, b));
        if let (&Node::ZeroExtend { by, arg: x }, &Node::ZeroExtend { by: other, arg: y }) =
            (pool.node(a), pool.node(b))
            && by == other
        {
            work.push((x, y));
        } else if let (&Node::Concat(high, low), &Node::Concat(other_high, other_low)) =
            (pool.node(a), pool.node(b))
            && width_of(pool, low) == width_of(pool, other_low)
        {
            work.extend([(high, other_high), (low, other_low)]);
        }
    }
}

/// Splits `literal`, known to be `holds`, into facts: `And` splits under truth and `Or`
/// under falsity, and the other two are clauses.
fn read_literal(pool: &ExprPool, literal: ExprId, holds: bool, facts: &mut impl FnMut(Fact)) {
    let mut work: SmallVec<[(ExprId, bool); 16]> = smallvec![(literal, holds)];
    while let Some((id, holds)) = work.pop() {
        facts(Fact::Holds(id, holds));
        match pool.node(id) {
            Node::Not(a) => work.push((*a, !holds)),
            Node::And(a, b) if holds => work.extend([(*a, true), (*b, true)]),
            Node::Or(a, b) if !holds => work.extend([(*a, false), (*b, false)]),
            Node::Or(a, b) => facts(Fact::Clause(*a, *b, true)),
            Node::And(a, b) => facts(Fact::Clause(*a, *b, false)),
            Node::Eq(a, b) if holds => {
                merge(pool, *a, *b, facts);
                for (term, other) in [(*a, *b), (*b, *a)] {
                    if let Some(value) = pool.const_value(other) {
                        known_value(pool, term, value, facts);
                    }
                    // `term == y & m`: no bit of `term` outside the mask is set, as solc's
                    // cleanup check `x == x & 0xff` says of a `uint8` argument.
                    if let &Node::Bin(BinOp::And, p, q) = pool.node(other)
                        && let Some(mask) = pool.const_value(p).or_else(|| pool.const_value(q))
                        && let Some(width) = width_of(pool, term)
                    {
                        facts(Fact::Within(term, Abs::bits(U256::ZERO, !mask, width)));
                    }
                }
            }
            Node::Ult(a, b) => bound(pool, *a, *b, holds, facts),
            Node::Slt(a, b) => signed_bound(pool, *a, *b, holds, facts),
            Node::Eq(_, _)
            | Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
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
            | Node::Apply { fun: _, args: _ } => {}
        }
    }
}

/// `a <s b` (or, if `!holds`, `b <=s a`) with one side constant bounds the other, in
/// unsigned ranges: the negative values are `[2^(w-1), 2^w - 1]` and come before the
/// others, `[0, 2^(w-1) - 1]`, so a bound that allows both signs is two ranges.
fn signed_bound(pool: &ExprPool, a: ExprId, b: ExprId, holds: bool, facts: &mut impl FnMut(Fact)) {
    let Some(width) = width_of(pool, a) else {
        return;
    };
    let one = U256::from(1u8);
    let mask = width.mask();
    let min = U256::from(1u8) << (usize::from(width.bits()) - 1);
    let max = min - one;
    let range = |lo: U256, hi: U256| Abs::range(lo, hi, width);
    // The values from signed `lo` to signed `hi`, both inclusive, as one or two ranges.
    let signed = |term: ExprId, lo: U256, hi: U256| match (lo >= min, hi >= min) {
        (true, true) | (false, false) => Fact::Within(term, range(lo, hi)),
        (true, false) => Fact::WithinEither(term, range(lo, mask), range(U256::ZERO, hi)),
        (false, true) => Fact::Within(term, None),
    };
    let fact = match (pool.const_value(a), pool.const_value(b), holds) {
        // a < k, so MIN <= a <= k - 1, and nothing is below MIN
        (None, Some(k), true) if k == min => Fact::Within(a, None),
        (None, Some(k), true) => signed(a, min, k.wrapping_sub(one) & mask),
        // k <= a <= MAX
        (None, Some(k), false) => signed(a, k, max),
        // k < b, so k + 1 <= b <= MAX, and nothing is above MAX
        (Some(k), None, true) if k == max => Fact::Within(b, None),
        (Some(k), None, true) => signed(b, k.wrapping_add(one) & mask, max),
        // MIN <= b <= k
        (Some(k), None, false) => signed(b, min, k),
        (None, None, _) | (Some(_), Some(_), _) => return,
    };
    facts(fact);
}

/// `a < b` (or, if `!holds`, `b <= a`) with one side constant bounds the other; with
/// neither constant, it orders them.
fn bound(pool: &ExprPool, a: ExprId, b: ExprId, holds: bool, facts: &mut impl FnMut(Fact)) {
    let Some(width) = width_of(pool, a) else {
        return;
    };
    let one = U256::from(1u8);
    let mask = width.mask();
    let (term, range) = match (pool.const_value(a), pool.const_value(b), holds) {
        // a < k, so a <= k - 1
        (None, Some(k), true) => (a, k.checked_sub(one).map(|hi| (U256::ZERO, hi))),
        // k <= a
        (None, Some(k), false) => (a, Some((k, mask))),
        // k < b, so b >= k + 1
        (Some(k), None, true) => (
            b,
            k.checked_add(one)
                .filter(|&lo| lo <= mask)
                .map(|lo| (lo, mask)),
        ),
        // b <= k
        (Some(k), None, false) => (b, Some((U256::ZERO, k))),
        (None, None, true) => {
            facts(Fact::Order {
                lesser: a,
                greater: b,
                strict: true,
            });
            return;
        }
        (None, None, false) => {
            facts(Fact::Order {
                lesser: b,
                greater: a,
                strict: false,
            });
            return;
        }
        (Some(_), Some(_), _) => return,
    };
    match range {
        Some((lo, hi)) => range_down(pool, term, lo, hi, facts),
        None => facts(Fact::Within(term, None)),
    }
}

/// `lo <= term <= hi`, and what it implies for the operand of each operator below `term`
/// that a constant shifts or flips, as `x - 100 < 0x99` bounds `x`. The values of `x` that
/// `x + k`, `x - k` or `k - x` maps into an interval form one interval modulo `2^w`, which
/// is two unsigned ranges when it wraps past zero; `!x` reverses the interval, and a zero
/// extension keeps the part within its argument's width. `x / k` and `x >> k` in
/// `[lo, hi]` put `x` in `[lo·k, hi·k + k - 1]` and `[lo << k, (hi << k) | (2^k - 1)]`,
/// with `hi` capped at the largest quotient, and no `x` at all past it. Each is the exact
/// preimage, so the operand's range is as sound as the term's. `x * k` and `x << k` have
/// none in one range: a product that may wrap meets the range in many places.
fn range_down(pool: &ExprPool, term: ExprId, lo: U256, hi: U256, facts: &mut impl FnMut(Fact)) {
    let mut work: SmallVec<[(ExprId, U256, U256); 4]> = smallvec![(term, lo, hi)];
    while let Some((term, lo, hi)) = work.pop() {
        let Some(width) = width_of(pool, term) else {
            continue;
        };
        facts(Fact::Within(term, Abs::range(lo, hi, width)));
        let mask = width.mask();
        // The operand's values, from `lo` round to `hi`: past the top and on from zero
        // when `lo > hi`.
        let preimage = match *pool.node(term) {
            Node::Bin(op, a, b) => {
                let (k, operand, const_left) = match (pool.const_value(a), pool.const_value(b)) {
                    (Some(k), None) => (k, b, true),
                    (None, Some(k)) => (k, a, false),
                    (Some(_), Some(_)) | (None, None) => continue,
                };
                match op {
                    BinOp::Div if !const_left && !k.is_zero() && lo <= hi => {
                        let top = mask / k;
                        if lo > top {
                            facts(Fact::Within(operand, None));
                            continue;
                        }
                        let to = hi
                            .min(top)
                            .wrapping_mul(k)
                            .saturating_add(k.wrapping_sub(U256::from(1u8)));
                        (operand, lo.wrapping_mul(k), to.min(mask))
                    }
                    BinOp::Shr if const_left && lo <= hi => {
                        let Some(s) = usize::try_from(k)
                            .ok()
                            .filter(|&s| s < usize::from(width.bits()))
                        else {
                            continue;
                        };
                        let top = mask >> s;
                        if lo > top {
                            facts(Fact::Within(operand, None));
                            continue;
                        }
                        let rest = (U256::from(1u8) << s).wrapping_sub(U256::from(1u8));
                        (operand, lo << s, (hi.min(top) << s) | rest)
                    }
                    BinOp::Add => (
                        operand,
                        lo.wrapping_sub(k) & mask,
                        hi.wrapping_sub(k) & mask,
                    ),
                    BinOp::Sub if const_left => (
                        operand,
                        k.wrapping_sub(hi) & mask,
                        k.wrapping_sub(lo) & mask,
                    ),
                    BinOp::Sub => (
                        operand,
                        lo.wrapping_add(k) & mask,
                        hi.wrapping_add(k) & mask,
                    ),
                    BinOp::And
                    | BinOp::Or
                    | BinOp::Xor
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::SDiv
                    | BinOp::Mod
                    | BinOp::SMod
                    | BinOp::Exp
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Sar
                    | BinOp::Byte
                    | BinOp::SignExtend => continue,
                }
            }
            Node::BvNot(arg) => (arg, !hi & mask, !lo & mask),
            Node::ZeroExtend { by: _, arg } => {
                let Some(arg_mask) = width_of(pool, arg).map(Width::mask) else {
                    continue;
                };
                if lo > arg_mask {
                    facts(Fact::Within(arg, None));
                    continue;
                }
                (arg, lo, hi.min(arg_mask))
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Ite(_, _, _)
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
            | Node::Apply { fun: _, args: _ } => continue,
        };
        let (operand, lo, hi) = preimage;
        if lo <= hi {
            work.push((operand, lo, hi));
        } else if let Some(operand_width) = width_of(pool, operand) {
            facts(Fact::WithinEither(
                operand,
                Abs::range(lo, operand_width.mask(), operand_width),
                Abs::range(U256::ZERO, hi, operand_width),
            ));
        }
    }
}

/// What adding to `term`'s value gives its operand's, and the operand, where `term` is the
/// operand plus or minus a constant.
fn constant_shift(pool: &ExprPool, term: ExprId) -> Option<(U256, ExprId)> {
    let &Node::Bin(op, a, b) = pool.node(term) else {
        return None;
    };
    match (op, pool.const_value(a), pool.const_value(b)) {
        (BinOp::Add, Some(k), None) => Some((k.wrapping_neg(), b)),
        (BinOp::Add, None, Some(k)) => Some((k.wrapping_neg(), a)),
        (BinOp::Sub, None, Some(k)) => Some((k, a)),
        _ => None,
    }
}

/// `term` has the bits `ones` set and `zeros` clear, or no value if `None`; so has `x`, as far
/// as its width goes, where `term` is `zero_extend(x)`, nested or not.
fn known_bits(
    pool: &ExprPool,
    term: ExprId,
    bits: Option<(U256, U256)>,
    facts: &mut impl FnMut(Fact),
) {
    let mut term = term;
    loop {
        let Some(width) = width_of(pool, term) else {
            return;
        };
        let abs = bits.and_then(|(ones, zeros)| Abs::bits(ones, zeros, width));
        facts(Fact::Within(term, abs));
        let &Node::ZeroExtend { by: _, arg } = pool.node(term) else {
            return;
        };
        let Some(inner) = width_of(pool, arg) else {
            return;
        };
        if bits.is_some_and(|(ones, _)| ones & !inner.mask() != U256::ZERO) {
            facts(Fact::Within(arg, None));
            return;
        }
        term = arg;
    }
}

/// `term = value`: walks down invertible operators, recording what each operand must be.
fn known_value(pool: &ExprPool, term: ExprId, value: U256, facts: &mut impl FnMut(Fact)) {
    let mut work: SmallVec<[(ExprId, U256); 4]> = smallvec![(term, value)];
    while let Some((term, value)) = work.pop() {
        let Some(width) = width_of(pool, term) else {
            continue;
        };
        facts(Fact::Within(term, Some(Abs::exact(value, width))));
        let mask = width.mask();
        match pool.node(term) {
            Node::Bin(op, a, b) => {
                let (k, operand, const_left) = match (pool.const_value(*a), pool.const_value(*b)) {
                    (Some(k), None) => (k, *b, true),
                    (None, Some(k)) => (k, *a, false),
                    (Some(_), Some(_)) | (None, None) => continue,
                };
                match op {
                    // operand & k = value: value has no bits outside k, and operand matches it inside k.
                    BinOp::And => known_bits(
                        pool,
                        operand,
                        (value & !k == U256::ZERO).then_some((value, k & !value)),
                        facts,
                    ),
                    // operand | k = value: value has every bit of k, and operand matches it outside k.
                    BinOp::Or => known_bits(
                        pool,
                        operand,
                        (value & k == k).then_some((value & !k, !value & !k)),
                        facts,
                    ),
                    BinOp::Xor => work.push((operand, value ^ k)),
                    BinOp::Add => work.push((operand, value.wrapping_sub(k) & mask)),
                    BinOp::Sub if const_left => work.push((operand, k.wrapping_sub(value) & mask)),
                    BinOp::Sub => work.push((operand, value.wrapping_add(k) & mask)),
                    // operand >> k = value: operand's bits from k up are value's.
                    BinOp::Shr if const_left => {
                        let Some(shift) = usize::try_from(k).ok().filter(|&shift| shift < 256)
                        else {
                            continue;
                        };
                        facts(Fact::Within(
                            operand,
                            ((value << shift) >> shift == value)
                                .then(|| Abs::bits(value << shift, (!value & mask) << shift, width))
                                .flatten(),
                        ));
                    }
                    BinOp::Shr
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::SDiv
                    | BinOp::Mod
                    | BinOp::SMod
                    | BinOp::Exp
                    | BinOp::Shl
                    | BinOp::Sar
                    | BinOp::Byte
                    | BinOp::SignExtend => {}
                }
            }
            Node::BvNot(a) => work.push((*a, !value & mask)),
            Node::ZeroExtend { by: _, arg } => {
                if width_of(pool, *arg).is_some_and(|w| value <= w.mask()) {
                    work.push((*arg, value));
                } else {
                    facts(Fact::Within(*arg, None));
                }
            }
            Node::Extract { hi: _, lo, arg } => {
                if let Some(arg_width) = width_of(pool, *arg) {
                    let s = usize::from(*lo);
                    facts(Fact::Within(
                        *arg,
                        Abs::bits(value << s, (!value & mask) << s, arg_width),
                    ));
                }
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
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
}

/// `node` with a commutative operation's operands in ID order. The pool orders them when it
/// builds a node, but a signature's operands are class representatives, which can come in the
/// other order: Solady's ERC721 compares one balance key as `key = c` and the other, built after
/// the constants, as `c = key` (corpus 10e378dc).
fn commuted(node: Node) -> Node {
    if let Node::Eq(a, b) = node
        && b < a
    {
        Node::Eq(b, a)
    } else if let Node::And(a, b) = node
        && b < a
    {
        Node::And(b, a)
    } else if let Node::Or(a, b) = node
        && b < a
    {
        Node::Or(b, a)
    } else if let Node::Bin(op, a, b) = node
        && op.is_commutative()
        && b < a
    {
        Node::Bin(op, b, a)
    } else {
        node
    }
}

/// Merges `f(a..)` with `f(b..)` whenever their operands are pairwise in one class, puts
/// `a == b` in the TRUE class once `a` and `b` share one, and merges an `ite` with its branch
/// once its condition is decided, until nothing changes.
/// Incremental (Nieuwenhuis–Oliveras): each class has a name, one of its members, and the parents
/// that use it. A merge keeps the name of the class with more parents and re-signs only
/// the other's parents, except where a class joins TRUE or FALSE, so each parent is re-signed
/// O(log n) times. Signatures in the table that name a class gone in a merge are never looked
/// up again: names don't return.
fn congruence(pool: &ExprPool, ids: &[ExprId], at: &impl Fn(ExprId) -> usize, uf: &mut UnionFind) {
    // By class index: the node that names a root's class, and the nodes using a member of it.
    let mut name: Vec<Option<ExprId>> = vec![None; ids.len() + 2];
    let mut uses = Uses::new(ids.len() + 2, ids.len() * 2);
    for &id in ids {
        if let Some(slot @ None) = name.get_mut(uf.find(at(id))) {
            *slot = Some(id);
        }
    }
    let mut table: FxHashMap<Signature, ExprId> = FxHashMap::default();
    table.reserve(ids.len());
    let mut pending = Vec::with_capacity(ids.len());
    let mut sign = |id: ExprId,
                    uf: &mut UnionFind,
                    name: &[Option<ExprId>],
                    pending: &mut Vec<(usize, usize)>| {
        let mut canonical = |child: ExprId| {
            name.get(uf.find(at(child)))
                .copied()
                .flatten()
                .unwrap_or(child)
        };
        let Some(signature) = remap(pool, pool.node(id), &mut canonical) else {
            return;
        };
        let signature = match signature {
            Signature::Node(node) => Signature::Node(commuted(node)),
            apply @ Signature::Apply(_, _) => apply,
        };
        if let Signature::Node(Node::Eq(a, b)) = signature
            && a == b
        {
            pending.push((at(id), TRUE));
        }
        // A decided condition picks its branch: ERC721's balance after a transfer to oneself
        // is `ite(key_from = key_to, …)`, whose keys the closure makes equal (corpus 10e378dc).
        if let Signature::Node(Node::Ite(cond, then, otherwise)) = signature {
            let cond = uf.find(at(cond));
            if cond == uf.find(TRUE) {
                pending.push((at(id), at(then)));
            } else if cond == uf.find(FALSE) {
                pending.push((at(id), at(otherwise)));
            }
        }
        match table.entry(signature) {
            Entry::Occupied(other) => pending.push((at(*other.get()), at(id))),
            Entry::Vacant(slot) => {
                slot.insert(id);
            }
        }
    };
    for &id in ids {
        sign(id, uf, &name, &mut pending);
        pool.for_each_child(id, |child| uses.push(uf.find(at(child)), id));
    }
    while let Some((a, b)) = pending.pop() {
        let (a, b) = (uf.find(a), uf.find(b));
        if a == b {
            continue;
        }
        let decided = [uf.find(TRUE), uf.find(FALSE)];
        let a_uses = uses.take(a);
        let b_uses = uses.take(b);
        let (big, small, kept, moved) = if a_uses.len >= b_uses.len {
            (a, b, a_uses, b_uses)
        } else {
            (b, a, b_uses, a_uses)
        };
        let mut take = |class: usize| name.get_mut(class).and_then(Option::take);
        let kept_name = take(big).or_else(|| take(small));
        take(small);
        uf.union(a, b);
        let root = uf.find(a);
        if let Some(kept_name) = kept_name
            && let Some(slot) = name.get_mut(root)
        {
            *slot = Some(kept_name);
        }
        for parent in uses.iter(moved) {
            sign(parent, uf, &name, &mut pending);
        }
        // An `ite` picks its branch only when it is signed with its condition decided, so a
        // class joining TRUE or FALSE re-signs its uses even when it is the bigger class: else
        // whether the rule fired depended on the classes' sizes, and so on how the conjuncts
        // were split (corpus 10e378dc). A class joins one of the two at most once.
        if decided.contains(&small) && !decided.contains(&big) {
            for parent in uses.iter(kept) {
                sign(parent, uf, &name, &mut pending);
            }
        }
        let joined = uses.joined(kept, moved);
        uses.put(root, joined);
    }
}

/// No entry: the end of a list, or an empty one.
const END: u32 = u32::MAX;

/// Each class's uses, the nodes with a child in it, as lists linked through one array:
/// a push appends one entry, and joining two classes links one list's tail to the other's
/// head, where a list per class would allocate on each and copy on every join.
struct Uses {
    lists: Vec<List>,
    node: Vec<ExprId>,
    next: Vec<u32>,
}

/// A list in [`Uses`]: its first and last entries and its length.
#[derive(Clone, Copy)]
struct List {
    head: u32,
    tail: u32,
    len: u32,
}

impl List {
    const EMPTY: Self = Self {
        head: END,
        tail: END,
        len: 0,
    };
}

impl Uses {
    fn new(classes: usize, entries: usize) -> Self {
        Self {
            lists: vec![List::EMPTY; classes],
            node: Vec::with_capacity(entries),
            next: Vec::with_capacity(entries),
        }
    }

    /// Adds `id` at the end of `class`'s list.
    fn push(&mut self, class: usize, id: ExprId) {
        let Ok(entry) = u32::try_from(self.node.len()) else {
            unreachable!("fewer uses than u32 entries: a pool's IDs are u32")
        };
        self.node.push(id);
        self.next.push(END);
        let Some(list) = self.lists.get_mut(class) else {
            return;
        };
        match self.next.get_mut(list.tail as usize) {
            Some(link) => *link = entry,
            None => list.head = entry,
        }
        list.tail = entry;
        list.len += 1;
    }

    /// `class`'s list, leaving it empty.
    fn take(&mut self, class: usize) -> List {
        self.lists
            .get_mut(class)
            .map_or(List::EMPTY, |list| std::mem::replace(list, List::EMPTY))
    }

    fn put(&mut self, class: usize, list: List) {
        if let Some(slot) = self.lists.get_mut(class) {
            *slot = list;
        }
    }

    /// `first`'s entries, then `second`'s.
    fn joined(&mut self, first: List, second: List) -> List {
        match self.next.get_mut(first.tail as usize) {
            Some(link) => {
                *link = second.head;
                List {
                    head: first.head,
                    tail: if second.len == 0 {
                        first.tail
                    } else {
                        second.tail
                    },
                    len: first.len + second.len,
                }
            }
            None => second,
        }
    }

    fn iter(&self, list: List) -> impl Iterator<Item = ExprId> + '_ {
        std::iter::successors(Some(list.head), |&entry| {
            self.next.get(entry as usize).copied()
        })
        .map_while(|entry| self.node.get(entry as usize).copied())
    }
}

/// A node with each child replaced by its class's name, so congruent nodes have equal
/// signatures.
#[derive(PartialEq, Eq, Hash)]
enum Signature {
    Node(Node),
    /// An application's arguments are a run in the pool's table, which only the pool can
    /// add to, so remapped ones are kept here.
    Apply(FunId, Box<[ExprId]>),
}

/// `node` with each operand replaced by its class's canonical member, or `None` for
/// leaves, which hash-consing already identifies.
fn remap(pool: &ExprPool, node: &Node, f: &mut impl FnMut(ExprId) -> ExprId) -> Option<Signature> {
    Some(Signature::Node(match node {
        Node::Bool(_) | Node::Const { value: _, width: _ } | Node::Var(_) => return None,
        Node::Not(a) => Node::Not(f(*a)),
        Node::And(a, b) => Node::And(f(*a), f(*b)),
        Node::Or(a, b) => Node::Or(f(*a), f(*b)),
        Node::Ite(c, a, b) => Node::Ite(f(*c), f(*a), f(*b)),
        Node::Eq(a, b) => Node::Eq(f(*a), f(*b)),
        Node::Ult(a, b) => Node::Ult(f(*a), f(*b)),
        Node::Slt(a, b) => Node::Slt(f(*a), f(*b)),
        Node::BvNot(a) => Node::BvNot(f(*a)),
        Node::Clz(a) => Node::Clz(f(*a)),
        Node::Bin(op, a, b) => Node::Bin(*op, f(*a), f(*b)),
        Node::AddMod(a, b, n) => Node::AddMod(f(*a), f(*b), f(*n)),
        Node::MulMod(a, b, n) => Node::MulMod(f(*a), f(*b), f(*n)),
        Node::MulHigh(a, b) => Node::MulHigh(f(*a), f(*b)),
        Node::MulDiv(a, b, d) => Node::MulDiv(f(*a), f(*b), f(*d)),
        Node::Concat(a, b) => Node::Concat(f(*a), f(*b)),
        Node::Extract { hi, lo, arg } => Node::Extract {
            hi: *hi,
            lo: *lo,
            arg: f(*arg),
        },
        Node::ZeroExtend { by, arg } => Node::ZeroExtend {
            by: *by,
            arg: f(*arg),
        },
        Node::ConstArray { index, value } => Node::ConstArray {
            index: *index,
            value: f(*value),
        },
        Node::Select { array, index } => Node::Select {
            array: f(*array),
            index: f(*index),
        },
        Node::Store {
            array,
            index,
            value,
        } => Node::Store {
            array: f(*array),
            index: f(*index),
            value: f(*value),
        },
        Node::Apply { fun, args } => {
            let args = pool.args(*args).iter().map(|&arg| f(arg)).collect();
            return Some(Signature::Apply(*fun, args));
        }
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        /// The classes of equal terms are those of a plain congruence closure: union the
        /// equated terms, then repeatedly union any two terms with one operator whose
        /// operands are in the same classes, until nothing changes. The operators built don't
        /// commute, but the pool can turn a difference into a sum, which does.
        #[test]
        fn classes_are_a_plain_congruence_closure(
            built in prop::collection::vec((any::<bool>(), 0..64usize, 0..64usize), 1..40),
            equated in prop::collection::vec((0..64usize, 0..64usize), 1..8),
        ) {
            let mut pool = ExprPool::new();
            let mut terms: Vec<_> = (0..2)
                .map(|i| pool.var(&format!("v{i}"), Sort::BitVec(Width::WORD)).unwrap())
                .collect();
            for &(shift, a, b) in &built {
                let op = if shift { BinOp::Shl } else { BinOp::Sub };
                let (a, b) = (terms[a % terms.len()], terms[b % terms.len()]);
                terms.push(pool.bin(op, a, b).unwrap());
            }
            let conjuncts: Vec<_> = equated
                .iter()
                .map(|&(a, b)| pool.eq(terms[a % terms.len()], terms[b % terms.len()]).unwrap())
                .collect();
            let knowledge = Knowledge::build(&pool, &conjuncts, Site::Check);
            prop_assume!(knowledge.is_some(), "folding equated two distinct constants");
            let knowledge = knowledge.unwrap();

            let ids = pool.reachable_all(&conjuncts);
            let at = |id| ids.binary_search(&id).unwrap();
            let mut reference = UnionFind::new(ids.len());
            for &conjunct in &conjuncts {
                if let &Node::Eq(a, b) = pool.node(conjunct) {
                    reference.union(at(a), at(b));
                }
            }
            loop {
                let mut changed = false;
                for (i, &x) in ids.iter().enumerate() {
                    for (j, &y) in ids.iter().enumerate().skip(i + 1) {
                        // The pool can turn `a - b` into an addition, whose operands the closure
                        // compares in either order.
                        if let (&Node::Bin(f, a, b), &Node::Bin(g, c, d)) = (pool.node(x), pool.node(y))
                            && f == g
                            && {
                                let mut same = |p, q| reference.find(at(p)) == reference.find(at(q));
                                (same(a, c) && same(b, d))
                                    || (f.is_commutative() && same(a, d) && same(b, c))
                            }
                        {
                            changed |= reference.union(i, j);
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            for (i, &x) in ids.iter().enumerate() {
                for (j, &y) in ids.iter().enumerate().skip(i + 1) {
                    if matches!(pool.sort(x), Sort::BitVec(_)) && matches!(pool.sort(y), Sort::BitVec(_)) {
                        prop_assert_eq!(
                            knowledge.class(x) == knowledge.class(y),
                            reference.find(i) == reference.find(j),
                            "{:?} and {:?}", pool.node(x), pool.node(y)
                        );
                    }
                }
            }
        }
    }

    /// A fact that no value satisfies contradicts the conjuncts: `(x & 0xf0) == 0x0f` asks
    /// for bits outside the mask.
    #[test]
    fn an_empty_range_contradicts() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let mask = pool.word(U256::from(0xf0));
        let masked = pool.bin(BinOp::And, x, mask).unwrap();
        let value = pool.word(U256::from(0x0f));
        let conjunct = pool.eq(masked, value).unwrap();
        assert_eq!(pool.bool_value(conjunct), None, "the pool folded it");
        assert!(Knowledge::build(&pool, &[conjunct], Site::Check).is_none());
    }
}
