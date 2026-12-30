//! What a path's branch checks share: its constraints with the variables they pin to
//! constants replaced ([`ExprPool::with_constants`]), and which of them are linked through
//! shared symbols. Kept per path and brought up to date with the constraints appended
//! since, so a check substitutes and slices only those, where it would otherwise redo
//! both over the whole path.

use ouroboros_expr::{ExprId, ExprPool, Node, PoolId, VarId};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

/// One path's constraints, substituted and partitioned into classes linked by symbols.
#[derive(Clone, Debug, Default)]
pub struct PathIndex {
    /// The pool the constraints live in.
    pool: Option<PoolId>,
    /// The constraints indexed so far, as the path holds them.
    originals: Vec<ExprId>,
    /// Each original with every pinned variable replaced, or the original if that is
    /// `true`, as [`ExprPool::with_constants`] gives it.
    images: Vec<ExprId>,
    /// The constant each pinned variable is equated with, by the first constraint to.
    pins: FxHashMap<VarId, ExprId>,
    /// Each image's symbols, as a range of `symbols`; empty for a symbol-free image.
    spans: Vec<(u32, u32)>,
    /// The images' symbols, as indices into `parent`.
    symbols: Vec<u32>,
    /// Each variable's and function's index into `parent`.
    locals: FxHashMap<Symbol, u32>,
    /// A union-find over the symbols: two images share a class when they are linked.
    parent: Vec<u32>,
    /// Each root's class size, so a union hangs the smaller class below the larger.
    size: Vec<u32>,
    /// A substitution failed: checks substitute the whole path themselves.
    failed: bool,
}

/// A variable or an uninterpreted function: what links two constraints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Symbol {
    Var(VarId),
    Fun(ouroboros_expr::FunId),
}

impl PathIndex {
    /// Brings the index up to `constraints`, which usually extend the constraints indexed so
    /// far; anything else, or another pool, starts it over.
    pub fn catch_up(&mut self, pool: &mut ExprPool, constraints: &[ExprId]) {
        if self.pool != Some(pool.id()) || !constraints.starts_with(&self.originals) {
            *self = Self {
                pool: Some(pool.id()),
                ..Self::default()
            };
        }
        let old = self.originals.len();
        let Some(added) = constraints.get(old..).filter(|added| !added.is_empty()) else {
            return;
        };
        self.originals.extend_from_slice(added);
        if self.failed {
            return;
        }
        let mut pinned: SmallVec<[VarId; 4]> = SmallVec::new();
        for &constraint in added {
            let Ok(pins) = pool.constant_vars(&[constraint]) else {
                self.failed = true;
                return;
            };
            for (var, constant) in pins {
                self.pins.entry(var).or_insert_with(|| {
                    pinned.push(var);
                    constant
                });
            }
        }
        // An earlier image changes only if its original reads a variable pinned just now.
        let stale: Vec<usize> = if pinned.is_empty() {
            Vec::new()
        } else {
            (0..old)
                .filter(|&i| {
                    self.originals
                        .get(i)
                        .is_some_and(|&original| pool.may_read_any(original, &pinned))
                })
                .collect()
        };
        let image = if self.pins.is_empty() {
            FxHashMap::default()
        } else {
            let mut roots: Vec<ExprId> = stale
                .iter()
                .filter_map(|&i| self.originals.get(i).copied())
                .collect();
            roots.extend_from_slice(added);
            let Ok(image) = pool.substitute(&roots, &self.pins) else {
                self.failed = true;
                return;
            };
            image
        };
        let imaged = |original: ExprId| {
            let replaced = image.get(&original).copied().unwrap_or(original);
            if pool.bool_value(replaced) == Some(true) {
                original
            } else {
                replaced
            }
        };
        let mut changed = false;
        for &i in &stale {
            if let (Some(&original), Some(current)) =
                (self.originals.get(i), self.images.get_mut(i))
            {
                let replaced = imaged(original);
                changed |= replaced != *current;
                *current = replaced;
            }
        }
        let first = self.images.len();
        self.images
            .extend(added.iter().map(|&original| imaged(original)));
        if changed {
            // An image lost symbols, which may split a class: build every class again.
            self.rebuild(pool, &stale, first);
        } else {
            for i in first..self.images.len() {
                self.add_symbols(pool, i);
            }
        }
    }

    /// The constraints indexed, substituted.
    pub fn images(&self) -> &[ExprId] {
        &self.images
    }

    /// The constraints indexed, as the path holds them.
    pub fn originals(&self) -> &[ExprId] {
        &self.originals
    }

    /// `cond` with the pinned variables replaced, as [`ExprPool::with_constants`] maps a
    /// term; `None` if the index or this substitution failed.
    pub fn image_of(&self, pool: &mut ExprPool, cond: ExprId) -> Option<ExprId> {
        if self.failed {
            return None;
        }
        if self.pins.is_empty() {
            return Some(cond);
        }
        let image = pool.substitute(&[cond], &self.pins).ok()?;
        Some(image.get(&cond).copied().unwrap_or(cond))
    }

    /// The images that apply a function, a hash among them, in path order.
    pub fn applying(&self) -> Vec<ExprId> {
        let funs: SmallVec<[u32; 4]> = self
            .locals
            .iter()
            .filter(|(symbol, _)| matches!(symbol, Symbol::Fun(_)))
            .map(|(_, &local)| local)
            .collect();
        if funs.is_empty() {
            return Vec::new();
        }
        self.images
            .iter()
            .zip(&self.spans)
            .filter(|&(_, &(start, end))| {
                self.symbols
                    .get(start as usize..end as usize)
                    .is_some_and(|symbols| symbols.iter().any(|local| funs.contains(local)))
            })
            .map(|(&image, _)| image)
            .collect()
    }

    /// The images linked to `cond` through shared symbols, transitively, with the
    /// symbol-free ones, and the rest, each in path order: the split
    /// `slice` makes of [`PathIndex::images`] and `cond`.
    pub fn partition(&self, pool: &ExprPool, cond: ExprId) -> (Vec<ExprId>, Vec<ExprId>) {
        let mut classes: SmallVec<[u32; 4]> = SmallVec::new();
        for_each_symbol(pool, cond, |symbol| {
            if let Some(&local) = self.locals.get(&symbol) {
                let root = self.find(local);
                if !classes.contains(&root) {
                    classes.push(root);
                }
            }
        });
        // Room for `cond`, which the caller adds to the slice.
        let mut sliced = Vec::with_capacity(self.images.len() + 1);
        let mut rest = Vec::with_capacity(self.images.len());
        for (&image, &(start, end)) in self.images.iter().zip(&self.spans) {
            let linked = start == end
                || self
                    .symbols
                    .get(start as usize)
                    .is_some_and(|&local| classes.contains(&self.find(local)));
            if linked {
                sliced.push(image);
            } else {
                rest.push(image);
            }
        }
        (sliced, rest)
    }

    /// Records image `i`'s symbols and joins their classes.
    fn add_symbols(&mut self, pool: &ExprPool, i: usize) {
        let Some(&image) = self.images.get(i) else {
            return;
        };
        let start = self.symbols.len();
        let mut found: SmallVec<[Symbol; 8]> = SmallVec::new();
        for_each_symbol(pool, image, |symbol| found.push(symbol));
        for symbol in found {
            let local = self.local(symbol);
            self.symbols.push(local);
        }
        let (start, end) = (span_end(start), span_end(self.symbols.len()));
        self.spans.push((start, end));
        self.union_span(start, end);
    }

    /// Records the symbols again, from scratch for the images in `stale` and from `first`
    /// on, and builds every class over them.
    fn rebuild(&mut self, pool: &ExprPool, stale: &[usize], first: usize) {
        let spans = std::mem::take(&mut self.spans);
        let symbols = std::mem::take(&mut self.symbols);
        self.symbols.reserve(symbols.len());
        for (local, (parent, size)) in self.parent.iter_mut().zip(&mut self.size).enumerate() {
            *parent = span_end(local);
            *size = 1;
        }
        let kept = spans.len().min(first);
        for (i, &(start, end)) in spans.iter().enumerate().take(kept) {
            if stale.binary_search(&i).is_ok() {
                let new_start = self.symbols.len();
                let mut found: SmallVec<[Symbol; 8]> = SmallVec::new();
                if let Some(&image) = self.images.get(i) {
                    for_each_symbol(pool, image, |symbol| found.push(symbol));
                }
                for symbol in found {
                    let local = self.local(symbol);
                    self.symbols.push(local);
                }
                let (start, end) = (span_end(new_start), span_end(self.symbols.len()));
                self.spans.push((start, end));
                self.union_span(start, end);
            } else {
                let new_start = span_end(self.symbols.len());
                if let Some(old) = symbols.get(start as usize..end as usize) {
                    self.symbols.extend_from_slice(old);
                }
                let new_end = span_end(self.symbols.len());
                self.spans.push((new_start, new_end));
                self.union_span(new_start, new_end);
            }
        }
        for i in first..self.images.len() {
            self.add_symbols(pool, i);
        }
    }

    /// `symbol`'s index into `parent`, a new singleton class the first time.
    fn local(&mut self, symbol: Symbol) -> u32 {
        let next = span_end(self.parent.len());
        let local = *self.locals.entry(symbol).or_insert(next);
        if local == next {
            self.parent.push(next);
            self.size.push(1);
        }
        local
    }

    /// Joins the classes of the symbols in `symbols[start..end]`.
    fn union_span(&mut self, start: u32, end: u32) {
        let Some(&first) = self.symbols.get(start as usize) else {
            return;
        };
        for at in start + 1..end {
            if let Some(&other) = self.symbols.get(at as usize) {
                self.union(first, other);
            }
        }
    }

    fn find(&self, mut local: u32) -> u32 {
        while let Some(&parent) = self.parent.get(local as usize) {
            if parent == local {
                break;
            }
            local = parent;
        }
        local
    }

    fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return;
        }
        let (size_a, size_b) = (
            self.size.get(a as usize).copied().unwrap_or(1),
            self.size.get(b as usize).copied().unwrap_or(1),
        );
        let (small, large) = if size_a < size_b { (a, b) } else { (b, a) };
        if let Some(parent) = self.parent.get_mut(small as usize) {
            *parent = large;
        }
        if let Some(size) = self.size.get_mut(large as usize) {
            *size = size_a + size_b;
        }
    }
}

/// Calls `f` on each variable and each function applied in `root`, once each.
fn for_each_symbol(pool: &ExprPool, root: ExprId, mut f: impl FnMut(Symbol)) {
    let mut funs: SmallVec<[ouroboros_expr::FunId; 4]> = SmallVec::new();
    for id in pool.reachable(root) {
        match *pool.node(id) {
            Node::Var(var) => f(Symbol::Var(var)),
            Node::Apply { fun, args: _ } => {
                if !funs.contains(&fun) {
                    funs.push(fun);
                    f(Symbol::Fun(fun));
                }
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
    }
}

fn span_end(len: usize) -> u32 {
    #[expect(
        clippy::expect_used,
        reason = "a path's symbols and constraints stay far below 4 billion"
    )]
    u32::try_from(len).expect("fits in u32")
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloy_primitives::U256;
    use ouroboros_expr::{Sort, Width};

    fn word_var(pool: &mut ExprPool, name: &str) -> ExprId {
        pool.var(name, Sort::BitVec(Width::WORD)).unwrap()
    }

    /// The index's path and slice, against substituting and slicing the whole path afresh.
    fn assert_matches_whole(pool: &mut ExprPool, index: &PathIndex, cond: ExprId) {
        let checked = index.image_of(pool, cond).unwrap();
        let (path, term) = match pool.with_constants(index.originals(), &[cond]).unwrap() {
            Some((path, terms)) => (path, terms[0]),
            None => (index.originals().to_vec(), cond),
        };
        assert_eq!(index.images(), path.as_slice());
        assert_eq!(checked, term);
        assert_eq!(
            index.partition(pool, checked),
            crate::slice(pool, &path, term)
        );
    }

    #[test]
    fn a_later_pin_splits_a_class() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let five = pool.word(U256::from(5));
        let three = pool.word(U256::from(3));
        let linked = pool.eq(y, x).unwrap();
        let pinned = pool.eq(x, five).unwrap();
        let cond = pool.ult(y, three).unwrap();
        let mut index = PathIndex::default();
        index.catch_up(&mut pool, &[linked]);
        assert_eq!(index.partition(&pool, cond), (vec![linked], vec![]));
        // `x == 5` turns `y == x` into `y == 5`, which no longer shares a symbol with it.
        index.catch_up(&mut pool, &[linked, pinned]);
        let y_is_five = pool.eq(y, five).unwrap();
        assert_eq!(index.images(), &[y_is_five, pinned]);
        let checked = index.image_of(&mut pool, cond).unwrap();
        assert_eq!(
            index.partition(&pool, checked),
            (vec![y_is_five], vec![pinned])
        );
        assert_matches_whole(&mut pool, &index, cond);
    }

    #[test]
    fn a_path_that_does_not_extend_the_index_starts_it_over() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let seven = pool.word(U256::from(7));
        let x_pinned = pool.eq(x, seven).unwrap();
        let y_pinned = pool.eq(y, seven).unwrap();
        let sum = pool.bin(ouroboros_expr::BinOp::Add, x, y).unwrap();
        let cond = pool.ult(sum, seven).unwrap();
        let mut index = PathIndex::default();
        index.catch_up(&mut pool, &[x_pinned]);
        index.catch_up(&mut pool, &[y_pinned]);
        assert_eq!(index.originals(), &[y_pinned]);
        assert_matches_whole(&mut pool, &index, cond);
        // Another pool's IDs mean other terms.
        let mut other = ExprPool::new();
        let z = word_var(&mut other, "z");
        let one = other.word(U256::from(1));
        let z_pinned = other.eq(z, one).unwrap();
        index.catch_up(&mut other, &[z_pinned]);
        assert_eq!(index.originals(), &[z_pinned]);
    }

    #[test]
    fn appending_in_steps_matches_the_whole_path() {
        let mut pool = ExprPool::new();
        let vars: Vec<ExprId> = (0..4)
            .map(|i| word_var(&mut pool, &format!("v{i}")))
            .collect();
        let ten = pool.word(U256::from(10));
        let two = pool.word(U256::from(2));
        let a = pool
            .bin(ouroboros_expr::BinOp::Add, vars[0], vars[1])
            .unwrap();
        let b = pool
            .bin(ouroboros_expr::BinOp::Mul, vars[2], vars[3])
            .unwrap();
        let path = [
            pool.ult(a, ten).unwrap(),
            pool.ult(b, ten).unwrap(),
            pool.eq(vars[1], two).unwrap(),
            pool.ult(vars[3], a).unwrap(),
            pool.eq(vars[2], two).unwrap(),
        ];
        let cond = pool.ult(vars[0], b).unwrap();
        let mut index = PathIndex::default();
        for end in 0..=path.len() {
            index.catch_up(&mut pool, &path[..end]);
            assert_matches_whole(&mut pool, &index, cond);
        }
    }
}
