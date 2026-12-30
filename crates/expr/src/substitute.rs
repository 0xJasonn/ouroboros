//! Replacing variables in expressions, the order variables first appear in, and hashes of
//! expressions' structure: what a runner needs to compare states up to a renaming of their
//! variables, and to order them by content alone.

use std::hash::{Hash, Hasher};

use rustc_hash::{FxBuildHasher, FxHashMap, FxHasher};

use alloy_primitives::U256;

use crate::pool::Visited;
use crate::{ExprId, ExprPool, Node, Sort, SortError, VarId};

impl ExprPool {
    /// Every expression reachable from `roots` with each variable in `vars` replaced by its
    /// image, rebuilt through the folding constructors: the map from each reachable
    /// expression with a variable of `vars` below it to its image. Any other expression is
    /// its own image and may be missing from the map. Variables not in `vars` stay. Children
    /// have smaller IDs than their parents, so one pass in ascending ID order rebuilds each
    /// node after its children, without recursion.
    ///
    /// ```
    /// use alloy_primitives::U256;
    /// use ouroboros_expr::{BinOp, ExprPool, Node, Sort, Width};
    /// use rustc_hash::FxHashMap;
    ///
    /// let mut pool = ExprPool::new();
    /// let x = pool.var("x", Sort::BitVec(Width::WORD))?;
    /// let three = pool.word(U256::from(3));
    /// let sum = pool.bin(BinOp::Add, x, three)?;
    /// let &Node::Var(var) = pool.node(x) else { unreachable!("var builds a variable") };
    ///
    /// let images = pool.substitute(&[sum], &FxHashMap::from_iter([(var, three)]))?;
    /// assert_eq!(pool.const_value(images[&sum]), Some(U256::from(6)));
    /// # Ok::<(), ouroboros_expr::SortError>(())
    /// ```
    pub fn substitute(
        &mut self,
        roots: &[ExprId],
        vars: &FxHashMap<VarId, ExprId>,
    ) -> Result<FxHashMap<ExprId, ExprId>, SortError> {
        self.rebuilt(roots, vars, &FxHashMap::default())
    }

    /// [`ExprPool::substitute`] for whole subterms: each expression in `terms` is replaced
    /// by its image, wherever it appears.
    pub fn replace(
        &mut self,
        roots: &[ExprId],
        terms: &FxHashMap<ExprId, ExprId>,
    ) -> Result<FxHashMap<ExprId, ExprId>, SortError> {
        self.rebuilt(roots, &FxHashMap::default(), terms)
    }

    fn rebuilt(
        &mut self,
        roots: &[ExprId],
        vars: &FxHashMap<VarId, ExprId>,
        terms: &FxHashMap<ExprId, ExprId>,
    ) -> Result<FxHashMap<ExprId, ExprId>, SortError> {
        // Only a node with a substituted variable below it can change; when no whole
        // subterms are replaced, the walk skips the rest.
        let reachable = if terms.is_empty() {
            let mask = vars
                .keys()
                .fold(0, |mask, &var| mask | crate::pool::var_bit(var));
            self.reachable_meeting(roots, mask)
        } else {
            self.reachable_all(roots)
        };
        let mut image: FxHashMap<ExprId, ExprId> =
            FxHashMap::with_capacity_and_hasher(reachable.len(), FxBuildHasher);
        for id in reachable {
            if let Some(&replaced) = terms.get(&id) {
                image.insert(id, replaced);
                continue;
            }
            let mapped = |child: ExprId| image.get(&child).copied().unwrap_or(child);
            let rebuilt = if let &Node::Var(var) = self.node(id) {
                vars.get(&var).copied().unwrap_or(id)
            } else {
                self.with_children(id, mapped, Applications::Folded)?
            };
            image.insert(id, rebuilt);
        }
        Ok(image)
    }

    /// `id` rebuilt through the folding constructors with each child replaced by its image
    /// under `mapped`, a hash or precompile of constants computed or kept as `applications`
    /// says.
    pub(crate) fn with_children(
        &mut self,
        id: ExprId,
        mapped: impl Fn(ExprId) -> ExprId,
        applications: Applications,
    ) -> Result<ExprId, SortError> {
        Ok(match *self.node(id) {
            Node::Bool(_) | Node::Const { value: _, width: _ } | Node::Var(_) => id,
            Node::Not(a) => self.not(mapped(a))?,
            Node::And(a, b) => self.and(mapped(a), mapped(b))?,
            Node::Or(a, b) => self.or(mapped(a), mapped(b))?,
            Node::Ite(c, a, b) => self.ite(mapped(c), mapped(a), mapped(b))?,
            Node::Eq(a, b) => self.eq(mapped(a), mapped(b))?,
            Node::Ult(a, b) => self.ult(mapped(a), mapped(b))?,
            Node::Slt(a, b) => self.slt(mapped(a), mapped(b))?,
            Node::BvNot(a) => self.bv_not(mapped(a))?,
            Node::Clz(a) => self.clz(mapped(a))?,
            // The address of the account a create makes is one for every salt, so it is one here
            // too: a plain word in its place could be any account's address.
            Node::Bin(op, a, b) => match self.created_from(id).map(&mapped) {
                Some(hash) if self.is_symbolic_hash(hash) => self.created_address(hash)?,
                Some(_) | None => self.bin(op, mapped(a), mapped(b))?,
            },
            Node::AddMod(a, b, n) => self.addmod(mapped(a), mapped(b), mapped(n))?,
            Node::MulMod(a, b, n) => self.mulmod(mapped(a), mapped(b), mapped(n))?,
            Node::MulHigh(a, b) => self.mul_high(mapped(a), mapped(b))?,
            Node::MulDiv(a, b, d) => self.mul_div(mapped(a), mapped(b), mapped(d))?,
            Node::Concat(hi, lo) => self.concat(mapped(hi), mapped(lo))?,
            Node::Extract { hi, lo, arg } => self.extract(hi, lo, mapped(arg))?,
            Node::ZeroExtend { by, arg } => self.zero_extend(by, mapped(arg))?,
            Node::ConstArray { index, value } => self.const_array(index, mapped(value))?,
            Node::Select { array, index } => self.select(mapped(array), mapped(index))?,
            Node::Store {
                array,
                index,
                value,
            } => self.store(mapped(array), mapped(index), mapped(value))?,
            Node::Apply { fun, args } => {
                let args: Vec<ExprId> = self.args(args).iter().map(|&arg| mapped(arg)).collect();
                match applications {
                    Applications::Folded => self.apply_folded(fun, &args)?,
                    Applications::Kept => self.apply(fun, &args)?,
                }
            }
        })
    }

    /// The constant each variable is equated with by one of `constraints`, directly or under a
    /// zero extension.
    pub fn constant_vars(
        &mut self,
        constraints: &[ExprId],
    ) -> Result<FxHashMap<VarId, ExprId>, SortError> {
        let mut pins = FxHashMap::default();
        for &constraint in constraints {
            // `!(0 < v)` is `v == 0`, as a checked subtraction from zero leaves it.
            if let &Node::Not(inner) = self.node(constraint)
                && let &Node::Ult(zero, var) = self.node(inner)
                && self.const_value(zero) == Some(U256::ZERO)
                && let &Node::Var(var_id) = self.node(var)
            {
                pins.entry(var_id).or_insert(zero);
                continue;
            }
            let &Node::Eq(a, b) = self.node(constraint) else {
                continue;
            };
            for (constant, other) in [(a, b), (b, a)] {
                let Some(value) = self.const_value(constant) else {
                    continue;
                };
                let (var, width) = if let Node::Var(var) = *self.node(other) {
                    (var, None)
                } else if let Node::ZeroExtend { by: _, arg } = *self.node(other)
                    && let Node::Var(var) = *self.node(arg)
                {
                    (var, Some(arg))
                } else {
                    continue;
                };
                let pinned = match width {
                    None => constant,
                    Some(arg) => {
                        let Sort::BitVec(width) = self.sort(arg) else {
                            continue;
                        };
                        if value > width.mask() {
                            continue;
                        }
                        self.bv_const(value, width)?
                    }
                };
                pins.entry(var).or_insert(pinned);
            }
        }
        Ok(pins)
    }

    /// `conjuncts` and `terms` with each variable one of `conjuncts` equates with a
    /// constant ([`ExprPool::constant_vars`]) replaced by it, and the terms over it
    /// refolded: hashes of constant inputs become constants, so two reads that the
    /// substitution makes the same term are one, where a solver would otherwise compare
    /// them bit by bit. The conjuncts that became true are kept as they were, so a model
    /// still gives each such variable its value. Wherever every conjunct holds, each one
    /// and each term equals its image, so the conjuncts keep their models. `None` when no
    /// conjunct equates a variable with a constant.
    #[expect(
        clippy::type_complexity,
        reason = "the conjuncts' and the terms' images, in the order given"
    )]
    pub fn with_constants(
        &mut self,
        conjuncts: &[ExprId],
        terms: &[ExprId],
    ) -> Result<Option<(Vec<ExprId>, Vec<ExprId>)>, SortError> {
        let constants = self.constant_vars(conjuncts)?;
        if constants.is_empty() {
            return Ok(None);
        }
        let mut roots = conjuncts.to_vec();
        roots.extend_from_slice(terms);
        let image = self.substitute(&roots, &constants)?;
        let mapped = |id: ExprId| image.get(&id).copied().unwrap_or(id);
        let conjuncts = conjuncts
            .iter()
            .map(|&conjunct| {
                let replaced = mapped(conjunct);
                if self.bool_value(replaced) == Some(true) {
                    conjunct
                } else {
                    replaced
                }
            })
            .collect();
        let terms = terms.iter().map(|&term| mapped(term)).collect();
        Ok(Some((conjuncts, terms)))
    }

    /// The variables `roots` mention, in the order a depth-first walk meets them: the
    /// roots in turn, each node's children left to right, shared subterms once. The order
    /// depends only on the expressions' shape and the order of `roots`, never on variable
    /// IDs, except where it follows the order the constructors put a commutative node's
    /// operands in.
    pub fn vars_in_order(&self, roots: &[ExprId]) -> Vec<VarId> {
        let mut seen = Visited::take(self.len());
        let mut found = Visited::take(self.var_count());
        let mut order = Vec::new();
        let mut stack: Vec<ExprId> = roots.iter().rev().copied().collect();
        while let Some(id) = stack.pop() {
            if !seen.insert(id.index()) {
                continue;
            }
            let node = self.node(id);
            if let &Node::Var(var) = node
                && found.insert(var.index())
            {
                order.push(var);
            }
            // Pushed, then reversed in place, so the first child is visited first.
            let start = stack.len();
            self.for_each_child(id, |child| {
                if !seen.contains(child.index()) {
                    stack.push(child);
                }
            });
            if let Some(pushed) = stack.get_mut(start..) {
                pushed.reverse();
            }
        }
        order
    }

    /// A hash of each expression reachable from `roots`, by structure alone: the same from
    /// run to run whatever order the expressions were made in, since neither IDs nor
    /// variables' names go in, and a commutative node's two operands go in sorted by hash. A
    /// variable hashes as its sort, so expressions that differ only in which variables
    /// they hold can collide: fine for ordering, never for telling states apart. Children
    /// have smaller IDs than their parents, so one pass in ascending ID order hashes each
    /// node after its children, without recursion.
    pub fn structure_hashes(&self, roots: &[ExprId]) -> FxHashMap<ExprId, u64> {
        let mut hashes = FxHashMap::default();
        // One buffer for every node's children's hashes, which hash as a slice either way.
        let mut children = Vec::new();
        for id in self.reachable_all(roots) {
            let node = self.node(id);
            children.clear();
            self.for_each_child(id, |child| {
                children.push(hashes.get(&child).copied().unwrap_or(0));
            });
            let mut hasher = FxHasher::default();
            let commutative = match node {
                Node::Bool(value) => {
                    (0u8, value).hash(&mut hasher);
                    false
                }
                Node::Const { value, width } => {
                    (1u8, self.constant(*value), width).hash(&mut hasher);
                    false
                }
                Node::Var(var) => {
                    (2u8, self.var_sort(*var)).hash(&mut hasher);
                    false
                }
                Node::Not(_) => {
                    3u8.hash(&mut hasher);
                    false
                }
                Node::And(..) => {
                    4u8.hash(&mut hasher);
                    true
                }
                Node::Or(..) => {
                    5u8.hash(&mut hasher);
                    true
                }
                Node::Ite(..) => {
                    6u8.hash(&mut hasher);
                    false
                }
                Node::Eq(..) => {
                    7u8.hash(&mut hasher);
                    true
                }
                Node::Ult(..) => {
                    8u8.hash(&mut hasher);
                    false
                }
                Node::Slt(..) => {
                    9u8.hash(&mut hasher);
                    false
                }
                Node::BvNot(_) => {
                    10u8.hash(&mut hasher);
                    false
                }
                Node::Clz(_) => {
                    11u8.hash(&mut hasher);
                    false
                }
                Node::Bin(op, ..) => {
                    (12u8, op).hash(&mut hasher);
                    op.is_commutative()
                }
                Node::AddMod(..) => {
                    13u8.hash(&mut hasher);
                    true
                }
                Node::MulMod(..) => {
                    14u8.hash(&mut hasher);
                    true
                }
                Node::MulHigh(..) => {
                    22u8.hash(&mut hasher);
                    true
                }
                Node::MulDiv(..) => {
                    23u8.hash(&mut hasher);
                    true
                }
                Node::Concat(..) => {
                    15u8.hash(&mut hasher);
                    false
                }
                Node::Extract { hi, lo, arg: _ } => {
                    (16u8, hi, lo).hash(&mut hasher);
                    false
                }
                Node::ZeroExtend { by, arg: _ } => {
                    (17u8, by).hash(&mut hasher);
                    false
                }
                Node::ConstArray { index, value: _ } => {
                    (18u8, index).hash(&mut hasher);
                    false
                }
                Node::Select { .. } => {
                    19u8.hash(&mut hasher);
                    false
                }
                Node::Store { .. } => {
                    20u8.hash(&mut hasher);
                    false
                }
                Node::Apply { fun, args: _ } => {
                    (21u8, &self.fun(*fun).name).hash(&mut hasher);
                    false
                }
            };
            // The modulus or divisor that three of them take third stays last.
            if commutative && let Some(operands) = children.get_mut(..2) {
                operands.sort_unstable();
            }
            children.hash(&mut hasher);
            hashes.insert(id, hasher.finish());
        }
        hashes
    }
}

/// What [`ExprPool::with_children`] makes of a hash or precompile whose arguments are all
/// constants.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Applications {
    /// Its value: substituting constants reaches applications no constructor saw constant.
    Folded,
    /// The application: a final query states each known hash as the function's value at its
    /// input, and folding that pin would turn it into `true`.
    Kept,
}
