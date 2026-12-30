use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use alloy_primitives::U256;
use imbl::OrdMap;

use crate::{
    ExprId, ExprPool, FunId, Interpretation, Node, Sort, SortError, VarId, Width, crypto, evm,
    precompile,
};

/// A total array: `default` everywhere except `entries`. Entries equal to the default
/// are never stored, so equal arrays compare equal. `entries` shares structure between
/// clones, so evaluating a chain of n stores costs O(n log n), not O(n^2).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArrayValue {
    pub(crate) index: Width,
    pub(crate) value: Width,
    pub(crate) default: U256,
    pub(crate) entries: OrdMap<U256, U256>,
}

impl ArrayValue {
    pub fn constant(index: Width, value: Width, default: U256) -> Self {
        Self {
            index,
            value,
            default,
            entries: OrdMap::new(),
        }
    }

    pub fn get(&self, key: U256) -> U256 {
        self.entries.get(&key).copied().unwrap_or(self.default)
    }

    pub fn set(&mut self, key: U256, value: U256) {
        if value == self.default {
            self.entries.remove(&key);
        } else {
            self.entries.insert(key, value);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    Bool(bool),
    Bv { value: U256, width: Width },
    Array(ArrayValue),
}

impl Value {
    pub fn word(value: U256) -> Self {
        Self::Bv {
            value,
            width: Width::WORD,
        }
    }

    pub fn sort(&self) -> Sort {
        match self {
            Self::Bool(_) => Sort::Bool,
            Self::Bv { value: _, width } => Sort::BitVec(*width),
            Self::Array(array) => Sort::Array {
                index: array.index,
                value: array.value,
            },
        }
    }

    /// The value a model assigns to anything it leaves unconstrained.
    pub fn zero(sort: Sort) -> Self {
        match sort {
            Sort::Bool => Self::Bool(false),
            Sort::BitVec(width) => Self::Bv {
                value: U256::ZERO,
                width,
            },
            Sort::Array { index, value } => {
                Self::Array(ArrayValue::constant(index, value, U256::ZERO))
            }
        }
    }

    fn fits(&self) -> bool {
        match self {
            Self::Bool(_) => true,
            Self::Bv { value, width } => *value <= width.mask(),
            Self::Array(array) => {
                array.default <= array.value.mask()
                    && array
                        .entries
                        .iter()
                        .all(|(k, v)| *k <= array.index.mask() && *v <= array.value.mask())
            }
        }
    }

    fn as_bool(&self) -> bool {
        match self {
            Self::Bool(b) => *b,
            Self::Bv { value: _, width: _ } | Self::Array(_) => {
                unreachable!("constructors check sorts, so a Bool operand is a Bool")
            }
        }
    }

    fn as_bv(&self) -> U256 {
        match self {
            Self::Bv { value, width: _ } => *value,
            Self::Bool(_) | Self::Array(_) => {
                unreachable!("constructors check sorts, so a bitvector operand is a bitvector")
            }
        }
    }

    fn as_array(&self) -> &ArrayValue {
        match self {
            Self::Array(array) => array,
            Self::Bool(_) | Self::Bv { value: _, width: _ } => {
                unreachable!("constructors check sorts, so an array operand is an array")
            }
        }
    }
}

/// Concrete values for variables and functions. Anything not assigned evaluates to the zero of
/// its sort, except a function with a definition, which evaluates as the real one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Model {
    vars: BTreeMap<VarId, Value>,
    pub(crate) funs: BTreeMap<FunId, BTreeMap<Vec<Value>, Value>>,
}

impl Model {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn assign(&mut self, pool: &ExprPool, var: VarId, value: Value) -> Result<(), SortError> {
        let expected = pool.var_sort(var);
        check_value(expected, &value)?;
        self.vars.insert(var, value);
        Ok(())
    }

    /// Fixes `fun(args) = result`.
    pub fn define(
        &mut self,
        pool: &ExprPool,
        fun: FunId,
        args: Vec<Value>,
        result: Value,
    ) -> Result<(), SortError> {
        let decl = pool.fun(fun);
        if decl.domain.len() != args.len() {
            return Err(SortError::Arity {
                name: decl.name.clone(),
                expected: decl.domain.len(),
                found: args.len(),
            });
        }
        for (expected, arg) in decl.domain.iter().zip(&args) {
            check_value(*expected, arg)?;
        }
        check_value(decl.range, &result)?;
        self.funs.entry(fun).or_default().insert(args, result);
        Ok(())
    }

    pub fn var(&self, var: VarId) -> Option<&Value> {
        self.vars.get(&var)
    }

    /// Leaves `var` unassigned again, so it evaluates as zero and the model doesn't list it.
    pub fn unassign(&mut self, var: VarId) {
        self.vars.remove(&var);
    }

    /// Drops `fun`'s entry at `args`, so the model gives it no value there.
    pub fn undefine(&mut self, fun: FunId, args: &[Value]) {
        if let Some(table) = self.funs.get_mut(&fun) {
            table.remove(args);
            if table.is_empty() {
                self.funs.remove(&fun);
            }
        }
    }

    /// `fun`'s value at `args`, if this model gives it one.
    pub fn entry(&self, fun: FunId, args: &[Value]) -> Option<&Value> {
        self.funs.get(&fun)?.get(args)
    }

    /// This model with `other`'s values wherever `other` has one.
    pub fn overlay(&mut self, other: Self) {
        self.vars.extend(other.vars);
        for (fun, entries) in other.funs {
            self.funs.entry(fun).or_default().extend(entries);
        }
    }

    /// This model with every function that has a definition, Keccak, secp256k1's or a
    /// precompile's, evaluating as the real one, whatever values it fixed for them.
    pub fn with_real_functions(&self, pool: &ExprPool) -> Self {
        let mut model = self.clone();
        model
            .funs
            .retain(|&fun, _| pool.fun(fun).interpretation.is_none());
        model
    }
}

fn check_value(expected: Sort, value: &Value) -> Result<(), SortError> {
    let found = value.sort();
    if found != expected {
        return Err(SortError::Mismatch {
            left: expected,
            right: found,
        });
    }
    if value.fits() {
        return Ok(());
    }
    Err(match value {
        Value::Bv { value, width } => SortError::ConstTooWide {
            value: *value,
            width: *width,
        },
        Value::Bool(_) | Value::Array(_) => SortError::Expected {
            expected: "array entries that fit the array's widths",
            found,
        },
    })
}

/// The value of `root` under `model`. Walks the DAG in post-order, so every
/// shared subterm is evaluated once and nothing recurses.
pub fn eval(pool: &ExprPool, model: &Model, root: ExprId) -> Value {
    Evaluator::new(pool, model).eval(root)
}

/// Evaluates many roots under one model, keeping every value it computes, so subterms
/// the roots share (a long store chain read many times) are evaluated once in total.
pub struct Evaluator<'a> {
    pool: &'a ExprPool,
    model: &'a Model,
    values: Values,
}

/// The values of a pool's nodes under one model, kept from one evaluation to the next while
/// the pool grows, so a run that evaluates many roots under a model that doesn't change, as
/// the branch checker's enumeration does, computes each node once.
pub struct Values {
    memo: Memo,
}

/// Computed values by expression ID. An evaluator touches a few hundred of the pool's
/// nodes, so a slot per node, indexing a compact list of values, beats hashing: lookups
/// are an index, and nothing rehashes as values arrive. A slot table sized to the pool
/// costs time in proportion to the pool, so tables are reused: dropping a memo clears the
/// slots it filled and keeps the table for the thread's next evaluator.
struct Memo {
    table: Table,
}

struct Table {
    /// For each node of the pool, 0 if not computed, else 1 + its position in `values`.
    slots: Vec<u32>,
    values: Vec<(ExprId, Value)>,
    /// Positions in `values` that [`Values::forget`] freed, for the next inserts to reuse.
    free: Vec<u32>,
    /// The walk's work stack, kept with the table so evaluators after the first don't grow
    /// one.
    stack: Vec<(ExprId, bool)>,
}

/// Tables a thread keeps for its next evaluators. The branch checker nests up to three
/// evaluators (a check's own, then two in witness repair, or one reading back stage 2B's
/// model), and with one spare every nested evaluator zeroed a table sized to the whole
/// pool: 1.7% of Test116's instructions went to that memset.
const SPARE_TABLES: usize = 4;

// The largest tables a thread has used stay here after its pool is gone: 4 bytes per node
// each, 40 MB for a 10M-node pool. Cap what `Drop` keeps if one thread ever works through
// several huge pools in turn.
thread_local! {
    static SPARE: RefCell<Vec<Table>> = const { RefCell::new(Vec::new()) };
    static EVALUATED: Cell<u64> = const { Cell::new(0) };
}

/// How many nodes this thread's evaluators have held values for, counted when an evaluator's
/// values are dropped. A node computed again after [`Values::forget`] mostly counts once, so
/// this is a lower bound on the work. It is for a search that shares itself out by what each
/// part costs, some of which builds no expression, and mustn't depend on the clock.
pub fn evaluated() -> u64 {
    EVALUATED.get()
}

impl Memo {
    fn new(nodes: usize) -> Self {
        // The largest spare, so a nested evaluator doesn't regrow a small one.
        let spare = SPARE
            .try_with(|spare| {
                let mut spare = spare.borrow_mut();
                let largest =
                    (0..spare.len()).max_by_key(|&i| spare.get(i).map_or(0, |t| t.slots.len()))?;
                Some(spare.swap_remove(largest))
            })
            .ok()
            .flatten();
        let mut table = spare.unwrap_or(Table {
            slots: Vec::new(),
            values: Vec::new(),
            free: Vec::new(),
            stack: Vec::new(),
        });
        if table.slots.len() < nodes {
            table.slots.resize(nodes, 0);
        }
        Self { table }
    }

    /// Makes room for nodes the pool gained since.
    fn grow(&mut self, nodes: usize) {
        if self.table.slots.len() < nodes {
            self.table.slots.resize(nodes, 0);
        }
    }

    fn get(&self, id: ExprId) -> Option<&Value> {
        let slot = *self.table.slots.get(id.index())?;
        let position = usize::try_from(slot.checked_sub(1)?).ok()?;
        self.table.values.get(position).map(|(_, value)| value)
    }

    fn contains(&self, id: ExprId) -> bool {
        self.table
            .slots
            .get(id.index())
            .is_some_and(|&slot| slot != 0)
    }

    fn insert(&mut self, id: ExprId, value: Value) {
        let slot = if let Some(slot) = self.table.free.pop()
            && let Some(entry) = usize::try_from(slot - 1)
                .ok()
                .and_then(|position| self.table.values.get_mut(position))
        {
            *entry = (id, value);
            slot
        } else {
            self.table.values.push((id, value));
            #[expect(
                clippy::expect_used,
                reason = "values holds at most one entry per pool node, and IDs are u32"
            )]
            u32::try_from(self.table.values.len()).expect("fewer values than u32::MAX")
        };
        #[expect(
            clippy::indexing_slicing,
            reason = "slots has an entry for every node of the pool the evaluator borrows"
        )]
        {
            self.table.slots[id.index()] = slot;
        }
    }
}

impl Drop for Memo {
    fn drop(&mut self) {
        let mut table = std::mem::replace(
            &mut self.table,
            Table {
                slots: Vec::new(),
                values: Vec::new(),
                free: Vec::new(),
                stack: Vec::new(),
            },
        );
        for &(id, _) in &table.values {
            if let Some(slot) = table.slots.get_mut(id.index()) {
                *slot = 0;
            }
        }
        // At thread exit there is nobody left to read it.
        let _ = EVALUATED.try_with(|count| count.set(count.get() + table.values.len() as u64));
        table.values.clear();
        table.free.clear();
        // When the spares are full, keep the larger tables. After the thread's storage is
        // gone, at thread exit, the table is just freed.
        let _ = SPARE.try_with(|spare| {
            let mut spare = spare.borrow_mut();
            if spare.len() < SPARE_TABLES {
                spare.push(table);
            } else if let Some(smallest) = spare
                .iter_mut()
                .min_by_key(|kept| kept.slots.len())
                .filter(|kept| kept.slots.len() < table.slots.len())
            {
                *smallest = table;
            }
        });
    }
}

impl<'a> Evaluator<'a> {
    pub fn new(pool: &'a ExprPool, model: &'a Model) -> Self {
        let mut values = Values::new();
        values.memo.grow(pool.len());
        Self {
            pool,
            model,
            values,
        }
    }

    /// An evaluator that starts from `values`, computed under `model`.
    pub fn with_values(pool: &'a ExprPool, model: &'a Model, values: Values) -> Self {
        Self {
            pool,
            model,
            values,
        }
    }

    pub fn eval(&mut self, root: ExprId) -> Value {
        self.values.eval(self.pool, self.model, root)
    }

    /// The values computed so far, to carry to an evaluator for a model that differs only
    /// in variables whose nodes [`Values::forget`] drops.
    pub fn into_values(self) -> Values {
        self.values
    }
}

impl Default for Values {
    fn default() -> Self {
        Self::new()
    }
}

impl Values {
    pub fn new() -> Self {
        Self { memo: Memo::new(0) }
    }

    /// Drops the values of `ids`, the nodes that read a variable about to change.
    pub fn forget(&mut self, ids: &[ExprId]) {
        for id in ids {
            if let Some(slot) = self.memo.table.slots.get_mut(id.index())
                && *slot != 0
            {
                self.memo.table.free.push(*slot);
                *slot = 0;
            }
        }
    }

    /// Gives `id` the value `value`, so evaluations above it read that and never walk below
    /// it.
    pub fn pin(&mut self, pool: &ExprPool, id: ExprId, value: Value) {
        self.memo.grow(pool.len());
        self.forget(&[id]);
        self.memo.insert(id, value);
    }

    /// `root`'s value under `model`, which must be the model of every earlier call, but
    /// for variables whose nodes [`Values::forget`] dropped since.
    pub fn eval(&mut self, pool: &ExprPool, model: &Model, root: ExprId) -> Value {
        self.memo.grow(pool.len());
        // Post-order: a node is pushed to expand it, then again to compute it once its
        // children, pushed after it, have been computed.
        let mut stack = std::mem::take(&mut self.memo.table.stack);
        stack.push((root, false));
        while let Some((id, expanded)) = stack.pop() {
            if self.memo.contains(id) {
                continue;
            }
            if expanded {
                let value = step(pool, model, &self.memo, id);
                self.memo.insert(id, value);
            } else {
                stack.push((id, true));
                pool.for_each_child(id, |child| {
                    if !self.memo.contains(child) {
                        stack.push((child, false));
                    }
                });
            }
        }
        self.memo.table.stack = stack;
        #[expect(
            clippy::expect_used,
            reason = "the walk evaluated root if it wasn't memoized"
        )]
        self.memo.get(root).cloned().expect("root was evaluated")
    }
}

fn step(pool: &ExprPool, model: &Model, memo: &Memo, id: ExprId) -> Value {
    #[expect(
        clippy::expect_used,
        reason = "the walk computes every child before its parent"
    )]
    let get = |child: ExprId| memo.get(child).expect("child evaluated before parent");
    let bv = |child: ExprId| get(child).as_bv();
    let result_width = || match pool.sort(id) {
        Sort::BitVec(width) => width,
        Sort::Bool | Sort::Array { index: _, value: _ } => {
            unreachable!("only bitvector nodes ask for a result width")
        }
    };
    let operand_width = |child: ExprId| match pool.sort(child) {
        Sort::BitVec(width) => width,
        Sort::Bool | Sort::Array { index: _, value: _ } => {
            unreachable!("constructors check sorts, so a bitvector operand is a bitvector")
        }
    };
    let bits = |value: U256| Value::Bv {
        value,
        width: result_width(),
    };
    match pool.node(id) {
        Node::Bool(b) => Value::Bool(*b),
        Node::Const { value, width } => Value::Bv {
            value: pool.constant(*value),
            width: *width,
        },
        Node::Var(var) => model
            .var(*var)
            .cloned()
            .unwrap_or_else(|| Value::zero(pool.var_sort(*var))),
        Node::Not(a) => Value::Bool(!get(*a).as_bool()),
        Node::And(a, b) => Value::Bool(get(*a).as_bool() && get(*b).as_bool()),
        Node::Or(a, b) => Value::Bool(get(*a).as_bool() || get(*b).as_bool()),
        Node::Ite(c, t, e) => {
            if get(*c).as_bool() {
                get(*t).clone()
            } else {
                get(*e).clone()
            }
        }
        Node::Eq(a, b) => Value::Bool(get(*a) == get(*b)),
        Node::Ult(a, b) => Value::Bool(evm::ult(bv(*a), bv(*b))),
        Node::Slt(a, b) => Value::Bool(evm::slt(bv(*a), bv(*b), operand_width(*a))),
        Node::BvNot(a) => bits(evm::not(bv(*a), result_width())),
        Node::Clz(a) => bits(evm::clz(bv(*a))),
        Node::Bin(op, a, b) => bits(evm::bin(*op, bv(*a), bv(*b), result_width())),
        Node::AddMod(a, b, n) => bits(evm::addmod(bv(*a), bv(*b), bv(*n))),
        Node::MulMod(a, b, n) => bits(evm::mulmod(bv(*a), bv(*b), bv(*n))),
        Node::MulHigh(a, b) => bits(evm::mul_high(bv(*a), bv(*b))),
        Node::MulDiv(a, b, d) => bits(evm::mul_div(bv(*a), bv(*b), bv(*d))),
        Node::Concat(hi, lo) => bits(evm::concat(bv(*hi), bv(*lo), operand_width(*lo))),
        Node::Extract { hi, lo, arg } => bits(evm::extract(bv(*arg), *hi, *lo)),
        Node::ZeroExtend { by: _, arg } => bits(bv(*arg)),
        Node::ConstArray { index, value } => Value::Array(ArrayValue::constant(
            *index,
            operand_width(*value),
            bv(*value),
        )),
        Node::Select { array, index } => bits(get(*array).as_array().get(bv(*index))),
        Node::Store {
            array,
            index,
            value,
        } => {
            let mut stored = get(*array).as_array().clone();
            stored.set(bv(*index), bv(*value));
            Value::Array(stored)
        }
        Node::Apply { fun, args } => {
            let args: Vec<Value> = pool
                .args(*args)
                .iter()
                .map(|&arg| get(arg).clone())
                .collect();
            let assigned = model.funs.get(fun).and_then(|table| table.get(&args));
            match (assigned, pool.fun(*fun).interpretation) {
                (Some(value), _) => value.clone(),
                (None, Some(Interpretation::Keccak)) => Value::word(keccak(&args)),
                (None, Some(Interpretation::Precompile { address, part })) => {
                    Value::word(precompile::part(address, part, &bytes(&args)))
                }
                (None, Some(interpretation)) => crypto_value(interpretation, &args),
                (None, None) => Value::zero(pool.sort(id)),
            }
        }
    }
}

/// What a secp256k1 function returns for `args`, words; zero where the real one has no
/// value, for a key that isn't one.
fn crypto_value(interpretation: Interpretation, args: &[Value]) -> Value {
    let words: Vec<U256> = args
        .iter()
        .map(|arg| match arg {
            Value::Bv { value, width: _ } => *value,
            Value::Bool(_) | Value::Array(_) => U256::ZERO,
        })
        .collect();
    let at = |index: usize| words.get(index).copied().unwrap_or_default();
    let signed = || crypto::sign(at(0), at(1));
    let address = |value: U256| Value::Bv {
        value,
        width: Width::ADDRESS,
    };
    match interpretation {
        Interpretation::VmAddr => address(crypto::address(at(0)).unwrap_or_default()),
        Interpretation::SignV => Value::word(signed().map_or(U256::ZERO, |signed| signed.v)),
        Interpretation::SignR => Value::word(signed().map_or(U256::ZERO, |signed| signed.r)),
        Interpretation::SignS => Value::word(signed().map_or(U256::ZERO, |signed| signed.s)),
        Interpretation::EcRecover => address(crypto::recover(at(0), at(1), at(2), at(3))),
        Interpretation::Keccak => Value::word(keccak(args)),
        Interpretation::Precompile { address, part } => {
            Value::word(precompile::part(address, part, &bytes(args)))
        }
    }
}

/// Keccak-256 of the bitvector values' bytes, each most significant first.
fn keccak(args: &[Value]) -> U256 {
    U256::from_be_bytes(alloy_primitives::keccak256(bytes(args)).0)
}

/// The bitvector values' bytes, each most significant first.
fn bytes(args: &[Value]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for arg in args {
        let Value::Bv { value, width } = arg else {
            unreachable!("byte functions' arguments are bitvectors")
        };
        let len = usize::from(width.bits() / 8);
        let word = value.to_be_bytes::<32>();
        bytes.extend(word.iter().skip(32 - len));
    }
    bytes
}

const _: () = assert!(
    size_of::<Value>() == 64,
    "a value is 64 bytes, one per evaluated node"
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BinOp;

    fn spare_sizes() -> Vec<usize> {
        SPARE.with(|spare| spare.borrow().iter().map(|t| t.slots.len()).collect())
    }

    /// Evaluators alive at once each give their table back, so the next nested ones reuse
    /// them instead of zeroing a new table sized to the pool.
    #[test]
    fn nested_evaluators_reuse_their_tables() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let model = Model::new();
        SPARE.with(|spare| spare.borrow_mut().clear());
        {
            let mut first = Evaluator::new(&pool, &model);
            let mut second = Evaluator::new(&pool, &model);
            let mut third = Evaluator::new(&pool, &model);
            for evaluator in [&mut first, &mut second, &mut third] {
                evaluator.eval(x);
            }
        }
        assert_eq!(spare_sizes(), vec![pool.len(); 3]);
        {
            let _first = Evaluator::new(&pool, &model);
            let _second = Evaluator::new(&pool, &model);
            let _third = Evaluator::new(&pool, &model);
            assert_eq!(spare_sizes(), Vec::<usize>::new());
        }
        assert_eq!(spare_sizes().len(), 3);
    }

    /// Past the cap, a returned table replaces the smallest spare only if it is larger.
    #[test]
    fn full_spares_keep_the_largest_tables() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        SPARE.with(|spare| {
            let mut spare = spare.borrow_mut();
            spare.clear();
            for size in [1, 2, 3, 4] {
                spare.push(Table {
                    slots: vec![0; size],
                    values: Vec::new(),
                    free: Vec::new(),
                    stack: Vec::new(),
                });
            }
        });
        drop(Memo {
            table: Table {
                slots: vec![0; 10],
                values: Vec::new(),
                free: Vec::new(),
                stack: Vec::new(),
            },
        });
        let mut sizes = spare_sizes();
        sizes.sort_unstable();
        assert_eq!(sizes, vec![2, 3, 4, 10]);
        drop(Memo {
            table: Table {
                slots: vec![0; 1],
                values: Vec::new(),
                free: Vec::new(),
                stack: Vec::new(),
            },
        });
        let mut sizes = spare_sizes();
        sizes.sort_unstable();
        assert_eq!(sizes, vec![2, 3, 4, 10], "a smaller table is not kept");
        let model = Model::new();
        let mut evaluator = Evaluator::new(&pool, &model);
        evaluator.eval(x);
        let mut sizes = spare_sizes();
        sizes.sort_unstable();
        assert_eq!(
            sizes,
            vec![2, 3, 4],
            "a new evaluator takes the largest spare"
        );
        drop(evaluator);
        let mut sizes = spare_sizes();
        sizes.sort_unstable();
        assert_eq!(
            sizes,
            vec![2, 3, 4, 10],
            "the largest spare served it and came back"
        );
    }

    fn var_id(pool: &ExprPool, id: ExprId) -> VarId {
        let &Node::Var(var) = pool.node(id) else {
            panic!("a variable");
        };
        var
    }

    /// Values carried to a new model are computed again only where `forget` dropped them:
    /// the nodes that read `x` take its new value, and `y + 1`, kept, is not evaluated again,
    /// so it still holds the old model's value even though `y` changed too.
    #[test]
    fn a_forgotten_cone_is_computed_again_and_the_rest_is_kept() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let one = pool.word(U256::from(1u8));
        let x_plus = pool.bin(BinOp::Add, x, one).unwrap();
        let y_plus = pool.bin(BinOp::Add, y, one).unwrap();
        let (x_var, y_var) = (var_id(&pool, x), var_id(&pool, y));
        let mut model = Model::new();
        model
            .assign(&pool, x_var, Value::word(U256::from(1u8)))
            .unwrap();
        model
            .assign(&pool, y_var, Value::word(U256::from(5u8)))
            .unwrap();
        let mut values = Values::new();
        assert_eq!(
            values.eval(&pool, &model, x_plus),
            Value::word(U256::from(2u8))
        );
        assert_eq!(
            values.eval(&pool, &model, y_plus),
            Value::word(U256::from(6u8))
        );

        model
            .assign(&pool, x_var, Value::word(U256::from(10u8)))
            .unwrap();
        model
            .assign(&pool, y_var, Value::word(U256::from(50u8)))
            .unwrap();
        values.forget(&[x, x_plus]);
        assert_eq!(
            values.eval(&pool, &model, x_plus),
            Value::word(U256::from(11u8))
        );
        assert_eq!(
            values.eval(&pool, &model, y_plus),
            Value::word(U256::from(6u8))
        );
    }
}
