//! Word-level XOR reasoning: Gaussian elimination over GF(2) on a query's equalities and
//! disequalities between XORs of terms.
//!
//! A relation `t1 ^ ~t2 ^ c == d` is affine over GF(2)^width, and its coefficients are the
//! same at every bit position: only the constant differs. So one elimination over a matrix
//! of 0/1 coefficients, with a whole word as each row's right-hand side, decides all the
//! bit positions at once. Bitwuzla bit-blasts these into parity clauses and searches
//! (22 ms of CaDiCaL on an 8-relation chain), while eliminating 8 rows took about 80 ns
//! in a stand-alone benchmark.
//!
//! [`solve`] is stateless and only reads the pool. Rows are the query's `Eq` and
//! `Not(Eq)` whose sides have an XOR or a NOT at the top, split through XOR, NOT and
//! constants, then any other equality or disequality over the same columns only; every
//! other term is an opaque column, matched by its ID, which hash-consing makes exact.
//! Other conjuncts are not rows: dropping them only weakens the system, so an Unsat still
//! holds, and a model is evaluated on them all. Equalities form the basis; disequalities
//! are reduced by it but never added, since a disequality is not a linear constraint.
//!
//! Unsat is returned only after an independent certificate: the original relations the
//! contradiction combines, flattened again from the pool, must cancel every term and leave
//! a contradictory constant. A model is returned only after it holds on the whole query
//! with the real hash functions.

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, VarId, Width};
use smallvec::SmallVec;

use crate::repair::flatten;

/// Work for one query, in node visits and row operations. The fixture's 8-relation chain
/// takes about 70: 32 visits to extract it, 7 row operations, 32 visits to check the
/// certificate.
pub const WORK: u32 = 4_096;

/// Columns and relations are bits of a `u64`.
const MAX_BITS: usize = 64;

/// The measured systems have at most 8 rows and 8 columns, so inline storage of 8 holds
/// them without allocating.
type Inline<T> = SmallVec<[T; 8]>;

/// A row's right-hand side as plain words, so a row operation is four word XORs.
type Rhs = [u64; 4];

/// A row's column bits, right-hand side and source relations.
type Row = (u64, Rhs, u64);

#[derive(Clone, Debug)]
pub enum Solved {
    /// The relations contradict each other, by a checked certificate.
    Unsat,
    /// The model satisfies every conjunct it was checked on.
    Sat(Model),
    NotApplicable(Skip),
}

/// Why [`solve`] decided nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Skip {
    /// The query lacks an XOR equality and a second XOR relation sharing a term with it:
    /// a single relation is decided by folding, the witness or the closure.
    Guard,
    /// More than 64 columns or relations.
    TooWide,
    /// The work ran out.
    Budget,
    /// The certificate didn't check. Elimination combines rows correctly, so this would be
    /// a bug in it, caught before it became a wrong Unsat.
    Certificate,
    /// No model built from the witness held on the whole query: an opaque term had to
    /// take a value, or a conjunct outside the system broke.
    Model,
}

/// [`solve_within`] with [`WORK`].
pub fn solve(
    pool: &ExprPool,
    relations: &[ExprId],
    whole: &[&[ExprId]],
    witness: &Model,
) -> Solved {
    solve_within(pool, relations, whole, witness, WORK)
}

/// Decides the XOR relations among the conjuncts `relations` (top-level `And`s are split):
/// Unsat if they contradict, or a model, starting from `witness`, under which every
/// conjunct of `whole` holds. `whole` must contain `relations`' conjuncts, or a model may
/// break them.
pub fn solve_within(
    pool: &ExprPool,
    relations: &[ExprId],
    whole: &[&[ExprId]],
    witness: &Model,
    work: u32,
) -> Solved {
    let mut work = Work(work);
    match run(pool, relations, whole, witness, &mut work) {
        Ok(solved) => solved,
        Err(skip) => Solved::NotApplicable(skip),
    }
}

struct Work(u32);

impl Work {
    fn spend(&mut self) -> Result<(), Skip> {
        self.0 = self.0.checked_sub(1).ok_or(Skip::Budget)?;
        Ok(())
    }
}

/// `sides.0 == sides.1` if `equal`, else `sides.0 != sides.1`.
struct Relation {
    sides: (ExprId, ExprId),
    equal: bool,
    width: Width,
    /// Whether a side has an XOR or a NOT at the top.
    xor: bool,
}

/// The bitvector equality or disequality `conjunct` states.
fn relation(pool: &ExprPool, conjunct: ExprId) -> Option<Relation> {
    let (eq, equal) = if let &Node::Not(inner) = pool.node(conjunct) {
        (inner, false)
    } else {
        (conjunct, true)
    };
    let &Node::Eq(a, b) = pool.node(eq) else {
        return None;
    };
    let Sort::BitVec(width) = pool.sort(a) else {
        return None;
    };
    let xor = |id| matches!(pool.node(id), Node::Bin(BinOp::Xor, _, _) | Node::BvNot(_));
    Some(Relation {
        sides: (a, b),
        equal,
        width,
        xor: xor(a) || xor(b),
    })
}

/// Toggles the opaque terms of `sides` in `atoms` and returns their constants XORed:
/// the relation says the atoms XOR to that constant. Shared subterms are visited once per
/// occurrence, since `t ^ t` must cancel.
fn terms(
    pool: &ExprPool,
    sides: (ExprId, ExprId),
    mask: U256,
    work: &mut Work,
    atoms: &mut Inline<ExprId>,
) -> Result<U256, Skip> {
    let mut constant = U256::ZERO;
    let mut stack: SmallVec<[ExprId; 16]> = SmallVec::new();
    stack.extend([sides.1, sides.0]);
    while let Some(id) = stack.pop() {
        work.spend()?;
        match *pool.node(id) {
            Node::Bin(BinOp::Xor, a, b) => stack.extend([b, a]),
            Node::BvNot(a) => {
                constant ^= mask;
                stack.push(a);
            }
            Node::Const { value, width: _ } => constant ^= pool.constant(value),
            Node::Bool(_)
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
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
            | Node::Apply { fun: _, args: _ } => {
                if let Some(at) = atoms.iter().position(|&atom| atom == id) {
                    atoms.remove(at);
                } else {
                    atoms.push(id);
                }
            }
        }
    }
    Ok(constant)
}

/// The columns, numbered by first appearance: variables from bit 0 up and opaque terms
/// from bit 63 down. The pivot is a row's lowest bit, so variables become pivots and
/// opaque terms, which only evaluation can give values, stay free.
#[derive(Default)]
struct Columns {
    vars: Inline<(ExprId, VarId)>,
    opaque: Inline<ExprId>,
}

impl Columns {
    /// `atom`'s column, if it has one.
    fn find(&self, atom: ExprId) -> Option<u64> {
        if let Some(index) = self.vars.iter().position(|&(id, _)| id == atom) {
            return Some(1 << index);
        }
        let index = self.opaque.iter().position(|&id| id == atom)?;
        Some(1 << (MAX_BITS - 1 - index))
    }

    fn bit(&mut self, pool: &ExprPool, atom: ExprId) -> Result<u64, Skip> {
        let full = self.vars.len() + self.opaque.len() >= MAX_BITS;
        if let &Node::Var(var) = pool.node(atom) {
            let index = match self.vars.iter().position(|&(id, _)| id == atom) {
                Some(index) => index,
                None if full => return Err(Skip::TooWide),
                None => {
                    self.vars.push((atom, var));
                    self.vars.len() - 1
                }
            };
            Ok(1 << index)
        } else {
            let index = match self.opaque.iter().position(|&id| id == atom) {
                Some(index) => index,
                None if full => return Err(Skip::TooWide),
                None => {
                    self.opaque.push(atom);
                    self.opaque.len() - 1
                }
            };
            Ok(1 << (MAX_BITS - 1 - index))
        }
    }
}

/// Rows as structure of arrays: column bits, right-hand side, and the original relations
/// the row combines, which is the Unsat certificate.
#[derive(Default)]
struct Rows {
    cols: Inline<u64>,
    rhs: Inline<Rhs>,
    src: Inline<u64>,
}

impl Rows {
    fn push(&mut self, (cols, rhs, src): Row) {
        self.cols.push(cols);
        self.rhs.push(rhs);
        self.src.push(src);
    }

    fn iter(&self) -> impl DoubleEndedIterator<Item = (u64, &Rhs, u64)> {
        self.cols
            .iter()
            .zip(&self.rhs)
            .zip(&self.src)
            .map(|((&cols, rhs), &src)| (cols, rhs, src))
    }

    /// `row` with every pivot of these rows cleared. Each basis row was reduced by the
    /// earlier ones, so it holds no earlier pivot, and one pass in insertion order clears
    /// them all.
    fn reduce(&self, mut row: Row, work: &mut Work) -> Result<Row, Skip> {
        for (cols, rhs, src) in self.iter() {
            if row.0 & lowest(cols) != 0 {
                work.spend()?;
                row.0 ^= cols;
                xor(&mut row.1, rhs);
                row.2 ^= src;
            }
        }
        Ok(row)
    }
}

fn lowest(bits: u64) -> u64 {
    bits.isolate_lowest_one()
}

fn xor(into: &mut Rhs, other: &Rhs) {
    for (word, other) in into.iter_mut().zip(other) {
        *word ^= other;
    }
}

fn is_zero(rhs: &Rhs) -> bool {
    rhs.iter().all(|&word| word == 0)
}

fn run(
    pool: &ExprPool,
    relations: &[ExprId],
    whole: &[&[ExprId]],
    witness: &Model,
    work: &mut Work,
) -> Result<Solved, Skip> {
    let conjuncts = flatten(pool, relations);
    let mut found: Inline<Relation> = conjuncts
        .iter()
        .filter_map(|&conjunct| relation(pool, conjunct))
        .filter(|relation| relation.xor)
        .collect();
    let Some(width) = found
        .iter()
        .find(|relation| relation.equal)
        .map(|relation| relation.width)
    else {
        return Err(Skip::Guard);
    };
    // Relations of another width share no term with these; leaving them out only weakens
    // the system.
    found.retain(|relation| relation.width == width);
    if found.len() < 2 {
        return Err(Skip::Guard);
    }
    if found.len() > MAX_BITS {
        return Err(Skip::TooWide);
    }
    let mask = width.mask();
    let mut columns = Columns::default();
    let mut rows = Rows::default();
    let mut atoms = Inline::new();
    for (i, relation) in found.iter().enumerate() {
        atoms.clear();
        let constant = terms(pool, relation.sides, mask, work, &mut atoms)?;
        let mut cols = 0;
        for &atom in &atoms {
            cols |= columns.bit(pool, atom)?;
        }
        rows.push((cols, *constant.as_limbs(), 1 << i));
    }
    let shares = found
        .iter()
        .zip(&rows.cols)
        .enumerate()
        .any(|(i, (e, &a))| {
            e.equal && (rows.cols.iter().enumerate()).any(|(j, &b)| i != j && a & b != 0)
        });
    if !shares {
        return Err(Skip::Guard);
    }
    // Other relations over the system's columns only, such as `x == y` or `x != 0`, join
    // it: the model then keeps them, and a contradiction may need them. One with a term of
    // its own would only add a column that evaluation has to fix.
    for conjunct in &conjuncts {
        let Some(relation) = relation(pool, *conjunct) else {
            continue;
        };
        if relation.xor || relation.width != width || found.len() == MAX_BITS {
            continue;
        }
        atoms.clear();
        let constant = terms(pool, relation.sides, mask, work, &mut atoms)?;
        let Some(cols) = atoms
            .iter()
            .map(|&atom| columns.find(atom))
            .try_fold(0, |cols, bit| bit.map(|bit| cols | bit))
        else {
            continue;
        };
        rows.push((cols, *constant.as_limbs(), 1 << found.len()));
        found.push(relation);
    }
    let mut basis = Rows::default();
    for (relation, (cols, rhs, src)) in found.iter().zip(rows.iter()) {
        if !relation.equal {
            continue;
        }
        let reduced = basis.reduce((cols, *rhs, src), work)?;
        if reduced.0 != 0 {
            basis.push(reduced);
        } else if !is_zero(&reduced.1) {
            return certified(pool, &found, reduced.2, mask, work);
        }
    }
    let mut residuals = Rows::default();
    for (relation, (cols, rhs, src)) in found.iter().zip(rows.iter()) {
        if relation.equal {
            continue;
        }
        let reduced = basis.reduce((cols, *rhs, src), work)?;
        if reduced.0 != 0 {
            residuals.push(reduced);
        } else if is_zero(&reduced.1) {
            return certified(pool, &found, reduced.2, mask, work);
        }
        // Otherwise it reduced to `0 != c` with `c` nonzero, which always holds.
    }
    let model = model(pool, &columns, &basis, &residuals, width, witness, work)?;
    let holds = {
        let mut evaluator = Evaluator::new(pool, &model);
        whole
            .iter()
            .flat_map(|conjuncts| conjuncts.iter())
            .all(|&conjunct| evaluator.eval(conjunct) == Value::Bool(true))
    };
    if holds {
        Ok(Solved::Sat(model))
    } else {
        Err(Skip::Model)
    }
}

/// Unsat if the relations `sources` names, flattened again from the pool, cancel every
/// term and leave a contradiction: equalities whose constants XOR to nonzero, or one
/// disequality and equalities whose constants XOR to zero (they imply the equality it
/// forbids). This uses neither the rows nor any independence between terms.
fn certified(
    pool: &ExprPool,
    found: &[Relation],
    sources: u64,
    mask: U256,
    work: &mut Work,
) -> Result<Solved, Skip> {
    if check_certificate(pool, found, sources, mask, work)? {
        Ok(Solved::Unsat)
    } else {
        Err(Skip::Certificate)
    }
}

fn check_certificate(
    pool: &ExprPool,
    found: &[Relation],
    sources: u64,
    mask: U256,
    work: &mut Work,
) -> Result<bool, Skip> {
    let mut atoms = Inline::new();
    let mut constant = U256::ZERO;
    let mut disequalities = 0usize;
    for (i, relation) in found.iter().enumerate() {
        if (sources >> i) & 1 == 0 {
            continue;
        }
        constant ^= terms(pool, relation.sides, mask, work, &mut atoms)?;
        disequalities += usize::from(!relation.equal);
    }
    let contradicts = match disequalities {
        0 => !constant.is_zero(),
        1 => constant.is_zero(),
        _ => false,
    };
    Ok(sources != 0 && atoms.is_empty() && contradicts)
}

/// Values for the variable columns: free ones keep the witness's value, so conjuncts
/// outside the system that the witness satisfied still hold where they don't involve the
/// changed variables; each disequality the witness breaks moves one of its variables to
/// the first of `k + 1` candidates that keeps every disequality on that variable true;
/// then pivots are set by back substitution. Opaque columns keep their value under the
/// witness.
fn model(
    pool: &ExprPool,
    columns: &Columns,
    basis: &Rows,
    residuals: &Rows,
    width: Width,
    witness: &Model,
    work: &mut Work,
) -> Result<Model, Skip> {
    let mut model = witness.with_real_functions(pool);
    let mut vars: Inline<U256> = columns
        .vars
        .iter()
        .map(|&(_, var)| {
            if let Some(&Value::Bv { value, width: _ }) = witness.var(var) {
                value
            } else {
                U256::ZERO
            }
        })
        .collect();
    let opaque: Inline<U256> = {
        let mut evaluator = Evaluator::new(pool, &model);
        columns
            .opaque
            .iter()
            .map(|&id| match evaluator.eval(id) {
                Value::Bv { value, width: _ } => value,
                Value::Bool(_) | Value::Array(_) => U256::ZERO,
            })
            .collect()
    };
    let value = |vars: &[U256], bit: u32| -> U256 {
        let bit = usize::try_from(bit).unwrap_or(MAX_BITS);
        if bit < vars.len() {
            vars.get(bit).copied().unwrap_or_default()
        } else {
            opaque.get(MAX_BITS - 1 - bit).copied().unwrap_or_default()
        }
    };
    let sum = |vars: &[U256], mut cols: u64| -> U256 {
        let mut total = U256::ZERO;
        while cols != 0 {
            total ^= value(vars, cols.trailing_zeros());
            cols &= cols - 1;
        }
        total
    };
    let rhs = |rhs: &Rhs| U256::from_limbs(*rhs);
    let mask = width.mask();
    let tries = residuals.cols.len() + 1;
    for (cols, wanted, _) in residuals.iter() {
        if sum(&vars, cols) != rhs(wanted) {
            continue;
        }
        let bit = cols.trailing_zeros();
        let index = usize::try_from(bit).unwrap_or(MAX_BITS);
        let Some(&current) = vars.get(index) else {
            // Only opaque terms are left free in it.
            return Err(Skip::Model);
        };
        let on_var = 1u64 << bit;
        let mut fixed = false;
        for step in 1..=tries {
            let candidate = current ^ U256::from(step);
            if candidate > mask {
                continue;
            }
            work.spend()?;
            if let Some(slot) = vars.get_mut(index) {
                *slot = candidate;
            }
            let holds = residuals
                .iter()
                .filter(|&(cols, _, _)| cols & on_var != 0)
                .all(|(cols, wanted, _)| sum(&vars, cols) != rhs(wanted));
            if holds {
                fixed = true;
                break;
            }
        }
        if !fixed {
            return Err(Skip::Model);
        }
    }
    // Each basis row holds only later rows' pivots besides its own, so backwards each
    // pivot's other columns are known.
    for (cols, wanted, _) in basis.iter().rev() {
        work.spend()?;
        let pivot = lowest(cols);
        let solved = rhs(wanted) ^ sum(&vars, cols & !pivot);
        let index = usize::try_from(pivot.trailing_zeros()).unwrap_or(MAX_BITS);
        if let Some(slot) = vars.get_mut(index) {
            *slot = solved;
        } else if solved != value(&vars, pivot.trailing_zeros()) {
            // An opaque term would have to take a value evaluation doesn't give it.
            return Err(Skip::Model);
        }
    }
    for (&(_, var), &value) in columns.vars.iter().zip(&vars) {
        model
            .assign(pool, var, Value::Bv { value, width })
            .map_err(|_| Skip::Model)?;
    }
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word_var(pool: &mut ExprPool, name: &str) -> ExprId {
        pool.var(name, Sort::BitVec(Width::WORD)).unwrap()
    }

    fn xor_eq(pool: &mut ExprPool, a: ExprId, b: ExprId, k: u64) -> ExprId {
        let x = pool.bin(BinOp::Xor, a, b).unwrap();
        let k = pool.word(U256::from(k));
        pool.eq(x, k).unwrap()
    }

    fn relations(pool: &ExprPool, conjuncts: &[ExprId]) -> Vec<Relation> {
        conjuncts
            .iter()
            .map(|&conjunct| relation(pool, conjunct).unwrap())
            .collect()
    }

    /// `x ^ y == 1` and `x ^ y == 2` contradict; the certificate takes both or neither.
    #[test]
    fn the_certificate_rejects_a_combination_that_does_not_cancel() {
        let mut pool = ExprPool::new();
        let (x, y, z) = (
            word_var(&mut pool, "x"),
            word_var(&mut pool, "y"),
            word_var(&mut pool, "z"),
        );
        let one = xor_eq(&mut pool, x, y, 1);
        let two = xor_eq(&mut pool, x, y, 2);
        let other = xor_eq(&mut pool, y, z, 3);
        let found = relations(&pool, &[one, two, other]);
        let mask = Width::WORD.mask();
        let mut work = Work(WORK);
        let mut check = |sources| check_certificate(&pool, &found, sources, mask, &mut work);
        assert_eq!(check(0b011), Ok(true));
        // Terms left over: `x ^ y` alone, or `x ^ z` from the first and third.
        assert_eq!(check(0b001), Ok(false));
        assert_eq!(check(0b101), Ok(false));
        // Nothing combined proves nothing.
        assert_eq!(check(0), Ok(false));
    }

    /// Two equal equalities cancel, but their constants XOR to zero: no contradiction.
    #[test]
    fn the_certificate_rejects_constants_that_agree() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let plain = xor_eq(&mut pool, x, y, 5);
        let five = pool.word(U256::from(5u8));
        let flipped = pool.bin(BinOp::Xor, y, x).unwrap();
        // `y ^ x` is hash-consed to `x ^ y`, so state the second through NOT twice.
        let not = pool.bv_not(flipped).unwrap();
        let not_five = pool.bv_not(five).unwrap();
        let negated = pool.eq(not, not_five).unwrap();
        let found = relations(&pool, &[plain, negated]);
        let mut work = Work(WORK);
        assert_eq!(
            check_certificate(&pool, &found, 0b11, Width::WORD.mask(), &mut work),
            Ok(false)
        );
    }

    /// A disequality certificate needs exactly one disequality.
    #[test]
    fn the_certificate_rejects_two_disequalities() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let equal = xor_eq(&mut pool, x, y, 5);
        let differs = pool.not(equal).unwrap();
        let five = pool.word(U256::from(5u8));
        let sum = pool.bin(BinOp::Xor, x, y).unwrap();
        let not = pool.bv_not(sum).unwrap();
        let not_five = pool.bv_not(five).unwrap();
        let negated = pool.eq(not, not_five).unwrap();
        let negated_differs = pool.not(negated).unwrap();
        let found = relations(&pool, &[differs, negated_differs]);
        let mut work = Work(WORK);
        assert_eq!(
            check_certificate(&pool, &found, 0b11, Width::WORD.mask(), &mut work),
            Ok(false)
        );
        assert_eq!(
            check_certificate(&pool, &found, 0b01, Width::WORD.mask(), &mut work),
            Ok(false)
        );
    }

    /// `x ^ y != 5` contradicts `x ^ y == 5` but not `x ^ y == 3`: one disequality needs
    /// the equalities' constants to cancel its own.
    #[test]
    fn a_disequality_contradicts_only_the_constant_it_forbids() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let three = xor_eq(&mut pool, x, y, 3);
        let five = xor_eq(&mut pool, x, y, 5);
        let not_five = pool.not(five).unwrap();
        let found = relations(&pool, &[three, five, not_five]);
        let mut work = Work(WORK);
        let mut check =
            |sources| check_certificate(&pool, &found, sources, Width::WORD.mask(), &mut work);
        assert_eq!(check(0b110), Ok(true));
        assert_eq!(check(0b101), Ok(false));
    }

    /// Unsat comes only through the certificate: sources that leave a term are refused.
    #[test]
    fn unsat_without_a_certificate_is_refused() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let one = xor_eq(&mut pool, x, y, 1);
        let two = xor_eq(&mut pool, x, y, 2);
        let found = relations(&pool, &[one, two]);
        let mask = Width::WORD.mask();
        let mut work = Work(WORK);
        assert!(matches!(
            certified(&pool, &found, 0b11, mask, &mut work),
            Ok(Solved::Unsat)
        ));
        assert!(matches!(
            certified(&pool, &found, 0b01, mask, &mut work),
            Err(Skip::Certificate)
        ));
    }

    /// The certificate spends work like extraction does, so a tiny budget stops it.
    #[test]
    fn the_certificate_check_runs_out_of_work() {
        let mut pool = ExprPool::new();
        let (x, y) = (word_var(&mut pool, "x"), word_var(&mut pool, "y"));
        let one = xor_eq(&mut pool, x, y, 1);
        let two = xor_eq(&mut pool, x, y, 2);
        let found = relations(&pool, &[one, two]);
        let mut work = Work(1);
        assert_eq!(
            check_certificate(&pool, &found, 0b11, Width::WORD.mask(), &mut work),
            Err(Skip::Budget)
        );
    }
}
