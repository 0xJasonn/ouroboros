//! The integer translation of a query's bitvector terms, shared by the back ends that solve it.
//!
//! Words are integer variables in `[0, 2^w)`. Where wrapping can happen, sums and products get
//! a carry variable (`s = a + b − 2^w·k`), so the encoding stays exact; constant divisions,
//! shifts, masks and extracts are `x = d·q + r` with `0 ≤ r < d`. Products and quotients of two
//! unknowns become variables the back end relates to their factors, and operations with no
//! linear form become fresh values, which only drops information. So `Unsat` holds for the real
//! query, while a model is one of the translation until its words satisfy every conjunct by
//! evaluation.
//!
//! The translation talks to its back end through [`Backend`], in the order it builds the
//! encoding: `ouroboros_arith::Solver` today (stage 2B, [`crate::lift`]).

use std::collections::BTreeMap;
use std::rc::Rc;

use alloy_primitives::U256;
use ouroboros_arith::{Constraint, Lit, Rat, Rel, Solver};
use ouroboros_expr::{
    ArrayValue, BinOp, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, VarId,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::Bounds;

/// Shift amounts with at most this many possible values become a case per value.
const SHIFT_VALUES: usize = 64;

/// Divisions by a variable whose ordered pairs get monotonicity axioms; each pair is checked
/// against every model that gets a product wrong, so they are capped.
const PAIRED_DIVISIONS: usize = 16;

/// Ordered pairs of products sharing a factor that get monotonicity axioms (see
/// [`Lifter::pair_products`]); quadratic in the products, so capped.
const PAIRED_PRODUCTS: usize = 64;

/// Runs of ones a constant mask may have for `&`, `|` and `^` to be lifted exactly; each costs
/// up to two remainders. Masks with more keep the bounds.
const MASK_RUNS: usize = 8;

/// What the translation needs from a solver: variables, literals for linear constraints, clauses,
/// and the facts about products it can't state linearly.
pub(crate) trait Backend {
    /// Products of two unknowns kept exact per query; later ones stay free variables with bounds.
    /// An exponent by a large constant expands into hundreds of word products, and refining that
    /// many costs minutes before any work limit is reached.
    const PRODUCTS: usize;

    /// A fresh variable, integral when `integer` is set.
    fn new_var(&mut self, integer: bool) -> usize;

    /// A fresh literal with no meaning yet.
    fn new_lit(&mut self) -> Lit;

    /// A literal equivalent to the constraint `c`.
    fn atom(&mut self, c: &Constraint) -> Lit;

    fn add_clause(&mut self, lits: &[Lit]);

    /// `p = x·y`.
    /// `x rel constant` as a literal.
    fn bound(&mut self, x: usize, rel: Rel, constant: Rat) -> Lit {
        self.atom(&Constraint {
            terms: vec![(x, Rat::ONE)],
            rel,
            constant,
        })
    }

    fn product(&mut self, p: usize, x: usize, y: usize);

    /// A valid clause of constraints, for the back end to add when a model breaks it.
    fn axiom(&mut self, clause: Vec<Constraint>);

    /// A valid identity `Σ terms + constant = 0`, for the back end to add when a model breaks it.
    fn identity(&mut self, terms: Vec<(usize, Rat)>, constant: Rat);

    /// The literal's value in the back end's model, if it has one there.
    fn value(&self, lit: Lit) -> Option<bool>;
}

impl Backend for Solver {
    const PRODUCTS: usize = 64;

    fn new_var(&mut self, integer: bool) -> usize {
        Solver::new_var(self, integer)
    }

    fn new_lit(&mut self) -> Lit {
        Solver::new_lit(self)
    }

    fn atom(&mut self, c: &Constraint) -> Lit {
        Solver::atom(self, c)
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        Solver::add_clause(self, lits);
    }

    fn bound(&mut self, x: usize, rel: Rel, constant: Rat) -> Lit {
        Solver::bound(self, x, rel, constant)
    }

    fn product(&mut self, p: usize, x: usize, y: usize) {
        Solver::product(self, p, x, y);
    }

    fn axiom(&mut self, clause: Vec<Constraint>) {
        Solver::axiom(self, clause);
    }

    fn identity(&mut self, terms: Vec<(usize, Rat)>, constant: Rat) {
        Solver::identity(self, terms, constant);
    }

    fn value(&self, lit: Lit) -> Option<bool> {
        Solver::value(self, lit)
    }
}

/// `Σ coefficient·x + constant` over solver variables, with the terms sorted by variable, one
/// per variable, and no zero coefficients: so sums merge in one pass and compare as they are.
#[derive(Clone, Debug)]
pub(crate) struct Lin {
    terms: Vec<(usize, Rat)>,
    constant: Rat,
}

impl Lin {
    fn constant(c: Rat) -> Lin {
        Lin {
            terms: Vec::new(),
            constant: c,
        }
    }

    fn var(x: usize) -> Lin {
        Lin {
            terms: vec![(x, Rat::ONE)],
            constant: Rat::ZERO,
        }
    }

    /// Like terms merged: `t + t` over a sum of `n` terms has `n`, not `2n`, so a chain of
    /// such additions stays as long as its variables (hevm PR #1151's 32 levels of `t + t`).
    fn plus(&self, other: &Lin) -> Lin {
        self.plus_scaled(other, &Rat::ONE)
    }

    fn scaled(&self, k: &Rat) -> Lin {
        if k.is_zero() {
            return Lin::constant(Rat::ZERO);
        }
        Lin {
            terms: self.terms.iter().map(|(x, a)| (*x, a * k)).collect(),
            constant: &self.constant * k,
        }
    }

    fn minus(&self, other: &Lin) -> Lin {
        self.plus_scaled(other, &-&Rat::ONE)
    }

    /// `self + k·other` by one merge of the two sorted term lists.
    fn plus_scaled(&self, other: &Lin, k: &Rat) -> Lin {
        debug_assert!(
            self.is_merged() && other.is_merged(),
            "a Lin's terms must be merged"
        );
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let mut left = self.terms.iter().peekable();
        let mut right = other.terms.iter().peekable();
        loop {
            let next = match (left.peek(), right.peek()) {
                (Some((x, _)), Some((y, _))) if x < y => left.next().cloned(),
                (Some((x, _)), Some((y, _))) if y < x => right.next().map(|(y, b)| (*y, b * k)),
                (Some(_), Some(_)) => match (left.next(), right.next()) {
                    (Some((x, a)), Some((_, b))) => Some((*x, a + &(b * k))),
                    (Some(_) | None, _) => None,
                },
                (Some(_), None) => left.next().cloned(),
                (None, Some(_)) => right.next().map(|(y, b)| (*y, b * k)),
                (None, None) => break,
            };
            if let Some(term) = next.filter(|(_, a)| !a.is_zero()) {
                terms.push(term);
            }
        }
        Lin {
            terms,
            constant: &self.constant + &(&other.constant * k),
        }
    }

    fn is_merged(&self) -> bool {
        self.terms.is_sorted_by(|(x, _), (y, _)| x < y)
            && self.terms.iter().all(|(_, a)| !a.is_zero())
    }

    /// The terms and the constant: equal for equal sums however they were built.
    fn canonical(&self) -> Sum {
        (self.terms.clone(), self.constant.clone())
    }

    /// The largest `c > 0` with every coefficient and the constant an integer multiple of it,
    /// when that is an integer, else 1.
    fn content(&self) -> Rat {
        let (terms, constant) = self.canonical();
        let g = terms.iter().fold(constant, |g, (_, a)| g.gcd(a));
        if g.is_integer() && g > Rat::ONE {
            g
        } else {
            Rat::ONE
        }
    }

    /// The sum's value under the solver's `values`.
    pub(crate) fn value(&self, values: &[Rat]) -> Option<Rat> {
        self.terms
            .iter()
            .try_fold(self.constant.clone(), |sum, (x, a)| {
                Some(&sum + &(a * values.get(*x)?))
            })
    }

    /// `self rel 0` as a solver constraint.
    fn against_zero(&self, rel: Rel) -> Constraint {
        Constraint {
            terms: self.terms.clone(),
            rel,
            constant: -&self.constant,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Term {
    /// Shared, so reading an operand's form copies a pointer, not its terms.
    Int(Rc<Lin>),
    Bool(Lit),
    /// An array, which no integer encodes.
    Array,
}

impl From<Lin> for Term {
    fn from(lin: Lin) -> Self {
        Term::Int(Rc::new(lin))
    }
}

/// A sum in canonical form: sorted terms and the constant.
type Sum = (Vec<(usize, Rat)>, Rat);

pub(crate) struct Lifter<'a, B: Backend> {
    pub(crate) pool: &'a ExprPool,
    /// Whether squares get their parity mod 4 (see `BinOp::Mul` in [`Lifter::bin`]).
    parity: bool,
    pub(crate) bounds: Bounds,
    pub(crate) backend: B,
    pub(crate) terms: FxHashMap<ExprId, Term>,
    /// The variable standing for each sum that is a product's factor, so products of one sum
    /// share a factor variable, as the solver's order and square lemmas need.
    factors: FxHashMap<Sum, usize>,
    /// Variables standing for products, which `wrapped` keeps out of sums.
    product_vars: FxHashSet<usize>,
    /// Each sum's quotients and remainders by constants, in the order made. Solady's sqrt shifts
    /// one word right by 32 in three places and by every multiple of 16 in another; with a pair
    /// per shift, relating them took the solver integer reasoning over 2^32-sized coefficients
    /// that it didn't finish in 1,000 rounds.
    quotients: FxHashMap<Sum, Vec<(Rat, Lin, Lin)>>,
    /// Each product's variable and upper bound, by its factors' sums in order. `MUL` and the
    /// encodings of `DIV` and `MOD` by a variable each ask for `y·q`; as two variables, every
    /// bound on one took a round of its own to reach the other (OpenZeppelin InvMod17).
    multiplied: FxHashMap<(Sum, Sum), (Lin, Rat)>,
    /// Variables that stand for a sum: remainders below their divisor (see [`Lifter::divmod`]).
    sums: FxHashMap<usize, Sum>,
    /// Products registered with the solver so far.
    products: usize,
    /// Each division by a variable's dividend, divisor and quotient, in the order made.
    divisions: Vec<(Lin, Lin, Lin)>,
    /// Each division by a constant's dividend, divisor and quotient, in the order made.
    constant_divisions: Vec<(Lin, Rat, Lin)>,
    /// The non-constant factors of each product of unknowns with their exponents, nested
    /// products multiplied out.
    monomials: FxHashMap<ExprId, BTreeMap<ExprId, U256>>,
    /// The word lifted for each monomial, by width (see `BinOp::Mul` in [`Lifter::bin`]).
    by_monomial: FxHashMap<(u32, BTreeMap<ExprId, U256>), Lin>,
    /// Each word's magnitude and whether it is negative, by its sum and width. A signed division
    /// and a signed product by one divisor each ask for it, and share the product `|b|·q` only
    /// if they share `|b|`.
    magnitudes: FxHashMap<(Sum, u32), (Lin, Lit)>,
    /// Bounds on the magnitudes of the signed results lifted so far (see [`Lifter::limit`]).
    limits: FxHashMap<ExprId, Rat>,
    /// Each quotient by a variable, by its dividend's and divisor's sums: `SDIV` and `SMOD` of
    /// one pair of words divide the same magnitudes.
    divided: FxHashMap<(Sum, Sum), Lin>,
}

fn rat(value: U256) -> Rat {
    Rat::from_u256(&value)
}

/// The operands of `x ^ y` when one of `a` and `b` is it and the other is 0.
fn xor_against_zero(pool: &ExprPool, a: ExprId, b: ExprId) -> Option<(ExprId, ExprId)> {
    [(a, b), (b, a)].into_iter().find_map(|(zero, other)| {
        if pool.const_value(zero) != Some(U256::ZERO) {
            return None;
        }
        if let Node::Bin(BinOp::Xor, x, y) = pool.node(other) {
            Some((*x, *y))
        } else {
            None
        }
    })
}

/// The runs of ones `[a, b)` in the low `width` bits of `mask`, lowest first.
fn runs(mask: U256, width: u32) -> Vec<(u32, u32)> {
    let mut runs = Vec::new();
    let mut start = None;
    for bit in 0..=width {
        let set = bit < width && mask.bit(bit as usize);
        match (set, start) {
            (true, None) => start = Some(bit),
            (false, Some(a)) => {
                runs.push((a, bit));
                start = None;
            }
            (true, Some(_)) | (false, None) => {}
        }
    }
    runs
}

fn pow2(bits: u32) -> Rat {
    Rat::pow2(bits)
}

/// The magnitude of the `bits`-wide two's-complement constant `d`, and whether `d` is negative.
fn constant_magnitude(d: U256, bits: u32) -> (Rat, bool) {
    let negative = d.bit(bits as usize - 1);
    let magnitude = if negative {
        &pow2(bits) - &rat(d)
    } else {
        rat(d)
    };
    (magnitude, negative)
}

fn width_of(pool: &ExprPool, id: ExprId) -> u32 {
    match pool.sort(id) {
        Sort::BitVec(width) => u32::from(width.bits()),
        Sort::Bool | Sort::Array { index: _, value: _ } => 0,
    }
}

impl<'a, B: Backend> Lifter<'a, B> {
    /// A lifter whose bounds are `bounds`, built over the conjuncts it will encode.
    pub(crate) fn new(pool: &'a ExprPool, bounds: Bounds, backend: B, parity: bool) -> Self {
        Lifter {
            parity,
            pool,
            bounds,
            backend,
            terms: FxHashMap::default(),
            factors: FxHashMap::default(),
            product_vars: FxHashSet::default(),
            quotients: FxHashMap::default(),
            multiplied: FxHashMap::default(),
            sums: FxHashMap::default(),
            products: 0,
            divisions: Vec::new(),
            constant_divisions: Vec::new(),
            monomials: FxHashMap::default(),
            by_monomial: FxHashMap::default(),
            magnitudes: FxHashMap::default(),
            limits: FxHashMap::default(),
            divided: FxHashMap::default(),
        }
    }

    /// Translates every term `conjuncts` reach, then states what relates their products and
    /// divisions.
    pub(crate) fn encode(&mut self, conjuncts: &[ExprId]) {
        let mut order = self.pool.reachable_all(conjuncts);
        // Hash-consing gives children smaller IDs than their parents.
        order.sort_unstable();
        for id in order {
            let term = self.translate(id);
            self.terms.insert(id, term);
            if let Some(limit) = self.signed_limit(id) {
                self.limits.insert(id, limit);
            }
        }
        self.distribute();
        self.pair_divisions();
        self.pair_products();
    }

    fn int(&self, id: ExprId) -> Option<Rc<Lin>> {
        match self.terms.get(&id)? {
            Term::Int(lin) => Some(Rc::clone(lin)),
            Term::Bool(_) | Term::Array => None,
        }
    }

    fn lit(&self, id: ExprId) -> Option<Lit> {
        match self.terms.get(&id)? {
            Term::Bool(lit) => Some(*lit),
            Term::Int(_) | Term::Array => None,
        }
    }

    fn upper(&mut self, id: ExprId) -> U256 {
        let own = self.pool.upper_bound(id);
        self.bounds
            .upper(self.pool, id)
            .map_or(own, |bound| bound.min(own))
    }

    /// A bound below `2^(w−1)` on the magnitude of `id` as a two's-complement word, if one is
    /// known: from its unsigned range when that lies on one side of the sign, and from the
    /// signed operation that made it.
    fn limit(&mut self, id: ExprId) -> Option<Rat> {
        let bits = width_of(self.pool, id);
        let half = pow2(bits.checked_sub(1)?);
        let upper = rat(self.upper(id));
        let ranged = if upper < half {
            Some(upper)
        } else {
            let lower = self.bounds.lower(self.pool, id).map(rat);
            lower
                .filter(|lower| *lower > half)
                .map(|lower| &pow2(bits) - &lower)
        };
        // Both hold: `0 < s` bounds an `int24` word only by 2^255, its extension by 2^23.
        ranged
            .into_iter()
            .chain(self.limits.get(&id).cloned())
            .min()
    }

    /// [`Self::limit`] for the result of a signed operation, or of arithmetic on one, from its
    /// operands' limits, which are recorded before it. A sum or product whose limit stays below
    /// `2^(w−1)` can't overflow. A difference of unsigned words gets none: it could be read as
    /// signed, but its product by magnitudes hid Uniswap V2's rounding loss from every racer.
    fn signed_limit(&mut self, id: ExprId) -> Option<Rat> {
        if let Node::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) | Node::Ite(_, a, b) =
            *self.pool.node(id)
            && !self.limits.contains_key(&a)
            && !self.limits.contains_key(&b)
        {
            return None;
        }
        let limit = match *self.pool.node(id) {
            Node::Bin(BinOp::SignExtend, byte, _) => {
                let byte = u32::try_from(self.pool.const_value(byte)?).ok()?;
                pow2(byte.checked_mul(8)?.checked_add(7)?)
            }
            // A quotient or remainder is no larger than its dividend.
            Node::Bin(BinOp::SDiv | BinOp::SMod, a, _) => self.limit(a)?,
            Node::Bin(BinOp::Add | BinOp::Sub, a, b) => &self.limit(a)? + &self.limit(b)?,
            Node::Bin(BinOp::Mul, a, b) => &self.limit(a)? * &self.limit(b)?,
            Node::Ite(_, a, b) => self.limit(a)?.max(self.limit(b)?),
            Node::Bin(
                BinOp::Div
                | BinOp::Mod
                | BinOp::Exp
                | BinOp::And
                | BinOp::Or
                | BinOp::Xor
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Sar
                | BinOp::Byte,
                _,
                _,
            )
            | Node::Bool(_)
            | Node::Const { .. }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Eq(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::BvNot(_)
            | Node::Clz(_)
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
            | Node::Apply { .. } => return None,
        };
        (limit < pow2(width_of(self.pool, id).checked_sub(1)?)).then_some(limit)
    }

    /// A fresh integer variable in `[lo, hi]`.
    fn var(&mut self, lo: &Rat, hi: &Rat) -> Lin {
        let x = self.backend.new_var(true);
        for (rel, bound) in [(Rel::Ge, lo), (Rel::Le, hi)] {
            let lit = self.backend.bound(x, rel, bound.clone());
            self.backend.add_clause(&[lit]);
        }
        Lin::var(x)
    }

    fn word(&mut self, bits: u32) -> Lin {
        self.var(&Rat::ZERO, &(&pow2(bits) - &Rat::ONE))
    }

    /// Asserts `lin rel 0`.
    fn assert(&mut self, lin: &Lin, rel: Rel) {
        let lit = self.backend.atom(&lin.against_zero(rel));
        self.backend.add_clause(&[lit]);
    }

    fn assert_eq(&mut self, a: &Lin, b: &Lin) {
        let d = a.minus(b);
        self.assert(&d, Rel::Le);
        self.assert(&d, Rel::Ge);
    }

    /// `a rel b` as a literal.
    fn atom(&mut self, a: &Lin, rel: Rel, b: &Lin) -> Lit {
        self.backend.atom(&a.minus(b).against_zero(rel))
    }

    /// Clauses making `a == b` hold whenever `when` does.
    fn eq_when(&mut self, when: Lit, a: &Lin, b: &Lin) {
        let le = self.atom(a, Rel::Le, b);
        let ge = self.atom(a, Rel::Ge, b);
        self.backend.add_clause(&[!when, le]);
        self.backend.add_clause(&[!when, ge]);
    }

    /// A literal equivalent to `a == b`.
    fn eq(&mut self, a: &Lin, b: &Lin) -> Lit {
        let le = self.atom(a, Rel::Le, b);
        let ge = self.atom(a, Rel::Ge, b);
        self.and(le, ge)
    }

    fn and(&mut self, a: Lit, b: Lit) -> Lit {
        let r = self.backend.new_lit();
        self.backend.add_clause(&[!r, a]);
        self.backend.add_clause(&[!r, b]);
        self.backend.add_clause(&[!a, !b, r]);
        r
    }

    fn or(&mut self, a: Lit, b: Lit) -> Lit {
        !self.and(!a, !b)
    }

    fn ite_lit(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        let r = self.backend.new_lit();
        self.backend.add_clause(&[!c, !a, r]);
        self.backend.add_clause(&[!c, a, !r]);
        self.backend.add_clause(&[c, !b, r]);
        self.backend.add_clause(&[c, b, !r]);
        r
    }

    /// `x / y` for `x` in `[0, upper]` and an unknown `y`: `y = 0` → `q = 0`; otherwise
    /// `y·q ≤ x < y·q + y`, with `y·q` a product.
    fn quotient(&mut self, x: &Lin, y: &Lin, upper: &Rat) -> Lin {
        let key = (x.canonical(), y.canonical());
        if let Some(q) = self.divided.get(&key) {
            return q.clone();
        }
        let q = self.var(&Rat::ZERO, upper);
        let zero = Lin::constant(Rat::ZERO);
        let y_zero = self.atom(y, Rel::Le, &zero);
        let q_zero = self.atom(&q, Rel::Le, &zero);
        self.backend.add_clause(&[!y_zero, q_zero]);
        let m = self.product(y, &q, upper);
        let below = self.atom(&m, Rel::Le, x);
        let above = self.atom(x, Rel::Lt, &m.plus(y));
        self.backend.add_clause(&[y_zero, below]);
        self.backend.add_clause(&[y_zero, above]);
        self.divisions.push((x.clone(), y.clone(), q.clone()));
        self.divided.insert(key, q.clone());
        q
    }

    /// `x mod y` as `MOD` defines it, for `x` in `[0, upper]` and the divisor `y`, whose value
    /// is `known` when it is a constant: 0 when `y = 0`.
    fn remainder(
        &mut self,
        dividend: &Lin,
        upper: &Rat,
        divisor: &Lin,
        known: Option<U256>,
    ) -> Lin {
        self.division(dividend, upper, divisor, known).1
    }

    /// `dividend = divisor·q + r` with `0 ≤ r < divisor`, for `dividend` in `[0, upper]`: `q` and
    /// `r`. For a zero divisor both are 0 when it is a constant; a symbolic one leaves `q` free
    /// (its callers pin it) and `r` 0.
    fn division(
        &mut self,
        dividend: &Lin,
        upper: &Rat,
        divisor: &Lin,
        known: Option<U256>,
    ) -> (Lin, Lin) {
        match known {
            Some(d) if d.is_zero() => (Lin::constant(Rat::ZERO), Lin::constant(Rat::ZERO)),
            Some(d) => self.divmod(dividend, &rat(d), upper),
            None => {
                // y = 0 → r = 0; otherwise x = y·q + r with r < y, with y·q a product. The
                // Z3 encoding has the bounds only, which leaves r free below min(x, y).
                // x < y → r = x is linear and spares the product lemmas.
                let q = self.var(&Rat::ZERO, upper);
                let r = self.var(&Rat::ZERO, upper);
                let zero = Lin::constant(Rat::ZERO);
                let y_zero = self.atom(divisor, Rel::Le, &zero);
                let r_zero = self.atom(&r, Rel::Le, &zero);
                let r_below = self.atom(&r, Rel::Lt, divisor);
                let x_below = self.atom(dividend, Rel::Lt, divisor);
                self.backend.add_clause(&[!y_zero, r_zero]);
                self.backend.add_clause(&[y_zero, r_below]);
                self.eq_when(x_below, &r, dividend);
                self.assert(&r.minus(dividend), Rel::Le);
                let m = self.product(divisor, &q, upper);
                self.eq_when(!y_zero, dividend, &m.plus(&r));
                (q, r)
            }
        }
    }

    /// The product of `a` and `b` taken exactly, beyond the word, and its upper bound.
    fn wide_product(&mut self, a: ExprId, b: ExprId) -> Option<(Lin, Rat)> {
        let pool = self.pool;
        let (left, right) = (self.int(a)?, self.int(b)?);
        let upper = &rat(self.upper(a)) * &rat(self.upper(b));
        let value = match (pool.const_value(a), pool.const_value(b)) {
            (Some(factor), _) => right.scaled(&rat(factor)),
            (None, Some(factor)) => left.scaled(&rat(factor)),
            (None, None) => self.product(&left, &right, &upper),
        };
        Some((value, upper))
    }

    /// [`Node::MulHigh`]: the exact product's quotient by `2^256`.
    fn mul_high(&mut self, a: ExprId, b: ExprId) -> Option<Lin> {
        let (product, upper) = self.wide_product(a, b)?;
        Some(self.divmod(&product, &pow2(256), &upper).0)
    }

    /// [`Node::MulDiv`]: the exact product's quotient by `d`, 0 for `d = 0`, modulo `2^256`.
    fn mul_div(&mut self, a: ExprId, b: ExprId, d: ExprId) -> Option<Lin> {
        let (product, upper) = self.wide_product(a, b)?;
        let divisor = self.int(d)?;
        let known = self.pool.const_value(d);
        let (quotient, _) = self.division(&product, &upper, &divisor, known);
        if known.is_none() {
            let zero = Lin::constant(Rat::ZERO);
            let d_zero = self.atom(&divisor, Rel::Le, &zero);
            self.eq_when(d_zero, &quotient, &zero);
        }
        let word = pow2(256);
        if upper >= word {
            // For d ≥ 1 the quotient fits in a word exactly when the product's high word is
            // below d: `a·b = 2^256·h + l < 2^256·d` then, and `d·q ≤ a·b` gives q < 2^256;
            // otherwise `a·b ≥ 2^256·d`. Implied by the division, but only through its product
            // `d·q`: nlsat proved one of Uniswap's `mulDivRoundingUp` queries only with this.
            let (high, _) = self.divmod(&product, &word, &upper);
            let below = high.minus(&divisor);
            for (high_side, quotient_side) in [
                (
                    below.against_zero(Rel::Ge),
                    quotient
                        .minus(&Lin::constant(&word - &Rat::ONE))
                        .against_zero(Rel::Le),
                ),
                (
                    below.against_zero(Rel::Lt),
                    quotient
                        .minus(&Lin::constant(word.clone()))
                        .against_zero(Rel::Ge),
                ),
            ] {
                self.backend.axiom(vec![
                    divisor.against_zero(Rel::Le),
                    high_side,
                    quotient_side,
                ]);
            }
        }
        Some(self.divmod(&quotient, &word, &upper).1)
    }

    /// `ADDMOD` and `MULMOD`: the sum or product of `a` and `b` taken exactly, beyond the word,
    /// and its remainder by `n`. `mulDiv`'s 512-bit product reads its high half from
    /// `mulmod(x, y, not(0))`, so proofs of it need the remainder exact (PRB's mulDiv against
    /// native arithmetic; halmos's bv2int proves it in 0.35 s with this encoding).
    fn modular(&mut self, multiply: bool, a: ExprId, b: ExprId, n: ExprId) -> Option<Lin> {
        let pool = self.pool;
        let (value, upper) = if multiply {
            self.wide_product(a, b)?
        } else {
            let (left, right) = (self.int(a)?, self.int(b)?);
            let upper = &rat(self.upper(a)) + &rat(self.upper(b));
            (left.plus(&right), upper)
        };
        let modulus = self.int(n)?;
        Some(self.remainder(&value, &upper, &modulus, pool.const_value(n)))
    }

    /// The magnitude of `x`, a `bits`-wide two's-complement word, and whether `x` is negative:
    /// `2^bits − x` when it is, else `x`.
    fn magnitude(&mut self, x: &Lin, bits: u32) -> (Lin, Lit) {
        let key = (x.canonical(), bits);
        if let Some(known) = self.magnitudes.get(&key) {
            return known.clone();
        }
        let half = pow2(bits - 1);
        let negative = self.atom(x, Rel::Ge, &Lin::constant(half.clone()));
        let m = self.var(&Rat::ZERO, &half);
        self.eq_when(negative, &m, &Lin::constant(pow2(bits)).minus(x));
        self.eq_when(!negative, &m, x);
        self.magnitudes.insert(key, (m.clone(), negative));
        (m, negative)
    }

    /// The `bits`-wide word of `magnitude`, at most `2^(bits−1)`, negated where `negative` holds.
    fn with_sign(&mut self, magnitude: &Lin, negative: Lit, bits: u32) -> Lin {
        // Negated, r = 2^w·k − m: k is 0 when m is 0 and 1 otherwise, as r is a word.
        let r = self.word(bits);
        let k = self.var(&Rat::ZERO, &Rat::ONE);
        self.eq_when(!negative, &r, magnitude);
        self.eq_when(negative, &r, &k.scaled(&pow2(bits)).minus(magnitude));
        r
    }

    /// `a·b` from the factors' magnitudes, when the words can wrap but their signed values can't
    /// overflow. Multiplied as words, a negative factor brings a carry of up to `2^w − 1`
    /// multiples of `2^w`, which hid `(t / s − 1)·s ≤ t` for `t < 0` from every racer of
    /// [`crate::nia`] (Uniswap V3's tick `compress`).
    fn signed_product(
        &mut self,
        (a, lhs): (ExprId, &Lin),
        (b, rhs): (ExprId, &Lin),
        upper: &Rat,
        bits: u32,
    ) -> Option<Lin> {
        if *upper < pow2(bits) {
            return None;
        }
        let limit = &self.limit(a)? * &self.limit(b)?;
        if limit >= pow2(bits - 1) {
            return None;
        }
        let (x, x_negative) = self.magnitude(lhs, bits);
        let (y, y_negative) = self.magnitude(rhs, bits);
        let differ = self.ite_lit(x_negative, !y_negative, y_negative);
        let magnitude = self.product(&x, &y, &limit);
        Some(self.with_sign(&magnitude, differ, bits))
    }

    /// `x = d·q + r` with `0 ≤ r < d`, for `x` in `[0, upper]` and `d > 0`. A sum divided before
    /// by a divisor or a multiple of `d` gets `q` and `r` from that division, so all of one
    /// word's shifts are exact linear functions of each other.
    fn divmod(&mut self, x: &Lin, d: &Rat, upper: &Rat) -> (Lin, Lin) {
        // Below the divisor the remainder is `x` itself: a variable in `[0, upper]` equal to it,
        // with no quotient, and recorded so `distribute` sees the sum through a mask the path
        // already satisfies (Test32's `x·((y + z) & mask)`). Bare, the sum lost the bounds that
        // product propagation and patching used, and 3 of Test32's models.
        if upper < d {
            let r = self.var(&Rat::ZERO, upper);
            self.assert_eq(&r, x);
            if let [(v, _)] = r.terms.as_slice() {
                self.sums.insert(*v, x.canonical());
            }
            return (Lin::constant(Rat::ZERO), r);
        }
        let key = x.canonical();
        let known = self.quotients.get(&key).cloned().unwrap_or_default();
        if let Some((_, q, r)) = known.iter().find(|(divisor, _, _)| divisor == d) {
            return (q.clone(), r.clone());
        }
        let divides = |small: &Rat, big: &Rat| (big / small).is_integer();
        let below = known
            .iter()
            .filter(|(divisor, _, _)| divides(divisor, d))
            .max_by(|one, other| one.0.cmp(&other.0));
        let above = known
            .iter()
            .filter(|(divisor, _, _)| divides(d, divisor))
            .min_by(|one, other| one.0.cmp(&other.0));
        let (q, r) = if let Some((small, q_small, r_small)) = below {
            // x = small·q_small + r_small and q_small = (d/small)·q + rest give
            // x = d·q + (small·rest + r_small), and that remainder divided by small is rest, r_small.
            let (q, rest) = self.divmod(q_small, &(d / small), &(upper / small).floor());
            let r = rest.scaled(small).plus(r_small);
            self.remember(&r, small, &rest, r_small);
            (q, r)
        } else if let Some((big, q_big, r_big)) = above {
            // x = big·q_big + r_big and r_big = d·digit + r give x = d·((big/d)·q_big + digit) + r,
            // and that quotient divided by big/d is q_big, digit, since digit < big/d.
            let (digit, r) = self.divmod(r_big, d, &(big - &Rat::ONE));
            let ratio = big / d;
            let q = q_big.scaled(&ratio).plus(&digit);
            self.remember(&q, &ratio, q_big, &digit);
            (q, r)
        } else {
            let q = self.var(&Rat::ZERO, &(upper / d).floor());
            let r = self.var(&Rat::ZERO, &(d - &Rat::ONE));
            self.assert_eq(x, &q.scaled(d).plus(&r));
            (q, r)
        };
        self.quotients
            .entry(key)
            .or_default()
            .push((d.clone(), q.clone(), r.clone()));
        self.constant_divisions
            .push((x.clone(), d.clone(), q.clone()));
        (q, r)
    }

    /// Records that `x` divided by `d` is `q` with remainder `r`, already implied.
    fn remember(&mut self, x: &Lin, d: &Rat, q: &Lin, r: &Lin) {
        let entries = self.quotients.entry(x.canonical()).or_default();
        if !entries.iter().any(|(e, _, _)| e == d) {
            entries.push((d.clone(), q.clone(), r.clone()));
        }
    }

    /// `value mod 2^bits` for `value` in `[0, upper]`: `value` itself when it can't reach
    /// `2^bits`, else `value − 2^bits·k` for an integer `k`, the result kept in range.
    fn wrapped(&mut self, value: &Lin, upper: &Rat, bits: u32) -> Lin {
        let modulus = pow2(bits);
        if *upper < modulus {
            return value.clone();
        }
        let k = self.var(&Rat::ZERO, &(upper / &modulus).floor());
        let s = value.minus(&k.scaled(&modulus));
        // A linear chain of wrapped additions and constant multiples stays one sum over its
        // inputs and wrap counts, so pinning its end to a constant is one constraint whose
        // coefficients' gcd the solver checks at once (`68 + 32·w = 80` has no solution mod
        // 2^256); named, the same fact took a search through every step's equation
        // (TestReturnBomb). A sum over a product stays named: its atoms would then follow the
        // product, which patching moves, and 24 satisfiable queries in F23 and Quotient lost
        // their models.
        if value
            .terms
            .iter()
            .any(|(v, _)| self.product_vars.contains(v))
        {
            let named = self.word(bits);
            self.assert_eq(&named, &s);
            return named;
        }
        self.assert(&s, Rel::Ge);
        self.assert(&s.minus(&Lin::constant(&modulus - &Rat::ONE)), Rel::Le);
        s
    }

    /// A variable for `x · y`, bounded by the factors' bounds, which the solver keeps equal to
    /// the product for the first [`PRODUCTS`] of a query. The clauses for a zero factor are
    /// implied, but cheap to state up front.
    ///
    /// A side's constant factor comes out first, `x·(c·z) = c·(x·z)`, so a product pinned to a
    /// value `c` doesn't divide fails the solver's GCD test at once: SyntheticManyBranch's
    /// `b·(4152811·d) = 22807517369`, refuted by Z3 alone before.
    fn product(&mut self, x: &Lin, y: &Lin, upper: &Rat) -> Lin {
        let (cx, cy) = (x.content(), y.content());
        if cx > Rat::ONE || cy > Rat::ONE {
            let c = &cx * &cy;
            let (x, y) = (x.scaled(&(&Rat::ONE / &cx)), y.scaled(&(&Rat::ONE / &cy)));
            return self.product(&x, &y, &upper.div_floor(&c)).scaled(&c);
        }
        let (fx, fy) = (x.canonical(), y.canonical());
        let key = if fx <= fy { (fx, fy) } else { (fy, fx) };
        if let Some((p, own)) = self.multiplied.get(&key).cloned() {
            // Each caller's bound holds for the product itself.
            if upper < &own {
                self.assert(&p.minus(&Lin::constant(upper.clone())), Rel::Le);
                self.multiplied.insert(key, (p.clone(), upper.clone()));
            }
            return p;
        }
        let p = self.var(&Rat::ZERO, upper);
        self.multiplied.insert(key, (p.clone(), upper.clone()));
        self.product_vars.extend(p.terms.iter().map(|(v, _)| *v));
        if self.products < B::PRODUCTS
            && let ([(v, _)], true) = (p.terms.as_slice(), p.constant.is_zero())
        {
            let (fx, fy) = (self.variable(x), self.variable(y));
            self.backend.product(*v, fx, fy);
            self.products += 1;
        }
        let zero = Lin::constant(Rat::ZERO);
        for factor in [x, y] {
            let is_zero = self.atom(factor, Rel::Le, &zero);
            let p_zero = self.atom(&p, Rel::Le, &zero);
            self.backend.add_clause(&[!is_zero, p_zero]);
        }
        // `x ≥ 1 → x·y ≥ y` for nonnegative integers, as an axiom; it holds for products past
        // `PRODUCTS` too, whose variables the solver only bounds. It gives a quotient's `q ≤ x`
        // from `y·q ≤ x`. (`x·y = 0 → x = 0 ∨ y = 0` needs none: a nonzero factor is a bound of
        // at least 1, which the product's bounds use.)
        for (one, other) in [(x, y), (y, x)] {
            self.backend.axiom(vec![
                one.against_zero(Rel::Le),
                p.minus(other).against_zero(Rel::Ge),
            ]);
        }
        p
    }

    /// `x₁ ≥ x₂ ∧ 1 ≤ y₁ ≤ y₂ → x₁ / y₁ ≥ x₂ / y₂` for each ordered pair of the first
    /// [`PAIRED_DIVISIONS`] divisions by a variable, as axioms (Z3's `nla_divisions`). It holds
    /// for nonnegative integers: `x₁ / y₁ ≥ x₂ / y₁ ≥ x₂ / y₂`. The first [`PAIRED_DIVISIONS`]
    /// divisions by a constant get `x₁ ≥ x₂ → x₁ / d ≥ x₂ / d` for each pair with one divisor:
    /// spark-psm's `(p − 1) / 10^27 ≤ p / 10^27`, which bound propagation reached only by
    /// halving a gap each round, past every lemma limit (13 queries of ProveSwapOutUsdsOriginal).
    fn pair_divisions(&mut self) {
        let made: Vec<(Lin, Lin, Lin)> = self
            .divisions
            .iter()
            .take(PAIRED_DIVISIONS)
            .cloned()
            .collect();
        for (i, (x1, y1, q1)) in made.iter().enumerate() {
            for (j, (x2, y2, q2)) in made.iter().enumerate() {
                if i == j {
                    continue;
                }
                self.backend.axiom(vec![
                    x1.minus(x2).against_zero(Rel::Lt),
                    y1.minus(y2).against_zero(Rel::Gt),
                    y1.against_zero(Rel::Le),
                    q1.minus(q2).against_zero(Rel::Ge),
                ]);
            }
        }
        let made: Vec<(Lin, Rat, Lin)> = self
            .constant_divisions
            .iter()
            .take(PAIRED_DIVISIONS)
            .cloned()
            .collect();
        for (i, (x1, d1, q1)) in made.iter().enumerate() {
            for (j, (x2, d2, q2)) in made.iter().enumerate() {
                if i == j || d1 != d2 {
                    continue;
                }
                self.backend.axiom(vec![
                    x1.minus(x2).against_zero(Rel::Lt),
                    q1.minus(q2).against_zero(Rel::Ge),
                ]);
            }
        }
    }

    /// `y₁ ≤ y₂ → x·y₁ ≤ x·y₂` for nonnegative `x`, for the first [`PAIRED_PRODUCTS`] ordered
    /// pairs of products sharing a factor `x`, as axioms. Two lifted words that are equal, such
    /// as a quotient and the `ite` that selects it, then give equal products: Uniswap's
    /// `mulDivRoundingUp` and Solady's `fullMulDiv` multiply the result by `d` again, and that
    /// product is the division's `d·q` only through these.
    fn pair_products(&mut self) {
        let mut products: Vec<((Sum, Sum), Lin)> = self
            .multiplied
            .iter()
            .map(|(key, (p, _))| (key.clone(), p.clone()))
            .collect();
        // The map's order depends on hashing; sorted, every run gets the same axioms.
        products.sort_unstable_by(|one, other| one.0.cmp(&other.0));
        let lin = |(terms, constant): &Sum| Lin {
            terms: terms.clone(),
            constant: constant.clone(),
        };
        let mut paired = 0;
        for (i, ((a1, b1), p1)) in products.iter().enumerate() {
            for (j, ((a2, b2), p2)) in products.iter().enumerate() {
                let shared = [
                    (a1, b1, a2, b2),
                    (a1, b1, b2, a2),
                    (b1, a1, a2, b2),
                    (b1, a1, b2, a2),
                ]
                .into_iter()
                .find(|(x1, _, x2, _)| x1 == x2);
                let (true, Some((x, y1, _, y2))) = (i != j, shared) else {
                    continue;
                };
                if paired == PAIRED_PRODUCTS {
                    return;
                }
                paired += 1;
                let (x, y1, y2) = (lin(x), lin(y1), lin(y2));
                self.backend.axiom(vec![
                    x.against_zero(Rel::Lt),
                    y1.minus(&y2).against_zero(Rel::Gt),
                    p1.minus(p2).against_zero(Rel::Le),
                ]);
            }
        }
    }

    /// Distributivity between the query's products: `x·(Σ cᵢ·vᵢ + c) = Σ cᵢ·(x·vᵢ) + c·x`
    /// wherever it multiplies `x` by a sum and by each of the sum's variables, as an identity
    /// the solver adds when a model breaks it. Test32's `x·(y + z)` against `x·y + x·z` was
    /// refuted by Z3 alone before. It holds for the integers' products, so it drops nothing.
    fn distribute(&mut self) {
        let mut pairs: Vec<(Sum, Sum)> = self.multiplied.keys().cloned().collect();
        // The map's order depends on hashing; sorted, the solver gets the same equations in
        // the same order on every run.
        pairs.sort_unstable();
        for (a, b) in &pairs {
            for (factor, sum) in [(a, b), (b, a)] {
                let sum = match sum.0.as_slice() {
                    [(v, c)] if *c == Rat::ONE && sum.1.is_zero() => match self.sums.get(v) {
                        Some(named) => named,
                        None => continue,
                    },
                    _ => sum,
                };
                if sum.0.len() < 2 {
                    continue;
                }
                let x = Lin {
                    terms: factor.0.clone(),
                    constant: factor.1.clone(),
                };
                let mut parts = x.scaled(&sum.1);
                for (v, c) in &sum.0 {
                    let single = (vec![(*v, Rat::ONE)], Rat::ZERO);
                    let key = if *factor <= single {
                        (factor.clone(), single)
                    } else {
                        (single, factor.clone())
                    };
                    let Some((p, _)) = self.multiplied.get(&key) else {
                        parts = Lin::constant(Rat::ZERO);
                        break;
                    };
                    parts = parts.plus(&p.scaled(c));
                }
                if parts.terms.is_empty() {
                    continue;
                }
                if let Some((whole, _)) = self.multiplied.get(&(a.clone(), b.clone())) {
                    let (terms, constant) = whole.minus(&parts).canonical();
                    self.backend.identity(terms, constant);
                }
            }
        }
    }

    /// A solver variable equal to `lin`: its own when it is one, else a new one.
    fn variable(&mut self, lin: &Lin) -> usize {
        if let ([(x, a)], true) = (lin.terms.as_slice(), lin.constant.is_zero())
            && *a == Rat::ONE
        {
            return *x;
        }
        let key = lin.canonical();
        if let Some(&v) = self.factors.get(&key) {
            return v;
        }
        let v = self.backend.new_var(true);
        self.assert_eq(&Lin::var(v), lin);
        self.factors.insert(key, v);
        v
    }

    fn fresh_term(&mut self, id: ExprId) -> Term {
        match self.pool.sort(id) {
            Sort::Bool => Term::Bool(self.backend.new_lit()),
            Sort::BitVec(width) => Term::from(self.word(u32::from(width.bits()))),
            Sort::Array { index: _, value: _ } => Term::Array,
        }
    }

    fn translate(&mut self, id: ExprId) -> Term {
        let pool = self.pool;
        let node = *pool.node(id);
        let width = width_of(pool, id);
        let encoded = match node {
            Node::Bool(b) => {
                let t = self
                    .backend
                    .atom(&Lin::constant(Rat::ZERO).against_zero(Rel::Le));
                Some(Term::Bool(if b { t } else { !t }))
            }
            Node::Const { value, width: _ } => {
                Some(Term::from(Lin::constant(rat(pool.constant(value)))))
            }
            Node::Not(a) => self.lit(a).map(|a| Term::Bool(!a)),
            Node::And(a, b) => self
                .lit(a)
                .zip(self.lit(b))
                .map(|(a, b)| Term::Bool(self.and(a, b))),
            Node::Or(a, b) => self
                .lit(a)
                .zip(self.lit(b))
                .map(|(a, b)| Term::Bool(self.or(a, b))),
            Node::Ite(c, a, b) => {
                match (
                    self.lit(c),
                    self.terms.get(&a).cloned(),
                    self.terms.get(&b).cloned(),
                ) {
                    (Some(c), Some(Term::Int(a)), Some(Term::Int(b))) => {
                        let r = self.word(width);
                        self.eq_when(c, &r, &a);
                        self.eq_when(!c, &r, &b);
                        Some(Term::from(r))
                    }
                    (Some(c), Some(Term::Bool(a)), Some(Term::Bool(b))) => {
                        Some(Term::Bool(self.ite_lit(c, a, b)))
                    }
                    (Some(_) | None, Some(_) | None, Some(_) | None) => None,
                }
            }
            // `x ^ y = 0` is `x = y`, which needs no linear form for `^`: SafeCast's
            // `signextend(15, x) ^ x = 0` range check.
            Node::Eq(a, b) if xor_against_zero(pool, a, b).is_some() => {
                xor_against_zero(pool, a, b)
                    .and_then(|(x, y)| self.int(x).zip(self.int(y)))
                    .map(|(x, y)| Term::Bool(self.eq(&x, &y)))
            }
            Node::Eq(a, b) => match (self.terms.get(&a).cloned(), self.terms.get(&b).cloned()) {
                (Some(Term::Int(a)), Some(Term::Int(b))) => Some(Term::Bool(self.eq(&a, &b))),
                (Some(Term::Bool(a)), Some(Term::Bool(b))) => {
                    Some(Term::Bool(self.ite_lit(a, b, !b)))
                }
                (Some(_) | None, Some(_) | None) => None,
            },
            Node::Ult(a, b) => self
                .int(a)
                .zip(self.int(b))
                .map(|(a, b)| Term::Bool(self.atom(&a, Rel::Lt, &b))),
            Node::Slt(a, b) => {
                let bits = width_of(pool, a);
                self.int(a).zip(self.int(b)).map(|(a, b)| {
                    let (a, b) = (self.signed(&a, bits), self.signed(&b, bits));
                    Term::Bool(self.atom(&a, Rel::Lt, &b))
                })
            }
            Node::BvNot(a) => self
                .int(a)
                .map(|a| Term::from(Lin::constant(&pow2(width) - &Rat::ONE).minus(&a))),
            Node::Bin(op, a, b) => self.bin(id, op, a, b, width),
            Node::Concat(hi, lo) => {
                let low_bits = width_of(pool, lo);
                self.int(hi)
                    .zip(self.int(lo))
                    .map(|(hi, lo)| Term::from(hi.scaled(&pow2(low_bits)).plus(&lo)))
            }
            Node::Extract { hi, lo, arg } => self.int(arg).map(|value| {
                let upper = rat(self.upper(arg));
                let (shifted, _) = self.divmod(&value, &pow2(u32::from(lo)), &upper);
                let shifted_upper = (&upper / &pow2(u32::from(lo))).floor();
                let bits = u32::from(hi) - u32::from(lo) + 1;
                let (_, low) = self.divmod(&shifted, &pow2(bits), &shifted_upper);
                Term::from(low)
            }),
            Node::ZeroExtend { by: _, arg } => self.int(arg).map(Term::Int),
            Node::AddMod(a, b, n) => self.modular(false, a, b, n).map(Term::from),
            Node::MulMod(a, b, n) => self.modular(true, a, b, n).map(Term::from),
            Node::MulHigh(a, b) => self.mul_high(a, b).map(Term::from),
            Node::MulDiv(a, b, d) => self.mul_div(a, b, d).map(Term::from),
            // Variables, and operations with no linear form, become fresh values in range.
            Node::Var(_)
            | Node::Clz(_)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => None,
        };
        encoded.unwrap_or_else(|| self.fresh_term(id))
    }

    /// The two's-complement value of `x`, a `bits`-wide word: `x − 2^bits·t` with `t ∈ {0, 1}`,
    /// which the result's range fixes.
    fn signed(&mut self, x: &Lin, bits: u32) -> Lin {
        let half = pow2(bits - 1);
        let s = self.var(&-&half, &(&half - &Rat::ONE));
        let t = self.var(&Rat::ZERO, &Rat::ONE);
        self.assert_eq(&s, &x.minus(&t.scaled(&pow2(bits))));
        s
    }

    fn bin(
        &mut self,
        id: ExprId,
        op: BinOp,
        left: ExprId,
        right: ExprId,
        width: u32,
    ) -> Option<Term> {
        let pool = self.pool;
        let (lhs, rhs) = (self.int(left)?, self.int(right)?);
        let (known_left, known_right) = (pool.const_value(left), pool.const_value(right));
        let (upper_left, upper_right) = (rat(self.upper(left)), rat(self.upper(right)));
        let result = match op {
            BinOp::Add => {
                let upper = &upper_left + &upper_right;
                self.wrapped(&lhs.plus(&rhs), &upper, width)
            }
            BinOp::Sub => {
                // a − b + 2^w·k with k = 1 exactly when b > a.
                let k = self.var(&Rat::ZERO, &Rat::ONE);
                let s = self.word(width);
                self.assert_eq(&s, &lhs.minus(&rhs).plus(&k.scaled(&pow2(width))));
                s
            }
            BinOp::Mul => {
                let upper = &upper_left * &upper_right;
                let product = match (known_left, known_right) {
                    (Some(c), _) => rhs.scaled(&rat(c)),
                    (None, Some(c)) => lhs.scaled(&rat(c)),
                    (None, None) => {
                        // Words multiply associatively and commutatively mod 2^w, so a product
                        // of the same factors is the same word however it was bracketed:
                        // `x·(x·(x·x))` and `(x·x)·(x·x)`, which Z3 normalizes to `x⁴`.
                        // Factors with exponents: a constant `EXP` is a chain of squarings,
                        // whose factor lists would double at each one.
                        let mut monomial = Some(self.monomial(left));
                        for (factor, power) in self.monomial(right) {
                            monomial = monomial.and_then(|mut monomial| {
                                let at = monomial.entry(factor).or_insert(U256::ZERO);
                                *at = at.checked_add(power)?;
                                Some(monomial)
                            });
                        }
                        let key = monomial.map(|monomial| (width, monomial));
                        if let Some(word) = key.as_ref().and_then(|key| self.by_monomial.get(key)) {
                            let word = word.clone();
                            if let Some((_, monomial)) = key {
                                self.monomials.insert(id, monomial);
                            }
                            return Some(Term::from(word));
                        }
                        let word = if let Some(word) =
                            self.signed_product((left, &lhs), (right, &rhs), &upper, width)
                        {
                            word
                        } else {
                            let product = self.product(&lhs, &rhs, &upper);
                            self.wrapped(&product, &upper, width)
                        };
                        // A square is its root's parity mod 4, as `x² ≡ x (mod 2)` and an
                        // even square is a multiple of 4; wrapping mod 2^w keeps that. The
                        // product lemmas never derive it, so without it nothing here refutes
                        // `x·x = 2`.
                        if self.parity && left == right && width >= 2 {
                            let (_, parity) = self.divmod(&lhs, &pow2(1), &upper_left);
                            let (_, low) =
                                self.divmod(&word, &pow2(2), &(&pow2(width) - &Rat::ONE));
                            self.assert_eq(&low, &parity);
                        }
                        if let Some(key) = key {
                            self.monomials.insert(id, key.1.clone());
                            self.by_monomial.insert(key, word.clone());
                        }
                        return Some(Term::from(word));
                    }
                };
                self.wrapped(&product, &upper, width)
            }
            BinOp::Div => match known_right {
                Some(d) if d.is_zero() => Lin::constant(Rat::ZERO),
                Some(d) => self.divmod(&lhs, &rat(d), &upper_left).0,
                None => self.quotient(&lhs, &rhs, &upper_left),
            },
            BinOp::SDiv => {
                // |a| / |b|, negated when the signs differ. `MIN / −1` needs no case: its
                // quotient 2^(w−1) negates to itself mod 2^w.
                let half = pow2(width - 1);
                let (a, a_negative) = self.magnitude(&lhs, width);
                let (q, differ) = match known_right {
                    Some(d) if d.is_zero() => return Some(Term::from(Lin::constant(Rat::ZERO))),
                    Some(d) => {
                        let (d, negative) = constant_magnitude(d, width);
                        let q = self.divmod(&a, &d, &half).0;
                        (q, if negative { !a_negative } else { a_negative })
                    }
                    None => {
                        let (b, b_negative) = self.magnitude(&rhs, width);
                        let q = self.quotient(&a, &b, &half);
                        (q, self.ite_lit(a_negative, !b_negative, b_negative))
                    }
                };
                self.with_sign(&q, differ, width)
            }
            BinOp::SMod => {
                // |a| mod |b| with the sign of a, and 0 for b = 0. The remainder is what the
                // quotient leaves, so `t % s == 0` says `t / s · s` is `t`.
                let half = pow2(width - 1);
                let (a, a_negative) = self.magnitude(&lhs, width);
                let r = match known_right {
                    Some(d) if d.is_zero() => return Some(Term::from(Lin::constant(Rat::ZERO))),
                    Some(d) => self.divmod(&a, &constant_magnitude(d, width).0, &half).1,
                    None => {
                        let (b, _) = self.magnitude(&rhs, width);
                        let q = self.quotient(&a, &b, &half);
                        let product = self.product(&b, &q, &half);
                        let r = self.var(&Rat::ZERO, &half);
                        let zero = Lin::constant(Rat::ZERO);
                        let b_zero = self.atom(&b, Rel::Le, &zero);
                        self.eq_when(b_zero, &r, &zero);
                        self.eq_when(!b_zero, &r, &a.minus(&product));
                        r
                    }
                };
                self.with_sign(&r, a_negative, width)
            }
            BinOp::Mod => self.remainder(&lhs, &upper_left, &rhs, known_right),
            BinOp::Shl | BinOp::Shr => {
                if let Some(amount) = known_left {
                    self.shift(op, &rhs, &upper_right, amount, width)
                } else {
                    // One case per value the amount can take; one of them holds.
                    let amounts = pool.values(left, SHIFT_VALUES)?;
                    let r = self.word(width);
                    let mut cases = Vec::with_capacity(amounts.len());
                    for amount in amounts {
                        let shifted = self.shift(op, &rhs, &upper_right, amount, width);
                        let is = self.eq(&lhs, &Lin::constant(rat(amount)));
                        self.eq_when(is, &r, &shifted);
                        cases.push(is);
                    }
                    self.backend.add_clause(&cases);
                    r
                }
            }
            BinOp::And | BinOp::Or | BinOp::Xor
                if let Some((other, upper, mask)) = match (known_left, known_right) {
                    (Some(mask), _) => Some((&rhs, &upper_right, mask)),
                    (None, Some(mask)) => Some((&lhs, &upper_left, mask)),
                    (None, None) => None,
                }
                .filter(|(_, _, mask)| runs(*mask, width).len() <= MASK_RUNS) =>
            {
                // With `m` constant, `x | m = x + m − (x & m)` and `x ^ m = x + m − 2·(x & m)`.
                let both = self.masked(other, upper, mask, width);
                let sum = other.plus(&Lin::constant(rat(mask)));
                if op == BinOp::Or {
                    sum.minus(&both)
                } else if op == BinOp::Xor {
                    sum.minus(&both.scaled(&pow2(1)))
                } else {
                    both
                }
            }
            BinOp::And => {
                if crate::cuts::disjoint(pool, left, right) {
                    Lin::constant(Rat::ZERO)
                } else {
                    let bits = self.word(width);
                    self.assert(&bits.minus(&lhs), Rel::Le);
                    self.assert(&bits.minus(&rhs), Rel::Le);
                    bits
                }
            }
            BinOp::Or | BinOp::Xor => {
                if crate::cuts::disjoint(pool, left, right) {
                    lhs.plus(&rhs)
                } else if op == BinOp::Or {
                    let bits = self.word(width);
                    self.assert(&bits.minus(&lhs), Rel::Ge);
                    self.assert(&bits.minus(&rhs), Rel::Ge);
                    self.assert(&bits.minus(&lhs.plus(&rhs)), Rel::Le);
                    bits
                } else {
                    return None;
                }
            }
            BinOp::SignExtend => {
                // The low `8·(b + 1)` bits, with every bit above them a copy of their top bit.
                // Solidity's `intN` arguments pass through it (Uniswap's `int128 liquidity`):
                // as a fresh word, a nonnegative value lost its own magnitude. The pool folds a
                // byte of 31 or more to `x` itself.
                let bits = u32::try_from(known_left?)
                    .ok()
                    .filter(|&byte| byte < width / 8 - 1)
                    .map(|byte| 8 * (byte + 1))?;
                let (_, low) = self.divmod(&rhs, &pow2(bits), &upper_right);
                let (sign, _) = self.divmod(&low, &pow2(bits - 1), &(&pow2(bits) - &Rat::ONE));
                low.plus(&sign.scaled(&(&pow2(width) - &pow2(bits))))
            }
            BinOp::Exp | BinOp::Sar | BinOp::Byte => return None,
        };
        Some(Term::from(result))
    }

    /// `id`'s factors with their exponents: its monomial if it is a product of unknowns, else
    /// `id` itself once.
    fn monomial(&self, id: ExprId) -> BTreeMap<ExprId, U256> {
        self.monomials
            .get(&id)
            .cloned()
            .unwrap_or_else(|| BTreeMap::from([(id, U256::from(1u8))]))
    }

    /// `x & mask` for `x` in `[0, upper]`: each run of ones `[a, b)` in `mask` is
    /// `(x mod 2^b) − (x mod 2^a)`, and the remainders of one value by powers of two share
    /// their digits in [`Self::divmod`].
    fn masked(&mut self, x: &Lin, upper: &Rat, mask: U256, width: u32) -> Lin {
        let mut both = Lin::constant(Rat::ZERO);
        for (a, b) in runs(mask, width) {
            let high = self.divmod(x, &pow2(b), upper).1;
            both = both.plus(&high);
            if a > 0 {
                let low = self.divmod(x, &pow2(a), upper).1;
                both = both.minus(&low);
            }
        }
        both
    }

    /// `value << amount` or `value >> amount` for a known amount, `value` in `[0, upper]`.
    fn shift(&mut self, op: BinOp, value: &Lin, upper: &Rat, amount: U256, width: u32) -> Lin {
        let Some(amount) = u32::try_from(amount).ok().filter(|&a| a < width) else {
            return Lin::constant(Rat::ZERO);
        };
        if op == BinOp::Shr {
            return self.divmod(value, &pow2(amount), upper).0;
        }
        // The low `width − amount` bits, moved up.
        let (_, low) = self.divmod(value, &pow2(width - amount), upper);
        low.scaled(&pow2(amount))
    }
}

/// Reading a back end's answer back in the query's terms.
impl<B: Backend> Lifter<'_, B> {
    /// The back end's `values` for its variables, as a model of the query's, if every conjunct
    /// holds under it.
    pub(crate) fn model(&self, conjuncts: &[ExprId], values: &[Rat]) -> Option<Model> {
        let model = self.words(conjuncts, values)?;
        let mut evaluator = Evaluator::new(self.pool, &model);
        conjuncts
            .iter()
            .all(|&conjunct| evaluator.eval(conjunct) == Value::Bool(true))
            .then_some(model)
    }

    /// The back end's `values` for its variables, read back as values of the query's, whether
    /// or not the query holds under them; `None` if one is not a word of its width.
    pub(crate) fn words(&self, conjuncts: &[ExprId], values: &[Rat]) -> Option<Model> {
        let nodes = self.pool.reachable_all(conjuncts);
        // Each read of an array variable is a fresh value in the lifting; the reads' indices
        // and values make the array, zero elsewhere.
        let mut arrays: FxHashMap<VarId, ArrayValue> = FxHashMap::default();
        for &id in &nodes {
            if let &Node::Select { array, index } = self.pool.node(id)
                && let &Node::Var(var) = self.pool.node(array)
                && let Sort::Array {
                    index: index_width,
                    value: value_width,
                } = self.pool.var_sort(var)
            {
                let (key, value) = (self.value_of(index, values)?, self.value_of(id, values)?);
                arrays
                    .entry(var)
                    .or_insert_with(|| ArrayValue::constant(index_width, value_width, U256::ZERO))
                    .set(key, value);
            }
        }
        let mut model = Model::new();
        for &id in &nodes {
            let &Node::Var(var) = self.pool.node(id) else {
                continue;
            };
            let value = match self.pool.sort(id) {
                Sort::Bool => match self.terms.get(&id)? {
                    // A literal the search left unassigned is free: either value serves.
                    Term::Bool(lit) => Value::Bool(self.backend.value(*lit).unwrap_or(false)),
                    Term::Int(_) | Term::Array => return None,
                },
                Sort::BitVec(width) => Value::Bv {
                    value: self.value_of(id, values)?,
                    width,
                },
                Sort::Array { index, value } => Value::Array(
                    arrays
                        .remove(&var)
                        .unwrap_or_else(|| ArrayValue::constant(index, value, U256::ZERO)),
                ),
            };
            model.assign(self.pool, var, value).ok()?;
        }
        // Likewise each application of an unknown function, such as a fork's unfetched
        // slots: its value, at its arguments' values as evaluation gives them. The lifting
        // leaves a Keccak key free too, so its value there isn't the real hash the model
        // evaluates. Children come first in `nodes`, so an argument that applies an unknown
        // function already has its entry. Two that disagree at the same arguments fail the
        // caller's check, as array reads do.
        for &id in &nodes {
            if let &Node::Apply { fun, args } = self.pool.node(id)
                && self.pool.fun(fun).interpretation.is_none()
                && let Sort::BitVec(width) = self.pool.sort(id)
            {
                let mut evaluator = Evaluator::new(self.pool, &model);
                let args = self
                    .pool
                    .args(args)
                    .iter()
                    .map(|&arg| evaluator.eval(arg))
                    .collect();
                let value = Value::Bv {
                    value: self.value_of(id, values)?,
                    width,
                };
                model.define(self.pool, fun, args, value).ok()?;
            }
        }
        Some(model)
    }

    /// The bitvector `id`'s value under the solver's `values`, if it is a word of its width.
    fn value_of(&self, id: ExprId, values: &[Rat]) -> Option<U256> {
        let (Term::Int(lin), Sort::BitVec(width)) = (self.terms.get(&id)?, self.pool.sort(id))
        else {
            return None;
        };
        let value = U256::try_from_be_slice(&lin.value(values)?.to_be_bytes()?)?;
        (value <= width.mask()).then_some(value)
    }
}

const _: () = assert!(
    size_of::<Lin>() == 48,
    "a linear form is 48 bytes, shared behind an Rc"
);

const _: () = assert!(
    size_of::<Term>() == 16,
    "a term is 16 bytes, one per translated node"
);
