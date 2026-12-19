//! A normal form of word arithmetic for final queries: each 256-bit term made of `+`, `-`,
//! `*`, `~` and shifts left by a constant becomes `constant + Σ coefficient · monomial`, with
//! coefficients modulo `2^256` and each monomial a sorted product of atoms. An atom is any
//! other node, rebuilt over children in normal form. Two spellings of one sum, whatever their
//! operand order, grouping or the side of `==` their terms sit on, meet as one term, so the
//! idiom laws in `idioms.rs` match a sum's terms rather than a tree's shape.
//!
//! Products distribute over a constant and multiply single terms into monomials of up to
//! [`MAX_DEGREE`] atoms; a product of two sums stays an atom. Multiplying sums out would turn
//! a Newton step `x * (2 - d * x)` into a polynomial whose size doubles with every step, so
//! the steps of one chain would alternate between expanded and atom forms.
//!
//! Every step is an identity of arithmetic modulo `2^256`. An equation `p == 0` is scaled
//! by the inverse of an odd leading coefficient, or negated, both bijections of words, so a
//! query and its normal form have the same models.

use alloy_primitives::U256;

use crate::substitute::Applications;
use crate::{BinOp, ExprId, ExprPool, Node, Sort, SortError, Width};

/// The most atoms in a monomial; a longer product stays an atom.
const MAX_DEGREE: usize = 4;

const WORD: Sort = Sort::BitVec(Width::WORD);

/// How many times a node the constructors or laws built is normalized again before it is
/// taken as it stands: each round normalizes what the last one's folds built.
const MAX_REVISITS: usize = 4;

/// Filler for a monomial's unused atom slots.
const NO_ATOM: ExprId = ExprId(u32::MAX);

/// A sorted product of atoms, a flag (`c ? 1 : 0`) at most once since its square is itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Monomial {
    degree: u8,
    atoms: [ExprId; MAX_DEGREE],
}

impl Monomial {
    fn atom(id: ExprId) -> Self {
        let mut atoms = [NO_ATOM; MAX_DEGREE];
        atoms[0] = id;
        Self { degree: 1, atoms }
    }

    /// The monomial of `atoms` once sorted, if there are at most [`MAX_DEGREE`].
    fn of(atoms: &[ExprId]) -> Option<Self> {
        let mut slots = [NO_ATOM; MAX_DEGREE];
        for (slot, &atom) in slots.iter_mut().zip(atoms) {
            *slot = atom;
        }
        let degree = u8::try_from(atoms.len()).ok()?;
        (atoms.len() <= MAX_DEGREE).then_some(Self {
            degree,
            atoms: slots,
        })
    }

    pub(crate) fn atoms(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.atoms.iter().copied().take(usize::from(self.degree))
    }

    /// The atom, when the monomial is a single one.
    pub(crate) fn single(&self) -> Option<ExprId> {
        (self.degree == 1).then_some(self.atoms[0])
    }

    /// The other atom of a product of two, when one of them is `atom`.
    pub(crate) fn other(&self, atom: ExprId) -> Option<ExprId> {
        match (self.degree, self.atoms) {
            (2, [x, y, _, _]) if x == atom => Some(y),
            (2, [x, y, _, _]) if y == atom => Some(x),
            _ => None,
        }
    }

    /// The monomial with `part`'s atoms taken out once each, when it holds them all and some
    /// atom is left.
    pub(crate) fn without(&self, part: &Self) -> Option<Self> {
        let mut left: Vec<ExprId> = self.atoms().collect();
        for atom in part.atoms() {
            let at = left.iter().position(|&x| x == atom)?;
            left.remove(at);
        }
        if left.is_empty() {
            return None;
        }
        Self::of(&left)
    }
}

/// `constant + Σ coefficient · monomial` modulo `2^256`, terms sorted by monomial, every
/// coefficient nonzero.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Poly {
    pub(crate) constant: U256,
    terms: Vec<(Monomial, U256)>,
}

impl Poly {
    pub(crate) fn constant(value: U256) -> Self {
        Self {
            constant: value,
            terms: Vec::new(),
        }
    }

    pub(crate) fn term(monomial: Monomial, coefficient: U256) -> Self {
        let terms = if coefficient.is_zero() {
            Vec::new()
        } else {
            vec![(monomial, coefficient)]
        };
        Self {
            constant: U256::ZERO,
            terms,
        }
    }

    pub(crate) fn atom(id: ExprId) -> Self {
        Self::term(Monomial::atom(id), U256::from(1u8))
    }

    pub(crate) fn terms(&self) -> &[(Monomial, U256)] {
        &self.terms
    }

    /// The single term, when the polynomial is one term with no constant.
    pub(crate) fn single(&self) -> Option<(Monomial, U256)> {
        match self.terms.as_slice() {
            &[term] if self.constant.is_zero() => Some(term),
            _ => None,
        }
    }

    pub(crate) fn plus(&self, other: &Self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut left, mut right) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        loop {
            let next = match (left.peek(), right.peek()) {
                (Some(&&(m, c)), Some(&&(n, d))) if m == n => {
                    left.next();
                    right.next();
                    (m, c.wrapping_add(d))
                }
                (Some(&&(m, c)), Some(&&(n, _))) if m < n => {
                    left.next();
                    (m, c)
                }
                (Some(_) | None, Some(&&(n, d))) => {
                    right.next();
                    (n, d)
                }
                (Some(&&(m, c)), None) => {
                    left.next();
                    (m, c)
                }
                (None, None) => break,
            };
            if !next.1.is_zero() {
                terms.push(next);
            }
        }
        Self {
            constant: self.constant.wrapping_add(other.constant),
            terms,
        }
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        self.plus(&other.scaled(U256::MAX))
    }

    pub(crate) fn scaled(&self, factor: U256) -> Self {
        Self {
            constant: self.constant.wrapping_mul(factor),
            terms: self
                .terms
                .iter()
                .map(|&(m, c)| (m, c.wrapping_mul(factor)))
                .filter(|(_, c)| !c.is_zero())
                .collect(),
        }
    }

    /// The coefficients in term order, then the constant: the order the sign of an equation
    /// is chosen by.
    fn coefficients(&self) -> impl Iterator<Item = U256> + '_ {
        self.terms
            .iter()
            .map(|&(_, c)| c)
            .chain(std::iter::once(self.constant))
    }

    /// Whether every term of `part` is a term of `self` with the same coefficient.
    pub(crate) fn contains(&self, part: &Self) -> bool {
        part.terms.iter().all(|&(m, c)| {
            self.terms
                .binary_search_by(|(n, _)| n.cmp(&m))
                .ok()
                .and_then(|i| self.terms.get(i))
                .is_some_and(|&(_, d)| d == c)
        })
    }
}

/// The normal form under construction: each node's normal form, and the polynomial of each
/// normal word, by node index.
pub(crate) struct Normal<'p> {
    pub(crate) pool: &'p mut ExprPool,
    forms: Vec<Option<ExprId>>,
    polys: Vec<Option<Poly>>,
    /// How many new nodes deep [`Normal::visit`] is normalizing.
    depth: usize,
}

impl<'p> Normal<'p> {
    pub(crate) fn new(pool: &'p mut ExprPool) -> Self {
        Self {
            pool,
            forms: Vec::new(),
            polys: Vec::new(),
            depth: 0,
        }
    }

    /// The normal form of `root`.
    pub(crate) fn run(&mut self, root: ExprId) -> Result<ExprId, SortError> {
        for id in self.pool.reachable(root) {
            if self.normal_of(id).is_none() {
                let normal = self.visit(id)?;
                self.set_normal(id, normal);
            }
        }
        Ok(self.normal_of(root).unwrap_or(root))
    }

    /// The polynomial of the normal word `id`: its own when it is a normal sum, else `id` as
    /// an atom.
    pub(crate) fn poly(&self, id: ExprId) -> Poly {
        if let Some(value) = self.pool.const_value(id) {
            return Poly::constant(value);
        }
        self.polys
            .get(id.index())
            .and_then(Option::as_ref)
            .cloned()
            .unwrap_or_else(|| Poly::atom(id))
    }

    /// `poly` as a word: the sum of its added terms less its subtracted ones, coefficients
    /// above `2^255` read as subtractions.
    pub(crate) fn build(&mut self, poly: &Poly) -> ExprId {
        if poly.terms.is_empty() {
            return self.pool.word(poly.constant);
        }
        let half = U256::MAX >> 1;
        let mut added: Vec<ExprId> = Vec::new();
        let mut subtracted: Vec<ExprId> = Vec::new();
        for &(monomial, coefficient) in &poly.terms {
            let product = self.product_of(monomial);
            let (list, magnitude) = if coefficient > half {
                (&mut subtracted, coefficient.wrapping_neg())
            } else {
                (&mut added, coefficient)
            };
            let term = if magnitude == U256::from(1u8) {
                product
            } else {
                let factor = self.pool.word(magnitude);
                self.raw(BinOp::Mul, factor, product)
            };
            list.push(term);
        }
        let constant = poly.constant;
        if constant > half {
            let magnitude = self.pool.word(constant.wrapping_neg());
            subtracted.push(magnitude);
        } else if !constant.is_zero() {
            let constant = self.pool.word(constant);
            added.push(constant);
        }
        let mut sum = added
            .into_iter()
            .reduce(|sum, term| self.raw(BinOp::Add, sum, term))
            .unwrap_or_else(|| self.pool.word(U256::ZERO));
        for term in subtracted {
            sum = self.raw(BinOp::Sub, sum, term);
        }
        self.set_poly(sum, poly.clone());
        self.set_normal(sum, sum);
        sum
    }

    /// The product of two polynomials, if it is one: a constant times anything, or a single
    /// term times a single term within [`MAX_DEGREE`]. Otherwise the product of the two as
    /// words, an atom.
    pub(crate) fn times(&mut self, p: &Poly, q: &Poly) -> Poly {
        if p.terms.is_empty() {
            return q.scaled(p.constant);
        }
        if q.terms.is_empty() {
            return p.scaled(q.constant);
        }
        if let (Some((m, c)), Some((n, d))) = (p.single(), q.single()) {
            let mut atoms: Vec<ExprId> = m.atoms().chain(n.atoms()).collect();
            atoms.sort_unstable();
            atoms.dedup_by(|x, y| x == y && self.is_flag(*x));
            if let Some(monomial) = Monomial::of(&atoms) {
                return Poly::term(monomial, c.wrapping_mul(d));
            }
        }
        // A factor `k + d * flag` is multiplied as the choice `flag ? k + d : k` it was
        // read from: a product of choices between constants stays one the solvers take
        // apart arm by arm, where a product of sums does not.
        let x = self.choice(p).unwrap_or_else(|| self.build(p));
        let y = self.choice(q).unwrap_or_else(|| self.build(q));
        let product = self.raw(BinOp::Mul, x, y);
        Poly::atom(product)
    }

    /// `k + d * flag` as the choice `c ? k + d : k`, for the flag `c ? 1 : 0`.
    fn choice(&mut self, p: &Poly) -> Option<ExprId> {
        let &[(ref monomial, d)] = p.terms() else {
            return None;
        };
        let flag = monomial.single()?;
        let &Node::Ite(cond, _, _) = self.pool.node(flag) else {
            return None;
        };
        if !self.is_flag(flag) {
            return None;
        }
        let yes = self.pool.word(p.constant.wrapping_add(d));
        let no = self.pool.word(p.constant);
        self.pool.ite(cond, yes, no).ok()
    }

    /// The normal form of an equation between words: `x - y == 0` with the idiom laws
    /// applied, an odd leading coefficient scaled to 1 and an even one's sign chosen, written
    /// as its added terms equal to its subtracted ones less the constant.
    pub(crate) fn equation(&mut self, x: ExprId, y: ExprId) -> Result<ExprId, SortError> {
        let difference = self.poly(x).minus(&self.poly(y));
        let difference = self.laws(difference)?;
        if let Some(check) = self.product_check(&difference)? {
            return Ok(check);
        }
        if let Some(order) = self.quotient_equation(&difference)? {
            return Ok(order);
        }
        let Some(&(_, leading)) = difference.terms.first() else {
            return Ok(self.pool.bool_const(difference.constant.is_zero()));
        };
        // An odd leading coefficient has one inverse, which makes it 1. An even one's odd
        // part is defined only modulo `2^(256 - e)`, so scaling by its inverses would give
        // equations that differ above that; only the sign is chosen then.
        let scaled = if leading.bit(0) {
            difference.scaled(inverse(leading))
        } else {
            let negated = difference.scaled(U256::MAX);
            if negated.coefficients().lt(difference.coefficients()) {
                negated
            } else {
                difference
            }
        };
        let half = U256::MAX >> 1;
        let (added, subtracted): (Vec<_>, Vec<_>) =
            scaled.terms.iter().partition(|&&(_, c)| c <= half);
        let left = Poly {
            constant: U256::ZERO,
            terms: added,
        };
        let right = Poly {
            constant: scaled.constant.wrapping_neg(),
            terms: subtracted
                .into_iter()
                .map(|(m, c)| (m, c.wrapping_neg()))
                .collect(),
        };
        let (left, right) = (self.build(&left), self.build(&right));
        // The constructor's folds decide some equations outright; the rest it may rearrange
        // into a form whose normal form is this one again, so the canonical one stands.
        let folded = self.pool.eq(left, right)?;
        if let Node::Bool(_) = self.pool.node(folded) {
            return Ok(folded);
        }
        Ok(self.pool.intern(Node::Eq(left, right), Sort::Bool))
    }

    /// `c * (x / b) + k == 0` with `c` odd: the quotient equals the constant `t = -k / c`
    /// exactly when it is neither below nor above it, two orders without the division. Solar
    /// writes `q != 0` where solc writes `0 < q`, and both meet here.
    fn quotient_equation(&mut self, difference: &Poly) -> Result<Option<ExprId>, SortError> {
        let &[(ref monomial, coefficient)] = difference.terms() else {
            return Ok(None);
        };
        let Some(quotient) = monomial.single() else {
            return Ok(None);
        };
        if !coefficient.bit(0) || !matches!(self.pool.node(quotient), Node::Bin(BinOp::Div, _, _)) {
            return Ok(None);
        }
        let target = self.pool.word(
            difference
                .constant
                .wrapping_neg()
                .wrapping_mul(inverse(coefficient)),
        );
        let (Some(below), Some(above)) = (
            self.ratio_order(quotient, target)?,
            self.ratio_order(target, quotient)?,
        ) else {
            return Ok(None);
        };
        let not_below = self.pool.not(below)?;
        let not_above = self.pool.not(above)?;
        self.pool.and(not_below, not_above).map(Some)
    }

    fn visit(&mut self, id: ExprId) -> Result<ExprId, SortError> {
        if self.pool.sort(id) == WORD
            && let Some(poly) = self.ring(id)
        {
            let poly = self.laws(poly)?;
            return Ok(self.build(&poly));
        }
        // An equation between words is the equation law's alone: the constructor would
        // rearrange the canonical form it builds.
        if let &Node::Eq(x, y) = self.pool.node(id)
            && self.pool.sort(x) == WORD
        {
            let (x, y) = (
                self.normal_of(x).unwrap_or(x),
                self.normal_of(y).unwrap_or(y),
            );
            let equation = self.equation(x, y)?;
            if equation == id {
                self.set_normal(id, id);
                return Ok(id);
            }
            return self.revisit(equation);
        }
        let rebuilt = {
            let forms = &self.forms;
            self.pool.with_children(
                id,
                |child| forms.get(child.index()).copied().flatten().unwrap_or(child),
                Applications::Kept,
            )?
        };
        if rebuilt != id {
            return self.revisit(rebuilt);
        }
        let lawful = self.atom_laws(id)?;
        if lawful != id {
            return self.revisit(lawful);
        }
        self.set_normal(id, id);
        Ok(id)
    }

    /// The normal form of `built`, a node a folding constructor or a law built, which may
    /// hold new nodes, a sum of normal parts among them: each round normalizes what the
    /// last one's folds built, up to [`MAX_REVISITS`] deep.
    fn revisit(&mut self, built: ExprId) -> Result<ExprId, SortError> {
        if let Some(normal) = self.normal_of(built) {
            return Ok(normal);
        }
        if self.depth >= MAX_REVISITS {
            self.set_normal(built, built);
            return Ok(built);
        }
        self.depth += 1;
        let normal = self.run(built);
        self.depth -= 1;
        normal
    }

    /// The polynomial of the word `id` from its children's normal forms, when `id` is
    /// arithmetic the normal form takes apart.
    fn ring(&mut self, id: ExprId) -> Option<Poly> {
        let child = |this: &Self, c: ExprId| this.poly(this.normal_of(c).unwrap_or(c));
        match *self.pool.node(id) {
            Node::Const { value: _, width: _ } => self.pool.const_value(id).map(Poly::constant),
            Node::Bin(BinOp::Add, a, b) => Some(child(self, a).plus(&child(self, b))),
            Node::Bin(BinOp::Sub, a, b) => Some(child(self, a).minus(&child(self, b))),
            Node::Bin(BinOp::Mul, a, b) => {
                let (p, q) = (child(self, a), child(self, b));
                Some(self.times(&p, &q))
            }
            Node::Bin(BinOp::Shl, shift, value) => {
                let shift = self.pool.const_value(shift)?;
                let shift = usize::try_from(shift).ok().filter(|&k| k < 256)?;
                Some(child(self, value).scaled(U256::from(1u8) << shift))
            }
            Node::BvNot(a) => Some(
                child(self, a)
                    .scaled(U256::MAX)
                    .plus(&Poly::constant(U256::MAX)),
            ),
            // Arms a constant `d` apart are `no + d * flag`: the pool folds a flag's
            // multiple into the sum beside it, `k + d * (c ? 1 : 0)` into `c ? k + d : k`,
            // and this takes it apart again so every spelling meets.
            Node::Ite(cond, yes, no) => {
                let apart = child(self, yes).minus(&child(self, no));
                if !apart.terms().is_empty() || self.is_flag(id) {
                    return None;
                }
                let cond = self.normal_of(cond).unwrap_or(cond);
                let one = self.pool.word(U256::from(1u8));
                let zero = self.pool.word(U256::ZERO);
                let flag = self.pool.ite(cond, one, zero).ok()?;
                if !self.is_flag(flag) {
                    return None;
                }
                Some(child(self, no).plus(&Poly::term(Monomial::atom(flag), apart.constant)))
            }
            Node::Bool(_)
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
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
            | Node::Apply { fun: _, args: _ } => None,
        }
    }

    /// Whether `id` is a flag, the word `c ? 1 : 0`.
    pub(crate) fn is_flag(&self, id: ExprId) -> bool {
        matches!(*self.pool.node(id), Node::Ite(_, one, zero)
            if self.pool.const_value(one) == Some(U256::from(1u8))
                && self.pool.const_value(zero) == Some(U256::ZERO))
    }

    fn product_of(&mut self, monomial: Monomial) -> ExprId {
        let mut atoms = monomial.atoms();
        let first = atoms.next().unwrap_or(NO_ATOM);
        atoms.fold(first, |product, atom| self.raw(BinOp::Mul, product, atom))
    }

    /// The word `op(a, b)` as it stands, without the constructors' folds, which could take a
    /// normal sum apart again; commutative operands in ID order, as the constructors put them.
    fn raw(&mut self, op: BinOp, a: ExprId, b: ExprId) -> ExprId {
        let (a, b) = if op.is_commutative() && b < a {
            (b, a)
        } else {
            (a, b)
        };
        self.pool.intern(Node::Bin(op, a, b), WORD)
    }

    fn normal_of(&self, id: ExprId) -> Option<ExprId> {
        self.forms.get(id.index()).copied().flatten()
    }

    pub(crate) fn set_normal(&mut self, id: ExprId, normal: ExprId) {
        if self.forms.len() <= id.index() {
            self.forms.resize(self.pool.len().max(id.index() + 1), None);
        }
        if let Some(slot) = self.forms.get_mut(id.index()) {
            *slot = Some(normal);
        }
    }

    fn set_poly(&mut self, id: ExprId, poly: Poly) {
        if self.polys.len() <= id.index() {
            self.polys.resize(self.pool.len().max(id.index() + 1), None);
        }
        if let Some(slot) = self.polys.get_mut(id.index()) {
            *slot = Some(poly);
        }
    }
}

/// The inverse of an odd word modulo `2^256`: `odd * odd` is 1 modulo 8, and each Newton step
/// doubles the bits that are right.
pub(crate) fn inverse(odd: U256) -> U256 {
    let two = U256::from(2u8);
    (0..7).fold(odd, |x, _| {
        x.wrapping_mul(two.wrapping_sub(odd.wrapping_mul(x)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn an_inverse_undoes_its_odd_word(bytes in any::<[u8; 32]>()) {
            let odd = U256::from_be_bytes(bytes) | U256::from(1u8);
            prop_assert_eq!(odd.wrapping_mul(inverse(odd)), U256::from(1u8));
        }
    }
}
