//! Polynomials with rational coefficients for the univariate cell lemma: products expanded into
//! their factors and equations substituted, until a constraint is a polynomial in one variable,
//! whose real roots then bound the integers where its sign is the one at the model.

use std::collections::{BTreeMap, BTreeSet};

use crate::Rat;

/// Variables with their exponents, sorted by variable; empty for the constant term.
type Monomial = Vec<(usize, u32)>;

/// `Σ coefficient·monomial`, with no zero coefficients.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Poly(BTreeMap<Monomial, Rat>);

impl Poly {
    /// `Σ aᵢ·vᵢ + constant`.
    pub(crate) fn linear(terms: &[(usize, Rat)], constant: &Rat) -> Poly {
        let mut p = Poly::default();
        p.add_term(Vec::new(), constant);
        for (v, a) in terms {
            p.add_term(vec![(*v, 1)], a);
        }
        p
    }

    pub(crate) fn var(v: usize) -> Poly {
        Poly::linear(&[(v, Rat::ONE)], &Rat::ZERO)
    }

    fn add_term(&mut self, m: Monomial, a: &Rat) {
        if a.is_zero() {
            return;
        }
        let sum = match self.0.get(&m) {
            Some(old) => old + a,
            None => a.clone(),
        };
        if sum.is_zero() {
            self.0.remove(&m);
        } else {
            self.0.insert(m, sum);
        }
    }

    pub(crate) fn plus(&self, other: &Poly) -> Poly {
        let mut sum = self.clone();
        for (m, a) in &other.0 {
            sum.add_term(m.clone(), a);
        }
        sum
    }

    pub(crate) fn scaled(&self, k: &Rat) -> Poly {
        if k.is_zero() {
            return Poly::default();
        }
        Poly(self.0.iter().map(|(m, a)| (m.clone(), a * k)).collect())
    }

    pub(crate) fn times(&self, other: &Poly) -> Poly {
        let mut product = Poly::default();
        for (m, a) in &self.0 {
            for (n, b) in &other.0 {
                product.add_term(merge(m, n), &(a * b));
            }
        }
        product
    }

    /// The polynomial with `v` replaced by `by`.
    pub(crate) fn substitute(&self, v: usize, by: &Poly) -> Poly {
        let mut powers: Vec<Poly> = vec![Poly::linear(&[], &Rat::ONE)];
        let mut out = Poly::default();
        for (m, a) in &self.0 {
            let Some(e) = m.iter().find(|(x, _)| *x == v).map(|(_, e)| *e) else {
                out.add_term(m.clone(), a);
                continue;
            };
            let e = usize::try_from(e).unwrap_or(usize::MAX);
            while powers.len() <= e {
                let next = powers.last().map_or_default(|p| p.times(by));
                powers.push(next);
            }
            let rest: Monomial = m.iter().filter(|(x, _)| *x != v).copied().collect();
            let Some(power) = powers.get(e) else {
                continue;
            };
            for (n, b) in &power.0 {
                out.add_term(merge(&rest, n), &(a * b));
            }
        }
        out
    }

    pub(crate) fn vars(&self) -> BTreeSet<usize> {
        self.0.keys().flatten().map(|(v, _)| *v).collect()
    }

    pub(crate) fn mentions(&self, v: usize) -> bool {
        self.0.keys().flatten().any(|(x, _)| *x == v)
    }

    pub(crate) fn is_linear(&self) -> bool {
        self.degree() <= 1
    }

    /// The variables in monomials of degree 2 or more.
    pub(crate) fn nonlinear_vars(&self) -> BTreeSet<usize> {
        self.0
            .keys()
            .filter(|m| degree(m) >= 2)
            .flatten()
            .map(|(v, _)| *v)
            .collect()
    }

    pub(crate) fn degree(&self) -> u32 {
        self.0.keys().map(degree).max().unwrap_or(0)
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// The most [bits](Rat::bits) of any coefficient.
    pub(crate) fn bits(&self) -> u64 {
        self.0.values().map(Rat::bits).max().unwrap_or(0)
    }

    /// `v`'s coefficient when `v` occurs only as the monomial `v` itself.
    pub(crate) fn alone(&self, v: usize) -> Option<Rat> {
        let mut coefficient = None;
        for (m, a) in &self.0 {
            match m.as_slice() {
                [(x, 1)] if *x == v => coefficient = Some(a.clone()),
                other if other.iter().any(|(x, _)| *x == v) => return None,
                _ => {}
            }
        }
        coefficient
    }

    /// The coefficients in `x`, constant first, when no other variable occurs.
    pub(crate) fn univariate(&self, x: usize) -> Option<Vec<Rat>> {
        let mut coefficients = vec![Rat::ZERO; usize::try_from(self.degree()).ok()? + 1];
        for (m, a) in &self.0 {
            let e = match m.as_slice() {
                [] => 0,
                [(v, e)] if *v == x => usize::try_from(*e).ok()?,
                _ => return None,
            };
            *coefficients.get_mut(e)? = a.clone();
        }
        Some(coefficients)
    }
}

fn degree(m: &Monomial) -> u32 {
    m.iter().map(|(_, e)| e).sum()
}

fn merge(m: &Monomial, n: &Monomial) -> Monomial {
    let mut exponents: BTreeMap<usize, u32> = m.iter().copied().collect();
    for (v, e) in n {
        *exponents.entry(*v).or_default() += e;
    }
    exponents.into_iter().collect()
}

/// `q(t)` for coefficients constant first (Horner).
pub(crate) fn eval(q: &[Rat], t: &Rat) -> Rat {
    q.iter().rev().fold(Rat::ZERO, |acc, a| &(&acc * t) + a)
}

fn trim(mut q: Vec<Rat>) -> Vec<Rat> {
    while q.last().is_some_and(Rat::is_zero) {
        q.pop();
    }
    q
}

fn derivative(q: &[Rat]) -> Vec<Rat> {
    q.iter()
        .enumerate()
        .skip(1)
        .map(|(i, a)| a * &Rat::int(i64::try_from(i).unwrap_or(i64::MAX)))
        .collect()
}

/// The quotient and remainder of `a` divided by `b`, which has a nonzero leading coefficient.
fn divide(a: &[Rat], b: &[Rat]) -> (Vec<Rat>, Vec<Rat>) {
    let mut r = trim(a.to_vec());
    let (Some(lead), Some(db)) = (b.last(), b.len().checked_sub(1)) else {
        return (Vec::new(), r);
    };
    let mut quotient = vec![Rat::ZERO; r.len().saturating_sub(db)];
    while r.len() > db && !r.is_empty() {
        let shift = r.len() - 1 - db;
        let Some(top) = r.last() else { break };
        let k = top / lead;
        for (i, c) in b.iter().enumerate() {
            if let Some(slot) = r.get_mut(shift + i) {
                *slot = &*slot - &(&k * c);
            }
        }
        if let Some(slot) = quotient.get_mut(shift) {
            *slot = k;
        }
        r.pop();
        r = trim(r);
    }
    (trim(quotient), r)
}

/// `q` scaled by a positive factor to a leading coefficient of ±1, which keeps its signs.
fn normalized(q: Vec<Rat>) -> Vec<Rat> {
    match q.last().map(Rat::abs) {
        Some(lead) if !lead.is_zero() => q.iter().map(|a| a / &lead).collect(),
        Some(_) | None => q,
    }
}

/// A Sturm sequence of the square-free part of a polynomial: the number of its distinct real
/// roots in `(a, b]` is `changes(a) − changes(b)`.
pub(crate) struct Sturm(Vec<Vec<Rat>>);

impl Sturm {
    /// `None` for a constant polynomial.
    pub(crate) fn new(q: &[Rat]) -> Option<Sturm> {
        let q = trim(q.to_vec());
        if q.len() < 2 {
            return None;
        }
        // gcd(q, q′) by Euclid; dividing it out leaves each root once.
        let (mut divisor, mut rest) = (q.clone(), derivative(&q));
        while !rest.is_empty() {
            let (_, remainder) = divide(&divisor, &rest);
            divisor = rest;
            rest = normalized(remainder);
        }
        let (square_free, _) = divide(&q, &divisor);
        let first = normalized(square_free);
        let mut sequence = vec![first.clone(), normalized(derivative(&first))];
        while let [.., before, last] = sequence.as_slice() {
            let (_, remainder) = divide(before, last);
            if remainder.is_empty() {
                break;
            }
            sequence.push(normalized(remainder.iter().map(|c| -c).collect()));
        }
        Some(Sturm(sequence))
    }

    /// Sign changes of the sequence at `t`, zeros skipped.
    pub(crate) fn changes(&self, t: &Rat) -> usize {
        let mut count = 0;
        let mut last: Option<bool> = None;
        for p in &self.0 {
            let v = eval(p, t);
            if v.is_zero() {
                continue;
            }
            let positive = v.is_positive();
            if last.is_some_and(|l| l != positive) {
                count += 1;
            }
            last = Some(positive);
        }
        count
    }

    /// Whether the square-free part vanishes at `t`.
    fn is_root(&self, t: &Rat) -> bool {
        self.0.first().is_some_and(|p| eval(p, t).is_zero())
    }
}

/// `1 + max |aᵢ / aₙ|`, above the absolute value of every real root (Cauchy's bound).
fn root_bound(q: &[Rat]) -> Option<Rat> {
    let q = trim(q.to_vec());
    let lead = q.last()?.abs();
    let most = q
        .iter()
        .take(q.len() - 1)
        .map(|a| &a.abs() / &lead)
        .max()
        .unwrap_or(Rat::ZERO);
    Some(&most + &Rat::ONE)
}

/// The integers around `x0`, where `q(x0) ≠ 0`, with no real root of `q` between them and `x0`:
/// `[L, H]`, each `None` when no root lies on that side. `q` keeps its sign at `x0` on every
/// integer of the cell. With no integer between `x0` and the root below it, `L = ⌈x0⌉`; with none
/// up to the root above, `H = ⌊x0⌋`. Either excludes a fractional `x0`, and with both the cell
/// holds no integer.
pub(crate) fn integer_cell(q: &[Rat], x0: &Rat) -> (Option<Rat>, Option<Rat>) {
    let (Some(sturm), Some(bound)) = (Sturm::new(q), root_bound(q)) else {
        return (None, None);
    };
    let two = Rat::int(2);
    let at_x0 = sturm.changes(x0);
    // Above: the smallest integer t > x0 with a root in (x0, t].
    let above = |t: &Rat| t > x0 && at_x0 > sturm.changes(t);
    let mut high = None;
    let top = bound.ceil();
    if above(&top) {
        let (mut lo, mut hi) = (x0.floor(), top);
        while &hi - &lo > Rat::ONE {
            let mid = (&lo + &hi).div_floor(&two);
            if above(&mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        high = Some(&hi - &Rat::ONE);
    }
    // Below: the largest integer s < x0 with a root in [s, x0).
    let below = |s: &Rat| s < x0 && sturm.changes(s) + usize::from(sturm.is_root(s)) > at_x0;
    let mut low = None;
    let bottom = (-&bound).floor();
    if below(&bottom) {
        let (mut lo, mut hi) = (bottom, x0.ceil());
        while &hi - &lo > Rat::ONE {
            let mid = (&lo + &hi).div_floor(&two);
            if below(&mid) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        low = Some(&lo + &Rat::ONE);
    }
    (low, high)
}

/// Whether `q` turns, its derivative having a real root strictly between `low` and `high`
/// (each `None` for unbounded).
pub(crate) fn turns_within(q: &[Rat], low: Option<&Rat>, high: Option<&Rat>) -> bool {
    let dq = derivative(q);
    let (Some(sturm), Some(bound)) = (Sturm::new(&dq), root_bound(&dq)) else {
        return false;
    };
    let low = low
        .cloned()
        .unwrap_or_else(|| &(-&bound).floor() - &Rat::ONE);
    let high = high.cloned().unwrap_or_else(|| &bound.ceil() + &Rat::ONE);
    if low >= high {
        return false;
    }
    // Roots in (low, high) = roots in (low, high] minus a root at high.
    sturm.changes(&low) > sturm.changes(&high) + usize::from(sturm.is_root(&high))
}

/// Whether `q` has no real root in `[low, high]`, by its Sturm sequence; checks a cell.
pub(crate) fn root_free(q: &[Rat], low: &Rat, high: &Rat) -> bool {
    let Some(sturm) = Sturm::new(q) else {
        return true;
    };
    low > high || (!sturm.is_root(low) && sturm.changes(low) == sturm.changes(high))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i64) -> Rat {
        Rat::int(n)
    }

    fn q(coefficients: &[i64]) -> Vec<Rat> {
        coefficients.iter().map(|c| r(*c)).collect()
    }

    #[test]
    fn a_double_root_bounds_the_cell_on_its_side() {
        // (x − 5)² at 9: the root 5 is below, nothing above.
        let square = q(&[25, -10, 1]);
        assert_eq!(integer_cell(&square, &r(9)), (Some(r(6)), None));
        assert_eq!(integer_cell(&square, &r(1)), (None, Some(r(4))));
    }

    #[test]
    fn distinct_roots_bound_the_cell_between_them() {
        // (x − 3)(x − 10), negative between its roots.
        let quadratic = q(&[30, -13, 1]);
        assert_eq!(integer_cell(&quadratic, &r(5)), (Some(r(4)), Some(r(9))));
        assert_eq!(integer_cell(&quadratic, &r(20)), (Some(r(11)), None));
    }

    #[test]
    fn irrational_roots_round_inwards() {
        // x² − 2 at 0: roots ±1.41…, so the cell is [−1, 1].
        let two = q(&[-2, 0, 1]);
        assert_eq!(integer_cell(&two, &r(0)), (Some(r(-1)), Some(r(1))));
    }

    #[test]
    fn a_fractional_point_next_to_a_root_has_a_cell_above_it() {
        // x − 3 at 3.5: the root is in [3, 3.5), so L = 4 > x0, and no root
        // bounds the cell above.
        let line = q(&[-3, 1]);
        let x0 = Rat::new(7, 2).unwrap();
        assert_eq!(integer_cell(&line, &x0), (Some(r(4)), None));
    }

    #[test]
    fn a_cube_has_one_real_root() {
        // x³ − 8 at 100: one real root, 2.
        let cube = q(&[-8, 0, 0, 1]);
        assert_eq!(integer_cell(&cube, &r(100)), (Some(r(3)), None));
        assert!(root_free(&cube, &r(3), &r(100)));
        assert!(!root_free(&cube, &r(2), &r(100)));
    }

    #[test]
    fn substitution_expands_powers() {
        // (x·y)[y := x + 1] = x² + x.
        let xy = Poly::var(0).times(&Poly::var(1));
        let x_plus_one = Poly::linear(&[(0, r(1))], &r(1));
        let expanded = xy.substitute(1, &x_plus_one);
        assert_eq!(expanded.univariate(0), Some(q(&[0, 1, 1])));
        assert_eq!(expanded.nonlinear_vars(), BTreeSet::from([0]));
    }
}
