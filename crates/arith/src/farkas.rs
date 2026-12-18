use crate::Rat;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rel {
    Le,
    Lt,
    Ge,
    Gt,
}

/// `Σ coefficient·x_i rel constant` over the caller's variables, independent of how the simplex
/// represents it, so certificates are checked against the input rather than the solver's state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constraint {
    pub terms: Vec<(usize, Rat)>,
    pub rel: Rel,
    pub constant: Rat,
}

/// A constraint's parts, borrowed: what certificates read. The solver's atoms state their
/// bounds this way over terms they share, where each kept two owned copies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Side<'a> {
    pub terms: &'a [(usize, Rat)],
    pub rel: Rel,
    pub constant: &'a Rat,
}

impl<'a> From<&'a Constraint> for Side<'a> {
    fn from(c: &'a Constraint) -> Self {
        Side {
            terms: &c.terms,
            rel: c.rel,
            constant: &c.constant,
        }
    }
}

impl Constraint {
    pub fn holds(&self, values: &[Rat]) -> bool {
        let lhs = self.terms.iter().fold(Rat::ZERO, |sum, (x, c)| {
            let value = values.get(*x).unwrap_or(&Rat::ZERO);
            &sum + &(c * value)
        });
        match self.rel {
            Rel::Le => lhs <= self.constant,
            Rel::Lt => lhs < self.constant,
            Rel::Ge => lhs >= self.constant,
            Rel::Gt => lhs > self.constant,
        }
    }
}

/// Whether the constraints, each multiplied by its positive multiplier and summed, give a
/// contradiction: every variable cancels and the sum reads `0 ≤ c` with `c < 0`, or `0 < c`
/// with `c ≤ 0`.
pub fn refutes<'a>(certificate: &[(impl Into<Side<'a>> + Copy, Rat)]) -> bool {
    let mut terms = Vec::new();
    let mut constant = Rat::ZERO;
    let mut strict = false;
    for (constraint, multiplier) in certificate {
        let constraint: Side<'a> = (*constraint).into();
        if !multiplier.is_positive() {
            return false;
        }
        // Each constraint as `Σ a·x ≤ c` or `Σ a·x < c`.
        let k = match constraint.rel {
            Rel::Le | Rel::Lt => multiplier.clone(),
            Rel::Ge | Rel::Gt => -multiplier,
        };
        strict |= matches!(constraint.rel, Rel::Lt | Rel::Gt);
        terms.extend(constraint.terms.iter().map(|(x, a)| (*x, a * &k)));
        constant = &constant + &(constraint.constant * &k);
    }
    sums(terms).iter().all(Rat::is_zero)
        && (constant.is_negative() || (strict && constant.is_zero()))
}

/// Whether integer equalities refute by divisibility. Each `(le, ge, multiplier)` is a pair
/// `t ≤ v`, `t ≥ v` over the same terms, so `t = v`. Their weighted sum `Σ a·t = Σ a·v` is a
/// linear form over integer variables, which only takes multiples of its coefficients' GCD,
/// so a constant that isn't one is a contradiction. `integer` says which variables are
/// integers; a variable outside it voids the certificate.
pub fn gcd_refutes<'a>(
    equalities: &[(impl Into<Side<'a>> + Copy, impl Into<Side<'a>> + Copy, Rat)],
    integer: impl Fn(usize) -> bool,
) -> bool {
    let mut terms = Vec::new();
    let mut constant = Rat::ZERO;
    for (le, ge, multiplier) in equalities {
        let (le, ge): (Side<'a>, Side<'a>) = ((*le).into(), (*ge).into());
        let pair = le.rel == Rel::Le
            && ge.rel == Rel::Ge
            && le.terms == ge.terms
            && le.constant == ge.constant;
        if !pair {
            return false;
        }
        for (x, a) in le.terms {
            if !integer(*x) {
                return false;
            }
            terms.push((*x, a * multiplier));
        }
        constant = &constant + &(le.constant * multiplier);
    }
    let g = sums(terms).iter().fold(Rat::ZERO, |g, a| g.gcd(a));
    if g.is_zero() {
        !constant.is_zero()
    } else {
        !(&constant / &g).is_integer()
    }
}

/// Each variable's total over `terms`, in variable order: a sort and one pass over runs, where
/// a tree keyed by variable rebalanced on every term.
fn sums(mut terms: Vec<(usize, Rat)>) -> Vec<Rat> {
    terms.sort_by_key(|&(x, _)| x);
    let mut totals: Vec<(usize, Rat)> = Vec::with_capacity(terms.len());
    for (x, a) in terms {
        match totals.last_mut() {
            Some((last, sum)) if *last == x => *sum = &*sum + &a,
            Some(_) | None => totals.push((x, a)),
        }
    }
    totals.into_iter().map(|(_, sum)| sum).collect()
}
