use std::borrow::Cow;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use fixedbitset::FixedBitSet;
use platsat::core::ExplainTheoryArg;
use platsat::theory::TheoryArg;
use platsat::{Callbacks, Lit, SolverInterface, SolverOpts, lbool};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::poly::{self, Poly};
use crate::{
    Asserted, Conflict, Constraint, Delta, Rat, Rel, Side, Simplex, Tag, Var, diophantine,
    gcd_refutes, refutes,
};

/// The most fixed variables [`Arith::diophantine`] solves together; its column operations grow
/// coefficients, which on 256-bit rows costs more than the search they save.
const DIOPHANTINE_EQUATIONS: usize = 64;

/// The most terms, the highest degree and the widest coefficient a polynomial reaches while
/// [`Arith::cells`] reduces a constraint; past any of them the constraint is left to the other
/// lemmas, so substitution can't grow without bound on wide queries. Fixed factors keep a
/// product's degree at zero, so only the width stops a chain of squares such as `x ** b`'s with
/// `x` fixed, whose coefficient doubles its bits each step. 2048 bits hold a degree-4 product of
/// 256-bit words with room to spare.
const CELL_TERMS: usize = 32;
const CELL_DEGREE: u32 = 4;
const CELL_BITS: u64 = 2048;
/// The most substitutions one reduction makes.
const CELL_STEPS: usize = 256;

/// The most cell lemmas one round adds.
const CELL_LEMMAS: usize = 8;
/// The most rounds of cell lemmas in one solver; they don't count toward the lemma limit (see
/// [`Arith::cells`]).
const CELL_ROUNDS: u64 = 4;

/// The [`Arith::by_sat_var`] entry of a SAT variable that is no atom's.
const NO_ATOM: u32 = u32::MAX;

/// Work limits for a solver, counted over all its solves. Each counts work, never time, so an
/// answer depends only on the queries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Conflicts learnt by the SAT search.
    pub conflicts: u64,
    /// Simplex pivots.
    pub pivots: u64,
    /// Branch-and-bound splits on fractional integer variables.
    pub branches: u64,
    /// Rounds of theory lemmas: bounds the rows or products imply, and lemmas about products.
    /// Rounds of cell lemmas, of only axioms and of only narrow product bounds don't count.
    pub lemmas: u64,
    /// Big-number arithmetic, in 64-bit words of the operands ([`crate::rat_work`]).
    pub arith: u64,
}

/// Work done by a solver so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    pub conflicts: u64,
    pub pivots: u64,
    pub branches: u64,
    pub lemmas: u64,
    pub arith: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// A value for every variable, integral where the variable is an integer, that satisfies
    /// the clauses.
    Sat(Vec<Rat>),
    /// Every conflict among the rows or equations on the way had a checked certificate, Farkas
    /// or GCD. Two contradicting bounds on one variable need none.
    Unsat,
    /// A limit ran out, or a theory conflict or lemma failed its check (an engine bug, so the
    /// answer is withheld rather than trusted).
    Unknown,
}

/// The work counters shared by the theory, which counts, and the SAT callbacks, which stop the
/// search once any counter passes its limit.
#[derive(Debug)]
struct Meter {
    limits: Limits,
    conflicts: Cell<u64>,
    pivots: Cell<u64>,
    branches: Cell<u64>,
    lemmas: Cell<u64>,
    /// [`crate::rat_work`] when the solver was made.
    arith_start: u64,
}

impl Meter {
    fn arith(&self) -> u64 {
        crate::rat_work().saturating_sub(self.arith_start)
    }

    fn exceeded(&self) -> bool {
        self.conflicts.get() > self.limits.conflicts
            || self.pivots.get() > self.limits.pivots
            || self.branches.get() > self.limits.branches
            || self.lemmas.get() > self.limits.lemmas
            || self.arith() > self.limits.arith
    }
}

struct Budget(Rc<Meter>);

impl Callbacks for Budget {
    fn on_new_clause(&mut self, _: &[Lit], _: platsat::clause::Kind) {
        self.0.conflicts.set(self.0.conflicts.get() + 1);
    }

    fn stop(&self) -> bool {
        self.0.exceeded()
    }
}

/// `subject ≤ upper` when its literal is true, `subject ≥ lower` when false. Over the caller's
/// variables, for checking certificates, these bounds read through the subject's definition
/// (see [`Arith::side`]).
#[derive(Clone, Debug)]
struct Atom {
    lit: Lit,
    subject: Var,
    upper: Delta,
    lower: Delta,
    /// The literal this atom's literal was last propagated from, for its explanation.
    reason: Option<Lit>,
}

/// Linear arithmetic over rationals and integers on top of the platsat CDCL search: atoms are
/// bounds on simplex variables, the simplex checks each partial assignment, and fractional
/// integer values are split on fresh atoms (branch and bound).
pub struct Solver {
    sat: platsat::Solver<Budget>,
    theory: Arith,
    meter: Rc<Meter>,
    true_lit: Lit,
}

impl Solver {
    pub fn new(limits: Limits) -> Solver {
        let meter = Rc::new(Meter {
            limits,
            conflicts: Cell::new(0),
            pivots: Cell::new(0),
            branches: Cell::new(0),
            lemmas: Cell::new(0),
            arith_start: crate::rat_work(),
        });
        let mut sat = platsat::Solver::new(SolverOpts::default(), Budget(Rc::clone(&meter)));
        let true_lit = Lit::new(sat.new_var_default(), true);
        sat.add_clause([true_lit]);
        let theory = Arith {
            simplex: Simplex::new(),
            inputs: Vec::new(),
            integer: FixedBitSet::new(),
            integral: FixedBitSet::new(),
            definitions: Vec::new(),
            products: Vec::new(),
            clauses: Vec::new(),
            atoms: Vec::new(),
            by_sat_var: Vec::new(),
            by_bound: Vec::new(),
            slacks: FxHashMap::default(),
            seen: 0,
            levels: Vec::new(),
            model: None,
            candidates: Vec::new(),
            uncertified: false,
            meter: Rc::clone(&meter),
            explanation: Vec::new(),
            pins: FxHashMap::default(),
            linearized: FxHashSet::default(),
            identities: Vec::new(),
            axioms: Vec::new(),
            solved_fixings: None,
            cell_rounds: 0,
            reductions: None,
        };
        Solver {
            sat,
            theory,
            meter,
            true_lit,
        }
    }

    /// A new variable; its index is its position in a `Sat` model and in `Constraint` terms.
    pub fn new_var(&mut self, integer: bool) -> usize {
        let x = self.theory.simplex.new_var();
        let index = self.theory.inputs.len();
        self.theory.define(x, integer, vec![(index, Rat::ONE)]);
        let flags = &mut self.theory.integer;
        let i = flags.len();
        flags.grow(i + 1);
        flags.set(i, integer);
        self.theory.inputs.push(x);
        self.theory.inputs.len() - 1
    }

    /// Constrains `p = x·y` for integer variables. The product is nonlinear, so the theory
    /// enforces it lazily: each model that gets it wrong gets lemmas that exclude it.
    ///
    /// Each pair of products with a common factor also gets order lemmas up front (as in
    /// Z3's and MathSAT's nonlinear solvers): for `p = x·y` and `q = x·z` over integers,
    /// `x ≥ 1 ∧ y > z → p − q ≥ x`, `x ≤ −1 ∧ y > z → p − q ≤ x`, the same with `y` and `z`
    /// swapped, and `y = z → p = q`. They are linear, hold for every value, and use no model
    /// point, so they add no large coefficients however wide the variables are.
    pub fn product(&mut self, p: usize, x: usize, y: usize) {
        let new = Product { p, x, y };
        for k in 0..self.theory.products.len() {
            let Some(&old) = self.theory.products.get(k) else {
                break;
            };
            for (shared, ours, theirs) in common_factors(new, old) {
                self.order_lemmas(shared, (p, ours), (old.p, theirs));
            }
        }
        self.theory.products.push(new);
    }

    /// `Σ cᵢ·vᵢ + c = 0`, an identity that holds whenever every product is right, such as
    /// distributivity between products. Like the other ground axioms it becomes a lemma only
    /// when a model breaks it, so a query it doesn't bear on gets no atoms for it.
    pub fn identity(&mut self, terms: Vec<(usize, Rat)>, constant: Rat) {
        self.theory.identities.push(Identity {
            terms,
            constant,
            added: false,
        });
    }

    /// A clause of constraints that holds whenever every product is right, such as `q ≤ x`
    /// for `q = x / y`. It becomes a lemma only when a model breaks it, as the identities do:
    /// stated up front, the division facts lost 28 Quotient models and doubled TestReturnBomb's
    /// time (v18).
    pub fn axiom(&mut self, clause: Vec<Constraint>) {
        self.theory.axioms.push(Axiom {
            clause,
            added: false,
        });
    }

    /// Order lemmas for `p = x·y` and `q = x·z` (see [`Solver::product`]).
    #[expect(
        clippy::many_single_char_names,
        reason = "the names are the lemmas' own, as stated on `product`"
    )]
    fn order_lemmas(&mut self, x: usize, (p, y): (usize, usize), (q, z): (usize, usize)) {
        let one = Rat::ONE;
        let minus_one = -&one;
        let constraint = |terms: &[(usize, &Rat)], rel, constant: &Rat| Constraint {
            terms: terms.iter().map(|(v, a)| (*v, (*a).clone())).collect(),
            rel,
            constant: constant.clone(),
        };
        let x_pos = self.atom(&constraint(&[(x, &one)], Rel::Ge, &one));
        let x_neg = self.atom(&constraint(&[(x, &one)], Rel::Le, &minus_one));
        let y_above = self.atom(&constraint(&[(y, &one), (z, &minus_one)], Rel::Ge, &one));
        let z_above = self.atom(&constraint(&[(z, &one), (y, &minus_one)], Rel::Ge, &one));
        let gap = |me: &mut Solver, hi: usize, lo: usize, rel| {
            me.atom(&constraint(
                &[(hi, &one), (lo, &minus_one), (x, &minus_one)],
                rel,
                &Rat::ZERO,
            ))
        };
        let p_over = gap(self, p, q, Rel::Ge);
        let q_over = gap(self, q, p, Rel::Ge);
        let p_under = gap(self, p, q, Rel::Le);
        let q_under = gap(self, q, p, Rel::Le);
        let same_le = self.atom(&constraint(
            &[(p, &one), (q, &minus_one)],
            Rel::Le,
            &Rat::ZERO,
        ));
        let same_ge = self.atom(&constraint(
            &[(p, &one), (q, &minus_one)],
            Rel::Ge,
            &Rat::ZERO,
        ));
        for clause in [
            [!x_pos, !y_above, p_over],
            [!x_pos, !z_above, q_over],
            [!x_neg, !y_above, p_under],
            [!x_neg, !z_above, q_under],
            [y_above, z_above, same_le],
            [y_above, z_above, same_ge],
        ] {
            self.add_clause(&clause);
        }
    }

    /// A fresh Boolean variable for the caller's own clauses.
    pub fn new_lit(&mut self) -> Lit {
        Lit::new(self.sat.new_var_default(), true)
    }

    /// The literal for a constraint over this solver's variables. Constraints that normalize to
    /// the same bound share a literal (or its negation).
    pub fn atom(&mut self, c: &Constraint) -> Lit {
        let Some(normal) = self.theory.normalize(c) else {
            let empty = Constraint {
                terms: Vec::new(),
                rel: c.rel,
                constant: c.constant.clone(),
            };
            return if empty.holds(&[]) {
                self.true_lit
            } else {
                !self.true_lit
            };
        };
        let (index, positive) = self.theory.atom_for(&normal, || self.sat.new_var_default());
        let lit = self
            .theory
            .atoms
            .get(index)
            .map_or(self.true_lit, |a| a.lit);
        if positive { lit } else { !lit }
    }

    /// The literal of `x rel constant` for a variable of the caller's: the atom
    /// [`Solver::atom`] makes for that one-term constraint, without building and normalizing
    /// one. Fresh variables get two such bounds each, most of the atoms a query makes.
    pub fn bound(&mut self, x: usize, rel: Rel, constant: Rat) -> Lit {
        let Some(&subject) = self.theory.inputs.get(x) else {
            return self.atom(&Constraint {
                terms: vec![(x, Rat::ONE)],
                rel,
                constant,
            });
        };
        let normal = Normal {
            subject,
            integer: self.theory.integer.contains(x),
            rel,
            constant,
        };
        let (index, positive) = self.theory.atom_for(&normal, || self.sat.new_var_default());
        let lit = self
            .theory
            .atoms
            .get(index)
            .map_or(self.true_lit, |a| a.lit);
        if positive { lit } else { !lit }
    }

    pub fn add_clause(&mut self, lits: &[Lit]) {
        self.theory.clauses.push(lits.to_vec());
        self.sat.add_clause(lits.iter().copied());
    }

    pub fn solve(&mut self) -> Answer {
        self.theory.model = None;
        self.theory.candidates.clear();
        let result = self
            .sat
            .solve_limited_preserving_trail_th(&mut self.theory, &[]);
        let answer = if self.theory.uncertified || self.meter.exceeded() {
            Answer::Unknown
        } else if result == lbool::TRUE {
            self.theory
                .model
                .clone()
                .map_or(Answer::Unknown, Answer::Sat)
        } else if result == lbool::FALSE {
            Answer::Unsat
        } else {
            Answer::Unknown
        };
        self.sat.pop_model(&mut self.theory);
        answer
    }

    /// The integral models of the last search that got a product wrong, oldest first. After an
    /// `Unknown`, a caller can evaluate its own constraints at them: one that satisfies them
    /// is a model, though the search never reached it.
    pub fn candidates(&self) -> &[Vec<Rat>] {
        &self.theory.candidates
    }

    /// The value of a literal in the last `Sat` answer: an atom's is its constraint's at the
    /// model, which can differ from the search's assignment when the model was patched (see
    /// `Arith::patched`); any other literal's is the search's.
    pub fn value(&self, lit: Lit) -> Option<bool> {
        if let (Some(model), Some(atom)) = (&self.theory.model, self.theory.atom_of(lit)) {
            let side = self.theory.side(atom, true)?;
            return holds(side, model).map(|v| v == (lit == atom.lit));
        }
        let v = self.sat.raw_value_lit(lit);
        if v == lbool::TRUE {
            Some(true)
        } else if v == lbool::FALSE {
            Some(false)
        } else {
            None
        }
    }

    pub fn work(&self) -> Work {
        Work {
            conflicts: self.meter.conflicts.get(),
            pivots: self.meter.pivots.get(),
            branches: self.meter.branches.get(),
            lemmas: self.meter.lemmas.get(),
            arith: self.meter.arith(),
        }
    }
}

/// A constraint in normal form: `subject rel constant`, where the subject is one of the caller's
/// variables or a slack for a sum.
struct Normal {
    subject: Var,
    integer: bool,
    rel: Rel,
    constant: Rat,
}

/// `p = x·y` over caller variables.
#[derive(Clone, Copy, Debug)]
struct Product {
    p: usize,
    x: usize,
    y: usize,
}

/// `Σ coefficient·x + constant = 0` over the caller's variables, and whether it was added as a
/// lemma yet.
#[derive(Clone, Debug)]
struct Identity {
    terms: Vec<(usize, Rat)>,
    constant: Rat,
    added: bool,
}

/// A clause of constraints over the caller's variables (see [`Solver::axiom`]), and whether it
/// was added as a lemma yet.
#[derive(Clone, Debug)]
struct Axiom {
    clause: Vec<Constraint>,
    added: bool,
}

struct Arith {
    simplex: Simplex,
    /// Per caller variable: its simplex variable and whether it is an integer.
    inputs: Vec<Var>,
    integer: FixedBitSet,
    /// Per simplex variable: whether it only takes integer values (an integer input, or a
    /// slack over integer inputs, whose coefficients are integers once normalized).
    integral: FixedBitSet,
    /// Per simplex variable: its terms over the caller's variables, for atoms on it.
    definitions: Vec<Vec<(usize, Rat)>>,
    products: Vec<Product>,
    /// The caller's clauses, for checking a patched model.
    clauses: Vec<Vec<Lit>>,
    atoms: Vec<Atom>,
    /// By SAT variable index, its atom's index, or `NO_ATOM`: a flat column where a hash map
    /// paid a hash on every trail literal.
    by_sat_var: Vec<u32>,
    /// By subject variable, its bound atoms as `(upper, atom)` sorted by `upper`: a short list
    /// per variable, searched by bisection, where a tree keyed by `(variable, bound)` compared
    /// the variable at every node.
    by_bound: Vec<Vec<(Delta, usize)>>,
    /// The slack variable for each normalized term list; lookup only.
    slacks: FxHashMap<Vec<(usize, Rat)>, Var>,
    /// Trail literals already asserted in the simplex, and that count at each level.
    seen: usize,
    levels: Vec<usize>,
    model: Option<Vec<Rat>>,
    /// The integral models that got a product wrong, in the order the search found them (see
    /// [`Solver::candidates`]).
    candidates: Vec<Vec<Rat>>,
    uncertified: bool,
    meter: Rc<Meter>,
    /// The clause `explain_propagation_clause` returns.
    explanation: Vec<Lit>,
    /// The factor values each product was last pinned at, by product index.
    pins: FxHashMap<usize, (Rat, Rat)>,
    /// The products already made linear at a fixed factor: product index, which factor
    /// (`false` for `x`), and its value.
    linearized: FxHashSet<(usize, bool, Rat)>,
    /// Linear identities among products (see [`Solver::identity`]).
    identities: Vec<Identity>,
    /// Clauses that hold where the products do (see [`Solver::axiom`]).
    axioms: Vec<Axiom>,
    /// The fixed bounds [`Arith::diophantine`] last found integer-feasible, by tag.
    solved_fixings: Option<Vec<Tag>>,
    /// Rounds of cell lemmas so far (see [`Arith::cells`]).
    cell_rounds: u64,
    /// The substitutions [`Arith::cells`] uses and the constraints it reduced with them.
    reductions: Option<Reductions>,
}

/// The equations the fixed bounds give, solved for one variable each, and the asserted bounds
/// reduced with them, by tag; built again when the fixed bounds change.
struct Reductions {
    fixed: Vec<(Var, Tag, Tag)>,
    factors: FxHashMap<usize, (usize, usize)>,
    substitutions: BTreeMap<usize, (Poly, Vec<Tag>)>,
    /// The variable each fixed simplex variable's equation eliminated.
    eliminates: FxHashMap<Var, usize>,
    /// What each of `fixed` did, in order, so that a rebuild can undo the steps after the
    /// fixed bounds it shares with this one.
    steps: Vec<Option<Step>>,
    candidates: FxHashMap<Var, Cached>,
}

/// The variable `v` an equation from `x`'s fixed bounds eliminated, and the substitutions it
/// changed as they were.
struct Step {
    x: Var,
    v: usize,
    updated: Vec<(usize, (Poly, Vec<Tag>))>,
}

/// What [`Arith::candidate`] found for a simplex variable's terms, which both its bounds share,
/// kept across rebuilds of the substitutions while none of the variables it read changed.
struct Cached {
    terms: Vec<(usize, Rat)>,
    found: Option<Rc<Reduced>>,
    keep: Option<usize>,
    /// Every variable the reduction saw: a new or changed substitution or factorization for
    /// any of them could change the result.
    read: Vec<usize>,
}

/// A simplex variable's terms reduced to a polynomial in `target`, without a bound's constant.
struct Reduced {
    target: usize,
    q: Vec<Rat>,
    premises: Vec<Tag>,
}

/// A bound reduced to `q(target) rel 0`, with the bounds its substitutions used.
struct Candidate {
    rel: Rel,
    target: usize,
    q: Vec<Rat>,
    premises: Vec<Tag>,
}

impl Arith {
    /// Merges terms, scales them (to coprime integers when every variable is an integer, else to
    /// a leading coefficient of 1), makes the leading coefficient positive, and finds the
    /// subject. `None` when no variable is left.
    fn normalize(&mut self, c: &Constraint) -> Option<Normal> {
        // Callers' sums usually arrive merged already: sorted, one term per variable, no zeros.
        let terms: Cow<'_, [(usize, Rat)]> = if c.terms.is_sorted_by(|(x, _), (y, _)| x < y)
            && c.terms.iter().all(|(_, a)| !a.is_zero())
        {
            Cow::Borrowed(&c.terms)
        } else {
            let mut sorted = c.terms.clone();
            sorted.sort_by_key(|(x, _)| *x);
            let mut terms: Vec<(usize, Rat)> = Vec::with_capacity(sorted.len());
            for (x, a) in sorted {
                match terms.last_mut() {
                    Some((last, sum)) if *last == x => *sum = &*sum + &a,
                    Some(_) | None => terms.push((x, a)),
                }
            }
            terms.retain(|(_, a)| !a.is_zero());
            Cow::Owned(terms)
        };
        let lead = terms.first()?.1.clone();
        let integer = terms.iter().all(|(x, _)| self.integer.contains(*x));
        let scale = if integer {
            terms.iter().fold(Rat::ZERO, |g, (_, a)| g.gcd(a))
        } else {
            lead.abs()
        };
        let scale = if lead.is_negative() { -&scale } else { scale };
        let (terms, constant) = if scale == Rat::ONE {
            (terms, c.constant.clone())
        } else {
            let terms = terms.iter().map(|(x, a)| (*x, a / &scale)).collect();
            (Cow::Owned(terms), &c.constant / &scale)
        };
        let rel = if scale.is_negative() {
            flip(c.rel)
        } else {
            c.rel
        };
        let subject = match &*terms {
            // Scaling leaves a single term with coefficient 1.
            [(x, _)] => *self.inputs.get(*x)?,
            _ => self.slack(&terms, integer)?,
        };
        debug_assert_eq!(
            self.definitions.get(subject.index()).map(Vec::as_slice),
            Some(&*terms),
            "an atom's subject is defined by its normalized terms"
        );
        Some(Normal {
            subject,
            integer,
            rel,
            constant,
        })
    }

    fn slack(&mut self, terms: &[(usize, Rat)], integer: bool) -> Option<Var> {
        if let Some(s) = self.slacks.get(terms) {
            return Some(*s);
        }
        let def = terms
            .iter()
            .map(|(x, a)| Some((*self.inputs.get(*x)?, a.clone())))
            .collect::<Option<Vec<_>>>()?;
        let s = self.simplex.add_row(&def);
        self.define(s, integer, terms.to_vec());
        self.slacks.insert(terms.to_vec(), s);
        Some(s)
    }

    /// The atom for a normal constraint, made with `fresh` if new, and whether the constraint
    /// is the atom's literal (`true`) or its negation.
    fn atom_for(&mut self, n: &Normal, fresh: impl FnOnce() -> platsat::Var) -> (usize, bool) {
        // Every relation is `subject ≤ u` or its negation `subject > u`.
        let (upper, positive) = match (n.integer, n.rel) {
            (false, Rel::Le) => (Delta::exact(n.constant.clone()), true),
            (false, Rel::Lt) => (Delta::below(n.constant.clone()), true),
            (false, Rel::Ge) => (Delta::below(n.constant.clone()), false),
            (false, Rel::Gt) => (Delta::exact(n.constant.clone()), false),
            (true, Rel::Le) => (Delta::exact(n.constant.floor()), true),
            (true, Rel::Lt) => (Delta::exact(&n.constant.ceil() - &Rat::ONE), true),
            (true, Rel::Ge) => (Delta::exact(&n.constant.ceil() - &Rat::ONE), false),
            (true, Rel::Gt) => (Delta::exact(n.constant.floor()), false),
        };
        let index = self.bound_atom(n.subject, upper, n.integer, fresh);
        (index, positive)
    }

    fn bound_atom(
        &mut self,
        subject: Var,
        upper: Delta,
        integer: bool,
        fresh: impl FnOnce() -> platsat::Var,
    ) -> usize {
        let bounds = self
            .by_bound
            .get(subject.index())
            .map_or(&[][..], Vec::as_slice);
        if let Ok(at) = bounds.binary_search_by(|(bound, _)| bound.cmp(&upper))
            && let Some(&(_, i)) = bounds.get(at)
        {
            return i;
        }
        let lower = if integer {
            Delta::exact(&upper.real + &Rat::ONE)
        } else {
            Delta {
                real: upper.real.clone(),
                delta: &upper.delta + &Rat::ONE,
            }
        };
        let lit = Lit::new(fresh(), true);
        let index = self.atoms.len();
        let sat = lit.var().idx() as usize;
        if self.by_sat_var.len() <= sat {
            self.by_sat_var.resize(sat + 1, NO_ATOM);
        }
        if let Some(slot) = self.by_sat_var.get_mut(sat) {
            *slot = u32::try_from(index).unwrap_or(NO_ATOM);
        }
        if self.by_bound.len() <= subject.index() {
            self.by_bound.resize_with(subject.index() + 1, Vec::new);
        }
        if let Some(bounds) = self.by_bound.get_mut(subject.index()) {
            let at = bounds.partition_point(|(bound, _)| *bound < upper);
            bounds.insert(at, (upper.clone(), index));
        }
        self.atoms.push(Atom {
            lit,
            subject,
            upper,
            lower,
            reason: None,
        });
        index
    }

    /// Asserts the trail's new atom literals, then checks the simplex; raises any conflict.
    fn assert_and_check(&mut self, acts: &mut TheoryArg<'_>) -> bool {
        let trail_len = acts.model().len();
        for k in self.seen..trail_len {
            let Some(&lit) = acts.model().get(k) else {
                break;
            };
            let Some(i) = self.atom_index(lit) else {
                continue;
            };
            let Some(atom) = self.atoms.get(i) else {
                continue;
            };
            let positive = lit == atom.lit;
            let tag = Tag(u32::try_from(2 * i + usize::from(!positive)).unwrap_or(u32::MAX));
            let (subject, bound) = (
                atom.subject,
                if positive { &atom.upper } else { &atom.lower },
            );
            let result = if positive {
                self.simplex.assert_upper(subject, bound.clone(), tag)
            } else {
                self.simplex.assert_lower(subject, bound.clone(), tag)
            };
            if let Err(conflict) = result {
                self.raise(acts, &conflict);
                return false;
            }
            if !self.propagate_atoms(i, positive, acts) {
                return false;
            }
        }
        self.seen = trail_len;
        let result = self.simplex.check();
        self.meter.pivots.set(self.simplex.pivots());
        if let Err(conflict) = result {
            self.raise(acts, &conflict);
            return false;
        }
        true
    }

    /// Sets the atoms on the same subject that the bound atom `i` just asserted implies, as
    /// Dutertre and de Moura's theory propagation does: `x ≤ u` makes every `x ≤ u'` with
    /// `u' ≥ u` true, and `x ≥ l` makes every `x ≤ u'` whose negation `x ≥ l'` has `l' ≤ l`
    /// false. Without it the search guesses such atoms and learns them from simplex conflicts,
    /// dozens a query, where Z3 decides the same queries without a decision. Whether the search
    /// can go on: a propagation to a false literal is a conflict.
    fn propagate_atoms(&mut self, i: usize, positive: bool, acts: &mut TheoryArg<'_>) -> bool {
        let Some(atom) = self.atoms.get(i) else {
            return true;
        };
        let (subject, reason) = (atom.subject, if positive { atom.lit } else { !atom.lit });
        let bounds = self
            .by_bound
            .get(subject.index())
            .map_or(&[][..], Vec::as_slice);
        // The implied atoms by position in `by_bound`, read one at a time, so the loop can set
        // their reasons without first copying them out.
        let range = if positive {
            bounds.partition_point(|(bound, _)| *bound < atom.upper)..bounds.len()
        } else {
            0..bounds.partition_point(|(bound, _)| *bound < atom.lower)
        };
        for step in 0..range.len() {
            // Upward from the bound for an upper bound, downward for a lower one.
            let k = if positive {
                range.start + step
            } else {
                range.end - 1 - step
            };
            let Some(&(_, j)) = self.by_bound.get(subject.index()).and_then(|b| b.get(k)) else {
                break;
            };
            let (Some(atom), Some(other)) = (self.atoms.get(i), self.atoms.get(j)) else {
                continue;
            };
            // An atom's lower bound is its upper bound plus one unit (integers) or one δ (reals),
            // so every atom below `atom.lower` has its negation's bound at or below it too.
            debug_assert!(positive || other.lower <= atom.lower);
            let lit = if positive { other.lit } else { !other.lit };
            if j == i || acts.value_lit(lit) != lbool::UNDEF {
                if acts.value_lit(lit) == lbool::FALSE {
                    // `reason` and `!lit` contradict on one subject: a conflict of two bounds.
                    acts.raise_conflict(&[lit, !reason], false);
                    return false;
                }
                continue;
            }
            if let Some(a) = self.atoms.get_mut(j) {
                a.reason = Some(reason);
            }
            if !acts.propagate(lit) {
                return false;
            }
        }
        true
    }

    fn define(&mut self, x: Var, integer: bool, terms: Vec<(usize, Rat)>) {
        let i = x.index();
        if self.integral.len() <= i {
            self.integral.grow(i + 1);
            self.definitions.resize(i + 1, Vec::new());
        }
        self.integral.set(i, integer);
        if let Some(slot) = self.definitions.get_mut(i) {
            *slot = terms;
        }
    }

    /// Adds the bounds the rows imply as lemmas, each certified by refuting its negation with
    /// its premises; whether there were any.
    fn propagate(&mut self, acts: &mut TheoryArg<'_>) -> bool {
        let integral = &self.integral;
        let implied = self.simplex.implied(|x| integral.contains(x.index()));
        let mut added = false;
        for imp in implied {
            // `x ≥ v` is the negation of the atom `x ≤ v − 1`.
            let at = if imp.upper {
                imp.value.clone()
            } else {
                &imp.value - &Rat::ONE
            };
            let index = self.bound_atom(imp.var, Delta::exact(at), true, || acts.new_var_default());
            let Some(atom) = self.atoms.get(index) else {
                continue;
            };
            let (lit, negation) = (if imp.upper { atom.lit } else { !atom.lit }, !imp.upper);
            let Some(negation) = self.side(atom, negation) else {
                continue;
            };
            let mut clause = vec![lit];
            let mut certificate = vec![(negation, imp.multiplier.clone())];
            let mut complete = true;
            for (tag, k) in &imp.premises {
                match self.bound(*tag) {
                    Some((retract, constraint)) => {
                        clause.push(retract);
                        certificate.push((constraint, k.clone()));
                    }
                    None => complete = false,
                }
            }
            if complete && refutes(&certificate) {
                acts.add_theory_lemma(clause);
                added = true;
            } else {
                // A lemma the check rejects would be an engine bug; withhold the answer.
                self.uncertified = true;
            }
        }
        if added {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        added
    }

    /// The asserted bound behind `tag`: the literal that retracts it, for conflict clauses, and
    /// its constraint over the caller's variables, for certificates.
    fn bound(&self, tag: Tag) -> Option<(Lit, Side<'_>)> {
        let code = usize::try_from(tag.0).ok()?;
        let atom = self.atoms.get(code / 2)?;
        Some(if code % 2 == 0 {
            (!atom.lit, self.side(atom, true)?)
        } else {
            (atom.lit, self.side(atom, false)?)
        })
    }

    /// The bound `atom`'s literal states (`positive`) or its negation does, over the caller's
    /// variables: the subject's definition with the bound's relation and constant.
    fn side<'a>(&'a self, atom: &'a Atom, positive: bool) -> Option<Side<'a>> {
        let terms = self.definitions.get(atom.subject.index())?;
        let (bound, rel) = match (
            positive,
            atom.upper.delta.is_zero(),
            atom.lower.delta.is_zero(),
        ) {
            (true, true, _) => (&atom.upper, Rel::Le),
            (true, false, _) => (&atom.upper, Rel::Lt),
            (false, _, true) => (&atom.lower, Rel::Ge),
            (false, _, false) => (&atom.lower, Rel::Gt),
        };
        Some(Side {
            terms,
            rel,
            constant: &bound.real,
        })
    }

    fn raise(&mut self, acts: &mut TheoryArg<'_>, conflict: &Conflict) {
        let mut clause = Vec::with_capacity(conflict.0.len());
        let mut certificate = Vec::with_capacity(conflict.0.len());
        for (tag, k) in &conflict.0 {
            let Some((lit, constraint)) = self.bound(*tag) else {
                continue;
            };
            clause.push(lit);
            certificate.push((constraint, k.clone()));
        }
        if !refutes(&certificate) {
            self.uncertified = true;
        }
        acts.raise_conflict(&clause, false);
    }

    /// Bounds through products, as Z3's `monomial_bounds` propagates them: the interval
    /// product of the factors' bounds bounds `p`, and with nonnegative factors `p`'s bounds
    /// bound each factor (see [`through_product`]). Each new bound is a lemma from the bounds it
    /// used, checked by deriving it again from those bounds' constraints over the caller's
    /// variables. Only bounds worth asserting count, by the rule rows use. Whether any was added.
    ///
    /// A round counts toward the lemma limit only if some new bound leaves its variable a range
    /// wider than 256. Narrower ranges hold finitely many bounds, so those rounds end
    /// on their own; counted, the case search of OpenZeppelin's InvMod17 steps through factors
    /// below 17 ran past the limit, where creep across a 256-bit range is what the limit is for.
    fn propagate_products(&mut self, acts: &mut TheoryArg<'_>) -> bool {
        let mut added = false;
        let mut wide = false;
        for k in 0..self.products.len() {
            let Some(&product) = self.products.get(k) else {
                break;
            };
            let vars = [product.p, product.x, product.y];
            let Some(simplex_vars) = vars
                .iter()
                .map(|i| self.inputs.get(*i).copied())
                .collect::<Option<Vec<Var>>>()
            else {
                continue;
            };
            let bounds: Vec<Interval> =
                simplex_vars.iter().map(|x| self.exact_bounds(*x)).collect();
            for derived in through_product(product, &bounds) {
                let Some(&x) = self.inputs.get(derived.var) else {
                    continue;
                };
                if !self.simplex.tightens(x, derived.upper, &derived.value) {
                    continue;
                }
                let own = vars
                    .iter()
                    .position(|v| *v == derived.var)
                    .and_then(|i| bounds.get(i));
                let other = if derived.upper {
                    own.and_then(|b| b.lower.as_ref())
                } else {
                    own.and_then(|b| b.upper.as_ref())
                };
                let narrow =
                    other.is_some_and(|(v, _)| (&derived.value - v).abs() <= Rat::int(256));
                if self.product_bound(product, &derived, acts) {
                    added = true;
                    wide |= !narrow;
                }
            }
        }
        if wide {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        added
    }

    /// Adds `x = a → p = a·y` for every product `p = x·y` with a factor its bounds fix at `a`,
    /// once per product, factor and value; whether there was one. Z3's nonlinear solver
    /// linearizes monomials with fixed variables the same way. Without it only a wrong model
    /// pins a product, and a Solady sqrt query, with `181 << s` fixed at 181, branched through
    /// the shifted product's values one bisection at a time. The fractional path runs this after
    /// the bounds' propagation: earlier, the new rows sent 24 Sat queries of F23 and Quotient
    /// past the lemma limit, and on the integral path it lost 2 more.
    fn linearize(&mut self, acts: &mut TheoryArg<'_>) -> bool {
        let mut added = false;
        for k in 0..self.products.len() {
            let Some(&product) = self.products.get(k) else {
                break;
            };
            for (second, fixed, other) in
                [(false, product.x, product.y), (true, product.y, product.x)]
            {
                let Some(&var) = self.inputs.get(fixed) else {
                    continue;
                };
                let Interval {
                    lower: Some((low, _)),
                    upper: Some((high, _)),
                } = self.exact_bounds(var)
                else {
                    continue;
                };
                if low != high || !self.linearized.insert((k, second, low.clone())) {
                    continue;
                }
                added |= self.pin(product.p, fixed, other, &low, acts);
            }
        }
        if added {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        added
    }

    /// `x = a → p = a·y` for `p = x·y`; whether it was added (an atom that normalizes to a
    /// constant, as `p = 1·y` when `p` is `y`, needs no lemma).
    fn pin(&mut self, p: usize, x: usize, y: usize, a: &Rat, acts: &mut TheoryArg<'_>) -> bool {
        let atoms = [
            Constraint {
                terms: vec![(x, Rat::ONE)],
                rel: Rel::Le,
                constant: a.clone(),
            },
            Constraint {
                terms: vec![(x, Rat::ONE)],
                rel: Rel::Ge,
                constant: a.clone(),
            },
            Constraint {
                terms: vec![(p, Rat::ONE), (y, -a)],
                rel: Rel::Le,
                constant: Rat::ZERO,
            },
            Constraint {
                terms: vec![(p, Rat::ONE), (y, -a)],
                rel: Rel::Ge,
                constant: Rat::ZERO,
            },
        ]
        .map(|c| self.lemma_atom(&c, acts));
        let [Some(x_le), Some(x_ge), Some(p_le), Some(p_ge)] = atoms else {
            return false;
        };
        acts.add_theory_lemma([!x_le, !x_ge, p_le]);
        acts.add_theory_lemma([!x_le, !x_ge, p_ge]);
        true
    }

    /// The exact bounds of `x`, with their tags; strict (real) bounds count as missing.
    fn exact_bounds(&self, x: Var) -> Interval {
        let exact = |b: Asserted<'_>| {
            b.filter(|(d, _)| d.delta.is_zero())
                .map(|(d, tag)| (d.real.clone(), tag))
        };
        let (lower, upper) = self.simplex.bounds(x);
        Interval {
            lower: exact(lower),
            upper: exact(upper),
        }
    }

    /// Adds `derived` as a lemma from its premises once the check accepts it; whether it did.
    fn product_bound(
        &mut self,
        product: Product,
        derived: &Derived,
        acts: &mut TheoryArg<'_>,
    ) -> bool {
        let bound = Constraint {
            terms: vec![(derived.var, Rat::ONE)],
            rel: if derived.upper { Rel::Le } else { Rel::Ge },
            constant: derived.value.clone(),
        };
        let Some(lit) = self.lemma_atom(&bound, acts) else {
            return false;
        };
        let mut clause = vec![lit];
        // The premises' bounds as read back from their constraints, per product variable.
        let mut read = [
            Interval::default(),
            Interval::default(),
            Interval::default(),
        ];
        for tag in &derived.premises {
            let Some((retract, constraint)) = self.bound(*tag) else {
                return false;
            };
            let Some((var, upper, value)) = single_bound(constraint) else {
                self.uncertified = true;
                return false;
            };
            // A square's factors are one variable, so a bound can fill more than one slot.
            let mut placed = false;
            for (slot, v) in read.iter_mut().zip([product.p, product.x, product.y]) {
                if v != var {
                    continue;
                }
                placed = true;
                let side = if upper {
                    &mut slot.upper
                } else {
                    &mut slot.lower
                };
                *side = Some((value.clone(), *tag));
            }
            if !placed {
                self.uncertified = true;
                return false;
            }
            if !clause.contains(&retract) {
                clause.push(retract);
            }
        }
        let confirmed = through_product(product, &read).iter().any(|again| {
            again.var == derived.var
                && again.upper == derived.upper
                && if derived.upper {
                    again.value <= derived.value
                } else {
                    again.value >= derived.value
                }
        });
        if !confirmed {
            // A bound its own premises don't give would be an engine bug; withhold the answer.
            self.uncertified = true;
            return false;
        }
        acts.add_theory_lemma(clause);
        true
    }

    /// A model found by fixing every product's factors at their values in `values`, and the
    /// product at theirs, then solving the linear part again: the second half of MathSAT's
    /// check, for queries where patching the products alone breaks a linear equation (a
    /// wrapped sum `s = p + w − 2²⁵⁶·k` needs `k` to move with `p`). The fixings go on a
    /// level of their own and are popped, whatever the outcome, so the search sees nothing.
    /// `None` when that is infeasible or fractional, or the result fails [`Self::patched`].
    fn resolved(&mut self, values: &[Rat], acts: &TheoryArg<'_>) -> Option<Vec<Rat>> {
        let mut fixings = Vec::new();
        for product in &self.products {
            let value = |i: usize| values.get(self.inputs.get(i)?.index());
            let (a, b) = (value(product.x)?.clone(), value(product.y)?.clone());
            let ab = &a * &b;
            for (i, v) in [(product.x, a), (product.y, b), (product.p, ab)] {
                fixings.push((*self.inputs.get(i)?, v));
            }
        }
        self.simplex.push();
        // The tag names no atom: a conflict here is never raised, only read as `None`.
        let tag = Tag(u32::MAX);
        let feasible = fixings.into_iter().all(|(x, v)| {
            self.simplex
                .assert_lower(x, Delta::exact(v.clone()), tag)
                .is_ok()
                && self.simplex.assert_upper(x, Delta::exact(v), tag).is_ok()
        }) && self.simplex.check().is_ok();
        self.meter.pivots.set(self.simplex.pivots());
        let found = if feasible {
            let values = self.simplex.model();
            if self.split(&values).is_none() {
                self.patched(&values, acts)
            } else {
                None
            }
        } else {
            None
        };
        self.simplex.pop();
        found
    }

    /// The atom whose literal, or its negation, is `lit`.
    fn atom_of(&self, lit: Lit) -> Option<&Atom> {
        self.atom_index(lit).and_then(|i| self.atoms.get(i))
    }

    /// The index of the atom whose literal, or its negation, is `lit`.
    fn atom_index(&self, lit: Lit) -> Option<usize> {
        self.by_sat_var
            .get(lit.var().idx() as usize)
            .filter(|&&i| i != NO_ATOM)
            .map(|&i| i as usize)
    }

    /// The simplex model with each product set to the product of its factors' values, if that
    /// still satisfies every clause of the caller's (MathSAT's linearization check, Cimatti
    /// et al., TOCL 2018). The model is integral here, so the result is a model of the whole query,
    /// found without refining products that are wrong only where nothing constrains them.
    /// Products are recomputed until none changes, since a product can be another's factor.
    fn patched(&self, values: &[Rat], acts: &TheoryArg<'_>) -> Option<Vec<Rat>> {
        let mut model: Vec<Rat> = self
            .inputs
            .iter()
            .map(|x| values.get(x.index()).cloned())
            .collect::<Option<_>>()?;
        let value =
            |model: &[Rat], product: &Product| Some(model.get(product.x)? * model.get(product.y)?);
        let mut moved = FixedBitSet::with_capacity(model.len());
        for _ in 0..=self.products.len() {
            let mut changed = false;
            for product in &self.products {
                let v = value(&model, product)?;
                let slot = model.get_mut(product.p)?;
                if *slot != v {
                    *slot = v;
                    changed = true;
                    moved.insert(product.p);
                }
            }
            if !changed {
                break;
            }
        }
        for product in &self.products {
            if model.get(product.p)? != &value(&model, product)? {
                return None;
            }
        }
        // Literals keep the search's values, which satisfy every clause, except atoms over a
        // moved product: those take their values at the patched model. Lemmas the theory
        // added hold at any model where the products do, so only the caller's clauses need
        // checking, and none at all when nothing moved.
        if moved.is_clear() {
            return Some(model);
        }
        let assigned: FxHashSet<Lit> = acts.model().iter().copied().collect();
        let mut evaluated: FxHashMap<Lit, bool> = FxHashMap::default();
        for clause in &self.clauses {
            let mut satisfied = false;
            for lit in clause {
                satisfied = match self.atom_of(*lit) {
                    Some(atom)
                        if self
                            .side(atom, true)
                            .is_some_and(|s| s.terms.iter().any(|(x, _)| moved.contains(*x))) =>
                    {
                        let at_model = if let Some(v) = evaluated.get(&atom.lit) {
                            *v
                        } else {
                            let v = holds(self.side(atom, true)?, &model)?;
                            evaluated.insert(atom.lit, v);
                            v
                        };
                        at_model == (*lit == atom.lit)
                    }
                    Some(_) | None => assigned.contains(lit),
                };
                if satisfied {
                    break;
                }
            }
            if !satisfied {
                return None;
            }
        }
        Some(model)
    }

    /// Raises a GCD-test conflict if a row has no integer solution; whether it did.
    fn gcd_conflict(&mut self, acts: &mut TheoryArg<'_>) -> bool {
        let integral = &self.integral;
        let Some(fixed) = self.simplex.gcd_test(|x| integral.contains(x.index())) else {
            return false;
        };
        let mut clause = Vec::with_capacity(2 * fixed.len());
        let mut certificate = Vec::with_capacity(fixed.len());
        let mut complete = true;
        for (lower, upper, a) in fixed {
            let (Some((lower_lit, ge)), Some((upper_lit, le))) =
                (self.bound(lower), self.bound(upper))
            else {
                complete = false;
                continue;
            };
            clause.extend([lower_lit, upper_lit]);
            certificate.push((le, ge, a));
        }
        if !complete || !gcd_refutes(&certificate, |x| self.integer.contains(x)) {
            self.uncertified = true;
        }
        clause.sort_unstable();
        clause.dedup();
        acts.raise_conflict(&clause, false);
        true
    }

    /// Raises a conflict if the fixed integer variables' equations, solved together, have no
    /// integer solution ([`diophantine::refutation`]); whether it did. One row at a time, the
    /// GCD test misses `x = 2u + 1 ∧ x = 2v`, which branching splits across a 256-bit range.
    /// A set of fixings found feasible before is not solved again.
    fn diophantine(&mut self, acts: &mut TheoryArg<'_>) -> bool {
        let integral = &self.integral;
        let fixed: Vec<(Tag, Tag)> = self
            .simplex
            .fixed_vars()
            .into_iter()
            .filter(|(x, _, _)| integral.contains(x.index()))
            .map(|(_, lower, upper)| (lower, upper))
            .collect();
        if fixed.len() < 2 || fixed.len() > DIOPHANTINE_EQUATIONS {
            return false;
        }
        let tags: Vec<Tag> = fixed.iter().flat_map(|(l, u)| [*l, *u]).collect();
        if self.solved_fixings.as_ref() == Some(&tags) {
            return false;
        }
        let mut pairs = Vec::with_capacity(fixed.len());
        for (lower, upper) in &fixed {
            let (Some((lower_lit, ge)), Some((upper_lit, le))) =
                (self.bound(*lower), self.bound(*upper))
            else {
                continue;
            };
            let integer = le.terms.iter().all(|(x, _)| self.integer.contains(*x));
            if integer {
                pairs.push((lower_lit, upper_lit, le, ge));
            }
        }
        let equations: Vec<diophantine::Equation> = pairs
            .iter()
            .map(|(_, _, le, _)| (le.terms.to_vec(), le.constant.clone()))
            .collect();
        let Some(multipliers) = diophantine::refutation(&equations) else {
            self.solved_fixings = Some(tags);
            return false;
        };
        let mut clause = Vec::new();
        let mut certificate = Vec::new();
        for ((lower_lit, upper_lit, le, ge), m) in pairs.iter().zip(multipliers) {
            if m.is_zero() {
                continue;
            }
            clause.extend([*lower_lit, *upper_lit]);
            certificate.push((*le, *ge, m));
        }
        if !gcd_refutes(&certificate, |x| self.integer.contains(x)) {
            self.uncertified = true;
        }
        clause.sort_unstable();
        clause.dedup();
        acts.raise_conflict(&clause, false);
        true
    }

    /// The literal for `c`, with atoms made on fresh SAT variables from `acts`. `None` when no
    /// variable is left, as when a product is its own factor (see [`Arith::pin`]).
    fn lemma_atom(&mut self, c: &Constraint, acts: &mut TheoryArg<'_>) -> Option<Lit> {
        let normal = self.normalize(c)?;
        let (index, positive) = self.atom_for(&normal, || acts.new_var_default());
        let lit = self.atoms.get(index)?.lit;
        Some(if positive { lit } else { !lit })
    }

    /// Whether some product the model gets wrong was last pinned at most one unit away in each
    /// factor.
    fn creeping(&self, values: &[Rat]) -> bool {
        let value = |i: usize| self.inputs.get(i).and_then(|v| values.get(v.index()));
        self.products.iter().enumerate().any(|(k, product)| {
            let (Some(vp), Some(a), Some(b)) =
                (value(product.p), value(product.x), value(product.y))
            else {
                return false;
            };
            let near = |u: &Rat, v: &Rat| (u - v).abs() <= Rat::ONE;
            *vp != a * b
                && self
                    .pins
                    .get(&k)
                    .is_some_and(|(pa, pb)| near(pa, a) && near(pb, b))
        })
    }

    /// Adds every identity the model breaks (see [`Solver::identity`]); whether there was one.
    fn identities(&mut self, values: &[Rat], acts: &mut TheoryArg<'_>) -> bool {
        let mut added = false;
        for k in 0..self.identities.len() {
            let Some(Identity {
                terms,
                constant,
                added: false,
            }) = self.identities.get(k).cloned()
            else {
                continue;
            };
            let value = terms.iter().try_fold(constant.clone(), |sum, (i, c)| {
                let x = self.inputs.get(*i)?;
                Some(&sum + &(c * values.get(x.index())?))
            });
            if value.is_none_or(|v| v.is_zero()) {
                continue;
            }
            for rel in [Rel::Le, Rel::Ge] {
                let c = Constraint {
                    terms: terms.clone(),
                    rel,
                    constant: -&constant,
                };
                if let Some(lit) = self.lemma_atom(&c, acts) {
                    acts.add_theory_lemma([lit]);
                }
            }
            if let Some(identity) = self.identities.get_mut(k) {
                identity.added = true;
            }
            added = true;
        }
        if added {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        added
    }

    /// Adds every axiom the model breaks (see [`Solver::axiom`]); whether there was one. Where a
    /// product is wrong they join another lemma's round instead of having one of their own:
    /// counted apart, they spent the lemma limit before the pins, and F23 and Quotient lost 21
    /// models.
    fn axioms(&mut self, values: &[Rat], acts: &mut TheoryArg<'_>) -> bool {
        let mut added = false;
        let Some(model) = self
            .inputs
            .iter()
            .map(|x| values.get(x.index()).cloned())
            .collect::<Option<Vec<Rat>>>()
        else {
            return false;
        };
        for k in 0..self.axioms.len() {
            let Some(Axiom {
                clause,
                added: false,
            }) = self.axioms.get(k).cloned()
            else {
                continue;
            };
            if clause
                .iter()
                .any(|c| holds(c.into(), &model).unwrap_or(true))
            {
                continue;
            }
            // A constraint with no variables left here is false (a true one would have skipped the
            // clause above), so it adds no literal. Kept, it has no atom, and the whole clause was
            // dropped: the pairing axiom of two divisions of one dividend never reached the search.
            let lits: Option<Vec<Lit>> = clause
                .iter()
                .filter(|c| c.terms.iter().any(|(_, a)| !a.is_zero()))
                .map(|c| self.lemma_atom(c, acts))
                .collect();
            if let Some(lits) = lits {
                acts.add_theory_lemma(lits);
                added = true;
            }
            if let Some(axiom) = self.axioms.get_mut(k) {
                axiom.added = true;
            }
        }
        added
    }

    /// Adds lemmas for every product whose value in the model is wrong; whether there was one.
    ///
    /// The lemmas pin a factor at its model value: `x = a → p = a·y`, and `y = b → p = b·x`
    /// (incremental linearization, Cimatti et al., TOCL 2018). They hold for every integer
    /// `x`, `y` with `p = x·y`, and at `x = a`, `y = b` force `p = a·b`, so the model is
    /// excluded. Tangent planes at the model point are left out: on 256-bit variables they
    /// gave fractional vertices that branching crawled across, and rows with 512-bit
    /// coefficients.
    fn refine(&mut self, values: &[Rat], acts: &mut TheoryArg<'_>) -> bool {
        let mut refined = false;
        for k in 0..self.products.len() {
            let Some(&Product { p, x, y }) = self.products.get(k) else {
                break;
            };
            let value = |i: usize| self.inputs.get(i).and_then(|v| values.get(v.index()));
            let (Some(vp), Some(a), Some(b)) = (value(p), value(x), value(y)) else {
                continue;
            };
            let (a, b) = (a.clone(), b.clone());
            if *vp == &a * &b {
                continue;
            }
            refined = true;
            self.pins.insert(k, (a.clone(), b.clone()));
            self.product_lemmas(Product { p, x, y }, &a, &b, acts);
        }
        if refined {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        refined
    }

    /// Adds a monotonicity lemma for every pair of products the model orders wrongly; whether
    /// there was one. For `p = x·y` and `q = u·v`, `0 ≤ x ≤ u ∧ 0 ≤ y ≤ v → p ≤ q` holds for
    /// every integer (and real) value, also with `u` and `v` swapped. Products with no
    /// common factor get no order lemma, so without this `x² ≤ (x + 1)²` needs refinement at
    /// each model point. Certora adds these for pairs of products on one path (Hozzová et
    /// al., LPAR 2024); here they come lazily, only for pairs the model breaks, as MathSAT's
    /// and cvc5's monotonicity lemmas do, since all pairs of 64 products would add thousands
    /// of atoms.
    fn monotone(&mut self, values: &[Rat], acts: &mut TheoryArg<'_>) -> bool {
        let value = |i: usize| self.inputs.get(i).and_then(|v| values.get(v.index()));
        let mut broken = Vec::new();
        for small in &self.products {
            for large in &self.products {
                let (Some(p), Some(q)) = (value(small.p), value(large.p)) else {
                    continue;
                };
                if p <= q {
                    continue;
                }
                for (u, v) in [(large.x, large.y), (large.y, large.x)] {
                    let pairs = [(small.x, u), (small.y, v)];
                    let ordered = pairs.iter().all(|(a, b)| match (value(*a), value(*b)) {
                        (Some(a), Some(b)) => !a.is_negative() && a <= b,
                        (None, _) | (_, None) => false,
                    });
                    if ordered {
                        broken.push((small.p, large.p, pairs));
                    }
                }
            }
        }
        let added = !broken.is_empty();
        for (p, q, pairs) in broken {
            let constraint = |terms: Vec<(usize, Rat)>| Constraint {
                terms,
                rel: Rel::Ge,
                constant: Rat::ZERO,
            };
            let Some(conclusion) =
                self.lemma_atom(&constraint(vec![(q, Rat::ONE), (p, -&Rat::ONE)]), acts)
            else {
                continue;
            };
            let mut clause = vec![conclusion];
            let mut premises = Vec::new();
            for (a, b) in pairs {
                premises.push(constraint(vec![(a, Rat::ONE)]));
                // `a ≤ b` is no premise when they are one variable.
                if a != b {
                    premises.push(constraint(vec![(b, Rat::ONE), (a, -&Rat::ONE)]));
                }
            }
            for premise in &premises {
                let Some(lit) = self.lemma_atom(premise, acts) else {
                    continue;
                };
                if !clause.contains(&!lit) {
                    clause.push(!lit);
                }
            }
            acts.add_theory_lemma(clause);
        }
        if added {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        added
    }

    /// Adds `x ≥ 1 ∧ y − z ≥ 2 → p − q ≥ 2x` for every pair `p = x·y`, `q = x·z` the model
    /// spreads too little; whether there was one. The up-front order lemmas are the gap of
    /// one; a CeilDiv query needs this one, as `b·q − b·q₁ ≤ b` there, and kept `q − q₁ = b`
    /// with `b·q − b·q₁ = b` otherwise. The gap stays 2, not the model's, so the lemma adds
    /// no model-sized coefficients. Only factors the model puts at 2 or more count: at 1 the
    /// pin `x = 1 → p = y` says as much, and the lemma there sent Sat InvMod queries past
    /// the lemma limit.
    fn gaps(&mut self, values: &[Rat], acts: &mut TheoryArg<'_>) -> bool {
        let value = |i: usize| self.inputs.get(i).and_then(|v| values.get(v.index()));
        let two = Rat::int(2);
        let mut narrow = Vec::new();
        for first in &self.products {
            for second in &self.products {
                for (x, y, z) in common_factors(*first, *second) {
                    let (Some(vp), Some(vq), Some(vx), Some(vy), Some(vz)) = (
                        value(first.p),
                        value(second.p),
                        value(x),
                        value(y),
                        value(z),
                    ) else {
                        continue;
                    };
                    if *vx >= two && vy - vz >= two && vp - vq < &two * vx {
                        narrow.push((first.p, second.p, x, y, z));
                    }
                }
            }
        }
        let added = !narrow.is_empty();
        let minus_one = -&Rat::ONE;
        for (p, q, x, y, z) in narrow {
            let atoms = [
                Constraint {
                    terms: vec![(x, Rat::ONE)],
                    rel: Rel::Ge,
                    constant: Rat::ONE,
                },
                Constraint {
                    terms: vec![(y, Rat::ONE), (z, minus_one.clone())],
                    rel: Rel::Ge,
                    constant: two.clone(),
                },
                Constraint {
                    terms: vec![(p, Rat::ONE), (q, minus_one.clone()), (x, -&two)],
                    rel: Rel::Ge,
                    constant: Rat::ZERO,
                },
            ]
            .map(|c| self.lemma_atom(&c, acts));
            let [Some(positive), Some(apart), Some(conclusion)] = atoms else {
                continue;
            };
            acts.add_theory_lemma([!positive, !apart, conclusion]);
        }
        if added {
            self.meter.lemmas.set(self.meter.lemmas.get() + 1);
        }
        added
    }

    fn product_lemmas(
        &mut self,
        Product { p, x, y }: Product,
        a: &Rat,
        b: &Rat,
        acts: &mut TheoryArg<'_>,
    ) {
        let bound = |x: usize, rel: Rel, c: &Rat| Constraint {
            terms: vec![(x, Rat::ONE)],
            rel,
            constant: c.clone(),
        };
        let pinned = |by: usize, k: &Rat, rel: Rel| Constraint {
            terms: vec![(p, Rat::ONE), (by, -k)],
            rel,
            constant: Rat::ZERO,
        };
        let atoms = [
            bound(x, Rel::Le, a),
            bound(x, Rel::Ge, a),
            bound(y, Rel::Le, b),
            bound(y, Rel::Ge, b),
            pinned(y, a, Rel::Le),
            pinned(y, a, Rel::Ge),
            pinned(x, b, Rel::Le),
            pinned(x, b, Rel::Ge),
        ]
        .map(|c| self.lemma_atom(&c, acts));
        let [
            Some(x_le),
            Some(x_ge),
            Some(y_le),
            Some(y_ge),
            Some(py_le),
            Some(py_ge),
            Some(px_le),
            Some(px_ge),
        ] = atoms
        else {
            return;
        };
        for clause in [
            [!x_le, !x_ge, py_le],
            [!x_le, !x_ge, py_ge],
            [!y_le, !y_ge, px_le],
            [!y_le, !y_ge, px_ge],
        ] {
            acts.add_theory_lemma(clause);
        }
    }

    /// Adds a univariate cell lemma for each asserted constraint that, with every product
    /// expanded into its factors and the asserted equations substituted, is a polynomial `q` in
    /// one variable `x` that the model's `x` violates; whether there was one.
    ///
    /// Between consecutive real roots `q` keeps its sign, so the constraint fails at every
    /// integer between the roots around the model's `x`: the lemma is `¬premises ∨ x ≤ L − 1
    /// ∨ x ≥ H + 1` for that integer cell `[L, H]` ([`poly::integer_cell`]). This is Z3's
    /// check of the linear model with nlsat (`nra_solver::check_assignment`) for one
    /// variable, where a cell is an interval. Pins exclude one point, so a double root such as
    /// Test135's `(x − 580923)² = 0` was approached one unit a round; a cell lemma moves the
    /// model to the root's side at once. Other variables are never fixed at their model
    /// values, as nlsat's sections would: fixed so, a wrap count of OverflowFourth's moved by
    /// one a round, each round a new lemma. Test135 and the univariate tests need none.
    ///
    /// A quadratic counts only where it turns inside `x`'s bounds. One that only grows or
    /// only falls across them, such as Solidity's overflow check `x² ≤ 2^256 − 1`, is bounded
    /// already by the square roots that product propagation takes; cells there repeated those
    /// bounds and sent TestDaedaluzzFoundryMaze0 past the lemma limit. Cubics and above have
    /// no such propagation, so they always count.
    ///
    /// Rounds of cell lemmas have a budget of their own, [`CELL_ROUNDS`], outside the lemma
    /// limit, as cvc5 keeps lemma kinds that can't repeat without end apart from those that
    /// can: a polynomial has finitely many root intervals. Counted with the other rounds, they
    /// took the last round from queries decided on it (a Test77 Sat query and a wide Unsat).
    fn cells(&mut self, values: &[Rat], acts: &mut TheoryArg<'_>) -> bool {
        if self.cell_rounds >= CELL_ROUNDS {
            return false;
        }
        let value = |i: usize| self.inputs.get(i).and_then(|x| values.get(x.index()));
        let wrong = self.products.iter().any(|p| {
            matches!((value(p.p), value(p.x), value(p.y)), (Some(vp), Some(a), Some(b)) if *vp != a * b)
        });
        if !wrong {
            return false;
        }
        let Some(model) = self
            .inputs
            .iter()
            .map(|x| values.get(x.index()).cloned())
            .collect::<Option<Vec<Rat>>>()
        else {
            return false;
        };
        let bounded: Vec<(Var, Option<Tag>, Option<Tag>, bool)> = self
            .simplex
            .bounded()
            .into_iter()
            .map(|(x, lower, upper)| {
                let (lower, upper) = (exact(lower), exact(upper));
                let fixed = matches!((lower, upper), (Some((l, _)), Some((u, _))) if l == u);
                (x, lower.map(|b| b.1), upper.map(|b| b.1), fixed)
            })
            .collect();
        let fixed: Vec<(Var, Tag, Tag)> = bounded
            .iter()
            .filter_map(|(x, lower, upper, fixed)| match (fixed, lower, upper) {
                (true, Some(l), Some(u)) => Some((*x, *l, *u)),
                (_, _, _) => None,
            })
            .collect();
        if self.reductions.as_ref().is_none_or(|r| r.fixed != fixed) {
            let old = self.reductions.take();
            self.reductions = Some(self.eliminate(fixed, old));
        }
        let mut added = 0;
        for (x, lower, upper, _) in &bounded {
            for tag in [*lower, *upper].into_iter().flatten() {
                if added >= CELL_LEMMAS {
                    break;
                }
                let Some(candidate) = self.candidate(*x, tag) else {
                    continue;
                };
                let Candidate { rel, target, q, .. } = &candidate;
                let Some(x0) = model.get(*target) else {
                    continue;
                };
                let at = poly::eval(q, x0);
                if at.is_zero() || !violates(&at, *rel) {
                    continue;
                }
                if q.len() <= 3 {
                    let Some(&var) = self.inputs.get(*target) else {
                        continue;
                    };
                    let bounds = self.exact_bounds(var);
                    let (low, high) = (bounds.lower.map(|b| b.0), bounds.upper.map(|b| b.0));
                    if !poly::turns_within(q, low.as_ref(), high.as_ref()) {
                        continue;
                    }
                }
                if self.cell_lemma(tag, &candidate, x0, acts) {
                    added += 1;
                }
            }
        }
        if added > 0 {
            self.cell_rounds += 1;
        }
        added > 0
    }

    /// The substitutions the fixed bounds give: each equation eliminates its highest variable
    /// that occurs alone in it, which the lifter names after the variables it is made of.
    fn eliminate(&self, mut fixed: Vec<(Var, Tag, Tag)>, old: Option<Reductions>) -> Reductions {
        // `p = x·p` defines nothing to expand: with `x` fixed at 1 it expanded into itself.
        let factors: FxHashMap<usize, (usize, usize)> = self
            .products
            .iter()
            .filter(|p| p.x != p.p && p.y != p.p)
            .map(|p| (p.p, (p.x, p.y)))
            .collect();
        let Some(old) = old.filter(|old| old.factors == factors) else {
            let mut reductions = Reductions {
                fixed: Vec::new(),
                factors,
                substitutions: BTreeMap::new(),
                eliminates: FxHashMap::default(),
                steps: Vec::new(),
                candidates: FxHashMap::default(),
            };
            self.extend(&mut reductions, fixed, &mut BTreeMap::new());
            return reductions;
        };
        // Rebuilds share a prefix of the fixed bounds with the build before them, about 60% of
        // their equations on wide queries: undo the steps after it rather than start over.
        let mut reductions = old;
        let shared = reductions
            .fixed
            .iter()
            .zip(&fixed)
            .take_while(|(a, b)| a == b)
            .count();
        let mut before = BTreeMap::new();
        while reductions.steps.len() > shared {
            let Some(step) = reductions.steps.pop() else {
                break;
            };
            let Some(Step { x, v, updated }) = step else {
                continue;
            };
            before
                .entry(v)
                .or_insert_with(|| reductions.substitutions.get(&v).cloned());
            reductions.substitutions.remove(&v);
            reductions.eliminates.remove(&x);
            for (other, value) in updated.into_iter().rev() {
                let entry = reductions.substitutions.insert(other, value);
                before.entry(other).or_insert(entry);
            }
        }
        reductions.fixed.truncate(shared);
        self.extend(&mut reductions, fixed.split_off(shared), &mut before);
        // Most rebuilds change a few substitutions; reducing every bound again was most of the
        // time the cells took on wide queries.
        let changed: FxHashSet<usize> = before
            .into_iter()
            .filter(|(v, value)| value.as_ref() != reductions.substitutions.get(v))
            .map(|(v, _)| v)
            .collect();
        reductions
            .candidates
            .retain(|_, cached| !cached.read.iter().any(|v| changed.contains(v)));
        reductions
    }

    /// Eliminates with each of `fixed` in turn after the steps in `reductions`, keeping in
    /// `before` what each substitution it changes was first.
    fn extend(
        &self,
        reductions: &mut Reductions,
        fixed: Vec<(Var, Tag, Tag)>,
        before: &mut BTreeMap<usize, Option<(Poly, Vec<Tag>)>>,
    ) {
        for (x, lower, upper) in fixed {
            reductions.fixed.push((x, lower, upper));
            let step = self.step(reductions, x, lower, upper, before);
            reductions.steps.push(step);
        }
    }

    /// Eliminates a variable with the equation the fixed bounds `lower` and `upper` give, if
    /// one occurs alone in it once reduced.
    fn step(
        &self,
        reductions: &mut Reductions,
        x: Var,
        lower: Tag,
        upper: Tag,
        before: &mut BTreeMap<usize, Option<(Poly, Vec<Tag>)>>,
    ) -> Option<Step> {
        let (_, le) = self.bound(upper)?;
        let equation = Poly::linear(le.terms, &-le.constant);
        let substitutions = &mut reductions.substitutions;
        let (equation, mut premises) = reduced(
            equation,
            substitutions,
            &reductions.factors,
            None,
            &mut Vec::new(),
        )?;
        let (v, a) = equation
            .vars()
            .into_iter()
            .rev()
            .find_map(|v| equation.alone(v).map(|a| (v, a)))?;
        let by = equation
            .plus(&Poly::linear(&[(v, -&a)], &Rat::ZERO))
            .scaled(&(&-&Rat::ONE / &a));
        // Premise lists are sets: kept sorted without repeats, since each elimination copies
        // them into every substitution it rewrites and repeats would compound down a chain.
        premises.extend([lower, upper]);
        premises.sort_unstable();
        premises.dedup();
        let mut updated = Vec::new();
        for (other, entry) in substitutions.iter_mut() {
            if entry.0.mentions(v) {
                before.entry(*other).or_insert_with(|| Some(entry.clone()));
                updated.push((*other, entry.clone()));
                entry.0 = entry.0.substitute(v, &by);
                entry.1.extend(premises.iter().copied());
                entry.1.sort_unstable();
                entry.1.dedup();
            }
        }
        // `v` had no substitution: the reduction would have replaced it.
        before.entry(v).or_insert(None);
        substitutions.insert(v, (by, premises));
        reductions.eliminates.insert(x, v);
        Some(Step { x, v, updated })
    }

    /// The bound `tag` on `x` reduced to a polynomial in one variable, if it is one. The
    /// reduction of `x`'s terms is cached until the substitutions it read change.
    fn candidate(&mut self, x: Var, tag: Tag) -> Option<Candidate> {
        let (_, c) = self.bound(tag)?;
        let (rel, terms, constant) = (c.rel, c.terms.to_vec(), c.constant.clone());
        let reductions = self.reductions.as_ref()?;
        let keep = reductions.eliminates.get(&x).copied();
        let known = reductions
            .candidates
            .get(&x)
            .filter(|c| c.keep == keep && c.terms == terms)
            .map(|c| c.found.clone());
        let found = if let Some(found) = known {
            found
        } else {
            let (found, read) = self.reduce_terms(&terms, keep)?;
            let cached = Cached {
                terms,
                found: found.clone(),
                keep,
                read,
            };
            self.reductions.as_mut()?.candidates.insert(x, cached);
            found
        }?;
        // Substitution is linear, so the bound's constant is added after reducing the terms.
        let mut q = found.q.clone();
        let first = q.first_mut()?;
        *first = &*first - &constant;
        Some(Candidate {
            rel,
            target: found.target,
            q,
            premises: found.premises.clone(),
        })
    }

    /// `terms` reduced to a polynomial in one variable, if they are one, and the variables the
    /// reduction read.
    fn reduce_terms(
        &self,
        terms: &[(usize, Rat)],
        keep: Option<usize>,
    ) -> Option<(Option<Rc<Reduced>>, Vec<usize>)> {
        let reductions = self.reductions.as_ref()?;
        // A sum of linear substitutions stays linear: only a product, or a variable whose
        // substitution is nonlinear, can make the reduced constraint a polynomial of degree 2.
        let nonlinear = terms.iter().any(|(v, _)| {
            reductions.factors.contains_key(v)
                || (Some(*v) != keep
                    && reductions
                        .substitutions
                        .get(v)
                        .is_some_and(|(by, _)| !by.is_linear()))
        });
        if !nonlinear {
            return Some((None, terms.iter().map(|(v, _)| *v).collect()));
        }
        let mut read = Vec::new();
        let found = reduced(
            Poly::linear(terms, &Rat::ZERO),
            &reductions.substitutions,
            &reductions.factors,
            keep,
            &mut read,
        )
        .and_then(|(q, mut premises)| {
            let [target] = q.nonlinear_vars().into_iter().collect::<Vec<_>>()[..] else {
                return None;
            };
            premises.sort_unstable();
            premises.dedup();
            Some(Rc::new(Reduced {
                target,
                q: q.univariate(target)?,
                premises,
            }))
        });
        read.sort_unstable();
        read.dedup();
        Some((found, read))
    }

    /// Adds the cell lemma for `candidate`, the bound `tag` reduced, at the model's `x0`, which
    /// violates it; whether it did.
    fn cell_lemma(
        &mut self,
        tag: Tag,
        candidate: &Candidate,
        x0: &Rat,
        acts: &mut TheoryArg<'_>,
    ) -> bool {
        let Candidate {
            rel,
            target,
            q,
            premises,
        } = candidate;
        let Some((retract, _)) = self.bound(tag) else {
            return false;
        };
        let (low, high) = poly::integer_cell(q, x0);
        // The cell is checked again: the constraint fails at its ends, and, when it has both, no
        // root is in it. A cell that fails would be an engine bug; withhold the answer.
        let (fails_at_ends, free) = match (&low, &high) {
            // No integer between `x0` and a root on either side: nothing to evaluate.
            (Some(l), Some(h)) if l > h => (true, true),
            (Some(l), Some(h)) => (
                violates(&poly::eval(q, l), *rel) && violates(&poly::eval(q, h), *rel),
                poly::root_free(q, l, h),
            ),
            (Some(end), None) | (None, Some(end)) => (violates(&poly::eval(q, end), *rel), true),
            (None, None) => (true, true),
        };
        if !fails_at_ends || !free {
            self.uncertified = true;
            return false;
        }
        let mut clause = vec![retract];
        for premise in premises {
            let Some((lit, _)) = self.bound(*premise) else {
                return false;
            };
            if !clause.contains(&lit) {
                clause.push(lit);
            }
        }
        for (end, rel, shift) in [(&low, Rel::Le, -&Rat::ONE), (&high, Rel::Ge, Rat::ONE)] {
            let Some(end) = end else {
                continue;
            };
            let side = Constraint {
                terms: vec![(*target, Rat::ONE)],
                rel,
                constant: end + &shift,
            };
            let Some(lit) = self.lemma_atom(&side, acts) else {
                return false;
            };
            clause.push(lit);
        }
        acts.add_theory_lemma(clause);
        true
    }

    /// Where to split, as the largest value of the lower side: the fractional integer
    /// variable with the narrowest range between its bounds (the lowest index among equals),
    /// at the middle of that range, as Yices branches. Halving the range bounds the splits
    /// on a variable by its width in bits, where splitting at the value can move by one each
    /// time across a 256-bit range. A variable without both bounds splits at `⌊v⌋`, and only
    /// when no variable has both.
    fn split(&self, values: &[Rat]) -> Option<(usize, Rat)> {
        let mut best: Option<(Rat, usize, Rat)> = None;
        let mut unbounded = None;
        for (i, x) in self.inputs.iter().enumerate() {
            let integer = self.integer.contains(i);
            let Some(v) = values.get(x.index()) else {
                continue;
            };
            if !integer || v.is_integer() {
                continue;
            }
            let (Some((lower, _)), Some((upper, _))) = self.simplex.bounds(*x) else {
                unbounded.get_or_insert_with(|| (i, v.floor()));
                continue;
            };
            let width = &upper.real - &lower.real;
            if best.as_ref().is_none_or(|(w, _, _)| width < *w) {
                let middle = (&(&lower.real + &upper.real) / &Rat::int(2)).floor();
                best = Some((width, i, middle));
            }
        }
        best.map(|(_, i, middle)| (i, middle)).or(unbounded)
    }
}

/// Each way `a` and `b` share a factor: the factor and the other factor of each.
fn common_factors(a: Product, b: Product) -> Vec<(usize, usize, usize)> {
    let mut shared = Vec::new();
    for (x, y) in [(a.x, a.y), (a.y, a.x)] {
        for (u, v) in [(b.x, b.y), (b.y, b.x)] {
            if x == u && !shared.contains(&(x, y, v)) {
                shared.push((x, y, v));
            }
        }
    }
    shared
}

/// A variable's exact bounds, each with the tag that asserted it.
#[derive(Clone, Debug, Default)]
struct Interval {
    lower: Option<(Rat, Tag)>,
    upper: Option<(Rat, Tag)>,
}

/// A bound derived through a product: `var ≤ value` when `upper`, else `var ≥ value`.
#[derive(Clone, Debug)]
struct Derived {
    var: usize,
    upper: bool,
    value: Rat,
    premises: Vec<Tag>,
}

/// Integer bounds that `p = x·y` gives from `bounds` of `[p, x, y]`:
/// - with both factors bounded, `p` lies between the least and greatest products of their
///   bounds (interval multiplication);
/// - with `p ≤ u` for `u ≥ 0` and a factor `b ≥ l > 0`, the other factor is at most `⌊u / l⌋`;
/// - with `p ≥ l ≥ 0` and a factor in `[l_b, u_b]` with `l_b > 0`, the other is at least
///   `⌈l / u_b⌉`.
fn through_product(product: Product, bounds: &[Interval]) -> Vec<Derived> {
    let mut out = Vec::new();
    let [bp, bx, by] = bounds else {
        return out;
    };
    if let (Some((lx, tlx)), Some((ux, tux)), Some((ly, tly)), Some((uy, tuy))) =
        (&bx.lower, &bx.upper, &by.lower, &by.upper)
    {
        let corners = [lx * ly, lx * uy, ux * ly, ux * uy];
        let premises = vec![*tlx, *tux, *tly, *tuy];
        if let (Some(least), Some(most)) = (corners.iter().min(), corners.iter().max()) {
            out.push(Derived {
                var: product.p,
                upper: false,
                value: least.clone(),
                premises: premises.clone(),
            });
            out.push(Derived {
                var: product.p,
                upper: true,
                value: most.clone(),
                premises,
            });
        }
    }
    // A square's factor directly from the square's bounds, as interval propagation inverts
    // `x²` (HC4): dividing by the factor's own bound instead moves it a little a round, and
    // Solidity's checked `x·x ≤ MAX` then took dozens of rounds to reach `x < 2^128`. Factors
    // are integers, so the roots round inwards.
    if product.x == product.y {
        if let Some((up, tup)) = bp.upper.as_ref().filter(|(u, _)| !u.is_negative()) {
            out.push(Derived {
                var: product.x,
                upper: true,
                value: up.floor_sqrt(),
                premises: vec![*tup],
            });
        }
        if let (Some((lp, tlp)), Some((_, tlx))) = (
            bp.lower.as_ref().filter(|(l, _)| l.is_positive()),
            bx.lower.as_ref().filter(|(l, _)| !l.is_negative()),
        ) {
            let least = lp.ceil();
            let root = least.floor_sqrt();
            let root = if (&root * &root) < least {
                &root + &Rat::ONE
            } else {
                root
            };
            out.push(Derived {
                var: product.x,
                upper: false,
                value: root,
                premises: vec![*tlp, *tlx],
            });
        }
    }
    for (a, bb) in [(product.x, by), (product.y, bx)] {
        let Some((lb, tlb)) = bb.lower.as_ref().filter(|(l, _)| l.is_positive()) else {
            continue;
        };
        if let Some((up, tup)) = bp.upper.as_ref().filter(|(u, _)| !u.is_negative()) {
            out.push(Derived {
                var: a,
                upper: true,
                value: up.div_floor(lb),
                premises: vec![*tup, *tlb],
            });
        }
        if let (Some((lp, tlp)), Some((ub, tub))) = (
            bp.lower.as_ref().filter(|(l, _)| !l.is_negative()),
            &bb.upper,
        ) {
            out.push(Derived {
                var: a,
                upper: false,
                value: lp.div_ceil(ub),
                premises: vec![*tlp, *tlb, *tub],
            });
        }
    }
    out
}

/// `x ≤ v` (`true`) or `x ≥ v` (`false`) when `c` is a bound on one variable with
/// coefficient 1, as the atoms on caller variables are.
fn single_bound(c: Side<'_>) -> Option<(usize, bool, Rat)> {
    let [(x, a)] = c.terms else {
        return None;
    };
    if *a != Rat::ONE {
        return None;
    }
    match c.rel {
        Rel::Le => Some((*x, true, c.constant.clone())),
        Rel::Ge => Some((*x, false, c.constant.clone())),
        Rel::Lt | Rel::Gt => None,
    }
}

/// `poly` with every product expanded into its factors and every substituted variable but
/// `keep` replaced, and the premises of the substitutions used. `None` once it passes
/// [`CELL_TERMS`] terms, degree [`CELL_DEGREE`], [`CELL_BITS`] bits in a coefficient or
/// [`CELL_STEPS`] substitutions.
fn reduced(
    mut poly: Poly,
    substitutions: &BTreeMap<usize, (Poly, Vec<Tag>)>,
    factors: &FxHashMap<usize, (usize, usize)>,
    keep: Option<usize>,
    read: &mut Vec<usize>,
) -> Option<(Poly, Vec<Tag>)> {
    let mut premises = Vec::new();
    // Products can still define each other in a cycle (`p = x·q`, `q = y·p` with `x` and `y`
    // fixed), which no term or degree limit stops.
    for _ in 0..CELL_STEPS {
        let vars = poly.vars();
        read.extend(vars.iter().copied());
        let next = vars.into_iter().find_map(|v| {
            if let Some((x, y)) = factors.get(&v) {
                return Some((v, Poly::var(*x).times(&Poly::var(*y)), None));
            }
            let (by, used) = substitutions.get(&v).filter(|_| Some(v) != keep)?;
            Some((v, by.clone(), Some(used)))
        });
        let Some((v, by, used)) = next else {
            return Some((poly, premises));
        };
        poly = poly.substitute(v, &by);
        premises.extend(used.into_iter().flatten().copied());
        if poly.len() > CELL_TERMS || poly.degree() > CELL_DEGREE || poly.bits() > CELL_BITS {
            return None;
        }
    }
    None
}

/// A bound if it is exact (not strict).
fn exact(b: Asserted<'_>) -> Asserted<'_> {
    b.filter(|(d, _)| d.delta.is_zero())
}

/// Whether a constraint `q rel 0` fails where `q` is `at`.
fn violates(at: &Rat, rel: Rel) -> bool {
    match rel {
        Rel::Le => at.is_positive(),
        Rel::Lt => !at.is_negative(),
        Rel::Ge => at.is_negative(),
        Rel::Gt => !at.is_positive(),
    }
}

/// Whether `c` holds at `model`; `None` when it names a variable the model lacks.
fn holds(c: Side<'_>, model: &[Rat]) -> Option<bool> {
    let mut sum = Rat::ZERO;
    for (x, a) in c.terms {
        sum = &sum + &(a * model.get(*x)?);
    }
    Some(match c.rel {
        Rel::Le => sum <= *c.constant,
        Rel::Lt => sum < *c.constant,
        Rel::Ge => sum >= *c.constant,
        Rel::Gt => sum > *c.constant,
    })
}

fn flip(rel: Rel) -> Rel {
    match rel {
        Rel::Le => Rel::Ge,
        Rel::Lt => Rel::Gt,
        Rel::Ge => Rel::Le,
        Rel::Gt => Rel::Lt,
    }
}

impl platsat::Theory for Arith {
    fn final_check(&mut self, acts: &mut TheoryArg<'_>) {
        if !self.assert_and_check(acts) {
            return;
        }
        let values = self.simplex.model();
        if let Some((i, at)) = self.split(&values) {
            // The equations are solved together only where the search would otherwise split, so
            // that they replace a branch and never the lemmas before it. Axioms the model breaks
            // come last, only when nothing else applies: beside every round's lemmas, they spent
            // the lemma limit of OpenZeppelin ceilDiv on an exact quotient (Unknown at 16).
            if self.gcd_conflict(acts)
                || self.cells(&values, acts)
                || self.propagate(acts)
                || self.propagate_products(acts)
                || self.linearize(acts)
                || self.diophantine(acts)
                || self.axioms(&values, acts)
            {
                return;
            }
            // Split on `x ≤ at`. The clause `a ∨ ¬a` only asks the search to decide the fresh
            // atom.
            self.meter.branches.set(self.meter.branches.get() + 1);
            let Some(&x) = self.inputs.get(i) else { return };
            let index = self.bound_atom(x, Delta::exact(at), true, || acts.new_var_default());
            if let Some(atom) = self.atoms.get(index) {
                let lit = atom.lit;
                acts.add_theory_lemma([lit, !lit]);
            }
            return;
        }
        let model = match self.patched(&values, acts) {
            Some(model) => Some(model),
            None => self.resolved(&values, acts),
        };
        if model.is_some() {
            self.model = model;
            return;
        }
        self.candidates.push(values.clone());
        // Rows before pinning a product next to where it was last pinned: a pin excludes one
        // point, and a MulWad query walked its quotient down one unit a round while the
        // refutation needed `q < x`, a bound only a row implies. Rows before every pin derailed
        // a Solady sqrt query instead, which pins far apart.
        // The axioms the model breaks join whatever round follows. Left to refinement's alone,
        // which runs when no other lemma applies, one of Uniswap's `mulDiv` queries spent all 16
        // rounds on the others without them.
        let _ = self.axioms(&values, acts);
        if self.cells(&values, acts)
            || self.propagate_products(acts)
            || self.monotone(&values, acts)
            || (self.creeping(&values) && self.propagate(acts))
            || self.gaps(&values, acts)
            || self.identities(&values, acts)
            || self.refine(&values, acts)
        {
            return;
        }
        // Unreachable in practice: a model with every product right passes `patched`.
        self.uncertified = true;
    }

    fn partial_check(&mut self, acts: &mut TheoryArg<'_>) {
        self.assert_and_check(acts);
    }

    fn create_level(&mut self) {
        self.levels.push(self.seen);
        self.simplex.push();
    }

    fn pop_levels(&mut self, n: usize) {
        for _ in 0..n {
            let Some(seen) = self.levels.pop() else {
                return;
            };
            self.seen = seen;
            self.simplex.pop();
        }
    }

    fn n_levels(&self) -> usize {
        self.levels.len()
    }

    fn explain_propagation_clause<'a>(
        &'a mut self,
        p: Lit,
        _: &'a mut ExplainTheoryArg,
        _: u8,
    ) -> &'a [Lit] {
        self.explanation.clear();
        self.explanation.push(p);
        let reason = self.atom_of(p).and_then(|a| a.reason);
        if let Some(reason) = reason {
            self.explanation.push(!reason);
        }
        &self.explanation
    }
}

const _: () = assert!(
    size_of::<Atom>() == 112,
    "an atom is 112 bytes, one per bound literal"
);

#[cfg(test)]
mod tests {
    use super::*;

    type Substitutions = BTreeMap<usize, (Poly, Vec<Tag>)>;

    /// `286^(2^e)`.
    fn power(e: u32) -> Rat {
        let mut value = Rat::int(286);
        for _ in 0..e {
            value = &value * &value;
        }
        value
    }

    /// The product `p_1 = p_0·p_0`, with `p_0` already substituted by `286^(2^e)`. Each
    /// elimination step stores the constant it reduces to as the next substitution, so with
    /// fixed factors a chain of squares (`x ** b` with `x` fixed) doubles the constant's bits
    /// a step while its degree stays zero.
    fn square(e: u32) -> (Substitutions, FxHashMap<usize, (usize, usize)>) {
        let constant = Poly::linear(&[], &power(e));
        let substitutions = BTreeMap::from([(0, (constant, Vec::new()))]);
        let factors = FxHashMap::from_iter([(1, (0, 0))]);
        (substitutions, factors)
    }

    /// `u = 1`, `w + u + v = 5`, `v + u = 3` and `p = 5` for the product `p = v·w`, each
    /// asserted as two bounds; the product's wrong models make the cell lemmas eliminate with
    /// the fixed rows. Reducing `v + u = 3` reads `u`'s premises twice, through `v`'s
    /// substitution and its own, and eliminating with it rewrites a substitution that already
    /// holds them.
    #[test]
    fn every_stored_premise_list_is_a_set() {
        let mut solver = Solver::new(Limits {
            conflicts: 1_000,
            pivots: 10_000,
            branches: 100,
            lemmas: 100,
            arith: u64::MAX,
        });
        let (u, v, w) = (
            solver.new_var(true),
            solver.new_var(true),
            solver.new_var(true),
        );
        let p = solver.new_var(true);
        solver.product(p, v, w);
        let one = Rat::ONE;
        for (terms, constant) in [
            (vec![(u, one.clone())], 1),
            (
                vec![(w, one.clone()), (u, one.clone()), (v, one.clone())],
                5,
            ),
            (vec![(v, one.clone()), (u, one.clone())], 3),
            (vec![(p, one)], 5),
        ] {
            for rel in [Rel::Le, Rel::Ge] {
                let lit = solver.atom(&Constraint {
                    terms: terms.clone(),
                    rel,
                    constant: Rat::int(constant),
                });
                solver.add_clause(&[lit]);
            }
        }
        solver.solve();
        let reductions = solver
            .theory
            .reductions
            .as_ref()
            .expect("the fixed rows eliminate");
        assert!(!reductions.substitutions.is_empty());
        for (v, (_, premises)) in &reductions.substitutions {
            assert!(
                premises.is_sorted() && premises.windows(2).all(|p| p[0] != p[1]),
                "{v}: {premises:?}"
            );
        }
    }

    #[test]
    fn a_square_within_the_width_limit_reduces_to_its_constant() {
        let (substitutions, factors) = square(6);
        let (poly, _) = reduced(
            Poly::var(1),
            &substitutions,
            &factors,
            None,
            &mut Vec::new(),
        )
        .expect("286^128 has 1046 bits");
        assert_eq!(poly, Poly::linear(&[], &power(7)));
    }

    #[test]
    fn a_square_past_the_width_limit_is_left_to_the_other_lemmas() {
        let (substitutions, factors) = square(7);
        assert!(
            reduced(
                Poly::var(1),
                &substitutions,
                &factors,
                None,
                &mut Vec::new()
            )
            .is_none()
        );
    }
}
