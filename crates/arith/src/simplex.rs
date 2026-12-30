use std::collections::BTreeMap;

use fixedbitset::FixedBitSet;
use smallvec::SmallVec;

use crate::{Delta, Rat};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var(u32);

impl Var {
    pub fn index(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.0).expect("u32 fits in usize")
    }
}

/// The caller's name for an asserted bound; conflicts are reported in these.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Tag(pub u32);

/// Asserted bounds whose conjunction is infeasible, each with its positive Farkas multiplier:
/// the bounds, written `±x ≤ c` and scaled by their multipliers, sum to a contradiction once
/// every variable is expanded into the caller's original ones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conflict(pub Vec<(Tag, Rat)>);

#[derive(Clone, Debug)]
struct Bound {
    value: Delta,
    tag: Tag,
}

#[derive(Clone, Debug, Default)]
struct VarState {
    lower: Option<Bound>,
    upper: Option<Bound>,
    value: Delta,
    /// The row this variable is basic in, if any.
    row: Option<usize>,
}

/// `basic = Σ coefficient·x` over non-basic variables, sorted by variable, with no zero
/// coefficients.
#[derive(Clone, Debug)]
struct Row {
    basic: Var,
    terms: Vec<(Var, Rat)>,
    /// The row as `Σ c·y = 0` over its terms and its basic variable, scaled to coprime
    /// integers, once [`Simplex::implied`] has needed it since the row last changed.
    scaled: Option<Vec<(Var, Rat)>>,
}

#[derive(Clone, Debug)]
enum Undo {
    Lower(Var, Option<Bound>),
    Upper(Var, Option<Bound>),
}

/// A variable's bound and the tag that asserted it, if it has one.
pub type Asserted<'a> = Option<(&'a Delta, Tag)>;

/// A bound that one row implies for one of its variables from the bounds of the others,
/// rounded to an integer: `var ≤ value` when `upper`, else `var ≥ value`.
///
/// `premises` are the bounds used, each with its Farkas multiplier, and `multiplier` goes with
/// the negation of the new bound: together they are infeasible over the reals, since the
/// rounding only moved the new bound past the real one, so the implication is certified by
/// the same check as any conflict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Implied {
    pub var: Var,
    pub upper: bool,
    pub value: Rat,
    pub premises: Vec<(Tag, Rat)>,
    pub multiplier: Rat,
}

/// The general simplex of Dutertre and de Moura (CAV 2006), as in Yices: rows define slack
/// variables, bounds are asserted and retracted on a stack, and `check` repairs the assignment
/// by pivoting. It picks the entering variable as Yices and Z3 do, and falls back to Bland's
/// rule, which guarantees termination, once leaving variables have repeated more than 1000 times.
///
/// Retracting bounds keeps the tableau and the assignment: both stay valid for the weaker bounds,
/// so a later `check` starts from where the last one ended.
#[derive(Clone, Debug, Default)]
pub struct Simplex {
    vars: Vec<VarState>,
    rows: Vec<Row>,
    /// For each variable, the rows it is a non-basic term of, in no particular order: a pivot
    /// or an update visits these rather than searching every row for the variable. A basic
    /// variable's list is empty.
    columns: Vec<SmallVec<[usize; 4]>>,
    /// A spare term list, so rewriting a row reuses the previous row's allocation.
    scratch: Vec<(Var, Rat)>,
    trail: Vec<Undo>,
    levels: Vec<usize>,
    pivots: u64,
    /// Basic variables that may be outside their bounds; every other basic variable is within
    /// them. A variable joins when its value moves, a bound on it tightens while it is basic,
    /// or it becomes basic, so `check` looks at these instead of every row: with wide
    /// rationals each comparison costs two big multiplications. Retracting bounds only
    /// loosens them, so it adds none. A bitset by variable index, so `check` takes the
    /// smallest first (Bland's order) without a tree insert per moved variable.
    suspects: FixedBitSet,
    /// Variables whose bounds changed, and rows created or rewritten, since the last
    /// [`Simplex::implied`]. Any other row gives the bounds it gave then, which are lemmas by
    /// now or were no stronger than bounds that still stand, so `implied` skips it.
    /// Bitsets by variable index and row, kept and cleared rather than rebuilt.
    changed_vars: FixedBitSet,
    changed_rows: FixedBitSet,
}

impl Simplex {
    pub fn new() -> Simplex {
        Simplex::default()
    }

    pub fn new_var(&mut self) -> Var {
        #[expect(
            clippy::expect_used,
            reason = "4 billion variables exceed any query's memory long before"
        )]
        let x = Var(u32::try_from(self.vars.len()).expect("fewer than 2^32 variables"));
        self.vars.push(VarState::default());
        self.columns.push(SmallVec::new());
        x
    }

    /// A new variable equal to `Σ coefficient·x`.
    pub fn add_row(&mut self, definition: &[(Var, Rat)]) -> Var {
        let mut sum = BTreeMap::new();
        for (x, c) in definition {
            match self.var(*x).row {
                Some(r) => add_scaled(&mut sum, &self.row(r).terms, c),
                None => add_scaled(&mut sum, &[(*x, Rat::ONE)], c),
            }
        }
        let terms = into_terms(sum);
        let value = terms
            .iter()
            .fold(Delta::default(), |v, (x, c)| &v + &self.value(*x).scale(c));
        let s = self.new_var();
        let r = self.rows.len();
        for (x, _) in &terms {
            self.column_mut(*x).push(r);
        }
        let state = self.var_mut(s);
        state.value = value;
        state.row = Some(r);
        self.rows.push(Row {
            basic: s,
            terms,
            scaled: None,
        });
        self.changed_rows.grow_and_insert(r);
        s
    }

    pub fn value(&self, x: Var) -> &Delta {
        &self.var(x).value
    }

    /// Pivots made so far: the simplex's work counter for budgets.
    pub fn pivots(&self) -> u64 {
        self.pivots
    }

    pub fn push(&mut self) {
        self.levels.push(self.trail.len());
    }

    /// Retracts the bounds asserted since the matching `push`.
    pub fn pop(&mut self) {
        debug_assert!(!self.levels.is_empty(), "pop without a matching push");
        let Some(len) = self.levels.pop() else { return };
        while self.trail.len() > len {
            match self.trail.pop() {
                Some(Undo::Lower(x, old)) => {
                    self.var_mut(x).lower = old;
                    self.changed_vars.grow_and_insert(x.index());
                }
                Some(Undo::Upper(x, old)) => {
                    self.var_mut(x).upper = old;
                    self.changed_vars.grow_and_insert(x.index());
                }
                None => break,
            }
        }
    }

    /// Asserts `x ≥ c`. A bound no stronger than the current one changes nothing; one above the
    /// current upper bound is a conflict and is not asserted.
    pub fn assert_lower(&mut self, x: Var, c: Delta, tag: Tag) -> Result<(), Conflict> {
        let state = self.var(x);
        if state.lower.as_ref().is_some_and(|l| c <= l.value) {
            return Ok(());
        }
        if let Some(u) = state.upper.as_ref().filter(|u| c > u.value) {
            return Err(Conflict(vec![(u.tag, Rat::ONE), (tag, Rat::ONE)]));
        }
        let old = self.var_mut(x).lower.replace(Bound {
            value: c.clone(),
            tag,
        });
        self.trail.push(Undo::Lower(x, old));
        self.changed_vars.grow_and_insert(x.index());
        if self.var(x).row.is_some() {
            self.suspects.grow_and_insert(x.index());
        } else if *self.value(x) < c {
            self.update(x, c);
        }
        Ok(())
    }

    /// Asserts `x ≤ c`; the mirror image of `assert_lower`.
    pub fn assert_upper(&mut self, x: Var, c: Delta, tag: Tag) -> Result<(), Conflict> {
        let state = self.var(x);
        if state.upper.as_ref().is_some_and(|u| c >= u.value) {
            return Ok(());
        }
        if let Some(l) = state.lower.as_ref().filter(|l| c < l.value) {
            return Err(Conflict(vec![(l.tag, Rat::ONE), (tag, Rat::ONE)]));
        }
        let old = self.var_mut(x).upper.replace(Bound {
            value: c.clone(),
            tag,
        });
        self.trail.push(Undo::Upper(x, old));
        self.changed_vars.grow_and_insert(x.index());
        if self.var(x).row.is_some() {
            self.suspects.grow_and_insert(x.index());
        } else if *self.value(x) > c {
            self.update(x, c);
        }
        Ok(())
    }

    /// Finds an assignment within every asserted bound, or a conflict.
    pub fn check(&mut self) -> Result<(), Conflict> {
        // The entering heuristic can cycle; Bland's rule cannot. Yices and Z3 switch once
        // variables that already left the basis in this check have left again this many times.
        const BLAND_AFTER: u32 = 1000;
        self.check_with(BLAND_AFTER)
    }

    /// [`Simplex::check`], switching to Bland's rule once variables that already left the basis
    /// have left again more than `bland_after` times.
    fn check_with(&mut self, bland_after: u32) -> Result<(), Conflict> {
        let mut left = FixedBitSet::new();
        let mut repeats = 0u32;
        let mut candidates = Vec::new();
        while let Some((r, below)) = self.violated() {
            let row = self.row(r);
            let bland = repeats > bland_after;
            candidates.clear();
            for (x, a) in &row.terms {
                if self.blocking(*x, a, below).is_none() {
                    candidates.push(*x);
                    if bland {
                        break;
                    }
                }
            }
            let leaving = row.basic;
            let basic = self.var(leaving);
            let violated = if below { &basic.lower } else { &basic.upper };
            let Some(violated) = violated.clone() else {
                break;
            };
            // No candidate means the scan saw the whole row, every term blocked: the conflict
            // is built only then, since most steps pivot.
            let Some(x) = self.entering(&candidates) else {
                let mut conflict: Vec<_> = row
                    .terms
                    .iter()
                    .filter_map(|(x, a)| Some((self.blocking(*x, a, below)?, a.abs())))
                    .collect();
                conflict.push((violated.tag, Rat::ONE));
                return Err(Conflict(conflict));
            };
            left.grow(self.vars.len());
            if left.put(leaving.index()) {
                repeats = repeats.saturating_add(1);
            }
            self.pivot_and_update(r, violated.value, x);
        }
        Ok(())
    }

    /// A concrete value for every variable after a successful `check`: δ is replaced by a
    /// positive number small enough that every bound still holds.
    pub fn model(&self) -> Vec<Rat> {
        let mut delta = Rat::ONE;
        for state in &self.vars {
            if let Some(l) = &state.lower {
                tighten(&mut delta, &l.value, &state.value);
            }
            if let Some(u) = &state.upper {
                tighten(&mut delta, &state.value, &u.value);
            }
        }
        self.vars
            .iter()
            .map(|state| state.value.at(&delta))
            .collect()
    }

    /// A row with no integer solution once its fixed variables are substituted (the GCD test
    /// of Dutertre and de Moura, CAV 2006): `Σ a·x = 0` over the row, with the fixed variables
    /// summing to `c` and the others' coefficients having GCD `g`, needs `g` to divide `c`.
    /// Only rows whose variables are all `integer` count. The answer is the fixed variables'
    /// lower and upper bound tags with their coefficients; the first such row, in row order.
    pub fn gcd_test(&self, integer: impl Fn(Var) -> bool) -> Option<Vec<(Tag, Tag, Rat)>> {
        let minus_one = -&Rat::ONE;
        for row in &self.rows {
            let all = || {
                row.terms
                    .iter()
                    .map(|(x, a)| (*x, a))
                    .chain([(row.basic, &minus_one)])
            };
            // With no fixed variable the constant is 0, which every `g` divides.
            if !all().all(|(x, _)| integer(x)) || !all().any(|(x, _)| self.fixed(x).is_some()) {
                continue;
            }
            let mut constant = Rat::ZERO;
            let mut g = Rat::ZERO;
            for (x, a) in all() {
                match self.fixed(x) {
                    Some((_, _, v)) => constant = &constant + &(a * v),
                    None => g = g.gcd(a),
                }
            }
            if !g.is_zero() && !(&constant / &g).is_integer() {
                let fixed = all().filter_map(|(x, a)| {
                    let (lower, upper, _) = self.fixed(x)?;
                    Some((lower, upper, a.clone()))
                });
                return Some(fixed.collect());
            }
        }
        None
    }

    /// Every variable whose bounds are equal and exact, in variable order, with the tags of
    /// its lower and upper bound.
    pub fn fixed_vars(&self) -> Vec<(Var, Tag, Tag)> {
        (0..self.vars.len())
            .filter_map(|i| {
                let x = Var(u32::try_from(i).ok()?);
                let (lower, upper, _) = self.fixed(x)?;
                Some((x, lower, upper))
            })
            .collect()
    }

    /// Every variable with an asserted bound, in variable order, with its bounds.
    pub fn bounded(&self) -> Vec<(Var, Asserted<'_>, Asserted<'_>)> {
        (0..self.vars.len())
            .filter_map(|i| {
                let x = Var(u32::try_from(i).ok()?);
                let (lower, upper) = self.bounds(x);
                (lower.is_some() || upper.is_some()).then_some((x, lower, upper))
            })
            .collect()
    }

    /// The asserted lower and upper bounds of `x`, with their tags.
    pub fn bounds(&self, x: Var) -> (Asserted<'_>, Asserted<'_>) {
        let state = self.var(x);
        (
            state.lower.as_ref().map(|b| (&b.value, b.tag)),
            state.upper.as_ref().map(|b| (&b.value, b.tag)),
        )
    }

    /// Bounds the rows imply for their variables (bound propagation with integer rounding, as
    /// Yices strengthens bounds before branching), in row order. Only rows whose variables are
    /// all `integer`, with exact bounds, count. A bound is kept only when it at least halves the
    /// variable's range, fixes it, bounds a side that had no bound, or tightens the variable's
    /// only bound, so propagation can't creep by one unit at a time across a 256-bit range.
    pub fn implied(&mut self, integer: impl Fn(Var) -> bool) -> Vec<Implied> {
        let minus_one = -&Rat::ONE;
        let mut found = Vec::new();
        let mut changed_rows = std::mem::take(&mut self.changed_rows);
        let mut changed_vars = std::mem::take(&mut self.changed_vars);
        for r in 0..self.rows.len() {
            let Some(row) = self.rows.get_mut(r) else {
                break;
            };
            let changed = changed_rows.contains(r)
                || changed_vars.contains(row.basic.index())
                || row
                    .terms
                    .iter()
                    .any(|(x, _)| changed_vars.contains(x.index()));
            if !changed {
                continue;
            }
            if !row.terms.iter().all(|(x, _)| integer(*x)) || !integer(row.basic) {
                continue;
            }
            // Scaled to coprime integers (the row holds −1, so the coefficients' gcd is one over
            // their denominators' lcm): with integer bounds every sum below is then an integer,
            // where a sum of fractions with 256-bit numerators paid a gcd at each step. The
            // bounds come out the same, and certificates scale every multiplier alike.
            if row.scaled.is_none() {
                let gcd = row
                    .terms
                    .iter()
                    .fold(minus_one.clone(), |g, (_, a)| g.gcd(a));
                row.scaled = Some(
                    row.terms
                        .iter()
                        .map(|(x, a)| (*x, a / &gcd))
                        .chain([(row.basic, &minus_one / &gcd)])
                        .collect(),
                );
            }
            let Some(entries) = self.rows.get(r).and_then(|row| row.scaled.as_ref()) else {
                continue;
            };
            // For `Σ c·y = 0`: `c_t·y_t = Σ_{i≠t} −c_i·y_i`, which each side's bounds limit.
            for high in [true, false] {
                // Counted before any product is taken: most rows miss two or more bounds.
                let missing = entries
                    .iter()
                    .filter(|(x, c)| self.contributing(*x, c, high).is_none())
                    .take(2)
                    .count();
                if missing > 1 {
                    continue;
                }
                let parts: Vec<Option<(Rat, Tag, Rat)>> = entries
                    .iter()
                    .map(|(x, c)| self.contribution(*x, c, high))
                    .collect();
                let total = parts
                    .iter()
                    .flatten()
                    .fold(Rat::ZERO, |sum, (v, _, _)| &sum + v);
                for (t, (x, c)) in entries.iter().enumerate() {
                    let own = parts.get(t).and_then(Option::as_ref);
                    if missing == 1 && own.is_some() {
                        continue;
                    }
                    let rest = own.map_or_else(|| total.clone(), |(v, _, _)| &total - v);
                    // `c·y ≤ rest` bounds y above when c > 0; `c·y ≥ rest`, when c < 0.
                    let upper = high == c.is_positive();
                    let value = if upper {
                        rest.div_floor(c)
                    } else {
                        rest.div_ceil(c)
                    };
                    if !self.tightens(*x, upper, &value) {
                        continue;
                    }
                    let premises = parts
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != t)
                        .filter_map(|(_, p)| p.as_ref().map(|(_, tag, k)| (*tag, k.clone())))
                        .collect();
                    found.push(Implied {
                        var: *x,
                        upper,
                        value,
                        premises,
                        multiplier: c.abs(),
                    });
                }
            }
        }
        changed_rows.clear();
        changed_vars.clear();
        self.changed_rows = changed_rows;
        self.changed_vars = changed_vars;
        found
    }

    /// The most `−c·x` can be (`high`) or the least, from `x`'s exact bounds, with the bound's
    /// tag and its multiplier `|c|`; `None` when the bound needed is missing or strict.
    fn contribution(&self, x: Var, c: &Rat, high: bool) -> Option<(Rat, Tag, Rat)> {
        let bound = self.contributing(x, c, high)?;
        Some((&-c * &bound.value.real, bound.tag, c.abs()))
    }

    /// The bound of `x` that [`Simplex::contribution`] reads, if it is there and exact.
    fn contributing(&self, x: Var, c: &Rat, high: bool) -> Option<&Bound> {
        let state = self.var(x);
        // −c·x grows with x when c < 0.
        let bound = if high == c.is_negative() {
            state.upper.as_ref()?
        } else {
            state.lower.as_ref()?
        };
        bound.value.delta.is_zero().then_some(bound)
    }

    /// Whether a new integer bound on `x` is worth asserting (see [`Simplex::implied`]).
    pub fn tightens(&self, x: Var, upper: bool, value: &Rat) -> bool {
        let state = self.var(x);
        let (own, other) = if upper {
            (&state.upper, &state.lower)
        } else {
            (&state.lower, &state.upper)
        };
        let Some(own) = own else {
            return true;
        };
        let stronger = if upper {
            *value < own.value.real
        } else {
            *value > own.value.real
        };
        let Some(other) = other.as_ref().filter(|_| stronger) else {
            return stronger;
        };
        // Widths measured from the other bound; a negative one crosses it, a conflict.
        let (width, new_width) = if upper {
            (
                &own.value.real - &other.value.real,
                value - &other.value.real,
            )
        } else {
            (
                &other.value.real - &own.value.real,
                &other.value.real - value,
            )
        };
        !new_width.is_positive() || &new_width * &Rat::int(2) <= width
    }

    /// The bound tags and the value of a variable whose bounds are equal and exact.
    fn fixed(&self, x: Var) -> Option<(Tag, Tag, &Rat)> {
        let state = self.var(x);
        let (lower, upper) = (state.lower.as_ref()?, state.upper.as_ref()?);
        (lower.value == upper.value && lower.value.delta.is_zero()).then_some((
            lower.tag,
            upper.tag,
            &lower.value.real,
        ))
    }

    /// The basic variable with the smallest index outside its bounds (Bland's rule), and
    /// whether it is below its lower bound.
    /// Suspects found within their bounds, or no longer basic, are dropped on the way.
    fn violated(&mut self) -> Option<(usize, bool)> {
        while let Some(i) = self.suspects.minimum() {
            let state = self.var(Var(u32::try_from(i).ok()?));
            if let Some(r) = state.row {
                let below = state.lower.as_ref().is_some_and(|l| state.value < l.value);
                let above = state.upper.as_ref().is_some_and(|u| state.value > u.value);
                if below || above {
                    return Some((r, below));
                }
            }
            self.suspects.set(i, false);
        }
        None
    }

    /// The tag of the bound that keeps non-basic `x`, with coefficient `a` in a row whose basic
    /// variable must rise (`below`) or fall, from moving the way that would help, when `x` sits
    /// on it. Raising the basic variable needs `x` up when `a > 0` and down when `a < 0`;
    /// lowering it, the reverse.
    fn blocking(&self, x: Var, a: &Rat, below: bool) -> Option<Tag> {
        let state = self.var(x);
        let bound = if a.is_positive() == below {
            &state.upper
        } else {
            &state.lower
        };
        bound
            .as_ref()
            .filter(|b| b.value == state.value)
            .map(|b| b.tag)
    }

    /// Among `candidates`, the non-basic variables that can repair a violated row, sorted: the one
    /// whose column holds the fewest bounded basic variables (plus one if it is bounded itself),
    /// then the one in the fewest rows, then the smallest. This is the entering rule of Yices and
    /// Z3: each bounded variable the pivot moves may leave its bounds and need a repair of its
    /// own, and every row holding the entering variable is rewritten by the pivot.
    fn entering(&self, candidates: &[Var]) -> Option<Var> {
        let [first, rest @ ..] = candidates else {
            return None;
        };
        if rest.is_empty() {
            return Some(*first);
        }
        // The violated row holds every candidate, so counting it shifts every score alike.
        candidates.iter().copied().min_by_key(|&x| {
            let column = self.column(x);
            let bounded = column
                .iter()
                .map(|&k| u32::from(!self.free(self.row(k).basic)))
                .fold(u32::from(!self.free(x)), u32::saturating_add);
            (bounded, column.len())
        })
    }

    /// Whether `x` has neither bound.
    fn free(&self, x: Var) -> bool {
        let state = self.var(x);
        state.lower.is_none() && state.upper.is_none()
    }

    /// Sets non-basic `x` to `v` and moves the basic variables with it.
    fn update(&mut self, x: Var, v: Delta) {
        let theta = &v - self.value(x);
        self.move_basics(None, x, &theta);
        self.var_mut(x).value = v;
    }

    /// Sets the basic variable of row `r` to `v` by moving non-basic `x`, then swaps them.
    fn pivot_and_update(&mut self, r: usize, v: Delta, x: Var) {
        let row = self.row(r);
        let basic = row.basic;
        let Some(a) = coefficient(row, x) else { return };
        let theta = (&v - self.value(basic)).scale(&(&Rat::ONE / a));
        self.pivots += 1;
        self.var_mut(basic).value = v;
        self.move_basics(Some(r), x, &theta);
        let state = self.var_mut(x);
        state.value = &state.value + &theta;
        self.pivot(r, x);
        self.suspects.grow_and_insert(x.index());
    }

    /// Moves the basic variable of every row holding `x`, except row `skip`, by its
    /// coefficient of `x` times `theta`. The fields are borrowed apart, so the moves go
    /// straight into the assignment.
    fn move_basics(&mut self, skip: Option<usize>, x: Var, theta: &Delta) {
        let Simplex {
            vars,
            rows,
            columns,
            suspects,
            ..
        } = self;
        let Some(column) = columns.get(x.index()) else {
            return;
        };
        for &k in column {
            if Some(k) == skip {
                continue;
            }
            let Some(row) = rows.get(k) else { continue };
            let Some(c) = coefficient(row, x) else {
                continue;
            };
            let Some(state) = vars.get_mut(row.basic.index()) else {
                continue;
            };
            state.value = &state.value + &theta.scale(c);
            suspects.grow_and_insert(row.basic.index());
        }
    }

    /// Makes `x` basic in row `r` and substitutes it out of every other row.
    fn pivot(&mut self, r: usize, x: Var) {
        let row = self.row(r);
        let basic = row.basic;
        let Some(a) = coefficient(row, x) else { return };
        let inverse = &Rat::ONE / a;
        // basic = a·x + rest  ⇒  x = basic/a − rest/a
        let negated = -&inverse;
        let mut solved = Vec::with_capacity(row.terms.len());
        merge(
            &mut solved,
            &mut vec![(basic, inverse)],
            x,
            &row.terms,
            &negated,
            |_, _| {},
        );
        self.changed_rows.grow_and_insert(r);
        // `x` becomes basic, so it leaves every row; the old basic variable joins row `r`.
        let rows_of_x = std::mem::take(self.column_mut(x));
        self.column_mut(basic).push(r);
        for k in rows_of_x {
            if k == r {
                continue;
            }
            let Some(other) = self.rows.get_mut(k) else {
                continue;
            };
            let Some(c) = coefficient(other, x).cloned() else {
                continue;
            };
            self.changed_rows.grow_and_insert(k);
            let columns = &mut self.columns;
            merge(
                &mut self.scratch,
                &mut other.terms,
                x,
                &solved,
                &c,
                |y, joined| {
                    let Some(column) = columns.get_mut(y.index()) else {
                        return;
                    };
                    if joined {
                        column.push(k);
                    } else if let Some(i) = column.iter().position(|&j| j == k) {
                        column.swap_remove(i);
                    }
                },
            );
            std::mem::swap(&mut other.terms, &mut self.scratch);
            other.scaled = None;
        }
        if let Some(row) = self.rows.get_mut(r) {
            *row = Row {
                basic: x,
                terms: solved,
                scaled: None,
            };
        }
        self.var_mut(basic).row = None;
        self.var_mut(x).row = Some(r);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a Var is an index this Simplex handed out"
    )]
    fn var(&self, x: Var) -> &VarState {
        &self.vars[x.index()]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a Var is an index this Simplex handed out"
    )]
    fn var_mut(&mut self, x: Var) -> &mut VarState {
        &mut self.vars[x.index()]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "row indices come from VarState::row or enumerate"
    )]
    fn row(&self, r: usize) -> &Row {
        &self.rows[r]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a Var is an index this Simplex handed out"
    )]
    fn column(&self, x: Var) -> &SmallVec<[usize; 4]> {
        &self.columns[x.index()]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a Var is an index this Simplex handed out"
    )]
    fn column_mut(&mut self, x: Var) -> &mut SmallVec<[usize; 4]> {
        &mut self.columns[x.index()]
    }
}

fn coefficient(row: &Row, x: Var) -> Option<&Rat> {
    let i = row.terms.binary_search_by_key(&x, |(y, _)| *y).ok()?;
    row.terms.get(i).map(|(_, a)| a)
}

fn add_scaled(sum: &mut BTreeMap<Var, Rat>, terms: &[(Var, Rat)], k: &Rat) {
    for (x, a) in terms {
        let entry = sum.entry(*x).or_default();
        *entry = &*entry + &(a * k);
    }
}

/// Writes `base + k·add` into `out` over terms sorted by variable, without `skip` and without
/// zeros, by one merge of the two lists: terms in only one list cost no addition, and none goes
/// through a map. `base` is left empty with its capacity. `changed(y, true)` reports a variable
/// that joins from `add`, and `changed(y, false)` one of `base` that cancels.
fn merge(
    out: &mut Vec<(Var, Rat)>,
    base: &mut Vec<(Var, Rat)>,
    skip: Var,
    add: &[(Var, Rat)],
    k: &Rat,
    mut changed: impl FnMut(Var, bool),
) {
    out.clear();
    out.reserve(base.len() + add.len());
    let mut add = add.iter().filter(|(y, _)| *y != skip);
    let mut next_add = add.next();
    for (y, b) in base.drain(..) {
        if y == skip {
            continue;
        }
        while let Some((a, c)) = next_add.filter(|(a, _)| *a < y) {
            changed(*a, true);
            out.push((*a, c * k));
            next_add = add.next();
        }
        match next_add {
            Some((a, c)) if *a == y => {
                let sum = &b + &(c * k);
                next_add = add.next();
                if sum.is_zero() {
                    changed(y, false);
                } else {
                    out.push((y, sum));
                }
            }
            Some(_) | None => out.push((y, b)),
        }
    }
    while let Some((a, c)) = next_add {
        changed(*a, true);
        out.push((*a, c * k));
        next_add = add.next();
    }
}

fn into_terms(sum: BTreeMap<Var, Rat>) -> Vec<(Var, Rat)> {
    sum.into_iter().filter(|(_, a)| !a.is_zero()).collect()
}

/// Lowers `delta` so that `lo ≤ hi`, which holds for an infinitesimal δ, also holds at `delta`.
fn tighten(delta: &mut Rat, lo: &Delta, hi: &Delta) {
    if lo.real < hi.real && lo.delta > hi.delta {
        let limit = &(&hi.real - &lo.real) / &(&lo.delta - &hi.delta);
        if limit < *delta {
            *delta = limit;
        }
    }
}

const _: () = assert!(
    size_of::<Bound>() == 56,
    "a bound is 56 bytes, two per variable"
);

#[cfg(test)]
mod tests {
    use super::*;

    /// A tableau from a random trace in which variable 1 leaves the basis twice in one check, and
    /// after that the entering rule and Bland's rule pick different variables.
    #[test]
    fn a_check_switches_to_blands_rule_after_a_repeated_leaving_variable() {
        let q = |n: i64, d: i64| Delta::exact(Rat::new(n, d).unwrap());
        let bounded = |lo: i64, hi: Option<i64>, tags: (u32, u32), value: Delta, row| VarState {
            lower: Some(Bound {
                value: q(lo, 1),
                tag: Tag(tags.0),
            }),
            upper: hi.map(|hi| Bound {
                value: q(hi, 1),
                tag: Tag(tags.1),
            }),
            value,
            row,
        };
        let row = |basic: u32, coefficients: [(i64, i64); 3]| Row {
            basic: Var(basic),
            terms: [1, 4, 5]
                .into_iter()
                .zip(coefficients)
                .map(|(x, (n, d))| (Var(x), Rat::new(n, d).unwrap()))
                .collect(),
            scaled: None,
        };
        let tableau = Simplex {
            vars: vec![
                bounded(-1, Some(0), (39, 18), q(-5, 4), Some(2)),
                bounded(-3, Some(-2), (5, 32), q(-3, 1), None),
                bounded(-3, Some(-2), (9, 30), q(-5, 4), Some(1)),
                bounded(0, None, (25, 0), q(-1, 2), Some(0)),
                bounded(-9, Some(-5), (27, 14), q(-5, 1), None),
                bounded(1, Some(4), (17, 36), q(1, 1), None),
                bounded(-2, None, (41, 0), q(-9, 4), Some(3)),
            ],
            rows: vec![
                row(3, [(3, 2), (-3, 4), (1, 4)]),
                row(2, [(-1, 4), (3, 8), (-1, 8)]),
                row(0, [(3, 4), (-1, 8), (3, 8)]),
                row(6, [(11, 4), (-9, 8), (3, 8)]),
            ],
            columns: [0, 4, 4, 0, 4, 4, 0]
                .into_iter()
                .map(|n| (0..n).collect())
                .collect(),
            suspects: [0, 2, 3, 6].into_iter().collect(),
            ..Simplex::default()
        };
        let mut heuristic = tableau.clone();
        let mut bland = tableau;
        assert_eq!(heuristic.check_with(u32::MAX), Ok(()));
        assert_eq!(bland.check_with(0), Ok(()));
        let values = |v: [(i64, i64); 7]| -> Vec<Rat> {
            v.into_iter()
                .map(|(n, d)| Rat::new(n, d).unwrap())
                .collect()
        };
        let heuristic_values = values([(0, 1), (-2, 1), (-2, 1), (2, 1), (-6, 1), (2, 1), (2, 1)]);
        let bland_values = values([(-1, 3), (-2, 1), (-2, 1), (2, 1), (-19, 3), (1, 1), (2, 1)]);
        assert_eq!(heuristic.model(), heuristic_values);
        assert_eq!(bland.model(), bland_values);
    }
}
