//! Small domains: a query whose free variables have few bits between them is decided by
//! evaluating it at every assignment, with Keccak, secp256k1 and the precompiles as the real
//! functions.
//! Bit-blasting solvers can't decide such a query when its arithmetic is wide: Solady's
//! `powWad` on a `uint8` and an `int8` is 32 multiplications and 11 signed divisions of
//! 256-bit words, which Bitwuzla, cvc5 and Yices each left `unknown` after 60 s, where
//! evaluating it at all 65,536 assignments takes well under a second.

use crate::Bounds;
use crate::repair::flatten;
use alloy_primitives::U256;
use ouroboros_expr::{Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, Values, VarId, Width};
use rustc_hash::{FxHashMap, FxHashSet};

/// The most node evaluations [`decide`] may spend: assignments times the query's nodes,
/// counted before it starts, so whether it runs doesn't depend on how soon it ends.
pub const WORK: u64 = 1 << 26;

/// The node evaluations [`decide_within`] may spend on a branch's query. The count is an
/// overestimate (shared nodes count once per conjunct, and every assignment is charged every
/// conjunct, where most fail on the first): on Solady's branch queries the slowest one
/// within it took 13 ms, while 2^20 left 25 that took at most that much undecided.
pub const BRANCH_WORK: u64 = 1 << 24;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Enumerated {
    /// The first assignment, in the order of [`decide`], under which every conjunct holds.
    Sat(Model),
    /// No assignment satisfies the conjuncts.
    Unsat,
}

/// Whether [`decide`] answers for `conjuncts`: they have no array variable, no function
/// without a real definition, and few enough bits for [`WORK`].
pub fn applies(pool: &ExprPool, conjuncts: &[ExprId]) -> bool {
    variables(pool, conjuncts).is_some()
}

/// Whether `conjuncts` can all hold, by trying every assignment of their variables, when
/// [`applies`]. Assignments count up from zero, the variable with the lowest ID in the
/// lowest bits.
///
/// A conjunct that reads one variable, such as an input's range, is tried once per value of
/// that variable instead of once per assignment, and the count skips the values it rules
/// out: the same assignments fail, in the same order, so the answer and the model are the
/// ones a plain count gives, at a fraction of the evaluations.
pub fn decide(pool: &ExprPool, conjuncts: &[ExprId]) -> Option<Enumerated> {
    let vars: Vec<Input> = variables(pool, conjuncts)?
        .into_iter()
        .map(|(var, width)| Input {
            var,
            width,
            low: 0,
            high: (1u64 << width.map_or(1, |width| width.bits())) - 1,
        })
        .collect();
    enumerate(pool, conjuncts, &vars, None)
}

/// [`decide`] over the values the conjuncts' ranges and known bits leave each variable
/// ([`Bounds`]), whatever its width, or `None` when it would evaluate more than `work`
/// nodes: the values tried for each variable times the nodes of its own conjuncts, then the
/// assignments left times the nodes of the rest. Both are counted before evaluating them,
/// so whether it answers depends on the query alone. Values outside the bounds fail some
/// conjunct, so the answer and model are still the plain count's.
pub fn decide_within(pool: &ExprPool, conjuncts: &[ExprId], work: u64) -> Option<Enumerated> {
    if !evaluable(pool, conjuncts) {
        return None;
    }
    decide_bounded(pool, conjuncts, work, &mut Bounds::new(pool, conjuncts))
}

/// Whether evaluation decides `conjuncts`: no array variable and no function without a real
/// definition, as [`decide_bounded`] and [`refuted_by_cuts`] need.
pub(crate) fn evaluable(pool: &ExprPool, conjuncts: &[ExprId]) -> bool {
    inputs(pool, conjuncts).is_some()
}

/// [`decide_within`] with `bounds` for `conjuncts`' bounds, so a caller that already built
/// the conjuncts' [`Knowledge`](crate::knowledge::Knowledge) can hand it over instead.
pub(crate) fn decide_bounded(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    work: u64,
    bounds: &mut Bounds,
) -> Option<Enumerated> {
    let inputs = inputs(pool, conjuncts)?;
    let vars = inputs
        .into_iter()
        .map(|(id, var, width)| {
            let (low, high) = match width {
                None => (0, 1),
                Some(width) => {
                    let mask = width.mask();
                    let high = bounds.upper(pool, id).map_or(mask, |high| high.min(mask));
                    let low = bounds.lower(pool, id).unwrap_or(U256::ZERO);
                    (u64::try_from(low).ok()?, u64::try_from(high).ok()?)
                }
            };
            (high.checked_sub(low)? < work).then_some(Input {
                var,
                width,
                low,
                high,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    enumerate(pool, conjuncts, &vars, Some(work))
}

/// The most values a term may take to be one of [`refuted_by_cuts`]' inputs.
const CUT_VALUES: u64 = 1 << 16;

/// Whether `conjuncts` can't all hold, found by enumerating their small terms: each lowest
/// term, from a variable up, whose `bounds` leave it at most `CUT_VALUES` values is an input,
/// tried at each of them, and each conjunct that reads a variable outside every such term is
/// left out. Leaving conjuncts out and taking the small terms apart from each other only
/// admits more assignments, so `true` holds for the real query, and `false` says nothing. A
/// storage read at `keccak(x % 5, 4)` compared with each slot the path wrote is one such
/// query: `x` is a word, but the comparisons read it only through `x % 5`.
///
/// Like `decide_bounded`, it counts the evaluations before it starts and answers `false`
/// past `work`, so whether it answers depends on the query alone.
pub fn refuted_by_cuts(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    work: u64,
    bounds: &mut Bounds,
) -> bool {
    if inputs(pool, conjuncts).is_none() {
        return false;
    }
    let flat = flatten(pool, conjuncts);
    // Children have smaller IDs than their parents, so each node comes after its children.
    let mut cuts: FxHashMap<ExprId, (u64, u64)> = FxHashMap::default();
    let mut wide: FxHashSet<ExprId> = FxHashSet::default();
    // A term is cut where it first has few values above a variable, so the terms above it,
    // computed from it, keep their relations to each other.
    for id in pool.reachable_all(&flat) {
        if !pool.reads_vars(id) {
            continue;
        }
        let mut reads_wide = matches!(pool.node(id), Node::Var(_));
        pool.for_each_child(id, |child| reads_wide |= wide.contains(&child));
        if !reads_wide {
            continue;
        }
        match small(pool, bounds, id) {
            Some(range) => {
                cuts.insert(id, range);
            }
            None => {
                wide.insert(id);
            }
        }
    }
    let mut kept: Vec<(usize, ExprId)> = flat
        .iter()
        .filter(|conjunct| !wide.contains(conjunct))
        .map(|&conjunct| (pool.reachable(conjunct).len(), conjunct))
        .collect();
    // Cheapest first, so most assignments fail before the large conjuncts are evaluated.
    kept.sort_unstable();
    // The cuts the kept conjuncts reach other than through another cut, and the nodes
    // evaluated above them.
    let mut inputs: Vec<(ExprId, (u64, u64))> = Vec::new();
    let mut above: Vec<ExprId> = Vec::new();
    let mut seen: FxHashSet<ExprId> = FxHashSet::default();
    let mut stack: Vec<ExprId> = kept.iter().map(|&(_, conjunct)| conjunct).collect();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        if let Some(&range) = cuts.get(&id) {
            inputs.push((id, range));
            continue;
        }
        above.push(id);
        pool.for_each_child(id, |child| {
            if !seen.contains(&child) {
                stack.push(child);
            }
        });
    }
    if inputs.is_empty() {
        return false;
    }
    inputs.sort_unstable();
    let Some(assignments) = inputs
        .iter()
        .try_fold(1u64, |n, &(_, (low, high))| n.checked_mul(high - low + 1))
    else {
        return false;
    };
    if assignments
        .checked_mul(u64::try_from(above.len()).unwrap_or(u64::MAX))
        .is_none_or(|cost| cost > work)
    {
        return false;
    }
    let model = Model::new();
    let pin = |values: &mut Values, id: ExprId, raw: u64| {
        let value = match pool.sort(id) {
            Sort::BitVec(width) => value_of(raw, Some(width)),
            Sort::Bool | Sort::Array { index: _, value: _ } => value_of(raw, None),
        };
        values.pin(pool, id, value);
    };
    // A count in mixed radix over the inputs' ranges, the first input fastest.
    let mut at: Vec<u64> = inputs.iter().map(|&(_, (low, _))| low).collect();
    let mut values = Values::new();
    for (&(id, _), &raw) in inputs.iter().zip(&at) {
        pin(&mut values, id, raw);
    }
    // Built when the first assignment fails: most queries end at the first.
    let mut readers: Option<Vec<Vec<ExprId>>> = None;
    loop {
        if kept
            .iter()
            .all(|&(_, conjunct)| values.eval(pool, &model, conjunct) == Value::Bool(true))
        {
            return false;
        }
        let mut digit = 0;
        loop {
            let (Some(raw), Some(&(_, (low, high)))) = (at.get_mut(digit), inputs.get(digit))
            else {
                return true;
            };
            if *raw < high {
                *raw += 1;
                break;
            }
            *raw = low;
            digit += 1;
        }
        let readers = readers.get_or_insert_with(|| readers_of(pool, &inputs, &mut above));
        for list in readers.iter().take(digit.min(63) + 1) {
            values.forget(list);
        }
        for (&(id, _), &raw) in inputs.iter().zip(&at).take(digit + 1) {
            pin(&mut values, id, raw);
        }
    }
}

/// For each input of [`refuted_by_cuts`], the nodes of `above` that read it, so a step
/// forgets only the values its changed inputs reach. Input `i` is bit `i`; those from the
/// 64th on share the last bit, which forgets more than they reach, never less.
fn readers_of(
    pool: &ExprPool,
    inputs: &[(ExprId, (u64, u64))],
    above: &mut [ExprId],
) -> Vec<Vec<ExprId>> {
    let bit = |i: usize| 1u64 << i.min(63);
    let mut reads: FxHashMap<ExprId, u64> = inputs
        .iter()
        .enumerate()
        .map(|(i, &(id, _))| (id, bit(i)))
        .collect();
    let mut readers: Vec<Vec<ExprId>> = vec![Vec::new(); inputs.len().min(64)];
    // Children have smaller IDs than their parents.
    above.sort_unstable();
    for &id in above.iter() {
        let mut mask = 0;
        pool.for_each_child(id, |child| mask |= reads.get(&child).copied().unwrap_or(0));
        reads.insert(id, mask);
        for (b, list) in readers.iter_mut().enumerate() {
            if mask & (1 << b) != 0 {
                list.push(id);
            }
        }
    }
    readers
}

/// The values `bounds` leave `id` as `low..=high`, if at most [`CUT_VALUES`]: a Boolean
/// variable takes two, and any other Boolean term gives `None`.
fn small(pool: &ExprPool, bounds: &mut Bounds, id: ExprId) -> Option<(u64, u64)> {
    match pool.sort(id) {
        Sort::Bool => matches!(pool.node(id), Node::Var(_)).then_some((0, 1)),
        Sort::BitVec(width) => {
            let mask = width.mask();
            let high = bounds.upper(pool, id).map_or(mask, |high| high.min(mask));
            let low = bounds.lower(pool, id).unwrap_or(U256::ZERO);
            let (low, high) = (u64::try_from(low).ok()?, u64::try_from(high).ok()?);
            (high.checked_sub(low)? < CUT_VALUES).then_some((low, high))
        }
        Sort::Array { index: _, value: _ } => None,
    }
}

/// A variable to enumerate and the values it takes: `low..=high`, as a bitvector of its
/// width, or as a Boolean (`0..=1`) for `None`.
struct Input {
    var: VarId,
    width: Option<Width>,
    low: u64,
    high: u64,
}

/// The values an [`Input`]'s own conjuncts leave it, ascending.
enum Domain {
    /// All of `low..=high`, for an input no conjunct reads alone. Never listed: two free
    /// `int24`s are 2^25 values, which took 5 s and 1.5 GB to list before the assignments they
    /// make were counted and found past the budget.
    Whole {
        low: u64,
        high: u64,
    },
    Kept(Vec<u64>),
}

impl Domain {
    fn len(&self) -> u64 {
        match self {
            Self::Whole { low, high } => high - low + 1,
            Self::Kept(values) => values.len() as u64,
        }
    }

    fn get(&self, i: u64) -> Option<u64> {
        match self {
            Self::Whole { low, high } => low.checked_add(i).filter(|raw| raw <= high),
            Self::Kept(values) => values.get(usize::try_from(i).ok()?).copied(),
        }
    }
}

fn enumerate(
    pool: &ExprPool,
    conjuncts: &[ExprId],
    vars: &[Input],
    work: Option<u64>,
) -> Option<Enumerated> {
    // Cheapest first, so most assignments fail on a small conjunct before the arithmetic
    // is evaluated; a conjunction's parts apart, so an input's range stands alone.
    let mut ordered: Vec<(usize, ExprId)> = flatten(pool, conjuncts)
        .iter()
        .map(|&conjunct| (pool.reachable(conjunct).len(), conjunct))
        .collect();
    ordered.sort_unstable();
    let mut unary: Vec<Vec<ExprId>> = vec![Vec::new(); vars.len()];
    let mut own_nodes = vec![0u64; vars.len()];
    let mut rest = Vec::new();
    let mut rest_nodes = 0u64;
    for &(size, conjunct) in &ordered {
        let size = u64::try_from(size).ok()?;
        let read: Vec<usize> = pool
            .reachable(conjunct)
            .iter()
            .filter_map(|&id| {
                if let Node::Var(var) = pool.node(id) {
                    vars.iter().position(|input| input.var == *var)
                } else {
                    None
                }
            })
            .collect();
        if let [only] = read.as_slice()
            && let (Some(own), Some(nodes)) = (unary.get_mut(*only), own_nodes.get_mut(*only))
        {
            own.push(conjunct);
            *nodes += size;
        } else {
            rest.push(conjunct);
            rest_nodes += size;
        }
    }
    let filtering = vars
        .iter()
        .zip(&own_nodes)
        .map(|(input, &nodes)| (input.high - input.low + 1) * nodes)
        .sum::<u64>();
    if work.is_some_and(|work| filtering > work) {
        return None;
    }
    let mut domains = Vec::with_capacity(vars.len());
    for (input, own) in vars.iter().zip(&unary) {
        if own.is_empty() {
            domains.push(Domain::Whole {
                low: input.low,
                high: input.high,
            });
            continue;
        }
        let mut kept = Vec::new();
        for raw in input.low..=input.high {
            let mut model = Model::new();
            model
                .assign(pool, input.var, value_of(raw, input.width))
                .ok()?;
            let mut evaluator = Evaluator::new(pool, &model);
            if own
                .iter()
                .all(|&conjunct| evaluator.eval(conjunct) == Value::Bool(true))
            {
                kept.push(raw);
            }
        }
        if kept.is_empty() {
            return Some(Enumerated::Unsat);
        }
        domains.push(Domain::Kept(kept));
    }
    if let Some(work) = work {
        let assignments = domains
            .iter()
            .try_fold(1u64, |n, domain| n.checked_mul(domain.len()))?;
        if filtering.checked_add(assignments.checked_mul(rest_nodes.max(1))?)? > work {
            return None;
        }
    }
    // A count in mixed radix over the domains, the first variable fastest.
    let mut at = vec![0u64; vars.len()];
    loop {
        let mut model = Model::new();
        for ((input, domain), &i) in vars.iter().zip(&domains).zip(&at) {
            let value = value_of(domain.get(i)?, input.width);
            model.assign(pool, input.var, value).ok()?;
        }
        let mut evaluator = Evaluator::new(pool, &model);
        if rest
            .iter()
            .all(|&conjunct| evaluator.eval(conjunct) == Value::Bool(true))
        {
            return Some(Enumerated::Sat(model));
        }
        let mut digit = 0;
        loop {
            let (Some(i), Some(domain)) = (at.get_mut(digit), domains.get(digit)) else {
                return Some(Enumerated::Unsat);
            };
            *i += 1;
            if *i < domain.len() {
                break;
            }
            *i = 0;
            digit += 1;
        }
    }
}

/// The value `raw` stands for at `width`, or as a Boolean for `None`.
fn value_of(raw: u64, width: Option<Width>) -> Value {
    match width {
        None => Value::Bool(raw & 1 == 1),
        Some(width) => Value::Bv {
            value: U256::from(raw) & width.mask(),
            width,
        },
    }
}

/// The variables of `conjuncts`, with their widths (`None` for a Boolean), in ascending
/// ID order, when [`decide`] can try every assignment of them.
fn variables(pool: &ExprPool, conjuncts: &[ExprId]) -> Option<Vec<(VarId, Option<Width>)>> {
    let mut bits = 0u32;
    let mut vars = Vec::new();
    for (_, var, width) in inputs(pool, conjuncts)? {
        bits += width.map_or(1, |width| u32::from(width.bits()));
        if bits >= u64::BITS {
            return None;
        }
        vars.push((var, width));
    }
    let size = u64::try_from(pool.reachable_all(conjuncts).len()).ok()?;
    ((1u64 << bits).checked_mul(size)? <= WORK).then_some(vars)
}

/// The variables of `conjuncts`, each with its node and width, in ascending ID order, when
/// evaluation can decide them: no array variable and no function without a real definition.
fn inputs(pool: &ExprPool, conjuncts: &[ExprId]) -> Option<Vec<(ExprId, VarId, Option<Width>)>> {
    let mut vars = Vec::new();
    for id in pool.reachable_all(conjuncts) {
        if let &Node::Var(var) = pool.node(id) {
            let width = match pool.var_sort(var) {
                Sort::Bool => None,
                Sort::BitVec(width) => Some(width),
                Sort::Array { index: _, value: _ } => return None,
            };
            vars.push((id, var, width));
        } else if let Node::Apply { fun, args: _ } = pool.node(id)
            && pool.fun(*fun).interpretation.is_none()
        {
            return None;
        }
    }
    Some(vars)
}
