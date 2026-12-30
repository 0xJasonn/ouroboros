//! Refining a model that the replay rejected. A final query leaves Keccak-256, `vm.addr`,
//! `vm.sign`, `ecrecover` and the other precompiles uninterpreted, so a model may give an
//! application any value, and its counterexample then fails only under that value. Pinning
//! each application the model got wrong to the real function's value at the model's
//! arguments, and solving again, steers the solver to inputs that fail with the real
//! functions. The real functions satisfy every pin, so a query that is unsat once pinned has
//! no real counterexample either. An unknown function can have real values too, such as a fork's
//! unfetched storage: an [`Unknown`] gives them.

use alloy_primitives::U256;
use ouroboros_expr::{
    ExprId, ExprPool, FunId, Interpretation, Model, Node, Sort, SortError, Value, Width, crypto,
    eval, precompile,
};

/// The real value of an application of an unknown function at concrete arguments, where
/// there is one, such as a fork's slot; `None` leaves the application free.
pub type Unknown<'a> = &'a dyn Fn(&ExprPool, FunId, &[(U256, Width)]) -> Option<U256>;

/// The pins for `model` of `query`: each application of a real function whose value under
/// `model` isn't the function's at the arguments there, equal to that value, as one Bool.
/// `None` when the model got every one right, so pinning can't change the answer.
pub fn pins(
    pool: &mut ExprPool,
    query: ExprId,
    model: &Model,
    unknown: Unknown<'_>,
) -> Result<Option<ExprId>, SortError> {
    let mut pins = Vec::new();
    for Wrong {
        fun,
        args,
        real,
        range,
    } in wrong(pool, query, model, unknown)
    {
        let constants = args
            .iter()
            .map(|&(value, width)| pool.bv_const(value, width))
            .collect::<Result<Vec<_>, _>>()?;
        let pinned = pool.apply(fun, &constants)?;
        let real = pool.bv_const(real, range)?;
        pins.push(pool.eq(pinned, real)?);
    }
    conjunction(pool, pins)
}

/// The bitvector variables in the arguments of the applications [`pins`] pins, each equal
/// to its value under `model`, as one Bool; `None` when there are none. Solved with the
/// pins, it keeps the next model at the arguments just pinned: free, an input such as a
/// mapping key moves to a value whose hashes nothing pins, and refinement starts over.
/// Only a hint: the real functions need not satisfy it.
pub fn held(
    pool: &mut ExprPool,
    query: ExprId,
    model: &Model,
    unknown: Unknown<'_>,
) -> Result<Option<ExprId>, SortError> {
    let mut args = Vec::new();
    for term in pool.reachable(query) {
        if wrong_at(pool, term, model, unknown).is_some()
            && let &Node::Apply { fun: _, args: list } = pool.node(term)
        {
            args.extend_from_slice(pool.args(list));
        }
    }
    let mut held = Vec::new();
    for var in pool.reachable_all(&args) {
        if !matches!(pool.node(var), Node::Var(_)) {
            continue;
        }
        let Value::Bv { value, width } = eval(pool, model, var) else {
            continue;
        };
        let value = pool.bv_const(value, width)?;
        held.push(pool.eq(var, value)?);
    }
    conjunction(pool, held)
}

/// `model` with every application of an unknown function that `unknown` knows given its
/// real value at the arguments there, such as a fork's slot at the key the model reads.
/// A real value can move a later read's key, so this repeats until no application is
/// wrong, at most `rounds` times; `None` if one still is after that. With every function
/// real where it is read, a model that satisfies `query` is a counterexample whatever the
/// solver assumes.
pub fn realized(
    pool: &mut ExprPool,
    query: ExprId,
    model: &Model,
    unknown: Unknown<'_>,
    rounds: usize,
) -> Result<Option<Model>, SortError> {
    let mut model = model.with_real_functions(pool);
    for _ in 0..rounds {
        let wrong = wrong(pool, query, &model, unknown);
        if wrong.is_empty() {
            return Ok(Some(model));
        }
        for Wrong {
            fun,
            args,
            real,
            range,
        } in wrong
        {
            let args = args
                .into_iter()
                .map(|(value, width)| Value::Bv { value, width })
                .collect();
            model.define(
                pool,
                fun,
                args,
                Value::Bv {
                    value: real,
                    width: range,
                },
            )?;
        }
    }
    Ok(wrong(pool, query, &model, unknown)
        .is_empty()
        .then_some(model))
}

fn conjunction(pool: &mut ExprPool, mut parts: Vec<ExprId>) -> Result<Option<ExprId>, SortError> {
    parts.sort_unstable();
    parts.dedup();
    let mut all = None;
    for part in parts {
        all = Some(match all {
            None => part,
            Some(all) => pool.and(all, part)?,
        });
    }
    Ok(all)
}

/// An application whose value under a model isn't the real function's.
struct Wrong {
    fun: FunId,
    /// The arguments' values under the model.
    args: Vec<(U256, Width)>,
    /// The real function's value there, of width `range`.
    real: U256,
    range: Width,
}

/// Each application of a real function in `query` whose value under `model` isn't the
/// function's at the arguments there.
fn wrong(pool: &mut ExprPool, query: ExprId, model: &Model, unknown: Unknown<'_>) -> Vec<Wrong> {
    pool.reachable(query)
        .into_iter()
        .filter_map(|term| wrong_at(pool, term, model, unknown))
        .collect()
}

fn wrong_at(
    pool: &mut ExprPool,
    term: ExprId,
    model: &Model,
    unknown: Unknown<'_>,
) -> Option<Wrong> {
    let &Node::Apply { fun, args } = pool.node(term) else {
        return None;
    };
    let args = pool.args(args).to_vec();
    let values = args
        .iter()
        .map(|&arg| match eval(pool, model, arg) {
            Value::Bv { value, width } => Some((value, width)),
            Value::Bool(_) | Value::Array(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let real = real_value(pool, fun, &values, unknown)?;
    let Sort::BitVec(range) = pool.fun(fun).range else {
        return None;
    };
    let got = eval(pool, model, term);
    let right = Value::Bv {
        value: real,
        width: range,
    };
    (got != right).then_some(Wrong {
        fun,
        args: values,
        real,
        range,
    })
}

/// The bytes of `args`, each most significant first.
fn bytes(args: &[(U256, Width)]) -> Option<Vec<u8>> {
    let mut input = Vec::new();
    for &(value, width) in args {
        let len = usize::from(width.bits() / 8);
        input.extend_from_slice(value.to_be_bytes::<32>().get(32 - len..)?);
    }
    Some(input)
}

/// What `fun` gives at the concrete `args`: a real function's value, or for an unknown one
/// `unknown`'s. `None` where there is none: `vm.addr` and `vm.sign` of a key that isn't
/// one revert in forge.
fn real_value(
    pool: &mut ExprPool,
    fun: FunId,
    args: &[(U256, Width)],
    unknown: Unknown<'_>,
) -> Option<U256> {
    let Some(interpretation) = pool.fun(fun).interpretation else {
        return unknown(pool, fun, args);
    };
    let word = |index: usize| args.get(index).map(|&(value, _)| value);
    match interpretation {
        Interpretation::Keccak => Some(pool.keccak_bytes(&bytes(args)?)),
        Interpretation::VmAddr => crypto::address(word(0)?),
        Interpretation::SignV => crypto::sign(word(0)?, word(1)?).map(|signed| signed.v),
        Interpretation::SignR => crypto::sign(word(0)?, word(1)?).map(|signed| signed.r),
        Interpretation::SignS => crypto::sign(word(0)?, word(1)?).map(|signed| signed.s),
        Interpretation::EcRecover => Some(crypto::recover(word(0)?, word(1)?, word(2)?, word(3)?)),
        Interpretation::Precompile { address, part } => {
            Some(precompile::part(address, part, &bytes(args)?))
        }
    }
}
