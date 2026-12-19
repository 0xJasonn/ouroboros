//! Quotients that cancel under what a path knows, as forge `--symbolic` cancels them
//! (`normalize/rounding.rs`), so that a final query never has to prove the cancellation
//! through a 256-bit division:
//!
//! - `(x * d) / d` is `x` when `d` is nonzero and `x * d` doesn't wrap;
//! - `(((x * d + (e - 1)) / e) * e) / d`, a quantity rounded up to a multiple of `e` and
//!   divided back, is `x` when `x * d` and the addition don't wrap and `e - 1 < d`: the
//!   rounded product lies in `[x * d, x * d + e - 1]`, and `d` exceeds that error. solc
//!   adds `e - 1` as `+ e` then `- 1`, which is the same sum when neither wraps;
//! - `(x * c) / d`, both constants and one dividing the other, is `x * (c / d)` or
//!   `x / (d / c)` when `x * c` doesn't wrap.
//!
//! The conditions come from the path's constraints ([`alias::Bounds`]): a product doesn't
//! wrap when the path holds solc's checked-multiplication test on it, or when the factors'
//! upper bounds keep it within a word. A path's constraints only grow, so the quotient
//! stays equal to the value it replaces wherever the path goes.

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Node};

use crate::alias;
use crate::word::{Word, well_sorted};

/// `numerator / divisor` as a term that the path's facts show it equals, or `None` to
/// divide.
pub(crate) fn cancelled(
    pool: &mut ExprPool,
    numerator: Word,
    divisor: Word,
    facts: &mut dyn alias::Bounds,
) -> Option<Word> {
    let Word::Symbolic(numerator) = numerator else {
        return None;
    };
    let divisor = divisor.expr(pool);
    let &Node::Bin(BinOp::Mul, left, right) = pool.node(numerator) else {
        return None;
    };
    for (factor, other) in [(left, right), (right, left)] {
        if other == divisor && nonzero(pool, divisor, facts) && fits(pool, factor, divisor, facts) {
            return Some(Word::from_expr(pool, factor));
        }
        if let Some(value) = rounded_back(pool, factor, other, divisor, facts) {
            return Some(Word::from_expr(pool, value));
        }
        if let Some(value) = rescaled(pool, factor, other, divisor, facts) {
            return Some(Word::from_expr(pool, value));
        }
    }
    None
}

/// `x` when `(rounded * scale) / divisor` divides back
/// `rounded = (x * divisor + scale - 1) / scale`.
fn rounded_back(
    pool: &mut ExprPool,
    rounded: ExprId,
    scale: ExprId,
    divisor: ExprId,
    facts: &mut dyn alias::Bounds,
) -> Option<ExprId> {
    let scale_value = pool.const_value(scale).filter(|scale| !scale.is_zero())?;
    let &Node::Bin(BinOp::Div, sum, rounding) = pool.node(rounded) else {
        return None;
    };
    if rounding != scale {
        return None;
    }
    let (product, added) = biased(pool, sum, scale_value)?;
    let &Node::Bin(BinOp::Mul, left, right) = pool.node(product) else {
        return None;
    };
    let value = if right == divisor {
        left
    } else if left == divisor {
        right
    } else {
        return None;
    };
    let error = pool.word(scale_value - U256::from(1));
    let exceeds = well_sorted(pool.ult(error, divisor));
    (facts.truth(pool, exceeds) == Some(true)
        && fits(pool, value, divisor, facts)
        && sum_fits(pool, product, added, facts))
    .then_some(value)
}

/// `x * (c / d)` for `(x * c) / d` when `d` divides `c`, or `x / (d / c)` when `c` divides
/// `d`, if `x * c` doesn't wrap: unit conversions write `amount * 1e18 / 1e6` where another
/// path writes `amount * 1e12`, and only one form lets the products cancel.
fn rescaled(
    pool: &mut ExprPool,
    factor: ExprId,
    scale: ExprId,
    divisor: ExprId,
    facts: &mut dyn alias::Bounds,
) -> Option<ExprId> {
    let scale_value = pool.const_value(scale).filter(|scale| !scale.is_zero())?;
    let divisor_value = pool
        .const_value(divisor)
        .filter(|divisor| !divisor.is_zero())?;
    let (op, ratio) = if (scale_value % divisor_value).is_zero() {
        (BinOp::Mul, scale_value / divisor_value)
    } else if (divisor_value % scale_value).is_zero() {
        (BinOp::Div, divisor_value / scale_value)
    } else {
        return None;
    };
    if !fits(pool, factor, scale, facts) {
        return None;
    }
    let ratio = pool.word(ratio);
    Some(well_sorted(pool.bin(op, factor, ratio)))
}

/// The product and the constant added to it in `sum`, which adds `scale - 1` to it: as
/// `product + (scale - 1)` or as `(product + scale) - 1`.
fn biased(pool: &ExprPool, sum: ExprId, scale: U256) -> Option<(ExprId, U256)> {
    if let &Node::Bin(BinOp::Add, left, right) = pool.node(sum) {
        let (product, added) = constant_operand(pool, left, right)?;
        return (added == scale - U256::from(1)).then_some((product, added));
    }
    let &Node::Bin(BinOp::Sub, total, one) = pool.node(sum) else {
        return None;
    };
    let &Node::Bin(BinOp::Add, left, right) = pool.node(total) else {
        return None;
    };
    let (product, added) = constant_operand(pool, left, right)?;
    (pool.const_value(one) == Some(U256::from(1)) && added == scale).then_some((product, added))
}

fn constant_operand(pool: &ExprPool, left: ExprId, right: ExprId) -> Option<(ExprId, U256)> {
    match (pool.const_value(left), pool.const_value(right)) {
        (Some(constant), None) => Some((right, constant)),
        (None, Some(constant)) => Some((left, constant)),
        _ => None,
    }
}

fn nonzero(pool: &mut ExprPool, value: ExprId, facts: &mut dyn alias::Bounds) -> bool {
    let zero = pool.word(U256::ZERO);
    let is_zero = well_sorted(pool.eq(value, zero));
    facts.truth(pool, is_zero) == Some(false)
}

/// Whether `left * right` can't wrap where the path holds.
fn fits(pool: &mut ExprPool, left: ExprId, right: ExprId, facts: &mut dyn alias::Bounds) -> bool {
    if let (Some(left_max), Some(right_max)) = (facts.upper(pool, left), facts.upper(pool, right))
        && left_max.checked_mul(right_max).is_some()
    {
        return true;
    }
    let product = well_sorted(pool.bin(BinOp::Mul, left, right));
    let zero = pool.word(U256::ZERO);
    // solc's tests, `right == (left * right) / left` alone or with `left == 0` before it:
    // either holds only when the product doesn't wrap (with `left` zero the product is too).
    [(left, right), (right, left)]
        .into_iter()
        .any(|(divisor, factor)| {
            let quotient = well_sorted(pool.bin(BinOp::Div, product, divisor));
            let check = well_sorted(pool.eq(factor, quotient));
            let is_zero = well_sorted(pool.eq(divisor, zero));
            let guarded = well_sorted(pool.or(is_zero, check));
            facts.truth(pool, check) == Some(true) || facts.truth(pool, guarded) == Some(true)
        })
}

/// Whether `product + added` can't wrap where the path holds: solc tests it as the sum
/// not below `added`.
fn sum_fits(
    pool: &mut ExprPool,
    product: ExprId,
    added: U256,
    facts: &mut dyn alias::Bounds,
) -> bool {
    if facts
        .upper(pool, product)
        .is_some_and(|max| max.checked_add(added).is_some())
    {
        return true;
    }
    let added = pool.word(added);
    let sum = well_sorted(pool.bin(BinOp::Add, product, added));
    let wraps = well_sorted(pool.ult(sum, added));
    facts.truth(pool, wraps) == Some(false)
}
