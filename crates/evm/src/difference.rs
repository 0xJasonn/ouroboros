//! Casts of a difference that keep it as it is under what a path knows. solc masks
//! `sqrtP - sqrtQ` over `uint160`s back to 160 bits each time it computes it, where Solar
//! leaves some of the masks out. Where the path holds `q <= p` the mask changes nothing, so
//! without it both compilers' code, and each compiler's own two spellings, give one term;
//! kept, a final query multiplies two differences that no solver sees are equal.

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprPool, Node};

use crate::alias;
use crate::word::{Word, well_sorted};

/// `p - q` for `word = (p - q) & (2^k - 1)` when the path's facts keep `q <= p < 2^k`. A
/// path's constraints only grow, so the two stay equal wherever it goes.
pub(crate) fn unmasked(
    pool: &mut ExprPool,
    word: Word,
    facts: &mut dyn alias::Bounds,
) -> Option<Word> {
    let Word::Symbolic(masked) = word else {
        return None;
    };
    let &Node::Bin(BinOp::And, left, right) = pool.node(masked) else {
        return None;
    };
    let (mask, difference) = match (pool.const_value(left), pool.const_value(right)) {
        (Some(mask), None) => (mask, right),
        (None, Some(mask)) => (mask, left),
        (Some(_), Some(_)) | (None, None) => return None,
    };
    if mask & mask.wrapping_add(U256::from(1)) != U256::ZERO {
        return None;
    }
    let &Node::Bin(BinOp::Sub, p, q) = pool.node(difference) else {
        return None;
    };
    if facts.upper(pool, p).is_none_or(|upper| upper > mask) {
        return None;
    }
    let below = well_sorted(pool.ult(p, q));
    (facts.truth(pool, below) == Some(false)).then(|| Word::from_expr(pool, difference))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ouroboros_expr::{ExprId, Sort, Width};

    /// `(p - q) & mask` for a `bits`-wide `p` and a word `q`, unmasked under `q <= p` if
    /// `ordered`; and `p - q`.
    fn masked(bits: u16, mask: U256, ordered: bool) -> (Option<ExprId>, ExprId) {
        let mut pool = ExprPool::new();
        let narrow = pool
            .var("p", Sort::BitVec(Width::new(bits).unwrap()))
            .unwrap();
        let p = pool.zero_extend(256 - bits, narrow).unwrap();
        let q = pool.var("q", Sort::BitVec(Width::WORD)).unwrap();
        let difference = pool.bin(BinOp::Sub, p, q).unwrap();
        let mask = pool.word(mask);
        let word = pool.bin(BinOp::And, difference, mask).unwrap();
        let below = pool.ult(p, q).unwrap();
        let path = if ordered {
            vec![pool.not(below).unwrap()]
        } else {
            Vec::new()
        };
        let word = Word::from_expr(&pool, word);
        let kept = unmasked(&mut pool, word, &mut alias::PathFacts::new(&path));
        (kept.map(|word| word.expr(&mut pool)), difference)
    }

    #[test]
    fn a_mask_that_keeps_an_ordered_difference_is_dropped() {
        let low = |bits: usize| U256::MAX >> (256 - bits);
        let (kept, difference) = masked(160, low(160), true);
        assert_eq!(kept, Some(difference));
        // Without the order the difference can wrap, and a narrower mask cuts it.
        assert_eq!(masked(160, low(160), false).0, None);
        assert_eq!(masked(160, low(159), true).0, None);
        // A mask with a hole.
        assert_eq!(masked(160, low(160) - U256::from(2), true).0, None);
    }
}
