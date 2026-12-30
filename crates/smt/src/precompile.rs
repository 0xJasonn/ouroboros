//! What final queries assume about precompiles with symbolic inputs, which they leave
//! uninterpreted. A counterexample is replayed with evm2's precompiles, so a wrong value
//! shows up as a mismatch, and the refinement then pins it. A PASS relies on these:
//!
//! - Success is 1 or 0, as it is.
//! - `sha256` and `ripemd160` hashes don't sit at the ends of the word range, as Keccak's
//!   are assumed not to (`crate::keccak`); a `ripemd160` hash is 160 bits.
//! - `sha256` and `ripemd160` are injective, through inverse functions of the hash, one for
//!   the input's length and one per input word, as Keccak's are. Without it a model may give
//!   another input a known input's hash, and pinning one input at a time never converges.
//! - Each value the pool computed from concrete bytes, if the query names it and it is at
//!   least `2^64`, is the function's value there, so an application at an equal input
//!   gives it. A `ripemd160` hash counts as named also as Solidity holds it, a `bytes20`
//!   shifted to the word's top. As with Keccak's known hashes, only values that large: the
//!   query can name one only after the pool computed it, so a query's text doesn't depend on
//!   what else the pool has run by the time it is built. Leaving the rest out only allows
//!   more models.

use std::collections::BTreeSet;

use alloy_primitives::U256;
use ouroboros_expr::precompile::Part;
use ouroboros_expr::{ExprId, ExprPool, Interpretation, Node, Sort, SortError, Width};

const SHA256: u16 = 2;
const RIPEMD160: u16 = 3;

/// The assumptions above about every precompile application in `query`, as one Bool.
pub(crate) fn precompile_axioms(pool: &mut ExprPool, query: ExprId) -> Result<ExprId, SortError> {
    let mut applied = Vec::new();
    let mut constants = BTreeSet::new();
    for term in pool.reachable(query) {
        if let Some((value, width)) = pool.literal(term)
            && width == Width::WORD
        {
            constants.insert(value);
        } else if let Node::Apply { fun, args } = pool.node(term)
            && let Some(Interpretation::Precompile { address, part }) =
                pool.fun(*fun).interpretation
        {
            let args = pool.args(*args);
            let len = args
                .iter()
                .map(|&arg| match pool.sort(arg) {
                    Sort::BitVec(width) => usize::from(width.bits() / 8),
                    Sort::Bool | Sort::Array { .. } => 0,
                })
                .sum::<usize>();
            applied.push((term, *fun, address, part, len, args.to_vec()));
        }
    }
    let mut axioms = pool.bool_const(true);
    let low_value = U256::from(1u8) << 64usize;
    let low = pool.word(low_value);
    let high = pool.word(U256::MAX - (U256::from(1u8) << 64usize) + U256::from(1u8));
    let address_limit = pool.word(U256::from(1u8) << 160usize);
    let one = pool.word(U256::from(1u8));
    let known: Vec<(u16, Part, Vec<u8>, U256)> = pool
        .precompiled()
        .filter(|&(address, _, _, value)| {
            value >= low_value
                && (constants.contains(&value)
                    || address == RIPEMD160 && constants.contains(&(value << 96usize)))
        })
        .map(|(address, part, input, value)| (address, part, input.to_vec(), value))
        .collect();
    let mut seen = BTreeSet::new();
    for (term, fun, address, part, len, args) in applied {
        let mut ranges = Vec::new();
        match (address, part) {
            (_, Part::Success) => {
                let above = pool.ult(one, term)?;
                ranges.push(pool.not(above)?);
            }
            (SHA256 | RIPEMD160, Part::Word(0)) => {
                axioms = injective(pool, axioms, address, term, &args)?;
                let below = pool.ult(term, low)?;
                ranges.push(pool.not(below)?);
                let limit = if address == SHA256 {
                    high
                } else {
                    address_limit
                };
                ranges.push(pool.ult(term, limit)?);
            }
            (_, Part::Word(_)) => {}
        }
        for range in ranges {
            axioms = pool.and(axioms, range)?;
        }
        if !seen.insert(fun) {
            continue;
        }
        for (_, _, input, value) in known
            .iter()
            .filter(|known| known.0 == address && known.1 == part && known.2.len() == len)
        {
            let mut words = Vec::new();
            for chunk in input.chunks(32) {
                words.push(pool.bv_const(U256::from_be_slice(chunk), chunk_width(chunk.len()))?);
            }
            let at = pool.apply(fun, &words)?;
            if matches!((address, part), (SHA256 | RIPEMD160, Part::Word(0))) {
                axioms = injective(pool, axioms, address, at, &words)?;
            }
            let value = pool.word(*value);
            let axiom = pool.eq(at, value)?;
            axioms = pool.and(axioms, axiom)?;
        }
    }
    Ok(axioms)
}

/// `axioms` and that `hash`, the hash at `address` of the input `words`, determines them:
/// inverse functions of it give the input's length in bytes and each word.
fn injective(
    pool: &mut ExprPool,
    axioms: ExprId,
    address: u16,
    hash: ExprId,
    words: &[ExprId],
) -> Result<ExprId, SortError> {
    let word_sort = pool.sort(hash);
    let len: usize = words
        .iter()
        .map(|&word| match pool.sort(word) {
            Sort::BitVec(width) => usize::from(width.bits() / 8),
            Sort::Bool | Sort::Array { .. } => 0,
        })
        .sum();
    let inv_len = pool.declare_fun(
        &format!("precompile_{address}_inv_len"),
        vec![word_sort],
        word_sort,
    )?;
    let found = pool.apply(inv_len, &[hash])?;
    let expected = pool.word(U256::from(len));
    let axiom = pool.eq(found, expected)?;
    let mut axioms = pool.and(axioms, axiom)?;
    for (index, &word) in words.iter().enumerate() {
        let inv = pool.declare_fun(
            &format!("precompile_{address}_inv#{len}_{index}"),
            vec![word_sort],
            pool.sort(word),
        )?;
        let found = pool.apply(inv, &[hash])?;
        let axiom = pool.eq(found, word)?;
        axioms = pool.and(axioms, axiom)?;
    }
    Ok(axioms)
}

#[expect(clippy::expect_used, reason = "1 to 32 bytes is 8 to 256 bits")]
fn chunk_width(bytes: usize) -> Width {
    Width::new(u16::try_from(bytes * 8).expect("at most 256")).expect("a width")
}
