//! The normal form is canonical: every spelling of one equation meets as one node, whatever
//! the order and grouping of its terms, the order of a product's operands, the side of `==`
//! a term sits on, its sign, or, when its leading coefficient is odd, an odd factor both
//! sides share.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);

/// Atoms a sum's terms are made of: three variables, a product, a remainder and a flag.
fn atoms(pool: &mut ExprPool) -> Vec<ExprId> {
    let a = pool.var("a", WORD).unwrap();
    let b = pool.var("b", WORD).unwrap();
    let d = pool.var("d", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, a, b).unwrap();
    let remainder = pool.mulmod(a, b, d).unwrap();
    let below = pool.ult(a, b).unwrap();
    let one = pool.word(U256::from(1u8));
    let zero = pool.word(U256::ZERO);
    let flag = pool.ite(below, one, zero).unwrap();
    vec![a, b, d, product, remainder, flag]
}

/// Coefficients with the edges: 1, -1, small values, powers of two and anything.
fn coefficient() -> impl Strategy<Value = U256> {
    prop_oneof![
        Just(U256::from(1u8)),
        Just(U256::MAX),
        (2u64..9).prop_map(U256::from),
        (1usize..256).prop_map(|k| U256::from(1u8) << k),
        any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ]
}

/// One way to write a sum.
#[derive(Clone, Copy, Debug)]
struct Spelling {
    /// Fold from the right rather than the left.
    right: bool,
    /// Write `c * t` as `t * c`.
    swapped: bool,
}

/// `coefficient * atom`. [`sum`], its caller, negates a coefficient from `2^255` up and subtracts
/// the term.
fn term(pool: &mut ExprPool, atom: ExprId, coefficient: U256, swapped: bool) -> ExprId {
    if coefficient == U256::from(1u8) {
        return atom;
    }
    let factor = pool.word(coefficient);
    let (x, y) = if swapped {
        (atom, factor)
    } else {
        (factor, atom)
    };
    pool.bin(BinOp::Mul, x, y).unwrap()
}

/// `start + Σ coefficient * atom`, folded as `spelling` says.
fn sum(pool: &mut ExprPool, start: ExprId, terms: &[(ExprId, U256)], spelling: Spelling) -> ExprId {
    let half = U256::MAX >> 1;
    let mut signed: Vec<(bool, ExprId)> = terms
        .iter()
        .map(|&(atom, c)| {
            if c > half {
                (false, term(pool, atom, c.wrapping_neg(), spelling.swapped))
            } else {
                (true, term(pool, atom, c, spelling.swapped))
            }
        })
        .collect();
    if spelling.right {
        // `start + (t1 + (t2 + ...))`, subtractions kept in their places by folding the
        // tail first.
        signed.reverse();
        let mut tail: Option<(bool, ExprId)> = None;
        for (added, t) in signed {
            tail = Some(match tail {
                None => (added, t),
                Some((tail_added, tail_term)) => {
                    // added*t + tail_sign*tail = sign(t) * (t + sign(t)*tail_sign*tail)
                    let op = if added == tail_added {
                        BinOp::Add
                    } else {
                        BinOp::Sub
                    };
                    (added, pool.bin(op, t, tail_term).unwrap())
                }
            });
        }
        match tail {
            None => start,
            Some((added, t)) => {
                let op = if added { BinOp::Add } else { BinOp::Sub };
                pool.bin(op, start, t).unwrap()
            }
        }
    } else {
        signed.into_iter().fold(start, |sum, (added, t)| {
            let op = if added { BinOp::Add } else { BinOp::Sub };
            pool.bin(op, sum, t).unwrap()
        })
    }
}

/// A sum's terms as `(atom index, coefficient)`.
type Terms = Vec<(usize, U256)>;

/// The terms, and a shuffle of them.
fn terms_and_shuffle() -> impl Strategy<Value = (Terms, Terms)> {
    prop::collection::vec((0usize..6, coefficient()), 1..6)
        .prop_flat_map(|terms| (Just(terms.clone()), Just(terms).prop_shuffle()))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn every_spelling_of_an_equation_has_one_normal_form(
        (terms, shuffled) in terms_and_shuffle(),
        constant in any::<[u8; 32]>().prop_map(U256::from_be_bytes),
        moved in 0usize..6,
        odd in prop_oneof![
            Just(U256::from(1u8)),
            Just(U256::MAX),
            any::<[u8; 32]>().prop_map(|b| U256::from_be_bytes(b) | U256::from(1u8)),
        ],
        spelling in (any::<bool>(), any::<bool>()).prop_map(|(right, swapped)| Spelling { right, swapped }),
    ) {
        let mut pool = ExprPool::new();
        let atoms = atoms(&mut pool);
        let resolve = |terms: &[(usize, U256)]| -> Vec<(ExprId, U256)> {
            terms.iter().map(|&(i, c)| (atoms[i], c)).collect()
        };
        // Σ terms == constant, left-folded, factors first.
        let zero = pool.word(U256::ZERO);
        let plain = Spelling { right: false, swapped: false };
        let left = sum(&mut pool, zero, &resolve(&terms), plain);
        let right = pool.word(constant);
        let first = pool.eq(left, right).unwrap();
        // The same, shuffled, the last `moved` terms carried across as `constant - ...`, and
        // both sides times an odd factor.
        let moved = moved.min(shuffled.len());
        let (kept, carried) = shuffled.split_at(shuffled.len() - moved);
        let negated: Vec<(usize, U256)> = carried.iter().map(|&(i, c)| (i, c.wrapping_neg())).collect();
        let left = sum(&mut pool, zero, &resolve(kept), spelling);
        let right = pool.word(constant);
        let right = sum(&mut pool, right, &resolve(&negated), spelling);
        // An odd factor has one canonical undoing only when the leading coefficient is odd;
        // otherwise the sum is canonical up to its sign.
        let mut merged = [U256::ZERO; 6];
        for &(i, c) in &terms {
            merged[i] = merged[i].wrapping_add(c);
        }
        let all_odd = merged.iter().all(|c| c.is_zero() || c.bit(0));
        let factor = if all_odd || odd == U256::MAX || odd == U256::from(1u8) {
            odd
        } else if odd.bit(1) {
            U256::MAX
        } else {
            U256::from(1u8)
        };
        let factor = pool.word(factor);
        let left = pool.bin(BinOp::Mul, factor, left).unwrap();
        let right = pool.bin(BinOp::Mul, right, factor).unwrap();
        let second = pool.eq(right, left).unwrap();
        let first = pool.unoptimize(first).unwrap();
        let second = pool.unoptimize(second).unwrap();
        prop_assert_eq!(first, second);
    }
}

/// `acc *= c ? 7 : 43`, as Solar writes it, branchless: the normal form reads the factor
/// as `43 - 36 * flag` where it adds it, but multiplies the choice, not the sum.
#[test]
fn a_choice_between_constants_is_multiplied_as_a_choice() {
    let mut pool = ExprPool::new();
    let a = pool.var("a", WORD).unwrap();
    let acc = pool.var("acc", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let cond = pool.eq(a, zero).unwrap();
    let (yes, no) = (pool.word(U256::from(7u8)), pool.word(U256::from(43u8)));
    let factor = pool.ite(cond, yes, no).unwrap();
    let product = pool.bin(BinOp::Mul, factor, acc).unwrap();
    let target = pool.word(U256::from(21u8));
    let equation = pool.eq(product, target).unwrap();
    let normal = pool.unoptimize(equation).unwrap();
    let mut products = 0;
    for id in pool.reachable(normal) {
        if let &ouroboros_expr::Node::Bin(BinOp::Mul, x, y) = pool.node(id) {
            products += 1;
            for operand in [x, y] {
                assert!(
                    !matches!(
                        pool.node(operand),
                        ouroboros_expr::Node::Bin(BinOp::Add | BinOp::Sub, _, _)
                    ),
                    "a sum is multiplied: {:?}",
                    pool.node(operand)
                );
            }
        }
    }
    assert!(products > 0, "the product is still there");
}
