//! `ExprPool::unoptimize` on the idioms libraries compile to: each form is built as its library
//! computes it, rewritten, and both are evaluated on the same words, which must agree; the
//! rewrite must also happen, and near misses must stay as they are.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Model, Node, Sort, Value, Width, eval, evm};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);

/// The variables `a`, `b` and `d`.
struct Vars {
    a: ExprId,
    b: ExprId,
    d: ExprId,
}

fn vars(pool: &mut ExprPool) -> Vars {
    Vars {
        a: pool.var("a", WORD).unwrap(),
        b: pool.var("b", WORD).unwrap(),
        d: pool.var("d", WORD).unwrap(),
    }
}

fn bin(pool: &mut ExprPool, op: BinOp, x: ExprId, y: ExprId) -> ExprId {
    pool.bin(op, x, y).unwrap()
}

fn word(pool: &mut ExprPool, value: u64) -> ExprId {
    pool.word(U256::from(value))
}

/// The word `x < y ? 1 : 0`, as EVM `LT` gives it.
fn lt(pool: &mut ExprPool, x: ExprId, y: ExprId) -> ExprId {
    let below = pool.ult(x, y).unwrap();
    let (one, zero) = (word(pool, 1), word(pool, 0));
    pool.ite(below, one, zero).unwrap()
}

/// `op(x, y)`, or `op(y, x)` when `swap`: the operand orders libraries write.
fn ordered(pool: &mut ExprPool, op: BinOp, x: ExprId, y: ExprId, swap: bool) -> ExprId {
    if swap {
        bin(pool, op, y, x)
    } else {
        bin(pool, op, x, y)
    }
}

/// How a library writes its 512-bit product's high word.
#[derive(Clone, Copy, Debug)]
enum High {
    /// OpenZeppelin and Uniswap: `sub(sub(mm, low), lt(mm, low))`.
    Nested,
    /// Solady: `sub(mm, add(low, lt(mm, low)))`.
    Grouped,
}

/// The high word of `a * b` as `high` writes it, and the low word.
fn mul512(pool: &mut ExprPool, a: ExprId, b: ExprId, high: High) -> (ExprId, ExprId) {
    let max = pool.word(U256::MAX);
    let mm = pool.mulmod(a, b, max).unwrap();
    let low = bin(pool, BinOp::Mul, a, b);
    let borrow = lt(pool, mm, low);
    let high = match high {
        High::Nested => {
            let difference = bin(pool, BinOp::Sub, mm, low);
            bin(pool, BinOp::Sub, difference, borrow)
        }
        High::Grouped => {
            let sum = bin(pool, BinOp::Add, low, borrow);
            bin(pool, BinOp::Sub, mm, sum)
        }
    };
    (high, low)
}

/// A shape of the full-precision quotient: the high word's form, which operands come first at
/// each commutative step, the Newton steps, and the seed's constants.
#[derive(Clone, Copy, Debug)]
struct Shape {
    high: High,
    swaps: [bool; 5],
    steps: usize,
    three: u64,
    two: u64,
}

impl Shape {
    fn library(high: High, swaps: [bool; 5]) -> Self {
        Self {
            high,
            swaps,
            steps: 6,
            three: 3,
            two: 2,
        }
    }
}

/// The quotient of `a * b` by `d` as Remco Bloemen's `mulDiv` computes it, with `twos`'s
/// operands (`x & -y`) and the remainder's divisor given separately so near misses can differ
/// from `d`.
fn quotient_with(
    pool: &mut ExprPool,
    (a, b, d): (ExprId, ExprId, ExprId),
    (twos_of, negated_of): (ExprId, ExprId),
    remainder_by: ExprId,
    shape: Shape,
) -> ExprId {
    let [s0, s1, s2, s3, s4] = shape.swaps;
    let (high, low) = mul512(pool, a, b, shape.high);
    let remainder = pool.mulmod(a, b, remainder_by).unwrap();
    let borrow = lt(pool, low, remainder);
    let high = bin(pool, BinOp::Sub, high, borrow);
    let low = bin(pool, BinOp::Sub, low, remainder);
    let zero = word(pool, 0);
    let negated = bin(pool, BinOp::Sub, zero, negated_of);
    let twos = ordered(pool, BinOp::And, twos_of, negated, s0);
    let odd = bin(pool, BinOp::Div, d, twos);
    let low = bin(pool, BinOp::Div, low, twos);
    let negated_twos = bin(pool, BinOp::Sub, zero, twos);
    let quotient = bin(pool, BinOp::Div, negated_twos, twos);
    let one = word(pool, 1);
    let flip = ordered(pool, BinOp::Add, quotient, one, s1);
    let shifted = ordered(pool, BinOp::Mul, high, flip, s2);
    let joined = ordered(pool, BinOp::Or, low, shifted, s3);
    let three = word(pool, shape.three);
    let tripled = bin(pool, BinOp::Mul, three, odd);
    let two = word(pool, shape.two);
    let mut inverse = bin(pool, BinOp::Xor, tripled, two);
    let two = word(pool, 2);
    for _ in 0..shape.steps {
        let product = bin(pool, BinOp::Mul, odd, inverse);
        let correction = bin(pool, BinOp::Sub, two, product);
        inverse = bin(pool, BinOp::Mul, inverse, correction);
    }
    ordered(pool, BinOp::Mul, joined, inverse, s4)
}

fn quotient(pool: &mut ExprPool, v: &Vars, shape: Shape) -> ExprId {
    quotient_with(pool, (v.a, v.b, v.d), (v.d, v.d), v.d, shape)
}

/// Whether a node `found` accepts is reachable from `root`.
fn contains(pool: &ExprPool, root: ExprId, found: impl Fn(&Node) -> bool) -> bool {
    pool.reachable(root)
        .into_iter()
        .any(|id| found(pool.node(id)))
}

fn is_mul_div(node: &Node) -> bool {
    matches!(node, Node::MulDiv(..))
}

fn is_mul_high(node: &Node) -> bool {
    matches!(node, Node::MulHigh(..))
}

fn is_sdiv(node: &Node) -> bool {
    matches!(node, Node::Bin(BinOp::SDiv, ..))
}

fn is_div(node: &Node) -> bool {
    matches!(node, Node::Bin(BinOp::Div, ..))
}

fn evaluate(pool: &ExprPool, v: &Vars, id: ExprId, (a, b, d): (U256, U256, U256)) -> Value {
    let mut model = Model::new();
    for (var, value) in [(v.a, a), (v.b, b), (v.d, d)] {
        let var = *pool.free_vars(var).first().unwrap();
        model.assign(pool, var, Value::word(value)).unwrap();
    }
    eval(pool, &model, id)
}

/// Words with the edges the idioms turn on: zero, one, the largest word, powers of two (whose
/// odd part is 1), and products that wrap.
fn edge_word() -> impl Strategy<Value = U256> {
    prop_oneof![
        3 => any::<[u64; 4]>().prop_map(U256::from_limbs),
        1 => Just(U256::ZERO),
        1 => Just(U256::from(1u8)),
        1 => Just(U256::MAX),
        1 => (0usize..256).prop_map(|k| U256::from(1u8) << k),
        1 => (1u64..1_000).prop_map(U256::from),
        1 => (0usize..256, 1u64..64).prop_map(|(k, odd)| U256::from(odd) << k),
    ]
}

/// Words at a signed product's edges: `MIN`, `-1`, their neighbours, and powers of two
/// near half a word, positive and negative, beside [`edge_word`]'s.
fn signed_edge_word() -> impl Strategy<Value = U256> {
    let min = U256::from(1u8) << 255usize;
    prop_oneof![
        3 => edge_word(),
        1 => Just(min),
        1 => Just(min + U256::from(1u8)),
        1 => Just(U256::MAX - U256::from(1u8)),
        1 => (120usize..136).prop_map(|k| U256::from(1u8) << k),
        1 => (120usize..136).prop_map(|k| (U256::from(1u8) << k).wrapping_neg()),
        1 => (0u64..4).prop_map(|k| (U256::from(1u8) << 128usize).wrapping_add(U256::from(k)).wrapping_neg()),
    ]
}

/// Factors a law's terms may carry: 1, -1 and another odd one.
fn scale() -> impl Strategy<Value = U256> {
    prop_oneof![
        Just(U256::from(1u8)),
        Just(U256::MAX),
        Just(U256::from(3u8))
    ]
}

/// Scales a ratio's dividend carries: WAD, RAY, a power of two and small factors.
fn ratio_scale() -> impl Strategy<Value = U256> {
    prop_oneof![
        Just(U256::from(10u8).pow(U256::from(18u8))),
        Just(U256::from(10u8).pow(U256::from(27u8))),
        Just(U256::from(1u8) << 128usize),
        Just(U256::from(3u8)),
        Just(U256::from(10u8)),
    ]
}

fn swaps() -> impl Strategy<Value = [bool; 5]> {
    any::<[bool; 5]>()
}

fn high() -> impl Strategy<Value = High> {
    prop_oneof![Just(High::Nested), Just(High::Grouped)]
}

proptest! {
    #[test]
    fn a_high_word_becomes_mul_high(high in high(), a in edge_word(), b in edge_word()) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let (word, _) = mul512(&mut pool, v.a, v.b, high);
        let rewritten = pool.unoptimize(word).unwrap();
        prop_assert!(matches!(pool.node(rewritten), Node::MulHigh(..)));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), Value::word(evm::mul_high(a, b)));
    }

    /// The high word's terms, each times `k`, are `k * mul_high(a, b)`: the factor reaches
    /// the law only once the terms meet in one sum.
    #[test]
    fn a_scaled_high_word_becomes_scaled_mul_high(k in scale(), a in edge_word(), b in edge_word()) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let max = pool.word(U256::MAX);
        let mm = pool.mulmod(v.a, v.b, max).unwrap();
        let low = bin(&mut pool, BinOp::Mul, v.a, v.b);
        let borrow = lt(&mut pool, mm, low);
        let factor = pool.word(k);
        let [mm, low, borrow] = [mm, low, borrow].map(|t| bin(&mut pool, BinOp::Mul, factor, t));
        let difference = bin(&mut pool, BinOp::Sub, mm, low);
        let scaled = bin(&mut pool, BinOp::Sub, difference, borrow);
        let rewritten = pool.unoptimize(scaled).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_high));
        prop_assert!(!contains(&pool, rewritten, |node| matches!(node, Node::MulMod(..))));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), evaluate(&pool, &v, scaled, (a, b, U256::ZERO)));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), Value::word(evm::mul_high(a, b).wrapping_mul(k)));
    }

    #[test]
    fn every_library_quotient_becomes_mul_div(
        high in high(),
        swaps in swaps(),
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let q = quotient(&mut pool, &v, Shape::library(high, swaps));
        let rewritten = pool.unoptimize(q).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_div));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), evaluate(&pool, &v, q, (a, b, d)));
    }

    /// The folder moves terms across `==`: `lt(mm, a * b) + d == mm - a * b` says the high
    /// word is `d`.
    #[test]
    fn a_high_word_equation_becomes_a_mul_high_equation(
        flip in any::<bool>(),
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let max = pool.word(U256::MAX);
        let mm = pool.mulmod(v.a, v.b, max).unwrap();
        let low = bin(&mut pool, BinOp::Mul, v.a, v.b);
        let borrow = lt(&mut pool, mm, low);
        let left = bin(&mut pool, BinOp::Add, borrow, v.d);
        let right = bin(&mut pool, BinOp::Sub, mm, low);
        let equation = if flip { pool.eq(right, left) } else { pool.eq(left, right) }.unwrap();
        let rewritten = pool.unoptimize(equation).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_high));
        prop_assert!(!contains(&pool, rewritten, |node| matches!(node, Node::MulMod(..))));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), evaluate(&pool, &v, equation, (a, b, d)));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), Value::Bool(evm::mul_high(a, b) == d));
    }

    /// `k * mulmod(a, b, d) + k * d * q - c`, with `q` the quotient bare or behind the
    /// rewrite's `d == 0` arm, is `k * a * b - c` for `d != 0` and `-c` for `d = 0`.
    #[test]
    fn euclids_identity_becomes_the_product(
        guarded in any::<bool>(),
        swap in any::<bool>(),
        k in scale(),
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let c = pool.var("c", WORD).unwrap();
        let remainder = pool.mulmod(v.a, v.b, v.d).unwrap();
        let mut quotient = pool.mul_div(v.a, v.b, v.d).unwrap();
        if guarded {
            let zero = word(&mut pool, 0);
            let d_zero = pool.eq(v.d, zero).unwrap();
            let high = pool.mul_high(v.a, v.b).unwrap();
            quotient = pool.ite(d_zero, high, quotient).unwrap();
        }
        let back = ordered(&mut pool, BinOp::Mul, v.d, quotient, swap);
        let factor = pool.word(k);
        let remainder = bin(&mut pool, BinOp::Mul, factor, remainder);
        let back = bin(&mut pool, BinOp::Mul, back, factor);
        let whole = ordered(&mut pool, BinOp::Add, remainder, back, swap);
        let sum = bin(&mut pool, BinOp::Sub, whole, c);
        let rewritten = pool.unoptimize(sum).unwrap();
        prop_assert!(!contains(&pool, rewritten, |node| matches!(node, Node::MulMod(..) | Node::MulDiv(..))));
        let mut model = Model::new();
        for (var, value) in [(v.a, a), (v.b, b), (v.d, d), (c, U256::from(7u8))] {
            let var = pool.free_vars(var)[0];
            model.assign(&pool, var, Value::word(value)).unwrap();
        }
        let pins = |pool: &ExprPool, id| eval(pool, &model, id);
        let product = if d.is_zero() { U256::ZERO } else { a.wrapping_mul(b).wrapping_mul(k) };
        prop_assert_eq!(pins(&pool, rewritten), pins(&pool, sum));
        prop_assert_eq!(pins(&pool, rewritten), Value::word(product.wrapping_sub(U256::from(7u8))));
    }

    /// A quotient times its divisor, `k * d * q` and `mul_high(d, q)`, with `q` bare or behind
    /// the rewrite's `d == 0` arm, leaves the quotient: its low word is the product less the
    /// remainder, its high word the product's high word modulo `d` less that borrow. Behind
    /// another condition, `a == 0`, it is a near miss and stays.
    #[test]
    fn a_quotient_times_its_divisor_becomes_word_arithmetic(
        guard in 0u8..3,
        swap in any::<bool>(),
        k in scale(),
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let mut quotient = pool.mul_div(v.a, v.b, v.d).unwrap();
        if guard > 0 {
            let zero = word(&mut pool, 0);
            let guarded = if guard == 1 { v.d } else { v.a };
            let is_zero = pool.eq(guarded, zero).unwrap();
            let high = pool.mul_high(v.a, v.b).unwrap();
            quotient = pool.ite(is_zero, high, quotient).unwrap();
        }
        // `(k * d) * q`, so `k` meets the law in one term.
        let factor = pool.word(k);
        let scaled = bin(&mut pool, BinOp::Mul, factor, v.d);
        let low = ordered(&mut pool, BinOp::Mul, scaled, quotient, swap);
        let high = if swap { pool.mul_high(quotient, v.d) } else { pool.mul_high(v.d, quotient) }.unwrap();
        for word in [low, high] {
            let rewritten = pool.unoptimize(word).unwrap();
            prop_assert_eq!(contains(&pool, rewritten, is_mul_div), guard == 2);
            prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), evaluate(&pool, &v, word, (a, b, d)));
        }
    }

    /// The high word of a quotient times its divisor as OpenZeppelin spells it, through
    /// `mulmod(d, q, MAX)`, is word arithmetic too: the low word inside it has become the
    /// product less the remainder, and the high word law still finds it.
    #[test]
    fn a_spelled_high_word_of_a_quotient_times_its_divisor_leaves_the_quotient(
        high in high(),
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let quotient = pool.mul_div(v.a, v.b, v.d).unwrap();
        let (word, _) = mul512(&mut pool, v.d, quotient, high);
        let rewritten = pool.unoptimize(word).unwrap();
        prop_assert!(!contains(&pool, rewritten, is_mul_div));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), evaluate(&pool, &v, word, (a, b, d)));
    }

    #[test]
    fn a_product_check_becomes_a_high_word_test(
        swap in any::<bool>(),
        a in edge_word(),
        b in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let product = bin(&mut pool, BinOp::Mul, v.a, v.b);
        let quotient = bin(&mut pool, BinOp::Div, product, v.a);
        let check = if swap { pool.eq(v.b, quotient) } else { pool.eq(quotient, v.b) }.unwrap();
        let rewritten = pool.unoptimize(check).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_high));
        prop_assert!(!contains(&pool, rewritten, is_div));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), evaluate(&pool, &v, check, (a, b, U256::ZERO)));
    }

    /// solmate's and Solar's signed check, `sdiv(a * b, a) == b`, with either factor first:
    /// a high word test of the magnitudes, with the check's truth value on every word,
    /// `-1 * MIN` (which `sdiv` gives back) and `MIN * -1` (which it doesn't) included.
    #[test]
    fn a_signed_product_check_becomes_a_high_word_test(
        swap in any::<bool>(),
        a in signed_edge_word(),
        b in signed_edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let product = ordered(&mut pool, BinOp::Mul, v.a, v.b, swap);
        let quotient = bin(&mut pool, BinOp::SDiv, product, v.a);
        let check = if swap { pool.eq(v.b, quotient) } else { pool.eq(quotient, v.b) }.unwrap();
        let rewritten = pool.unoptimize(check).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_high));
        prop_assert!(!contains(&pool, rewritten, is_sdiv));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), evaluate(&pool, &v, check, (a, b, U256::ZERO)));
    }

    #[test]
    fn a_quotient_bound_becomes_a_high_word_test(a in edge_word(), b in edge_word()) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let max = pool.word(U256::MAX);
        let bound = bin(&mut pool, BinOp::Div, max, v.b);
        let over = pool.ult(bound, v.a).unwrap();
        let rewritten = pool.unoptimize(over).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_high));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), evaluate(&pool, &v, over, (a, b, U256::ZERO)));
    }

    /// A ratio held against a constant, as `k·a / b` is against its scale `k` (a WAD ratio
    /// against one), with a small constant added to it: a comparison of `a` with a multiple of
    /// `b` wherever the constant is a multiple of `k`, and the same truth value on every word.
    #[test]
    fn a_ratio_against_its_scale_becomes_an_order_of_its_terms(
        shape in 0u8..4,
        k in ratio_scale(),
        offset in 0u64..3,
        a in edge_word(),
        b in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let scale = pool.word(k);
        let scaled = bin(&mut pool, BinOp::Mul, scale, v.a);
        let ratio = bin(&mut pool, BinOp::Div, scaled, v.b);
        let d = word(&mut pool, offset);
        let shifted = bin(&mut pool, BinOp::Add, d, ratio);
        let comparison = match shape {
            0 => pool.ult(shifted, scale).unwrap(),
            1 => pool.ult(scale, shifted).unwrap(),
            2 => {
                let twice = pool.word(k * U256::from(2u8));
                pool.ult(shifted, twice).unwrap()
            }
            _ => {
                let other = word(&mut pool, 7);
                pool.ult(other, shifted).unwrap()
            }
        };
        let rewritten = pool.unoptimize(comparison).unwrap();
        prop_assert_eq!(
            evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)),
            evaluate(&pool, &v, comparison, (a, b, U256::ZERO))
        );
        // The ratio below `k` or `2k`, or above `k` once 1 is added (challenge 13's
        // `1e18 < lossPerUnit + 1`): the threshold on the quotient is a multiple of `k`.
        if matches!((shape, offset), (0 | 2, 0) | (1, 1)) {
            prop_assert!(
                contains(&pool, rewritten, |node| matches!(node, Node::Ult(x, _) if *x == v.a)),
                "{:?}",
                pool.node(rewritten)
            );
        }
    }

    /// A quotient subtracted from a constant, held below or above another, as a window on a
    /// ratio is (`1e18 - 1 - lossPerUnit < 1e9`): the same truth value on every word, wrap
    /// included, and no division left.
    #[test]
    fn a_quotient_subtracted_from_a_constant_becomes_a_product_comparison(
        above in any::<bool>(),
        shift in edge_word(),
        c in edge_word(),
        a in edge_word(),
        b in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let quotient = bin(&mut pool, BinOp::Div, v.a, v.b);
        let from = pool.word(shift);
        let difference = bin(&mut pool, BinOp::Sub, from, quotient);
        let constant = pool.word(c);
        let comparison = if above {
            pool.ult(constant, difference).unwrap()
        } else {
            pool.ult(difference, constant).unwrap()
        };
        let rewritten = pool.unoptimize(comparison).unwrap();
        prop_assert!(!contains(&pool, rewritten, is_div));
        prop_assert_eq!(
            evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)),
            evaluate(&pool, &v, comparison, (a, b, U256::ZERO))
        );
    }

    /// A quotient by a constant against a word whose structure bounds it, as a gain against
    /// an 80-bit amount (`seized < gain / 1e18`): the same truth value on every word and no
    /// division left, while `(t + 1) * k` can't wrap, and the comparison kept where it can.
    #[test]
    fn a_quotient_against_a_bounded_word_becomes_a_product_comparison(
        above in any::<bool>(),
        k in prop_oneof![ratio_scale(), Just(U256::ZERO), Just(U256::from(1u8))],
        bits in 1u16..200,
        a in edge_word(),
        d in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let low = pool.extract(bits - 1, 0, v.d).unwrap();
        let bounded = pool.zero_extend(256 - bits, low).unwrap();
        let scale = pool.word(k);
        let quotient = bin(&mut pool, BinOp::Div, v.a, scale);
        let comparison = if above {
            pool.ult(bounded, quotient).unwrap()
        } else {
            pool.ult(quotient, bounded).unwrap()
        };
        let rewritten = pool.unoptimize(comparison).unwrap();
        let fits = usize::from(bits) + k.bit_len() <= 256;
        if fits && k > U256::from(1u8) {
            prop_assert!(!contains(&pool, rewritten, is_div));
        }
        prop_assert_eq!(
            evaluate(&pool, &v, rewritten, (a, U256::ZERO, d)),
            evaluate(&pool, &v, comparison, (a, U256::ZERO, d))
        );
    }

    /// The high word of a product whose operands' structure bounds their lengths to 256 bits
    /// together is 0; one that may pass the word stays.
    #[test]
    fn a_narrow_products_high_word_is_zero(low in 1u16..200, scale_bits in 1usize..256) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let width = Width::new(low).unwrap();
        let narrow = pool.extract(low - 1, 0, v.a).unwrap();
        let widened = pool.zero_extend(256 - low, narrow).unwrap();
        let scale = pool.word((U256::from(1u8) << (scale_bits - 1)) | U256::from(1u8));
        let high = pool.mul_high(scale, widened).unwrap();
        let fits = usize::from(width.bits()) + scale_bits <= 256;
        prop_assert_eq!(pool.const_value(high) == Some(U256::ZERO), fits);
    }

    /// A quotient against any constant, below or above it, keeps its truth value on every
    /// word and no longer divides.
    #[test]
    fn a_quotient_against_a_constant_becomes_a_product_comparison(
        above in any::<bool>(),
        c in edge_word(),
        a in edge_word(),
        b in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let quotient = bin(&mut pool, BinOp::Div, v.a, v.b);
        let constant = pool.word(c);
        let comparison = if above {
            pool.ult(constant, quotient).unwrap()
        } else {
            pool.ult(quotient, constant).unwrap()
        };
        let rewritten = pool.unoptimize(comparison).unwrap();
        prop_assert!(!contains(&pool, rewritten, is_div));
        prop_assert_eq!(
            evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)),
            evaluate(&pool, &v, comparison, (a, b, U256::ZERO))
        );
    }

    /// A product's quotient by one of its factors, as written or with the product or a factor
    /// negated, as signed libraries take absolute values: the other factor, unless the divisor
    /// is 0 or the product wraps.
    #[test]
    fn a_products_quotient_by_a_factor_is_the_other_factor_unless_it_wraps(
        shape in 0u8..4,
        a in edge_word(),
        b in edge_word(),
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let zero = word(&mut pool, 0);
        let product = bin(&mut pool, BinOp::Mul, v.a, v.b);
        let (dividend, divisor) = match shape {
            0 => (product, v.b),
            1 => {
                let negated = bin(&mut pool, BinOp::Sub, zero, v.a);
                (bin(&mut pool, BinOp::Mul, negated, v.b), v.b)
            }
            2 => (bin(&mut pool, BinOp::Sub, zero, product), v.b),
            _ => (product, bin(&mut pool, BinOp::Sub, zero, v.b)),
        };
        let quotient = bin(&mut pool, BinOp::Div, dividend, divisor);
        let rewritten = pool.unoptimize(quotient).unwrap();
        prop_assert!(contains(&pool, rewritten, is_mul_high));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, U256::ZERO)), evaluate(&pool, &v, quotient, (a, b, U256::ZERO)));
    }

    /// Near misses stay: a divisor that isn't a factor, a dividend with another term, an even
    /// coefficient, which has no inverse, and a library's own choice over a checked quotient,
    /// which the product check must not read through.
    #[test]
    fn a_quotient_by_a_non_factor_is_left_as_it_is(miss in 0u8..4, a in edge_word(), b in edge_word(), d in edge_word()) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let product = bin(&mut pool, BinOp::Mul, v.a, v.b);
        let query = match miss {
            0 => bin(&mut pool, BinOp::Div, product, v.d),
            1 => {
                let one = word(&mut pool, 1);
                let more = bin(&mut pool, BinOp::Add, product, one);
                bin(&mut pool, BinOp::Div, more, v.b)
            }
            2 => {
                let two = word(&mut pool, 2);
                let doubled = bin(&mut pool, BinOp::Mul, two, v.b);
                let dividend = bin(&mut pool, BinOp::Mul, v.a, doubled);
                bin(&mut pool, BinOp::Div, dividend, doubled)
            }
            _ => {
                let quotient = bin(&mut pool, BinOp::Div, product, v.a);
                let zero = word(&mut pool, 0);
                let d_zero = pool.eq(v.d, zero).unwrap();
                let chosen = pool.ite(d_zero, v.d, quotient).unwrap();
                pool.eq(chosen, v.b).unwrap()
            }
        };
        let rewritten = pool.unoptimize(query).unwrap();
        if miss < 3 {
            prop_assert!(!contains(&pool, rewritten, is_mul_high));
        }
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), evaluate(&pool, &v, query, (a, b, d)));
    }

    /// Near misses stay: fewer Newton steps, another seed, another divisor's lowest bit, `d`
    /// masked by another word's negation, or another remainder. Each would compute something
    /// other than the quotient for some inputs.
    #[test]
    fn a_near_miss_is_left_as_it_is(miss in 0u8..6, a in edge_word(), b in edge_word(), d in edge_word()) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let mut shape = Shape::library(High::Nested, [false; 5]);
        let (twos_of, remainder_by) = match miss {
            0 => { shape.steps = 5; ((v.d, v.d), v.d) }
            1 => { shape.three = 5; ((v.d, v.d), v.d) }
            2 => { shape.two = 3; ((v.d, v.d), v.d) }
            3 => ((v.a, v.a), v.d),
            4 => ((v.d, v.a), v.d),
            _ => ((v.d, v.d), v.a),
        };
        let q = quotient_with(&mut pool, (v.a, v.b, v.d), twos_of, remainder_by, shape);
        let rewritten = pool.unoptimize(q).unwrap();
        prop_assert!(!contains(&pool, rewritten, is_mul_div));
        prop_assert_eq!(evaluate(&pool, &v, rewritten, (a, b, d)), evaluate(&pool, &v, q, (a, b, d)));
    }

    /// The quotient times its divisor, past the word: its high word is `hi % d` less the borrow
    /// of `lo - mulmod(a, b, d)`, wrapped or not, and 0 for `d = 0`.
    #[test]
    fn the_quotient_times_its_divisor_has_the_products_high_word(
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
    ) {
        let q = evm::mul_div(a, b, d);
        let high = evm::mul_high(a, b);
        let low = a.wrapping_mul(b);
        let r = evm::mulmod(a, b, d);
        let rem = if d.is_zero() { U256::ZERO } else { high % d };
        prop_assert_eq!(evm::mul_high(d, q), rem.wrapping_sub(U256::from(low < r)));
    }

    #[test]
    fn mul_high_and_mul_div_hold_the_product(a in edge_word(), b in edge_word(), d in edge_word()) {
        // The 512-bit product read back through MULMOD: its high word, as mul512 takes it.
        let mm = evm::mulmod(a, b, U256::MAX);
        let low = a.wrapping_mul(b);
        let high = mm.wrapping_sub(low).wrapping_sub(U256::from(mm < low));
        prop_assert_eq!(evm::mul_high(a, b), high);
        // q * d + r = a * b, with r = mulmod(a, b, d) below d, when q fits in a word.
        if !d.is_zero() && high < d {
            let q = evm::mul_div(a, b, d);
            let r = evm::mulmod(a, b, d);
            prop_assert!(r < d);
            prop_assert_eq!(q.wrapping_mul(d).wrapping_add(r), low);
            prop_assert_eq!(evm::mul_high(q, d) + U256::from(q.wrapping_mul(d).overflowing_add(r).1), high);
        }
    }
}

#[test]
fn mul_div_by_zero_is_zero() {
    assert_eq!(evm::mul_div(U256::MAX, U256::MAX, U256::ZERO), U256::ZERO);
    assert_eq!(
        evm::mul_high(U256::MAX, U256::MAX),
        U256::MAX - U256::from(1u8)
    );
}

/// The idiom nested in another's operand is found in a later round: a quotient of quotients.
#[test]
fn an_idiom_inside_an_idiom_is_rewritten_too() {
    let mut pool = ExprPool::new();
    let v = vars(&mut pool);
    let shape = Shape::library(High::Nested, [false; 5]);
    let inner = quotient(&mut pool, &v, shape);
    let outer = quotient_with(&mut pool, (inner, v.b, v.d), (v.d, v.d), v.d, shape);
    let rewritten = pool.unoptimize(outer).unwrap();
    let divisions = pool
        .reachable(rewritten)
        .into_iter()
        .filter(|&id| is_mul_div(pool.node(id)))
        .count();
    assert_eq!(divisions, 2);
    for inputs in [
        (U256::MAX, U256::MAX, U256::from(3u8)),
        (
            U256::from(1u8) << 200,
            U256::from(7u8),
            U256::from(1u8) << 100,
        ),
        (U256::from(5u8), U256::from(9u8), U256::ZERO),
    ] {
        assert_eq!(
            evaluate(&pool, &v, rewritten, inputs),
            evaluate(&pool, &v, outer, inputs)
        );
    }
}

/// A refinement pin, `keccak(c) == h` with the real hash, stays in the normal form: computed,
/// it would be `h == h`, and the next model could get the same hash wrong again.
#[test]
fn a_hash_pin_survives() {
    let mut pool = ExprPool::new();
    let k = pool.var("k", WORD).unwrap();
    let bytes: Vec<ExprId> = (0..32u16)
        .rev()
        .map(|i| pool.extract(i * 8 + 7, i * 8, k).unwrap())
        .collect();
    let hash = pool.keccak(&bytes).unwrap();
    let &Node::Apply { fun, args: _ } = pool.node(hash) else {
        panic!("a hash of a variable is an application");
    };
    let input = word(&mut pool, 7);
    let pinned = pool.apply(fun, &[input]).unwrap();
    let real = pool.keccak_bytes(&U256::from(7u8).to_be_bytes::<32>());
    let real = pool.word(real);
    let pin = pool.eq(pinned, real).unwrap();
    let five = word(&mut pool, 5);
    let four = word(&mut pool, 4);
    let remainder = bin(&mut pool, BinOp::Mod, hash, five);
    let wanted = pool.eq(remainder, four).unwrap();
    let query = pool.and(wanted, pin).unwrap();
    let rewritten = pool.unoptimize(query).unwrap();
    assert!(pool.reachable(rewritten).contains(&pinned));
}

/// Solar's checked signed product divides by the second factor, solmate's `wadMul` by the
/// first: after the law both read the same high word of the magnitudes, which is what lets a
/// solver see them as one condition.
#[test]
fn signed_product_checks_by_either_factor_share_their_high_word() {
    let mut pool = ExprPool::new();
    let v = vars(&mut pool);
    let product = bin(&mut pool, BinOp::Mul, v.a, v.b);
    let by_a = bin(&mut pool, BinOp::SDiv, product, v.a);
    let by_b = bin(&mut pool, BinOp::SDiv, product, v.b);
    let solmate = pool.eq(v.b, by_a).unwrap();
    let solar = pool.eq(v.a, by_b).unwrap();
    let solmate = pool.unoptimize(solmate).unwrap();
    let solar = pool.unoptimize(solar).unwrap();
    let highs = |pool: &ExprPool, root| -> Vec<ExprId> {
        pool.reachable(root)
            .into_iter()
            .filter(|&id| is_mul_high(pool.node(id)))
            .collect()
    };
    let shared = highs(&pool, solmate);
    assert_eq!(shared.len(), 1, "{shared:?}");
    assert_eq!(highs(&pool, solar), shared);
}

/// How code writes a product's high word from its operands' 128-bit halves.
#[derive(Clone, Copy, Debug)]
enum Halves {
    /// OpenZeppelin's tests: both middle products' low halves carried at once.
    Together,
    /// Hacker's Delight: the product of `a`'s high half carried first.
    LeftFirst,
    /// The product of `b`'s high half carried first.
    RightFirst,
}

/// The high word of `a * b` as `halves` writes it, `off` added to the carry's sum, and each
/// sum's operands swapped if `swap`.
fn split_high(
    pool: &mut ExprPool,
    (a, b): (ExprId, ExprId),
    halves: Halves,
    off: u64,
    swap: bool,
) -> ExprId {
    let mask = pool.word(U256::MAX >> 128usize);
    let half = word(pool, 128);
    let high = |pool: &mut ExprPool, x| bin(pool, BinOp::Shr, half, x);
    let low = |pool: &mut ExprPool, x| bin(pool, BinOp::And, x, mask);
    let add = |pool: &mut ExprPool, x, y| ordered(pool, BinOp::Add, x, y, swap);
    let (x1, x0, y1, y0) = (high(pool, a), low(pool, a), high(pool, b), low(pool, b));
    let top = bin(pool, BinOp::Mul, x1, y1);
    let left = bin(pool, BinOp::Mul, x1, y0);
    let right = bin(pool, BinOp::Mul, x0, y1);
    let bottom = bin(pool, BinOp::Mul, x0, y0);
    let bottom = high(pool, bottom);
    let off = word(pool, off);
    let bottom = add(pool, bottom, off);
    let (first, second) = match halves {
        Halves::Together => {
            let (left_low, right_low) = (low(pool, left), low(pool, right));
            let carry = add(pool, left_low, right_low);
            let carry = add(pool, carry, bottom);
            let (left, right, carry) = (high(pool, left), high(pool, right), high(pool, carry));
            (add(pool, left, right), carry)
        }
        Halves::LeftFirst | Halves::RightFirst => {
            let (first, second) = if matches!(halves, Halves::LeftFirst) {
                (left, right)
            } else {
                (right, left)
            };
            let first = add(pool, first, bottom);
            let rest = low(pool, first);
            let second = add(pool, rest, second);
            (high(pool, first), high(pool, second))
        }
    };
    let sum = add(pool, top, first);
    add(pool, sum, second)
}

const HALVES: [Halves; 3] = [Halves::Together, Halves::LeftFirst, Halves::RightFirst];

#[test]
fn a_high_word_written_from_halves_is_the_products() {
    for halves in HALVES {
        for swap in [false, true] {
            for squared in [false, true] {
                let mut pool = ExprPool::new();
                let v = vars(&mut pool);
                let b = if squared { v.a } else { v.b };
                let written = split_high(&mut pool, (v.a, b), halves, 0, swap);
                let rewritten = pool.unoptimize(written).unwrap();
                let high = pool.mul_high(v.a, b).unwrap();
                assert_eq!(rewritten, high, "{halves:?} {swap} {squared}");
            }
        }
    }
}

#[test]
fn a_high_word_with_a_wrong_carry_stays_as_it_is() {
    for halves in HALVES {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let written = split_high(&mut pool, (v.a, v.b), halves, 1, false);
        let rewritten = pool.unoptimize(written).unwrap();
        assert!(!contains(&pool, rewritten, is_mul_high), "{halves:?}");
    }
}

proptest! {
    /// The rewrite is an identity on every word, scaled and beside another term.
    #[test]
    fn a_high_word_written_from_halves_keeps_its_value(
        a in edge_word(),
        b in edge_word(),
        d in edge_word(),
        k in scale(),
        halves in prop::sample::select(HALVES.to_vec()),
        off in 0u64..2,
    ) {
        let mut pool = ExprPool::new();
        let v = vars(&mut pool);
        let written = split_high(&mut pool, (v.a, v.b), halves, off, false);
        let k = pool.word(k);
        let scaled = bin(&mut pool, BinOp::Mul, k, written);
        let written = bin(&mut pool, BinOp::Add, scaled, v.d);
        let rewritten = pool.unoptimize(written).unwrap();
        prop_assert_eq!(contains(&pool, rewritten, is_mul_high), off == 0);
        prop_assert_eq!(
            evaluate(&pool, &v, written, (a, b, d)),
            evaluate(&pool, &v, rewritten, (a, b, d))
        );
    }
}
