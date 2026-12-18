//! Conditions on one input built from Solidity's checked arithmetic, which reduce to a polynomial
//! in that input: squares, square-root bounds, quadratics, products of shifts and cubics. Each
//! must be decided within the engine's own limits ([`exact_limits`]), with roots far enough from
//! zero that stepping toward them one model at a time cannot reach them. Sat answers are checked
//! by evaluating the query under the model.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_branch::exact_limits;
use ouroboros_branch::lift::{Lifted, check};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Value, Width};

const WORD: Sort = Sort::BitVec(Width::WORD);

fn word(pool: &mut ExprPool, value: &str) -> ExprId {
    pool.word(value.parse::<U256>().unwrap())
}

/// `a·b`, with Solidity's overflow check `a = 0 ∨ (a·b)/a = b` added to `query`.
fn mul(pool: &mut ExprPool, query: &mut Vec<ExprId>, a: ExprId, b: ExprId) -> ExprId {
    let product = pool.bin(BinOp::Mul, a, b).unwrap();
    let zero = pool.word(U256::ZERO);
    let a_zero = pool.eq(a, zero).unwrap();
    let quotient = pool.bin(BinOp::Div, product, a).unwrap();
    let exact = pool.eq(quotient, b).unwrap();
    query.push(pool.or(a_zero, exact).unwrap());
    product
}

/// `a + b`, with Solidity's overflow check `¬(a + b < a)` added to `query`.
fn add(pool: &mut ExprPool, query: &mut Vec<ExprId>, a: ExprId, b: ExprId) -> ExprId {
    let sum = pool.bin(BinOp::Add, a, b).unwrap();
    let wrapped = pool.ult(sum, a).unwrap();
    query.push(pool.not(wrapped).unwrap());
    sum
}

fn decide(pool: &ExprPool, query: &[ExprId]) -> Lifted {
    let (answer, work) = check(pool, query, exact_limits(pool, query));
    if matches!(answer, Lifted::Unknown | Lifted::Spurious) {
        panic!("undecided: {answer:?} after {work:?}");
    }
    answer
}

fn assert_sat(pool: &ExprPool, query: &[ExprId]) {
    let Lifted::Sat(model) = decide(pool, query) else {
        panic!("satisfiable");
    };
    for &conjunct in query {
        assert_eq!(
            ouroboros_expr::eval(pool, &model, conjunct),
            Value::Bool(true)
        );
    }
}

fn assert_unsat(pool: &ExprPool, query: &[ExprId]) {
    assert_eq!(decide(pool, query), Lifted::Unsat);
}

/// `x² + k = m·x`, checked: the query of a `x² + k − m·x == 0` test.
fn quadratic(pool: &mut ExprPool, x: ExprId, k: &str, m: &str) -> Vec<ExprId> {
    let mut query = Vec::new();
    let square = mul(pool, &mut query, x, x);
    let k = word(pool, k);
    let left = add(pool, &mut query, square, k);
    let m = word(pool, m);
    let right = mul(pool, &mut query, x, m);
    query.push(pool.eq(left, right).unwrap());
    query
}

/// Test135's `check_rarelyFalse`: `(x − 580923)² = 0`, a double root.
#[test]
fn a_double_root_is_found() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let query = quadratic(&mut pool, x, "337471531929", "1161846");
    assert_sat(&pool, &query);
}

/// `(x − (2^40 + 15))² = 0`.
#[test]
fn a_double_root_beyond_2_to_the_40_is_found() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let query = quadratic(&mut pool, x, "1208925819647614523539681", "2199023255582");
    assert_sat(&pool, &query);
}

/// `x² = n²` for `n = 2^50 + 123`.
#[test]
fn a_square_equal_to_a_perfect_square_is_found() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let square = mul(&mut pool, &mut query, x, x);
    let n_squared = word(&mut pool, "1267650600228506372873786506009");
    query.push(pool.eq(square, n_squared).unwrap());
    assert_sat(&pool, &query);
}

/// `x² = n² + 1`: no integer square lies between `n²` and `(n + 1)²`.
#[test]
fn a_square_equal_to_a_non_square_is_refuted() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let square = mul(&mut pool, &mut query, x, x);
    let c = word(&mut pool, "1267650600228506372873786506010");
    query.push(pool.eq(square, c).unwrap());
    assert_unsat(&pool, &query);
}

/// `x² < c ∧ x ≥ s` for `c = 10^30 + 7` and `s = ⌊√(c − 1)⌋ + 1 = 10^15 + 1`: `s² ≥ c`.
#[test]
fn a_square_below_c_bounds_its_root_by_the_integer_square_root() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let square = mul(&mut pool, &mut query, x, x);
    let c = word(&mut pool, "1000000000000000000000000000007");
    query.push(pool.ult(square, c).unwrap());
    let s = word(&mut pool, "1000000000000001");
    let below_s = pool.ult(x, s).unwrap();
    query.push(pool.not(below_s).unwrap());
    assert_unsat(&pool, &query);
}

/// `x² < c ∧ x ≥ s − 1`, the bound's other side: `x = 10^15` holds.
#[test]
fn a_square_below_c_reaches_the_integer_square_root() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let square = mul(&mut pool, &mut query, x, x);
    let c = word(&mut pool, "1000000000000000000000000000007");
    query.push(pool.ult(square, c).unwrap());
    let s = word(&mut pool, "1000000000000000");
    let below_s = pool.ult(x, s).unwrap();
    query.push(pool.not(below_s).unwrap());
    assert_sat(&pool, &query);
}

/// `(x − r₁)(x − r₂) = 0` with `r₁ = 10^9 + 7`, `r₂ = 10^12 + 39`, and `x > r₁`: only `r₂` holds.
#[test]
fn the_larger_of_two_distinct_roots_is_found() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = quadratic(&mut pool, x, "1000000007039000000273", "1001000000046");
    let r1 = word(&mut pool, "1000000007");
    query.push(pool.ult(r1, x).unwrap());
    assert_sat(&pool, &query);
}

/// The same quadratic with `r₁ < x < r₂`: it is negative between its roots.
#[test]
fn a_quadratic_has_no_root_strictly_between_its_roots() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = quadratic(&mut pool, x, "1000000007039000000273", "1001000000046");
    let r1 = word(&mut pool, "1000000007");
    let r2 = word(&mut pool, "1000000000039");
    query.push(pool.ult(r1, x).unwrap());
    query.push(pool.ult(x, r2).unwrap());
    assert_unsat(&pool, &query);
}

/// `(x + 1)(x + 2) = c`, both factors checked sums.
fn consecutive(pool: &mut ExprPool, c: &str) -> Vec<ExprId> {
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let one = pool.word(U256::from(1));
    let two = pool.word(U256::from(2));
    let x1 = add(pool, &mut query, x, one);
    let x2 = add(pool, &mut query, x, two);
    let product = mul(pool, &mut query, x1, x2);
    let c = word(pool, c);
    query.push(pool.eq(product, c).unwrap());
    query
}

/// `(x + 1)(x + 2) = (n + 1)(n + 2)` for `n = 2^45 + 3`.
#[test]
fn a_product_of_shifts_is_solved() {
    let mut pool = ExprPool::new();
    let query = consecutive(&mut pool, "1237940039285696934247923732");
    assert_sat(&pool, &query);
}

/// `(x + 1)(x + 2) = (n + 1)(n + 2) + 1`: consecutive values of `(x + 1)(x + 2)` are `2(x + 2)`
/// apart.
#[test]
fn a_product_of_shifts_between_its_values_is_refuted() {
    let mut pool = ExprPool::new();
    let query = consecutive(&mut pool, "1237940039285696934247923733");
    assert_unsat(&pool, &query);
}

/// `x³ = c`, checked.
fn cube(pool: &mut ExprPool, c: &str) -> Vec<ExprId> {
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let square = mul(pool, &mut query, x, x);
    let cube = mul(pool, &mut query, square, x);
    let c = word(pool, c);
    query.push(pool.eq(cube, c).unwrap());
    query
}

/// `x³ = n³` for `n = 2^30 + 5`.
#[test]
fn a_cube_equal_to_a_perfect_cube_is_found() {
    let mut pool = ExprPool::new();
    let query = cube(&mut pool, "1237940056579202924532465789");
    assert_sat(&pool, &query);
}

/// `x³ = n³ + 1`: no integer cube lies between `n³` and `(n + 1)³`.
#[test]
fn a_cube_equal_to_a_non_cube_is_refuted() {
    let mut pool = ExprPool::new();
    let query = cube(&mut pool, "1237940056579202924532465790");
    assert_unsat(&pool, &query);
}

/// `(x − p)(x − q)(x − r) = 0` as `x³ + e₂·x = e₁·x² + e₃`, with roots `p = 10^6 + 3`,
/// `q = 10^9 + 9`, `r = 10^12 + 3` and `p < x < r`: only the middle root holds.
#[test]
fn the_middle_root_of_a_cubic_is_found() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut query = Vec::new();
    let square = mul(&mut pool, &mut query, x, x);
    let cube = mul(&mut pool, &mut query, square, x);
    let e2 = word(&mut pool, "1001001012006012000063");
    let e2x = mul(&mut pool, &mut query, x, e2);
    let left = add(&mut pool, &mut query, cube, e2x);
    let e1 = word(&mut pool, "1001001000015");
    let e1x2 = mul(&mut pool, &mut query, square, e1);
    let e3 = word(&mut pool, "1000003009003027009027000081");
    let right = add(&mut pool, &mut query, e1x2, e3);
    query.push(pool.eq(left, right).unwrap());
    let p = word(&mut pool, "1000003");
    let r = word(&mut pool, "1000000000003");
    query.push(pool.ult(p, x).unwrap());
    query.push(pool.ult(x, r).unwrap());
    assert_sat(&pool, &query);
}
