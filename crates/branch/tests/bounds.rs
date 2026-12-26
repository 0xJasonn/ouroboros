//! Path bounds: what comparisons on a path bound, including through orderings between
//! two unknowns, and, against every assignment of small variables, never excluding a
//! value the path allows.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_branch::{Bounds, Budget, Feasibility, check};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Model, Node, Sort, Value, Width, eval};
use proptest::prelude::*;

fn w(x: u64) -> U256 {
    U256::from(x)
}

/// Words `i`, `n` and `m`: 128-bit inputs zero-extended, as solc passes a `uint128`.
fn inputs(pool: &mut ExprPool) -> [ExprId; 3] {
    let narrow = Sort::BitVec(Width::new(128).unwrap());
    ["i", "n", "m"].map(|name| {
        let var = pool.var(name, narrow).unwrap();
        pool.zero_extend(128, var).unwrap()
    })
}

#[test]
fn a_constant_bounds_what_is_below_it() {
    let mut pool = ExprPool::new();
    let [i, _, _] = inputs(&mut pool);
    let limit = pool.word(w(307));
    let below = pool.ult(i, limit).unwrap();
    assert_eq!(Bounds::new(&pool, &[below]).upper(&pool, i), Some(w(306)));
}

#[test]
fn an_ordering_passes_the_greater_sides_bound_down() {
    let mut pool = ExprPool::new();
    let [i, n, _] = inputs(&mut pool);
    let limit = pool.word(w(307));
    let path = [pool.ult(n, i).unwrap(), pool.ult(i, limit).unwrap()];
    assert_eq!(Bounds::new(&pool, &path).upper(&pool, n), Some(w(305)));
}

#[test]
fn orderings_chain() {
    let mut pool = ExprPool::new();
    let [i, n, m] = inputs(&mut pool);
    let limit = pool.word(w(307));
    // Listed so that one pass in order doesn't see `i`'s bound before `m`'s ordering.
    let path = [
        pool.ult(n, m).unwrap(),
        pool.ult(m, i).unwrap(),
        pool.ult(i, limit).unwrap(),
    ];
    let mut bounds = Bounds::new(&pool, &path);
    assert_eq!(bounds.upper(&pool, m), Some(w(305)));
    assert_eq!(bounds.upper(&pool, n), Some(w(304)));
}

/// Orderings that form a strict cycle can't all hold: `n < i` and `i < n`, or a longer
/// chain back to its start, so the checker answers `Infeasible` without the solver.
#[test]
fn strict_order_cycles_are_infeasible() {
    for len in [2usize, 3] {
        let mut pool = ExprPool::new();
        let vars: Vec<ExprId> = (0..len)
            .map(|k| {
                pool.var(&format!("v{k}"), Sort::BitVec(Width::new(256).unwrap()))
                    .unwrap()
            })
            .collect();
        let mut orders: Vec<ExprId> = (0..len)
            .map(|k| pool.ult(vars[k], vars[(k + 1) % len]).unwrap())
            .collect();
        let cond = orders.pop().unwrap();
        let answer = check(&pool, &orders, &Model::default(), cond, Budget::default());
        assert!(
            matches!(answer, Feasibility::Infeasible),
            "a strict cycle of {len} orderings: {answer:?}"
        );
    }
}

/// `!(i < n)` is `n <= i`, which bounds `n` by `i`'s bound itself.
#[test]
fn a_failed_comparison_orders_without_the_gap() {
    let mut pool = ExprPool::new();
    let [i, n, _] = inputs(&mut pool);
    let limit = pool.word(w(307));
    let less = pool.ult(i, n).unwrap();
    let path = [pool.not(less).unwrap(), pool.ult(i, limit).unwrap()];
    assert_eq!(Bounds::new(&pool, &path).upper(&pool, n), Some(w(306)));
}

/// Nothing is below 0, so the path can't hold and no bound is claimed.
#[test]
fn an_ordering_below_zero_contradicts() {
    let mut pool = ExprPool::new();
    let [i, n, _] = inputs(&mut pool);
    let one = pool.word(w(1));
    let path = [pool.ult(n, i).unwrap(), pool.ult(i, one).unwrap()];
    assert_eq!(Bounds::new(&pool, &path).upper(&pool, n), None);
}

/// Echidna PR 1409's example: `!(x - 100 >= 0x99)` bounds `x` itself, to `[100, 0xfc]`.
#[test]
fn a_bound_on_a_difference_bounds_the_variable() {
    let mut pool = ExprPool::new();
    let x = pool
        .var("x", Sort::BitVec(Width::new(256).unwrap()))
        .unwrap();
    let hundred = pool.word(w(100));
    let diff = pool.bin(BinOp::Sub, x, hundred).unwrap();
    let limit = pool.word(w(0x99));
    let below = pool.ult(diff, limit).unwrap();
    let mut bounds = Bounds::new(&pool, &[below]);
    assert_eq!(bounds.lower(&pool, x), Some(w(100)));
    assert_eq!(bounds.upper(&pool, x), Some(w(0xfc)));
}

/// `x + 10 < 20` holds for `x` in `[2^w - 10, 2^w - 1]` too, where the sum wraps: the
/// preimage is two ranges, so `x` gets no single range, and a path that also rules out
/// the low one keeps the high one.
#[test]
fn a_bound_that_wraps_keeps_both_ranges() {
    let mut pool = ExprPool::new();
    let width = Width::new(8).unwrap();
    let x = pool.var("x", Sort::BitVec(width)).unwrap();
    let ten = pool.bv_const(w(10), width).unwrap();
    let sum = pool.bin(BinOp::Add, x, ten).unwrap();
    let twenty = pool.bv_const(w(20), width).unwrap();
    let below = pool.ult(sum, twenty).unwrap();
    assert_eq!(Bounds::new(&pool, &[below]).upper(&pool, x), Some(w(255)));
    let hundred = pool.bv_const(w(100), width).unwrap();
    let high = pool.ult(hundred, x).unwrap();
    let mut bounds = Bounds::new(&pool, &[below, high]);
    assert_eq!(bounds.lower(&pool, x), Some(w(246)));
    assert_eq!(bounds.upper(&pool, x), Some(w(255)));
}

const BITS: u16 = 4;

/// A variable, alone or under an operator with a constant that range inversion sees through.
fn term() -> impl Strategy<Value = (usize, u8, u64)> {
    (0usize..3, 0u8..5, 0u64..16)
}

fn build_term(pool: &mut ExprPool, vars: &[ExprId], (var, op, k): (usize, u8, u64)) -> ExprId {
    let width = Width::new(BITS).unwrap();
    let x = vars[var];
    let k = pool.bv_const(w(k), width).unwrap();
    match op {
        0 => x,
        1 => pool.bin(BinOp::Add, x, k).unwrap(),
        2 => pool.bin(BinOp::Sub, x, k).unwrap(),
        3 => pool.bin(BinOp::Sub, k, x).unwrap(),
        _ => pool.bv_not(x).unwrap(),
    }
}

/// A comparison between two of three 4-bit variables or a constant, maybe negated.
/// A comparison (`Ult`, `Slt` or `Eq`) of two sides, each a constant or a term of a variable,
/// that holds or is negated.
type Comparison = (
    u8,
    (usize, u8, u64),
    Option<u64>,
    (usize, u8, u64),
    Option<u64>,
    bool,
);

fn comparison() -> impl Strategy<Value = Comparison> {
    let side = || (term(), prop::option::weighted(0.3, 0u64..16));
    (0u8..3, side(), side(), any::<bool>())
        .prop_map(|(op, (a, ka), (b, kb), holds)| (op, a, ka, b, kb, holds))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Unsigned, signed and equality comparisons of wrapping terms: every bound claimed on a
    /// variable holds for every assignment the path allows.
    #[test]
    fn bounds_never_fall_below_an_allowed_value(path in prop::collection::vec(comparison(), 1..6)) {
        let mut pool = ExprPool::new();
        let width = Width::new(BITS).unwrap();
        let vars: Vec<ExprId> = ["a", "b", "c"]
            .iter()
            .map(|name| pool.var(name, Sort::BitVec(width)).unwrap())
            .collect();
        let mut conjuncts = Vec::new();
        for (op, a, ka, b, kb, holds) in path {
            let side = |pool: &mut ExprPool, term, k: Option<u64>| match k {
                Some(k) => pool.bv_const(w(k), width).unwrap(),
                None => build_term(pool, &vars, term),
            };
            let (x, y) = (side(&mut pool, a, ka), side(&mut pool, b, kb));
            let compared = match op {
                0 => pool.ult(x, y),
                1 => pool.slt(x, y),
                _ => pool.eq(x, y),
            }
            .unwrap();
            conjuncts.push(if holds { compared } else { pool.not(compared).unwrap() });
        }
        let mut bounds = Bounds::new(&pool, &conjuncts);
        let claimed: Vec<(Option<U256>, Option<U256>)> = vars
            .iter()
            .map(|&v| (bounds.lower(&pool, v), bounds.upper(&pool, v)))
            .collect();
        let size = 1u64 << BITS;
        for code in 0..size * size * size {
            let values = [code % size, code / size % size, code / size / size];
            let mut model = Model::default();
            for (&var, &value) in vars.iter().zip(&values) {
                let Node::Var(id) = *pool.node(var) else {
                    panic!("a variable");
                };
                model.assign(&pool, id, Value::Bv { value: w(value), width }).unwrap();
            }
            let holds = conjuncts.iter().all(|&c| eval(&pool, &model, c) == Value::Bool(true));
            if !holds {
                continue;
            }
            for (var, &value) in values.iter().enumerate() {
                let (lo, hi) = claimed[var];
                prop_assert!(lo.is_none_or(|lo| lo <= w(value)), "var {var} = {value} below {lo:?}");
                prop_assert!(hi.is_none_or(|hi| w(value) <= hi), "var {var} = {value} above {hi:?}");
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Comparisons of shifted or flipped variables with constants: every bound claimed on a
    /// variable holds for every assignment the path allows, and the checker never calls a
    /// satisfiable path infeasible.
    #[test]
    fn inverted_bounds_hold_for_every_allowed_value(
        path in prop::collection::vec((term(), 0u64..16, any::<bool>(), any::<bool>()), 1..5)
    ) {
        let mut pool = ExprPool::new();
        let width = Width::new(BITS).unwrap();
        let vars: Vec<ExprId> = ["a", "b", "c"]
            .iter()
            .map(|name| pool.var(name, Sort::BitVec(width)).unwrap())
            .collect();
        let mut conjuncts = Vec::new();
        for (side, k, const_right, holds) in path {
            let t = build_term(&mut pool, &vars, side);
            let k = pool.bv_const(w(k), width).unwrap();
            let less = if const_right { pool.ult(t, k) } else { pool.ult(k, t) }.unwrap();
            conjuncts.push(if holds { less } else { pool.not(less).unwrap() });
        }
        let mut bounds = Bounds::new(&pool, &conjuncts);
        let claimed: Vec<(Option<U256>, Option<U256>)> = vars
            .iter()
            .map(|&v| (bounds.lower(&pool, v), bounds.upper(&pool, v)))
            .collect();
        let size = 1u64 << BITS;
        let mut satisfiable = None;
        for code in 0..size * size * size {
            let values = [code % size, code / size % size, code / size / size];
            let mut model = Model::default();
            for (&var, &value) in vars.iter().zip(&values) {
                let Node::Var(id) = *pool.node(var) else {
                    panic!("a variable");
                };
                model.assign(&pool, id, Value::Bv { value: w(value), width }).unwrap();
            }
            if !conjuncts.iter().all(|&c| eval(&pool, &model, c) == Value::Bool(true)) {
                continue;
            }
            for (var, &value) in values.iter().enumerate() {
                let (lo, hi) = claimed[var];
                prop_assert!(lo.is_none_or(|lo| lo <= w(value)), "var {var} = {value} below {lo:?}");
                prop_assert!(hi.is_none_or(|hi| w(value) <= hi), "var {var} = {value} above {hi:?}");
            }
            satisfiable.get_or_insert(model);
        }
        if let Some(model) = satisfiable {
            let (&cond, path) = conjuncts.split_last().unwrap();
            let answer = check(&pool, path, &model, cond, Budget::default());
            prop_assert!(!matches!(answer, Feasibility::Infeasible), "a satisfiable path called infeasible");
        }
    }
}

/// A disjunction whose other disjuncts the path refutes holds by its last one, through
/// nested `Or`s and an `And` known false: `x = 20 ∨ x < 10` with `x ≠ 20` bounds `x` by 9.
/// With `x = 20` still open nothing is read.
#[test]
fn a_disjunction_with_one_disjunct_left_holds_by_it() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
    let (nine, ten, twenty, one) = (
        pool.word(w(9)),
        pool.word(w(10)),
        pool.word(w(20)),
        pool.word(w(1)),
    );
    let is_twenty = pool.eq(x, twenty).unwrap();
    let below_ten = pool.ult(x, ten).unwrap();
    let not_twenty = pool.not(is_twenty).unwrap();
    let y_is_one = pool.eq(y, one).unwrap();
    let y_not_one = pool.not(y_is_one).unwrap();
    let above_nine = pool.ult(nine, x).unwrap();
    let flat = pool.or(is_twenty, below_ten).unwrap();
    let inner = pool.or(is_twenty, y_not_one).unwrap();
    let nested = pool.or(inner, below_ten).unwrap();
    let both = pool.and(above_nine, y_is_one).unwrap();
    let not_both = pool.not(both).unwrap();
    for path in [
        vec![flat, not_twenty],
        vec![nested, y_is_one, not_twenty],
        vec![not_both, y_is_one],
    ] {
        assert_eq!(
            Bounds::new(&pool, &path).upper(&pool, x),
            Some(w(9)),
            "{path:?}"
        );
    }
    assert_ne!(Bounds::new(&pool, &[flat]).upper(&pool, x), Some(w(9)));
}

/// A bound on `x / k` or `x >> k` bounds `x` by the exact preimage: `x / 10 < 5` is
/// `x <= 49`, `3 < x / 10` is `x >= 40`, `x >> 4 < 2` is `x <= 31` and `1 < x >> 8` is
/// `x >= 512`. A quotient above the largest one `x` can give leaves no `x`.
#[test]
fn a_quotient_bound_bounds_the_dividend() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let word = |pool: &mut ExprPool, v: u64| pool.word(w(v));
    let (ten, five, three, four, two, one, eight) = (
        word(&mut pool, 10),
        word(&mut pool, 5),
        word(&mut pool, 3),
        word(&mut pool, 4),
        word(&mut pool, 2),
        word(&mut pool, 1),
        word(&mut pool, 8),
    );
    let tenth = pool.bin(BinOp::Div, x, ten).unwrap();
    let below = pool.ult(tenth, five).unwrap();
    assert_eq!(Bounds::new(&pool, &[below]).upper(&pool, x), Some(w(49)));
    let above = pool.ult(three, tenth).unwrap();
    assert_eq!(Bounds::new(&pool, &[above]).lower(&pool, x), Some(w(40)));
    let sixteenth = pool.bin(BinOp::Shr, four, x).unwrap();
    let small = pool.ult(sixteenth, two).unwrap();
    assert_eq!(Bounds::new(&pool, &[small]).upper(&pool, x), Some(w(31)));
    let high = pool.bin(BinOp::Shr, eight, x).unwrap();
    let large = pool.ult(one, high).unwrap();
    assert_eq!(Bounds::new(&pool, &[large]).lower(&pool, x), Some(w(512)));
    // x / 2 is at most MAX / 2, so MAX / 2 < x / 2 holds for no x.
    let half = pool.bin(BinOp::Div, x, two).unwrap();
    let max_half = pool.word(U256::MAX / w(2));
    let past = pool.ult(max_half, half).unwrap();
    let result = check(
        &pool,
        &[],
        &Model::new(),
        past,
        Budget {
            exact: false,
            sweeps: true,
            repairs: 0,
        },
    );
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// `x % y` is `x` when every `x` is below every `y`: with `2 < x < 5` and `10 < y`, the
/// remainder is at least 3.
#[test]
fn a_dividend_below_the_divisor_is_the_remainder() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
    let (two, five, ten) = (pool.word(w(2)), pool.word(w(5)), pool.word(w(10)));
    let path = [
        pool.ult(two, x).unwrap(),
        pool.ult(x, five).unwrap(),
        pool.ult(ten, y).unwrap(),
    ];
    let remainder = pool.bin(BinOp::Mod, x, y).unwrap();
    assert_eq!(
        Bounds::new(&pool, &path).lower(&pool, remainder),
        Some(w(3))
    );
}

/// `x != k` removes `k` when it is an end of `x`'s range, repeatedly: `x < 10` with
/// `x != 0` gives `1 <= x`, and with `x != 1` too, `2 <= x`. A value inside the range stays,
/// and excluding the only value left leaves no `x`.
#[test]
fn an_excluded_end_narrows_the_range() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let word = |pool: &mut ExprPool, v: u64| pool.word(w(v));
    let differs = |pool: &mut ExprPool, v: u64| {
        let k = pool.word(w(v));
        let same = pool.eq(x, k).unwrap();
        pool.not(same).unwrap()
    };
    let ten = word(&mut pool, 10);
    let below_ten = pool.ult(x, ten).unwrap();
    let (not_zero, not_one, not_five, not_nine) = (
        differs(&mut pool, 0),
        differs(&mut pool, 1),
        differs(&mut pool, 5),
        differs(&mut pool, 9),
    );
    assert_eq!(
        Bounds::new(&pool, &[below_ten, not_zero]).lower(&pool, x),
        Some(w(1))
    );
    // Listed so that the first exclusion is read before the end reaches it.
    let mut bounds = Bounds::new(&pool, &[not_one, not_zero, below_ten, not_nine]);
    assert_eq!(bounds.lower(&pool, x), Some(w(2)));
    assert_eq!(bounds.upper(&pool, x), Some(w(8)));
    let mut inside = Bounds::new(&pool, &[below_ten, not_five]);
    assert_eq!(inside.lower(&pool, x), Some(w(0)));
    assert_eq!(inside.upper(&pool, x), Some(w(9)));
    let (four, six) = (word(&mut pool, 4), word(&mut pool, 6));
    let only_five = [
        pool.ult(four, x).unwrap(),
        pool.ult(x, six).unwrap(),
        not_five,
    ];
    assert_eq!(Bounds::new(&pool, &only_five).lower(&pool, x), None);
    let (&cond, path) = only_five.split_last().unwrap();
    let answer = check(&pool, path, &Model::new(), cond, Budget::default());
    assert!(matches!(answer, Feasibility::Infeasible), "{answer:?}");
}

/// An ordering bounds both sides: `5 < a` and `a < b` give `7 <= b`, as `b < 10` with
/// `a < b` gives `a <= 8`.
#[test]
fn an_ordering_raises_the_greater_sides_lower_bound() {
    let mut pool = ExprPool::new();
    let [a, b, _] = inputs(&mut pool);
    let (five, ten) = (pool.word(w(5)), pool.word(w(10)));
    let path = [
        pool.ult(five, a).unwrap(),
        pool.ult(a, b).unwrap(),
        pool.ult(b, ten).unwrap(),
    ];
    let mut bounds = Bounds::new(&pool, &path);
    assert_eq!(bounds.lower(&pool, b), Some(w(7)));
    assert_eq!(bounds.upper(&pool, a), Some(w(8)));
    // The non-strict order `b <= a` (from `!(a < b)`) raises `a` to `b`'s lower bound.
    let a_below_b = pool.ult(a, b).unwrap();
    let path = [pool.ult(five, b).unwrap(), pool.not(a_below_b).unwrap()];
    assert_eq!(Bounds::new(&pool, &path).lower(&pool, a), Some(w(6)));
}

/// Echidna PR 1649 drops a signed range with a negative end (`-100 <= x <= 100` for an
/// `int`). On 8 bits its values are `[0, 100]` and `[0x9c, 0xff]`: both pieces are kept,
/// and a comparison the hull leaves open is decided piece by piece.
#[test]
fn a_signed_range_keeps_both_pieces() {
    let mut pool = ExprPool::new();
    let width = Width::new(8).unwrap();
    let x = pool.var("x", Sort::BitVec(width)).unwrap();
    let byte = |pool: &mut ExprPool, v: u64| pool.bv_const(w(v), width).unwrap();
    let (minus_101, hundred_one) = (byte(&mut pool, 0x9b), byte(&mut pool, 101));
    let path = [
        pool.slt(minus_101, x).unwrap(),
        pool.slt(x, hundred_one).unwrap(),
    ];
    let mut bounds = Bounds::new(&pool, &path);
    let pieces: Vec<(U256, U256)> = bounds
        .pieces(&pool, x)
        .unwrap()
        .iter()
        .map(|abs| (abs.lo(), abs.hi()))
        .collect();
    assert_eq!(pieces, [(w(0), w(100)), (w(0x9c), w(0xff))]);
    for (value, inside) in [(0x80, false), (0x70, false), (0x65, false), (0x9b, false)] {
        let k = byte(&mut pool, value);
        let same = pool.eq(x, k).unwrap();
        assert_eq!(bounds.truth(&pool, same), Some(inside), "x == {value:#x}");
    }
    for value in [0x00, 0x64, 0x9c, 0xff] {
        let k = byte(&mut pool, value);
        let same = pool.eq(x, k).unwrap();
        assert_eq!(bounds.truth(&pool, same), None, "x == {value:#x}");
    }
}

/// Echidna PR 1649 reads `x + 100 < 0x99` over integers as `x <= 52` and loses the values
/// where the sum wraps. On 8 bits they are `[156, 255]`, kept as a second piece.
#[test]
fn a_wrapping_sum_keeps_the_wrapped_values() {
    let mut pool = ExprPool::new();
    let width = Width::new(8).unwrap();
    let x = pool.var("x", Sort::BitVec(width)).unwrap();
    let (hundred, limit) = (
        pool.bv_const(w(100), width).unwrap(),
        pool.bv_const(w(0x99), width).unwrap(),
    );
    let sum = pool.bin(BinOp::Add, x, hundred).unwrap();
    let below = pool.ult(sum, limit).unwrap();
    let mut bounds = Bounds::new(&pool, &[below]);
    let pieces: Vec<(U256, U256)> = bounds
        .pieces(&pool, x)
        .unwrap()
        .iter()
        .map(|abs| (abs.lo(), abs.hi()))
        .collect();
    assert_eq!(pieces, [(w(0), w(52)), (w(156), w(255))]);
    let middle = pool.bv_const(w(100), width).unwrap();
    let same = pool.eq(x, middle).unwrap();
    assert_eq!(bounds.truth(&pool, same), Some(false));
    let wrapped = pool.bv_const(w(255), width).unwrap();
    let same = pool.eq(x, wrapped).unwrap();
    assert_eq!(bounds.truth(&pool, same), None);
}

/// A literal over a variable or a shifted or flipped one: unsigned, signed, or an equality,
/// with a constant on either side, maybe negated.
fn literal() -> impl Strategy<Value = ((usize, u8, u64), u8, u64, bool, bool)> {
    (term(), 0u8..3, 0u64..16, any::<bool>(), any::<bool>())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Signed and unsigned comparisons and disequalities, through wrapping terms: every
    /// allowed value of each variable lies in one of its pieces, and every comparison of a
    /// variable with a constant that the bounds decide has that value under every
    /// assignment the path allows.
    #[test]
    fn pieces_and_decisions_hold_for_every_allowed_value(
        path in prop::collection::vec(literal(), 1..5)
    ) {
        let mut pool = ExprPool::new();
        let width = Width::new(BITS).unwrap();
        let vars: Vec<ExprId> = ["a", "b", "c"]
            .iter()
            .map(|name| pool.var(name, Sort::BitVec(width)).unwrap())
            .collect();
        let mut conjuncts = Vec::new();
        for (side, kind, k, const_right, holds) in path {
            let t = build_term(&mut pool, &vars, side);
            let k = pool.bv_const(w(k), width).unwrap();
            let (x, y) = if const_right { (t, k) } else { (k, t) };
            let lit = match kind {
                0 => pool.ult(x, y),
                1 => pool.slt(x, y),
                _ => pool.eq(x, y),
            }
            .unwrap();
            conjuncts.push(if holds { lit } else { pool.not(lit).unwrap() });
        }
        let mut bounds = Bounds::new(&pool, &conjuncts);
        let pieces: Vec<Option<Vec<ouroboros_branch::Abs>>> = vars
            .iter()
            .map(|&v| bounds.pieces(&pool, v).map(|p| p.to_vec()))
            .collect();
        let mut probes = Vec::new();
        for &var in &vars {
            for k in 0..16u64 {
                let k = pool.bv_const(w(k), width).unwrap();
                for probe in [pool.eq(var, k), pool.ult(var, k), pool.slt(var, k)] {
                    let probe = probe.unwrap();
                    if let Some(truth) = bounds.truth(&pool, probe) {
                        probes.push((probe, truth));
                    }
                }
            }
        }
        let size = 1u64 << BITS;
        for code in 0..size * size * size {
            let values = [code % size, code / size % size, code / size / size];
            let mut model = Model::default();
            for (&var, &value) in vars.iter().zip(&values) {
                let Node::Var(id) = *pool.node(var) else {
                    panic!("a variable");
                };
                model.assign(&pool, id, Value::Bv { value: w(value), width }).unwrap();
            }
            if !conjuncts.iter().all(|&c| eval(&pool, &model, c) == Value::Bool(true)) {
                continue;
            }
            for (var, &value) in values.iter().enumerate() {
                if let Some(pieces) = &pieces[var] {
                    prop_assert!(
                        pieces.iter().any(|abs| abs.contains(w(value))),
                        "var {var} = {value} outside {pieces:?}"
                    );
                }
            }
            for &(probe, truth) in &probes {
                prop_assert_eq!(eval(&pool, &model, probe), Value::Bool(truth), "{:?}", probe);
            }
        }
    }
}

/// solc's cleanup check on a `uint8` argument, `x == x & 0xff`, holds only when the high
/// bits are clear, so it bounds the full word (design item 6, input-domains-design.md).
#[test]
fn a_cleanup_check_bounds_the_argument_by_its_mask() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let mask = pool.word(w(0xff));
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    let clean = pool.eq(x, masked).unwrap();
    let mut bounds = Bounds::new(&pool, &[clean]);
    assert_eq!(bounds.upper(&pool, x), Some(w(0xff)));
    let abs = bounds.abs(&pool, x).unwrap();
    assert_eq!(abs.hi(), w(0xff));
}

/// The ranges `bounds` gives the 8-bit `x`, as `(lo, hi)` pairs.
fn ranges_of(bounds: &mut Bounds, pool: &ExprPool, x: ExprId) -> Vec<(U256, U256)> {
    bounds
        .pieces(pool, x)
        .unwrap()
        .iter()
        .map(|piece| (piece.lo(), piece.hi()))
        .collect()
}

/// An 8-bit argument and its word, as calldata gives it.
fn byte_argument(pool: &mut ExprPool) -> (ExprId, ExprId) {
    let x = pool.var("x", Sort::BitVec(Width::new(8).unwrap())).unwrap();
    let word = pool.zero_extend(248, x).unwrap();
    (x, word)
}

/// `word != 77` leaves the byte under it two ranges, one each side.
#[test]
fn a_value_left_out_inside_the_range_splits_it() {
    let mut pool = ExprPool::new();
    let (x, word) = byte_argument(&mut pool);
    let value = pool.word(w(77));
    let equal = pool.eq(word, value).unwrap();
    let differs = pool.not(equal).unwrap();
    let mut bounds = Bounds::new(&pool, &[differs]);
    assert_eq!(
        ranges_of(&mut bounds, &pool, x),
        [(w(0), w(76)), (w(78), w(255))]
    );
}

/// `-5 <= signextend(0, word) < 7`, an `int8` argument's range, is two ranges of its byte.
#[test]
fn a_signed_range_on_the_cleaned_word_is_two_ranges_of_the_byte() {
    let mut pool = ExprPool::new();
    let (x, word) = byte_argument(&mut pool);
    let zero = pool.word(w(0));
    let signed = pool.bin(BinOp::SignExtend, zero, word).unwrap();
    let minus_five = pool.word(U256::from(5u8).wrapping_neg());
    let seven = pool.word(w(7));
    let below = pool.slt(signed, minus_five).unwrap();
    let at_least = pool.not(below).unwrap();
    let under = pool.slt(signed, seven).unwrap();
    let mut bounds = Bounds::new(&pool, &[at_least, under]);
    assert_eq!(
        ranges_of(&mut bounds, &pool, x),
        [(w(0), w(6)), (w(251), w(255))]
    );
}

/// `(word + 100) & 0xff < 50`, an unchecked `uint8` sum, is the byte's values that wrap past
/// 255 to below 50.
#[test]
fn a_range_of_a_narrow_sum_is_taken_back_to_the_byte() {
    let mut pool = ExprPool::new();
    let (x, word) = byte_argument(&mut pool);
    let hundred = pool.word(w(100));
    let sum = pool.bin(BinOp::Add, word, hundred).unwrap();
    let mask = pool.word(w(0xff));
    let low = pool.bin(BinOp::And, mask, sum).unwrap();
    let fifty = pool.word(w(50));
    let under = pool.ult(low, fifty).unwrap();
    let mut bounds = Bounds::new(&pool, &[under]);
    assert_eq!(ranges_of(&mut bounds, &pool, x), [(w(156), w(205))]);
    // Moved by 50 under 100, the byte's values wrap from 255 to 0: two ranges.
    let mut pool = ExprPool::new();
    let (x, word) = byte_argument(&mut pool);
    let fifty = pool.word(w(50));
    let sum = pool.bin(BinOp::Add, word, fifty).unwrap();
    let mask = pool.word(w(0xff));
    let low = pool.bin(BinOp::And, sum, mask).unwrap();
    let hundred = pool.word(w(100));
    let under = pool.ult(low, hundred).unwrap();
    let mut bounds = Bounds::new(&pool, &[under]);
    assert_eq!(
        ranges_of(&mut bounds, &pool, x),
        [(w(0), w(49)), (w(206), w(255))]
    );
}

/// `word & 0x0f == 5` sets the byte's low four bits.
#[test]
fn bits_known_of_the_word_are_known_of_the_byte() {
    let mut pool = ExprPool::new();
    let (x, word) = byte_argument(&mut pool);
    let mask = pool.word(w(0x0f));
    let low = pool.bin(BinOp::And, word, mask).unwrap();
    let five = pool.word(w(5));
    let equal = pool.eq(low, five).unwrap();
    let mut bounds = Bounds::new(&pool, &[equal]);
    let abs = bounds.abs(&pool, x).unwrap();
    assert_eq!((abs.ones(), abs.zeros()), (w(0x05), w(0x0a)));
    assert_eq!((abs.lo(), abs.hi()), (w(5), w(245)));
}
