//! The printer's encodings, checked by Bitwuzla against `ouroboros_expr::evm`, and the
//! runner's models, checked by evaluating the query under them. Needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]
#![allow(
    clippy::many_single_char_names,
    reason = "short names mirror the algebra under test"
)]

use std::io::Write;

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Value, Width, eval, evm};
use ouroboros_smt::{
    PrintError, Solver, SolverError, Verdict, print, print_bounded, print_conjuncts, print_named,
};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);
const BYTE: Sort = Sort::BitVec(Width::BYTE);
const MEM: Sort = Sort::Array {
    index: Width::WORD,
    value: Width::BYTE,
};

const BINOPS: [BinOp; 16] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
    BinOp::Div,
    BinOp::SDiv,
    BinOp::Mod,
    BinOp::SMod,
    BinOp::Exp,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::Sar,
    BinOp::Byte,
    BinOp::SignExtend,
];

fn w(x: u64) -> U256 {
    U256::from(x)
}

fn solve(pool: &ExprPool, assertion: ExprId) -> Verdict {
    let script = print(pool, assertion).unwrap();
    Solver::default().check(pool, &script).unwrap()
}

/// Sat, and the model makes the assertion true under our own evaluator.
fn assert_sat_and_replays(pool: &ExprPool, assertion: ExprId) {
    match solve(pool, assertion) {
        Verdict::Sat(model) => assert_eq!(eval(pool, &model, assertion), Value::Bool(true)),
        verdict @ (Verdict::SatAbstracted(_) | Verdict::Unsat | Verdict::Unknown { reason: _ }) => {
            panic!("expected sat, got {verdict:?}")
        }
    }
}

fn is_unsat(pool: &ExprPool, assertion: ExprId) -> bool {
    match solve(pool, assertion) {
        Verdict::Unsat => true,
        Verdict::Sat(_) | Verdict::SatAbstracted(_) | Verdict::Unknown { reason: _ } => false,
    }
}

/// Whether Bitwuzla finds the full-width text Yices gets for `assertion` unsat.
fn wide_is_unsat(pool: &ExprPool, assertion: ExprId) -> bool {
    let script = print(pool, assertion).unwrap();
    let text = script.wide_text().unwrap_or_else(|| script.text());
    let mut bitwuzla = std::process::Command::new("bitwuzla")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    bitwuzla
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    let output = bitwuzla.wait_with_output().unwrap();
    String::from_utf8(output.stdout).unwrap().trim() == "unsat"
}

/// Words weighted toward the edges where EVM semantics differ from naive arithmetic.
fn word() -> impl Strategy<Value = U256> {
    let min = U256::from(1u8) << 255;
    prop_oneof![
        prop::sample::select(vec![
            U256::ZERO,
            w(1),
            w(2),
            w(31),
            w(32),
            w(255),
            w(256),
            U256::MAX,
            U256::MAX - w(1),
            min,
            min - w(1),
        ]),
        (0u16..300).prop_map(U256::from),
        any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ]
}

/// One encoded operation and the constant `evm::*` says it must equal.
struct Check {
    name: String,
    expr: ExprId,
    expected: ExprId,
}

fn checks(
    pool: &mut ExprPool,
    a: U256,
    b: U256,
    n: U256,
    slice: (u16, u16),
) -> (ExprId, Vec<Check>) {
    let byte = |v: U256| v & w(0xff);
    let (a8, b8) = (byte(a), byte(b));
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let x8 = pool.var("x8", BYTE).unwrap();
    let y8 = pool.var("y8", BYTE).unwrap();
    let mut checks = Vec::new();
    let mut check = |name: String, expr: ExprId, expected: ExprId| {
        checks.push(Check {
            name,
            expr,
            expected,
        });
    };
    for op in BINOPS {
        if op == BinOp::Exp {
            continue;
        }
        let expr = pool.bin(op, x, y).unwrap();
        let expected = pool.word(evm::bin(op, a, b, Width::WORD));
        check(format!("{op:?}"), expr, expected);
    }
    let expr = pool.addmod(x, y, z).unwrap();
    let expected = pool.word(evm::addmod(a, b, n));
    check("AddMod".into(), expr, expected);
    let expr = pool.mulmod(x, y, z).unwrap();
    let expected = pool.word(evm::mulmod(a, b, n));
    check("MulMod".into(), expr, expected);
    let expr = pool.mul_high(x, y).unwrap();
    let expected = pool.word(evm::mul_high(a, b));
    check("MulHigh".into(), expr, expected);
    let high = pool.mul_high(x, y).unwrap();
    let zero = pool.word(U256::ZERO);
    let expr = pool.eq(high, zero).unwrap();
    let expected = pool.bool_const(evm::mul_high(a, b).is_zero());
    check("MulHigh == 0".into(), expr, expected);
    let expr = pool.eq(zero, high).unwrap();
    check("0 == MulHigh".into(), expr, expected);
    let expr = pool.eq(high, x).unwrap();
    let expected = pool.bool_const(evm::mul_high(a, b) == a);
    check("MulHigh == x".into(), expr, expected);
    let expr = pool.mul_div(x, y, z).unwrap();
    let expected = pool.word(evm::mul_div(a, b, n));
    check("MulDiv".into(), expr, expected);
    let expr = pool.clz(x).unwrap();
    let expected = pool.word(evm::clz(a));
    check("Clz".into(), expr, expected);
    let expr = pool.bv_not(x).unwrap();
    let expected = pool.word(evm::not(a, Width::WORD));
    check("Not".into(), expr, expected);
    let expr = pool.ult(x, y).unwrap();
    let expected = pool.bool_const(evm::ult(a, b));
    check("Ult".into(), expr, expected);
    let expr = pool.slt(x, y).unwrap();
    let expected = pool.bool_const(evm::slt(a, b, Width::WORD));
    check("Slt".into(), expr, expected);
    for op in [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
    ] {
        let expr = pool.bin(op, x8, y8).unwrap();
        let expected = pool
            .bv_const(evm::bin(op, a8, b8, Width::BYTE), Width::BYTE)
            .unwrap();
        check(format!("{op:?}/8"), expr, expected);
    }
    let expr = pool.bv_not(x8).unwrap();
    let expected = pool
        .bv_const(evm::not(a8, Width::BYTE), Width::BYTE)
        .unwrap();
    check("Not/8".into(), expr, expected);
    let expr = pool.ult(x8, y8).unwrap();
    let expected = pool.bool_const(evm::ult(a8, b8));
    check("Ult/8".into(), expr, expected);
    let expr = pool.slt(x8, y8).unwrap();
    let expected = pool.bool_const(evm::slt(a8, b8, Width::BYTE));
    check("Slt/8".into(), expr, expected);
    let (hi, lo) = slice;
    let expr = pool.extract(hi, lo, x).unwrap();
    let width = Width::new(hi - lo + 1).unwrap();
    let expected = pool.bv_const(evm::extract(a, hi, lo), width).unwrap();
    check(format!("Extract[{hi}:{lo}]"), expr, expected);
    let expr = pool.concat(x8, y8).unwrap();
    let expected = pool
        .bv_const(evm::concat(a8, b8, Width::BYTE), Width::new(16).unwrap())
        .unwrap();
    check("Concat".into(), expr, expected);
    let expr = pool.zero_extend(8, x8).unwrap();
    let expected = pool.bv_const(a8, Width::new(16).unwrap()).unwrap();
    check("ZeroExtend".into(), expr, expected);

    let mut pins = pool.bool_const(true);
    for (var, value, width) in [
        (x, a, Width::WORD),
        (y, b, Width::WORD),
        (z, n, Width::WORD),
        (x8, a8, Width::BYTE),
        (y8, b8, Width::BYTE),
    ] {
        let value = pool.bv_const(value, width).unwrap();
        let pin = pool.eq(var, value).unwrap();
        pins = pool.and(pins, pin).unwrap();
    }
    (pins, checks)
}

fn differs(pool: &mut ExprPool, check: &Check) -> ExprId {
    let same = pool.eq(check.expr, check.expected).unwrap();
    pool.not(same).unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    /// With the inputs pinned, no encoded operation can differ from `evm::*`.
    #[test]
    fn encodings_match_evm(
        a in word(),
        b in word(),
        n in word(),
        slice in (0u16..256, 0u16..256).prop_map(|(p, q)| (p.max(q), p.min(q))),
    ) {
        let mut pool = ExprPool::new();
        let (pins, checks) = checks(&mut pool, a, b, n, slice);
        let mut any_differs = pool.bool_const(false);
        for check in &checks {
            let differs = differs(&mut pool, check);
            any_differs = pool.or(any_differs, differs).unwrap();
        }
        let query = pool.and(pins, any_differs).unwrap();
        if !is_unsat(&pool, query) {
            let mut wrong = Vec::new();
            for check in &checks {
                let differs = differs(&mut pool, check);
                let query = pool.and(pins, differs).unwrap();
                if !is_unsat(&pool, query) {
                    wrong.push(check.name.clone());
                }
            }
            prop_assert!(false, "encodings differ from evm::* for {wrong:?}");
        }
    }

    /// A model for `op(x, y) = c` makes the query true when we evaluate it.
    #[test]
    fn models_replay(
        op in prop::sample::select(BINOPS.iter().copied().filter(|&op| op != BinOp::Exp).collect::<Vec<_>>()),
        a in word(),
        b in word(),
    ) {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let y = pool.var("y", WORD).unwrap();
        let expr = pool.bin(op, x, y).unwrap();
        let c = pool.word(evm::bin(op, a, b, Width::WORD));
        let query = pool.eq(expr, c).unwrap();
        assert_sat_and_replays(&pool, query);
    }
}

/// The low `bits` bits set.
fn mask(bits: u16) -> U256 {
    if bits >= 256 {
        U256::MAX
    } else {
        (U256::from(1u8) << bits) - w(1)
    }
}

/// Multiplications, divisions and remainders of operands bounded by masks of `bits` and
/// by a shift, with the inputs pinned, so that the narrow encodings run at many widths,
/// at the edges of their bounds, and where products are too wide to narrow.
fn bounded_checks(
    pool: &mut ExprPool,
    (a, b, c): (U256, U256, U256),
    (i, j, k): (u16, u16, u16),
) -> (ExprId, Vec<Check>) {
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let mut masked = |var: ExprId, bits: u16| {
        let mask = pool.word(mask(bits));
        pool.bin(BinOp::And, var, mask).unwrap()
    };
    let (xm, ym, zm) = (masked(x, i), masked(y, j), masked(z, k));
    let shift = pool.word(U256::from(256 - k));
    let zs = pool.bin(BinOp::Shr, shift, z).unwrap();
    let (am, bm, cm) = (a & mask(i), b & mask(j), c & mask(k));
    let cs = c >> usize::from(256 - k);
    let op = |op: BinOp, p: U256, q: U256| evm::bin(op, p, q, Width::WORD);
    let constant = pool.word(c);
    let mut checks = Vec::new();
    let mut check = |pool: &mut ExprPool, name: &str, expr: ExprId, value: U256| {
        let expected = pool.word(value);
        checks.push(Check {
            name: name.into(),
            expr,
            expected,
        });
    };
    let xy = pool.bin(BinOp::Mul, xm, ym).unwrap();
    check(pool, "xm*ym", xy, op(BinOp::Mul, am, bm));
    let xyz = pool.bin(BinOp::Mul, xy, zm).unwrap();
    check(
        pool,
        "xm*ym*zm",
        xyz,
        op(BinOp::Mul, op(BinOp::Mul, am, bm), cm),
    );
    let xc = pool.bin(BinOp::Mul, xm, constant).unwrap();
    check(pool, "xm*c", xc, op(BinOp::Mul, am, c));
    let xs = pool.bin(BinOp::Mul, xm, zs).unwrap();
    check(pool, "xm*(z>>)", xs, op(BinOp::Mul, am, cs));
    for (div, name) in [(BinOp::Div, "div"), (BinOp::Mod, "mod")] {
        let e = pool.bin(div, xm, y).unwrap();
        check(pool, &format!("xm {name} y"), e, op(div, am, b));
        let e = pool.bin(div, xm, ym).unwrap();
        check(pool, &format!("xm {name} ym"), e, op(div, am, bm));
        let e = pool.bin(div, xy, zm).unwrap();
        check(
            pool,
            &format!("xm*ym {name} zm"),
            e,
            op(div, op(BinOp::Mul, am, bm), cm),
        );
        let e = pool.bin(div, zs, xm).unwrap();
        check(pool, &format!("(z>>) {name} xm"), e, op(div, cs, am));
    }
    let mut pins = pool.bool_const(true);
    for (var, value) in [(x, a), (y, b), (z, c)] {
        let value = pool.word(value);
        let pin = pool.eq(var, value).unwrap();
        pins = pool.and(pins, pin).unwrap();
    }
    (pins, checks)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    /// With the inputs pinned, no multiplication, division or remainder of bounded
    /// operands can differ from `evm::*`, narrowed or at the full width Yices gets.
    #[test]
    fn narrow_encodings_match_evm(
        a in word(),
        b in word(),
        c in word(),
        i in 1u16..=256,
        j in 1u16..=256,
        k in 1u16..=256,
    ) {
        let mut pool = ExprPool::new();
        let (pins, checks) = bounded_checks(&mut pool, (a, b, c), (i, j, k));
        let mut wrong = Vec::new();
        for check in &checks {
            let differs = differs(&mut pool, check);
            let query = pool.and(pins, differs).unwrap();
            if !is_unsat(&pool, query) {
                wrong.push(format!("narrow {}", check.name));
            }
            if !wide_is_unsat(&pool, query) {
                wrong.push(format!("wide {}", check.name));
            }
        }
        prop_assert!(wrong.is_empty(), "encodings differ from evm::* for {wrong:?}");
    }

    /// A model for a product of bounded operands equal to a product they can reach
    /// replays under our evaluator: the narrow multiplier finds only real factorings.
    /// Operands of at most 24 bits keep the factoring easy: at 128 bits a case took Bitwuzla
    /// minutes.
    #[test]
    fn narrow_products_replay(a in word(), b in word(), i in 1u16..=24, j in 1u16..=24) {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let y = pool.var("y", WORD).unwrap();
        let (mx, my) = (pool.word(mask(i)), pool.word(mask(j)));
        let xm = pool.bin(BinOp::And, x, mx).unwrap();
        let ym = pool.bin(BinOp::And, y, my).unwrap();
        let product = pool.bin(BinOp::Mul, xm, ym).unwrap();
        let c = pool.word(evm::bin(BinOp::Mul, a & mask(i), b & mask(j), Width::WORD));
        let query = pool.eq(product, c).unwrap();
        assert_sat_and_replays(&pool, query);
    }
}

#[test]
fn bounded_products_and_quotients_print_narrow() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let byte = pool.word(w(0xff));
    let xm = pool.bin(BinOp::And, x, byte).unwrap();
    let ym = pool.bin(BinOp::And, y, byte).unwrap();
    let product = pool.bin(BinOp::Mul, xm, ym).unwrap();
    let quotient = pool.bin(BinOp::Div, xm, y).unwrap();
    let remainder = pool.bin(BinOp::Mod, xm, y).unwrap();
    let wide = pool.bin(BinOp::Mul, x, y).unwrap();
    let mut query = pool.bool_const(true);
    for term in [product, quotient, remainder, wide] {
        let zero = pool.word(U256::ZERO);
        let nonzero = pool.ult(zero, term).unwrap();
        query = pool.and(query, nonzero).unwrap();
    }
    let script = print(&pool, query).unwrap();
    let text = script.text();
    // 255 * 255 needs 16 bits; a byte dividend, 8.
    assert!(
        text.contains("((_ zero_extend 240) (bvmul ((_ extract 15 0)"),
        "{text}"
    );
    assert!(
        text.contains("((_ zero_extend 248) (ite (= ((_ extract 7 0)"),
        "{text}"
    );
    assert!(text.contains("(bvudiv ((_ extract 7 0)"), "{text}");
    assert!(text.contains("(bvurem ((_ extract 7 0)"), "{text}");
    assert!(text.contains("(bvmul v0 v1)"), "{text}");
    let wide = script.wide_text().unwrap();
    assert!(!wide.contains("zero_extend"), "{wide}");
    assert!(wide.contains("(bvudiv e"), "{wide}");
    assert!(wide.contains("(bvurem e"), "{wide}");
    assert_eq!(wide.matches("(bvmul e").count(), 1, "{wide}");
    assert!(wide.contains("(bvmul v0 v1)"), "{wide}");
}

/// `x * x * x * x == 0` bounds the product by 0, which narrows it to one bit, where any
/// even `x` makes it 0: a narrowed model need not satisfy the query, and the full-width
/// text answers instead of the run stopping on it.
#[test]
fn a_model_that_breaks_a_path_bound_is_solved_again_at_full_width() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(x, zero).unwrap();
    let nonzero = pool.not(is_zero).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let fourth = pool.bin(BinOp::Mul, square, square).unwrap();
    let vanishes = pool.eq(fourth, zero).unwrap();
    let query = pool.and(nonzero, vanishes).unwrap();
    let script =
        print_bounded(&pool, query, &mut |id| (id == fourth).then_some(U256::ZERO)).unwrap();
    assert!(script.wide_text().is_some(), "{}", script.text());
    let Verdict::Sat(model) = Solver::default().check(&pool, &script).unwrap() else {
        panic!("x = 2^64 satisfies the query");
    };
    assert_eq!(eval(&pool, &model, query), Value::Bool(true));
}

/// Bitwuzla's answer to `text`: `sat`, `unsat` or `unknown`.
fn bitwuzla_answer(text: &str) -> String {
    let mut bitwuzla = std::process::Command::new("bitwuzla")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    bitwuzla
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    let output = bitwuzla.wait_with_output().unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    stdout.lines().next().unwrap_or_default().to_owned()
}

#[test]
fn products_and_quotients_of_two_unknowns_are_abstracted() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let three = pool.word(w(3));
    let mut terms = vec![pool.bin(BinOp::Mul, x, three).unwrap()];
    for op in [BinOp::Mul, BinOp::Div, BinOp::Mod, BinOp::SDiv, BinOp::SMod] {
        terms.push(pool.bin(op, x, y).unwrap());
    }
    let mut query = pool.bool_const(true);
    for term in terms {
        let zero = pool.eq(term, x).unwrap();
        query = pool.and(query, zero).unwrap();
    }
    let script = print(&pool, query).unwrap();
    let text = script.abstracted_text().unwrap();
    for op in ["bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem"] {
        let declared =
            format!("(declare-fun ouro_{op}_256 ((_ BitVec 256) (_ BitVec 256)) (_ BitVec 256))");
        assert!(text.contains(&declared), "{text}");
        assert!(text.contains(&format!("(ouro_{op}_256 v0 v1)")), "{text}");
        assert!(!text.contains(&format!("({op} v0 v1)")), "{text}");
    }
    assert!(
        text.contains("(bvmul v0 "),
        "a product by a constant stays: {text}"
    );
    assert!(script.text().contains("(bvmul v0 v1)"), "{}", script.text());
}

#[test]
fn a_query_without_products_of_unknowns_has_no_abstraction() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let three = pool.word(w(3));
    let product = pool.bin(BinOp::Mul, x, three).unwrap();
    let same = pool.eq(product, y).unwrap();
    let script = print(&pool, same).unwrap();
    assert_eq!(script.abstracted_text(), None, "{}", script.text());
}

/// A narrowed product is abstracted at the width it is printed at.
#[test]
fn a_narrowed_product_is_abstracted_at_its_narrow_width() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let small = pool.word(w(200));
    let below = pool.ult(product, small).unwrap();
    let script = print_bounded(&pool, below, &mut |id| (id == product).then_some(w(199))).unwrap();
    let text = script.abstracted_text().unwrap();
    assert!(
        text.contains("(declare-fun ouro_bvmul_8 ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))"),
        "{text}"
    );
}

/// `x * x == 2` has no solution (2 is no square modulo 2^256), but with the product
/// uninterpreted any `x` has one. Its model fails the real query, which then answers.
#[test]
fn an_abstraction_model_that_fails_the_real_query_falls_back_to_it() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let two = pool.word(w(2));
    let query = pool.eq(square, two).unwrap();
    let script = print(&pool, query).unwrap();
    assert_eq!(bitwuzla_answer(script.abstracted_text().unwrap()), "sat");
    let checked = Solver::default().check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert!(!checked.abstracted);
}

#[test]
fn the_abstraction_decides_unsat_and_models_that_hold() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let five = pool.word(w(5));
    let six = pool.word(w(6));
    let is_five = pool.eq(product, five).unwrap();
    let is_six = pool.eq(product, six).unwrap();
    let both = pool.and(is_five, is_six).unwrap();
    let script = print(&pool, both).unwrap();
    let checked = Solver::default().check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert!(checked.abstracted);

    let two = pool.word(w(2));
    let three = pool.word(w(3));
    let x_two = pool.eq(x, two).unwrap();
    let y_three = pool.eq(y, three).unwrap();
    let pinned = pool.and(x_two, y_three).unwrap();
    let query = pool.and(pinned, is_six).unwrap();
    let script = print(&pool, query).unwrap();
    let checked = Solver::default().check_by(&pool, &script).unwrap();
    let Verdict::Sat(model) = &checked.verdict else {
        panic!("x = 2, y = 3 satisfies the query: {checked:?}");
    };
    assert_eq!(eval(&pool, model, query), Value::Bool(true));
    assert!(checked.abstracted);
}

/// `amount * weight / 1e6` with a 128-bit amount and a 32-bit weight, as Drips' `split`
/// computes a receiver's share.
fn share(pool: &mut ExprPool, amount: ExprId, weight: ExprId) -> (ExprId, ExprId, ExprId) {
    let amount_mask = pool.word(U256::MAX >> 128usize);
    let weight_mask = pool.word(w(u64::from(u32::MAX)));
    let amount = pool.bin(BinOp::And, amount, amount_mask).unwrap();
    let weight = pool.bin(BinOp::And, weight, weight_mask).unwrap();
    let product = pool.bin(BinOp::Mul, amount, weight).unwrap();
    let total = pool.word(w(1_000_000));
    let share = pool.bin(BinOp::Div, product, total).unwrap();
    (amount, weight, share)
}

#[test]
fn a_share_of_a_product_that_cannot_wrap_is_at_most_the_amount() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (amount, weight, share) = share(&mut pool, x, y);
    let total = pool.word(w(1_000_000));
    let over = pool.ult(total, weight).unwrap();
    let capped = pool.not(over).unwrap();
    let exceeds = pool.ult(amount, share).unwrap();
    let query = pool.and(capped, exceeds).unwrap();
    let script = print(&pool, query).unwrap();
    let lemma = format!(
        "(assert (=> (bvule e{} (_ bv1000000 256)) (bvule e{} e{})))",
        weight.index(),
        share.index(),
        amount.index()
    );
    assert!(script.text().contains(&lemma), "{}", script.text());
    assert!(script.wide_text().unwrap().contains(&lemma));
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Unsat
    ));
}

/// A depositor's gain, `1e18 * seized / total` per unit times their deposit, can't exceed
/// what was seized while the deposit is at most the total: the share of a quotient's lemma
/// says so, which no solver finds through the division circuit.
#[test]
fn a_part_of_a_quotient_is_at_most_its_dividend() {
    let mut pool = ExprPool::new();
    let mask = pool.word(U256::MAX >> 176usize);
    let [seized, total, deposit] = ["seized", "total", "deposit"].map(|name| {
        let var = pool.var(name, WORD).unwrap();
        pool.bin(BinOp::And, var, mask).unwrap()
    });
    let scale = pool.word(w(1_000_000_000_000_000_000));
    let scaled = pool.bin(BinOp::Mul, scale, seized).unwrap();
    let per_unit = pool.bin(BinOp::Div, scaled, total).unwrap();
    let gain = pool.bin(BinOp::Mul, per_unit, deposit).unwrap();
    let over = pool.ult(total, deposit).unwrap();
    let within = pool.not(over).unwrap();
    let exceeds = pool.ult(scaled, gain).unwrap();
    let query = pool.and(within, exceeds).unwrap();
    let script = print(&pool, query).unwrap();
    let lemma = format!(
        "(assert (=> (bvule e{} e{}) (bvule e{} e{})))",
        deposit.index(),
        total.index(),
        gain.index(),
        scaled.index()
    );
    assert!(script.text().contains(&lemma), "{}", script.text());
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Unsat
    ));
}

/// Bounds on the product alone don't rule out a wrap: a wrapped product can be small.
#[test]
fn a_product_that_can_wrap_gets_no_share_lemma() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let total = pool.word(w(1_000_000));
    let share = pool.bin(BinOp::Div, product, total).unwrap();
    let exceeds = pool.ult(y, share).unwrap();
    for script in [
        print(&pool, exceeds).unwrap(),
        print_bounded(&pool, exceeds, &mut |id| (id == product).then_some(w(5))).unwrap(),
    ] {
        assert!(!script.text().contains("(assert (=>"), "{}", script.text());
    }
}

#[test]
fn a_query_with_nothing_to_narrow_has_one_text() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let quotient = pool.bin(BinOp::Div, x, y).unwrap();
    let same = pool.eq(product, quotient).unwrap();
    let script = print(&pool, same).unwrap();
    assert!(script.class().nonlinear);
    assert_eq!(script.wide_text(), None, "{}", script.text());
}

#[test]
fn arrays_functions_and_bools_replay() {
    let mut pool = ExprPool::new();
    let mem = pool.var("mem", MEM).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let y8 = pool.var("y8", BYTE).unwrap();
    let flag = pool.var("flag", Sort::Bool).unwrap();
    let f = pool.declare_fun("f", vec![WORD], WORD).unwrap();
    let g = pool.declare_fun("g", vec![], BYTE).unwrap();
    let stored = pool.store(mem, x, y8).unwrap();
    let read = pool.select(stored, z).unwrap();
    let answer = pool.bv_const(w(0x2a), Width::BYTE).unwrap();
    let ten = pool.word(w(10));
    let one = pool.word(w(1));
    let fx = pool.apply(f, &[x]).unwrap();
    let x_plus_one = pool.bin(BinOp::Add, x, one).unwrap();
    let g0 = pool.apply(g, &[]).unwrap();
    let same = pool.eq(z, x).unwrap();
    let mut conditions = vec![
        pool.eq(read, answer).unwrap(),
        pool.not(same).unwrap(),
        pool.ult(x, ten).unwrap(),
        pool.eq(fx, x_plus_one).unwrap(),
        pool.eq(g0, y8).unwrap(),
        flag,
    ];
    let mut query = conditions.pop().unwrap();
    for condition in conditions {
        query = pool.and(query, condition).unwrap();
    }
    assert_sat_and_replays(&pool, query);
}

#[test]
fn array_models_with_many_stores_replay() {
    let mut pool = ExprPool::new();
    let mem = pool.var("mem", MEM).unwrap();
    let mut query = pool.bool_const(true);
    for i in 0..300u64 {
        let index = pool.word(w(i * 7));
        let read = pool.select(mem, index).unwrap();
        let value = pool.bv_const(w(i % 251 + 1), Width::BYTE).unwrap();
        let eq = pool.eq(read, value).unwrap();
        query = pool.and(query, eq).unwrap();
    }
    assert_sat_and_replays(&pool, query);
}

#[test]
fn contradictions_are_unsat() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (five, ten) = (pool.word(w(5)), pool.word(w(10)));
    let below = pool.ult(x, five).unwrap();
    let above = pool.ult(ten, x).unwrap();
    let query = pool.and(below, above).unwrap();
    assert!(is_unsat(&pool, query));
}

#[test]
fn symbolic_exp_is_uninterpreted() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let power = pool.bin(BinOp::Exp, x, y).unwrap();
    let (two, seven) = (pool.word(w(2)), pool.word(w(7)));
    let base = pool.eq(x, two).unwrap();
    let odd = pool.eq(power, seven).unwrap();
    let query = pool.and(base, odd).unwrap();
    let script = print(&pool, query).unwrap();
    assert!(script.text().contains("(declare-fun evm_exp "));
    assert!(script.uses_exp());
    // 2^y is never 7, but as an unknown function it may be: Sat for the solver, which
    // must not be mistaken for a counterexample.
    let verdict = Solver::default().check(&pool, &script).unwrap();
    let Verdict::SatAbstracted(_) = verdict else {
        panic!("expected sat only under the abstraction, got {verdict:?}");
    };
}

#[test]
fn a_time_limit_gives_unknown() {
    // Factoring the 216-bit product of the Mersenne primes 2^127 - 1 and 2^89 - 1.
    let p = (U256::from(1u8) << 127) - w(1);
    let q = (U256::from(1u8) << 89) - w(1);
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let target = pool.word(p * q);
    let (one, bound) = (pool.word(w(1)), pool.word(U256::from(1u8) << 128));
    let mut query = pool.eq(product, target).unwrap();
    for var in [x, y] {
        let above = pool.ult(one, var).unwrap();
        let below = pool.ult(var, bound).unwrap();
        query = pool.and(query, above).unwrap();
        query = pool.and(query, below).unwrap();
    }
    let script = print(&pool, query).unwrap();
    let result = Solver::default()
        .with_time_limit_ms(1)
        .check(&pool, &script);
    let Ok(Verdict::Unknown { reason }) = &result else {
        panic!("expected unknown, got {result:?}");
    };
    assert!(reason.contains("time limit 1 ms"), "{reason}");
}

#[test]
fn names_cannot_break_the_script() {
    let mut pool = ExprPool::new();
    let x = pool.var("a|b\\c\n(assert false)", WORD).unwrap();
    let f = pool.declare_fun("f|\n", vec![WORD], WORD).unwrap();
    let fx = pool.apply(f, &[x]).unwrap();
    let one = pool.word(w(1));
    let query = pool.eq(fx, one).unwrap();
    assert_sat_and_replays(&pool, query);
}

#[test]
fn long_chains_print_and_solve() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut acc = pool.var("y", WORD).unwrap();
    for _ in 0..20_000 {
        acc = pool.bin(BinOp::Add, acc, x).unwrap();
    }
    let (one, seven) = (pool.word(w(1)), pool.word(w(7)));
    let unit = pool.eq(x, one).unwrap();
    let total = pool.eq(acc, seven).unwrap();
    let query = pool.and(unit, total).unwrap();
    assert_sat_and_replays(&pool, query);
}

#[test]
fn only_bool_assertions_print() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    assert_eq!(print(&pool, x).unwrap_err(), PrintError::NotBool(WORD));
}

/// `x > lo` and `x < hi`, printed as two conjuncts rather than one assertion.
fn between(pool: &mut ExprPool, lo: u64, hi: u64) -> Vec<ExprId> {
    let x = pool.var("x", WORD).unwrap();
    let (lo, hi) = (pool.word(w(lo)), pool.word(w(hi)));
    vec![pool.ult(lo, x).unwrap(), pool.ult(x, hi).unwrap()]
}

#[test]
fn every_printed_conjunct_is_asserted() {
    let mut pool = ExprPool::new();
    let conjuncts = between(&mut pool, 5, 9);
    let script = print_conjuncts(&pool, &conjuncts).unwrap();
    let Verdict::Sat(model) = Solver::default().check(&pool, &script).unwrap() else {
        panic!("expected sat");
    };
    for &conjunct in &conjuncts {
        assert_eq!(eval(&pool, &model, conjunct), Value::Bool(true));
    }
    let mut pool = ExprPool::new();
    let conjuncts = between(&mut pool, 5, 3);
    let script = print_conjuncts(&pool, &conjuncts).unwrap();
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Unsat
    ));
}

/// Each named conjunct can be named in an unsat core, and only those the refutation
/// needs are: `x > 5` and `x < 3` contradict, and `y < 10` beside them doesn't matter.
#[test]
fn an_unsat_core_names_the_conjuncts_it_needs() {
    let mut pool = ExprPool::new();
    let mut conjuncts = between(&mut pool, 5, 3);
    let y = pool.var("y", WORD).unwrap();
    let ten = pool.word(w(10));
    conjuncts.push(pool.ult(y, ten).unwrap());
    let background = pool.bool_const(true);
    let script = print_named(&pool, &conjuncts, &[background]).unwrap();
    let mut child = std::process::Command::new("bitwuzla")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.text().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let mut lines = text.lines();
    assert_eq!(lines.next(), Some("unsat"));
    let mut core: Vec<&str> = lines
        .next()
        .unwrap()
        .trim_matches(['(', ')'])
        .split_whitespace()
        .collect();
    core.sort_unstable();
    assert_eq!(core, ["c0", "c1"]);
    assert_eq!(
        print_named(&pool, &[], &[background]).unwrap_err(),
        PrintError::NoConjuncts
    );
}

#[test]
fn conjuncts_print_only_when_all_are_bool() {
    let mut pool = ExprPool::new();
    let mut conjuncts = between(&mut pool, 5, 9);
    conjuncts.push(pool.var("y", WORD).unwrap());
    assert_eq!(
        print_conjuncts(&pool, &conjuncts).unwrap_err(),
        PrintError::NotBool(WORD)
    );
    assert_eq!(
        print_conjuncts(&pool, &[]).unwrap_err(),
        PrintError::NoConjuncts
    );
}

#[test]
fn a_missing_solver_is_a_spawn_error() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::Bool).unwrap();
    let script = print(&pool, x).unwrap();
    let err = Solver::new("/nonexistent/bitwuzla")
        .check(&pool, &script)
        .unwrap_err();
    let SolverError::Spawn {
        program: _,
        source: _,
    } = err
    else {
        panic!("expected a spawn error, got {err}");
    };
}

#[test]
fn a_program_that_is_not_a_solver_is_a_solver_error() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::Bool).unwrap();
    let script = print(&pool, x).unwrap();
    let err = Solver::new("false").check(&pool, &script).unwrap_err();
    let SolverError::Solver(_) = err else {
        panic!("expected a solver error, got {err}");
    };
}

/// A directory of this test process's own, so parallel runs never share a file.
fn scratch() -> std::path::PathBuf {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("fake-solvers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Writes `script` to `path` from a child process. Written from this process, a test thread
/// forking at that moment hands the open file to its child until it execs, and starting
/// the script meanwhile fails with ETXTBSY ("Text file busy").
fn write_executable(path: &std::path::Path, script: &str) {
    let mut writer = std::process::Command::new("sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    writer
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    assert!(writer.wait().unwrap().success());
}

/// A stand-in solver: a shell script that answers the session with `answers`, a shell
/// `case` body matched against each line it reads.
fn fake_solver(name: &str, prelude: &str, answers: &str) -> std::path::PathBuf {
    // Under target/, so the scripts go with `cargo clean` instead of piling up in /tmp.
    let dir = scratch();
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    let script = format!(
        "#!/bin/sh\n{prelude}\nwhile read -r line; do\n  case \"$line\" in\n{answers}\n    *exit*) exit 0 ;;\n  esac\ndone\n"
    );
    write_executable(&path, &script);
    path
}

/// The real Bitwuzla, started at once but with its input held back by `delay` seconds.
/// The forwarder stops after `(exit)`: `cat` would wait for stdin to close, which `check`
/// does only after reading stdout to the end, and the shell keeps stdout open until both
/// sides of the pipe have exited.
fn slow_input_bitwuzla(name: &str, delay: &str) -> std::path::PathBuf {
    let path = scratch().join(name);
    let script =
        format!("#!/bin/sh\n(sleep {delay}; sed -u '/^(exit)$/q') | exec bitwuzla \"$@\"\n");
    write_executable(&path, &script);
    path
}

#[test]
fn the_time_limit_counts_only_solving() {
    // With a limit from process start, input that takes longer to arrive than the limit
    // got `unknown` for a trivial query.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let seven = pool.word(w(7));
    let query = pool.eq(x, seven).unwrap();
    let script = print(&pool, query).unwrap();
    let result = Solver::new(slow_input_bitwuzla("slow-input", "0.5"))
        .with_time_limit_ms(300)
        .check(&pool, &script);
    let Ok(Verdict::Sat(model)) = &result else {
        panic!("expected sat, got {result:?}");
    };
    assert_eq!(eval(&pool, model, query), Value::Bool(true));
}

fn bool_query() -> (ExprPool, ouroboros_smt::Script) {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::Bool).unwrap();
    let script = print(&pool, x).unwrap();
    (pool, script)
}

#[test]
fn a_model_that_contradicts_the_query_is_an_error() {
    let (pool, script) = bool_query();
    let solver = fake_solver(
        "wrong-model",
        "",
        "    *check-sat*) echo sat ;;\n    *get-value*) echo '((v0 false))' ;;",
    );
    let err = Solver::new(solver).check(&pool, &script).unwrap_err();
    let SolverError::Model(message) = err else {
        panic!("expected a model error, got {err}");
    };
    assert!(message.contains("makes the query Bool(false)"), "{message}");
}

#[test]
fn values_for_the_wrong_terms_are_an_error() {
    let (pool, script) = bool_query();
    let solver = fake_solver(
        "misaligned",
        "",
        "    *check-sat*) echo sat ;;\n    *get-value*) echo '((v1 true))' ;;",
    );
    let err = Solver::new(solver).check(&pool, &script).unwrap_err();
    let SolverError::Model(message) = err else {
        panic!("expected a model error, got {err}");
    };
    assert!(message.contains("expected a value for v0"), "{message}");
}

#[test]
fn echoed_literals_match_in_any_form() {
    // cvc5 echoes a requested `(_ bv5 8)` as `#b00000101`, which once made Test96's
    // model unusable.
    let mut pool = ExprPool::new();
    let f = pool.declare_fun("f", vec![BYTE], BYTE).unwrap();
    let five = pool.bv_const(w(5), Width::BYTE).unwrap();
    let seven = pool.bv_const(w(7), Width::BYTE).unwrap();
    let f5 = pool.apply(f, &[five]).unwrap();
    let query = pool.eq(f5, seven).unwrap();
    let script = print(&pool, query).unwrap();
    assert_eq!(
        script.get_value(&pool).as_deref(),
        Some("(get-value ((_ bv5 8) e2))\n")
    );
    let solver = fake_solver(
        "literal-echo",
        "",
        "    *check-sat*) echo sat ;;\n    *get-value*) echo '((#b00000101 #b00000101) (e2 #x07))' ;;",
    );
    let result = Solver::new(solver).check(&pool, &script);
    let Ok(Verdict::Sat(model)) = &result else {
        panic!("expected sat, got {result:?}");
    };
    assert_eq!(eval(&pool, model, query), Value::Bool(true));
    for (echo, why) in [
        ("((#x06 #x05) (e2 #x07))", "another value"),
        ("(((_ bv5 16) #x05) (e2 #x07))", "another width"),
        ("((#x05 #x05) (e3 #x07))", "another term"),
    ] {
        let solver = fake_solver(
            "literal-echo-wrong",
            "",
            &format!("    *check-sat*) echo sat ;;\n    *get-value*) echo '{echo}' ;;"),
        );
        let err = Solver::new(solver).check(&pool, &script).unwrap_err();
        let SolverError::Model(message) = err else {
            panic!("expected a model error for {why}, got {err}");
        };
        assert!(
            message.contains("got one for another term"),
            "{why}: {message}"
        );
    }
}

#[test]
fn a_full_stderr_pipe_does_not_hang() {
    let (pool, script) = bool_query();
    let solver = fake_solver(
        "noisy",
        "head -c 200000 /dev/zero | tr '\\000' x >&2",
        "    *check-sat*) echo unsat ;;",
    );
    let verdict = Solver::new(solver).check(&pool, &script).unwrap();
    let Verdict::Unsat = verdict else {
        panic!("expected unsat, got {verdict:?}");
    };
}

#[test]
fn unreadable_output_is_a_solver_error() {
    let (pool, script) = bool_query();
    let solver = fake_solver("binary", "", "    *check-sat*) printf '\\377\\n' ;;");
    let err = Solver::new(solver).check(&pool, &script).unwrap_err();
    let SolverError::Solver(message) = err else {
        panic!("expected a solver error, got {err}");
    };
    assert!(
        message.contains("reading the answer to check-sat"),
        "{message}"
    );
}

#[test]
fn a_solver_that_exits_after_answering_is_fine() {
    let (pool, script) = bool_query();
    // Closing its input before answering makes our closing "(exit)" hit a closed pipe.
    let solver = fake_solver(
        "early-exit",
        "",
        "    *check-sat*) exec 0<&-; echo unknown; exit 0 ;;",
    );
    let verdict = Solver::new(solver).check(&pool, &script).unwrap();
    let Verdict::Unknown { reason: _ } = verdict else {
        panic!("expected unknown, got {verdict:?}");
    };
}

#[test]
fn a_misbehaving_solver_does_not_outlive_the_check() {
    let (pool, script) = bool_query();
    let pid_file = scratch().join("stuck.pid");
    let solver = fake_solver(
        "stuck",
        "",
        &format!(
            "    *check-sat*) echo $$ > {}; echo garbage; exec sleep 600 ;;",
            pid_file.display()
        ),
    );
    let err = Solver::new(solver).check(&pool, &script).unwrap_err();
    let SolverError::Solver(_) = err else {
        panic!("expected a solver error, got {err}");
    };
    let pid = std::fs::read_to_string(&pid_file).unwrap();
    assert!(
        !std::path::Path::new(&format!("/proc/{}", pid.trim())).exists(),
        "solver {} is still running or unreaped",
        pid.trim()
    );
}

/// `sdiv(a, b)`, `smod(a, b)` and whether `sdiv(a, b) * b + smod(a, b)` misses `a`.
fn signed_division(pool: &mut ExprPool) -> (ExprId, ExprId, ExprId, ExprId) {
    let a = pool.var("a", WORD).unwrap();
    let b = pool.var("b", WORD).unwrap();
    let q = pool.bin(BinOp::SDiv, a, b).unwrap();
    let r = pool.bin(BinOp::SMod, a, b).unwrap();
    let product = pool.bin(BinOp::Mul, q, b).unwrap();
    let sum = pool.bin(BinOp::Add, product, r).unwrap();
    let same = pool.eq(sum, a).unwrap();
    let misses = pool.not(same).unwrap();
    (a, b, r, misses)
}

#[test]
fn signed_division_and_remainder_add_back_up() {
    let mut pool = ExprPool::new();
    let (_, b, _, misses) = signed_division(&mut pool);
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(b, zero).unwrap();
    let nonzero = pool.not(is_zero).unwrap();
    let query = pool.and(nonzero, misses).unwrap();
    let script = print(&pool, query).unwrap();
    assert!(script.text().contains("(bvadd (bvmul"), "{}", script.text());
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Unsat
    ));
}

/// Division by zero gives 0 and 0, which don't add up to a nonzero `a`: the lemma must
/// leave that model.
#[test]
fn signed_division_by_zero_still_misses() {
    let mut pool = ExprPool::new();
    let (_, _, _, misses) = signed_division(&mut pool);
    let script = print(&pool, misses).unwrap();
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Sat(_)
    ));
}

#[test]
fn a_signed_remainder_has_the_sign_of_its_dividend() {
    let mut pool = ExprPool::new();
    let (a, _, r, _) = signed_division(&mut pool);
    let zero = pool.word(U256::ZERO);
    let r_zero = pool.eq(r, zero).unwrap();
    let r_nonzero = pool.not(r_zero).unwrap();
    let r_negative = pool.slt(r, zero).unwrap();
    let a_negative = pool.slt(a, zero).unwrap();
    let same_sign = pool.eq(r_negative, a_negative).unwrap();
    let differs = pool.not(same_sign).unwrap();
    let query = pool.and(r_nonzero, differs).unwrap();
    let script = print(&pool, query).unwrap();
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Unsat
    ));
    // A negative remainder is possible, for a negative dividend.
    let script = print(&pool, r_negative).unwrap();
    assert!(matches!(
        Solver::default().check(&pool, &script).unwrap(),
        Verdict::Sat(_)
    ));
}

/// A product checked for overflow, `MulHigh(x, y) == 0`, is SMT-LIB 2.7's `bvumulo` for
/// Bitwuzla and cvc5, a smaller circuit than the 512-bit product, and stays the product in
/// the text Yices gets, which has no overflow predicates. The pool orders an equality's
/// sides by creation, so the zero comes first or second.
#[test]
fn a_checked_product_is_an_overflow_predicate_except_for_yices() {
    for zero_first in [true, false] {
        let mut pool = ExprPool::new();
        let early = zero_first.then(|| pool.word(U256::ZERO));
        let x = pool.var("x", WORD).unwrap();
        let y = pool.var("y", WORD).unwrap();
        let high = pool.mul_high(x, y).unwrap();
        let zero = early.unwrap_or_else(|| pool.word(U256::ZERO));
        let fits = pool.eq(high, zero).unwrap();
        let half = pool.word(U256::from(1u8) << 128usize);
        let x_low = pool.ult(x, half).unwrap();
        let y_low = pool.ult(y, half).unwrap();
        let x_big = pool.not(x_low).unwrap();
        let y_big = pool.not(y_low).unwrap();
        let both_big = pool.and(x_big, y_big).unwrap();
        let wraps = pool.and(fits, both_big).unwrap();
        let script = print(&pool, wraps).unwrap();
        assert!(
            script.text().contains("(not (bvumulo v"),
            "{}",
            script.text()
        );
        let wide = script.wide_text().unwrap();
        assert!(!wide.contains("bvumulo"), "{wide}");
        assert!(wide.contains("(_ extract 511 256)"), "{wide}");
        assert!(is_unsat(&pool, wraps));
        assert!(wide_is_unsat(&pool, wraps));
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let target = pool.word(U256::MAX - w(1));
        let hits = pool.eq(product, target).unwrap();
        let exact = pool.and(fits, hits).unwrap();
        let exact_big = pool.and(exact, x_big).unwrap();
        assert_sat_and_replays(&pool, exact_big);
    }
}

/// The abstracted text, asked first of every solver Yices included, keeps a checked product
/// a product: Yices has no `bvumulo`, and failed on it, so it dropped out of those races.
#[test]
fn the_abstracted_text_keeps_a_checked_product() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let high = pool.mul_high(x, y).unwrap();
    let zero = pool.word(U256::ZERO);
    let fits = pool.eq(high, zero).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let target = pool.word(U256::MAX - w(1));
    let hits = pool.eq(product, target).unwrap();
    let exact = pool.and(fits, hits).unwrap();
    let script = print(&pool, exact).unwrap();
    assert!(script.text().contains("bvumulo"), "{}", script.text());
    let abstracted = script.abstracted_text().unwrap();
    assert!(!abstracted.contains("bvumulo"), "{abstracted}");
    assert_sat_and_replays(&pool, exact);
}

/// A high word compared with anything but zero is no overflow check.
#[test]
fn a_high_word_against_a_nonzero_value_stays_a_product() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let high = pool.mul_high(x, y).unwrap();
    let seven = pool.word(w(7));
    let is_seven = pool.eq(high, seven).unwrap();
    assert!(!print(&pool, is_seven).unwrap().text().contains("bvumulo"));
    assert_sat_and_replays(&pool, is_seven);
}
