//! The query class the printer records, which picks the solver that starts first.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};
use ouroboros_smt::{QueryClass, print};

const WORD: Sort = Sort::BitVec(Width::WORD);

/// The class of the query `term == 0`.
fn class_of(pool: &mut ExprPool, term: ExprId) -> QueryClass {
    let zero = pool.word(U256::ZERO);
    let query = pool.eq(term, zero).unwrap();
    print(pool, query).unwrap().class()
}

fn vars(pool: &mut ExprPool) -> (ExprId, ExprId) {
    (pool.var("x", WORD).unwrap(), pool.var("y", WORD).unwrap())
}

#[test]
fn sums_are_linear() {
    let mut pool = ExprPool::new();
    let (x, y) = vars(&mut pool);
    let sum = pool.bin(BinOp::Add, x, y).unwrap();
    let three = pool.word(U256::from(3u8));
    let scaled = pool.bin(BinOp::Mul, sum, three).unwrap();
    assert_eq!(class_of(&mut pool, scaled), QueryClass::default());
}

#[test]
fn a_product_of_two_unknowns_is_nonlinear() {
    for op in [BinOp::Mul, BinOp::Div, BinOp::SDiv, BinOp::Mod, BinOp::SMod] {
        let mut pool = ExprPool::new();
        let (x, y) = vars(&mut pool);
        let term = pool.bin(op, x, y).unwrap();
        let class = class_of(&mut pool, term);
        assert!(class.nonlinear && !class.bitwise, "{op:?}: {class:?}");
    }
}

#[test]
fn a_constant_divided_by_an_unknown_is_nonlinear() {
    for op in [BinOp::Div, BinOp::SDiv, BinOp::Mod, BinOp::SMod] {
        let mut pool = ExprPool::new();
        let (x, _) = vars(&mut pool);
        let seven = pool.word(U256::from(7u8));
        let by_unknown = pool.bin(op, seven, x).unwrap();
        assert!(class_of(&mut pool, by_unknown).nonlinear, "{op:?}");
        let by_constant = pool.bin(op, x, seven).unwrap();
        assert!(!class_of(&mut pool, by_constant).nonlinear, "{op:?}");
    }
}

#[test]
fn modulo_an_unknown_is_nonlinear() {
    let mut pool = ExprPool::new();
    let (x, y) = vars(&mut pool);
    let two = pool.word(U256::from(2u8));
    // x * 2 mod y: one factor is constant, but the modulus isn't.
    let term = pool.mulmod(x, two, y).unwrap();
    assert!(class_of(&mut pool, term).nonlinear);
    let seven = pool.word(U256::from(7u8));
    let term = pool.addmod(x, y, seven).unwrap();
    assert!(!class_of(&mut pool, term).nonlinear);
}

#[test]
fn masks_and_constant_shifts_are_not_bitwise() {
    let mut pool = ExprPool::new();
    let (x, y) = vars(&mut pool);
    let mask = pool.word((U256::from(1u8) << 160) - U256::from(1u8));
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    let shift = pool.word(U256::from(224u16));
    let selector = pool.bin(BinOp::Shr, shift, masked).unwrap();
    assert!(!class_of(&mut pool, selector).bitwise);
    for op in [
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Sar,
        BinOp::Byte,
    ] {
        let term = pool.bin(op, x, y).unwrap();
        let class = class_of(&mut pool, term);
        assert!(class.bitwise && !class.nonlinear, "{op:?}: {class:?}");
    }
}

#[test]
fn arrays_and_functions_are_recorded() {
    let mut pool = ExprPool::new();
    let (x, y) = vars(&mut pool);
    let zero = pool.word(U256::ZERO);
    let empty = pool.const_array(Width::WORD, zero).unwrap();
    let stored = pool.store(empty, x, y).unwrap();
    let read = pool.select(stored, y).unwrap();
    let class = class_of(&mut pool, read);
    assert!(class.arrays && !class.functions, "{class:?}");
    let hash = pool.declare_fun("hash", vec![WORD], WORD).unwrap();
    let applied = pool.apply(hash, &[x]).unwrap();
    let class = class_of(&mut pool, applied);
    assert!(class.functions && !class.arrays, "{class:?}");
    let power = pool.bin(BinOp::Exp, x, y).unwrap();
    assert!(class_of(&mut pool, power).functions);
}

#[test]
fn options_come_before_the_logic() {
    let mut pool = ExprPool::new();
    let (x, _) = vars(&mut pool);
    let zero = pool.word(U256::ZERO);
    let query = pool.eq(x, zero).unwrap();
    let script = print(&pool, query).unwrap();
    assert!(
        script
            .text()
            .starts_with("(set-option :produce-models true)\n(set-logic QF_AUFBV)\n"),
        "{}",
        script.text()
    );
}
