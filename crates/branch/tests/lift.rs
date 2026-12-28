//! Stage 2B's linear encoding for the in-house solver, checked against `ouroboros_expr::evm`
//! with the inputs pinned: no real value is ever refuted, and the exact encodings refute every
//! other value.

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

use alloy_primitives::U256;
use ouroboros_arith::Limits;
use ouroboros_branch::cuts::Stop;
use ouroboros_branch::exact_limits;
use ouroboros_branch::lift::{Lifted, check};
use ouroboros_branch::nia::{Answer, Racer, race};
use ouroboros_expr::{BinOp, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, Width, evm};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);
const BYTE: Sort = Sort::BitVec(Width::BYTE);

/// Operations the encoding takes exactly, with a variable second operand.
const EXACT: [BinOp; 7] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::SDiv,
    BinOp::Mod,
    BinOp::SMod,
];

/// Operations encoded exactly only with a constant second operand, or by fresh values
/// with bounds.
const BOUNDED: [BinOp; 9] = [
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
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

const LIMITS: Limits = Limits {
    conflicts: 100_000,
    pivots: 1_000_000,
    branches: 10_000,
    lemmas: 50,
    arith: u64::MAX,
};

fn refuted(pool: &ExprPool, conjuncts: &[ExprId]) -> bool {
    check(pool, conjuncts, LIMITS).0 == Lifted::Unsat
}

/// Words weighted toward the edges where EVM semantics differ from integer arithmetic.
fn word() -> impl Strategy<Value = U256> {
    let min = U256::from(1u8) << 255;
    prop_oneof![
        prop::sample::select(vec![
            U256::ZERO,
            w(1),
            w(2),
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

/// `x` and `y` pinned to `a` and `b`, and each expression over them with its value under
/// the pins, as `(name, expression, value)`.
fn cases(pool: &mut ExprPool, a: U256, b: U256) -> (Vec<ExprId>, Vec<(String, ExprId, ExprId)>) {
    let (a8, b8) = (a & w(0xff), b & w(0xff));
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let x8 = pool.var("x8", BYTE).unwrap();
    let y8 = pool.var("y8", BYTE).unwrap();
    let mut out = Vec::new();
    let word = |pool: &mut ExprPool, v: U256| pool.word(v);
    for op in EXACT.into_iter().chain(BOUNDED) {
        let expr = pool.bin(op, x, y).unwrap();
        let value = word(pool, evm::bin(op, a, b, Width::WORD));
        out.push((format!("{op:?}"), expr, value));
        let k = pool.word(b);
        let expr = pool.bin(op, x, k).unwrap();
        out.push((format!("{op:?} by {b}"), expr, value));
    }
    for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
        let expr = pool.bin(op, x8, y8).unwrap();
        let value = pool
            .bv_const(evm::bin(op, a8, b8, Width::BYTE), Width::BYTE)
            .unwrap();
        out.push((format!("{op:?}/8"), expr, value));
    }
    // Flags: values with a few known bits, which Or and Xor add when no bit is in both.
    let (before, after) = (pool.ult(x, y).unwrap(), pool.ult(y, x).unwrap());
    let flag = |pool: &mut ExprPool, c: ExprId, holds: bool, yes: u64, no: u64| {
        let (yes_word, no_word) = (pool.word(w(yes)), pool.word(w(no)));
        let value = if holds { yes } else { no };
        (pool.ite(c, yes_word, no_word).unwrap(), U256::from(value))
    };
    let disjoint = [
        flag(pool, before, a < b, 1, 2),
        flag(pool, after, b < a, 4, 0),
    ];
    // 3 and 1 share a bit, which folding each side's values by `&` or `^`, not `|`, misses.
    let overlapping = [
        flag(pool, before, a < b, 1, 3),
        flag(pool, after, b < a, 1, 0),
    ];
    for (kind, [(p, pv), (q, qv)]) in [("disjoint", disjoint), ("overlapping", overlapping)] {
        for op in [BinOp::Or, BinOp::Xor] {
            let expr = pool.bin(op, p, q).unwrap();
            let value = word(pool, evm::bin(op, pv, qv, Width::WORD));
            out.push((format!("{op:?} {kind} flags"), expr, value));
        }
    }
    let low = (U256::from(1u8) << (b & w(0xff)).to::<usize>()) - w(1);
    let mask = pool.word(low);
    let expr = pool.bin(BinOp::And, x, mask).unwrap();
    let value = word(pool, a & low);
    out.push((format!("And low mask {low}"), expr, value));
    // A byte at some offset and one more bit: few runs of ones, which `&`, `|` and `^` lift exactly.
    let (offset, bit): (usize, usize) = (
        ((b >> 8usize) & w(0x7f)).to(),
        ((b >> 16usize) & w(0xff)).to(),
    );
    let sparse = ((b & w(0xff)) << offset) | (U256::from(1u8) << bit);
    let mask = pool.word(sparse);
    for op in [BinOp::And, BinOp::Or, BinOp::Xor] {
        let expr = pool.bin(op, x, mask).unwrap();
        let value = word(pool, evm::bin(op, a, sparse, Width::WORD));
        out.push((format!("{op:?} sparse mask {sparse}"), expr, value));
    }
    let shift = b & w(0x1ff);
    let amount = pool.word(shift);
    for op in [BinOp::Shl, BinOp::Shr] {
        let expr = pool.bin(op, amount, x).unwrap();
        let value = word(pool, evm::bin(op, shift, a, Width::WORD));
        out.push((format!("{op:?} const {shift}"), expr, value));
    }
    // Every byte the pool leaves to the encoding, below 31: `intN` arguments for N = 8..=248.
    let byte = (b >> 24usize) % w(31);
    let index = pool.word(byte);
    let expr = pool.bin(BinOp::SignExtend, index, x).unwrap();
    let value = word(pool, evm::signextend(byte, a));
    out.push((format!("SignExtend const {byte}"), expr, value));
    // Products whose signed values fit where the words' product wraps: `intN` factors, and each
    // operation a signed bound passes through, against a factor of either sign.
    let narrow = byte % w(14);
    let index = pool.word(narrow);
    let [sx, sy] = [x, y].map(|v| pool.bin(BinOp::SignExtend, index, v).unwrap());
    let (sa, sb) = (evm::signextend(narrow, a), evm::signextend(narrow, b));
    let mut factors = vec![("extended", sx, sa)];
    for (name, op) in [
        ("sum", BinOp::Add),
        ("difference", BinOp::Sub),
        ("quotient", BinOp::SDiv),
    ] {
        let factor = pool.bin(op, sx, sy).unwrap();
        factors.push((name, factor, evm::bin(op, sa, sb, Width::WORD)));
    }
    let less = pool.ult(x, y).unwrap();
    let chosen = pool.ite(less, sx, sy).unwrap();
    factors.push(("choice", chosen, if a < b { sa } else { sb }));
    for (name, factor, value) in factors {
        let expr = pool.bin(BinOp::Mul, factor, sy).unwrap();
        let value = word(pool, evm::bin(BinOp::Mul, value, sb, Width::WORD));
        out.push((format!("Mul signed {name} {narrow}"), expr, value));
    }
    let remainder = pool.bin(BinOp::SMod, sx, sy).unwrap();
    let expr = pool.bin(BinOp::Mul, remainder, sy).unwrap();
    let value = evm::bin(BinOp::SMod, sa, sb, Width::WORD);
    let value = word(pool, evm::bin(BinOp::Mul, value, sb, Width::WORD));
    out.push((format!("SMod signed product {narrow}"), expr, value));
    let comparisons = [
        ("Ult", pool.ult(x, y).unwrap(), evm::ult(a, b)),
        ("Slt", pool.slt(x, y).unwrap(), evm::slt(a, b, Width::WORD)),
        (
            "Slt/8",
            pool.slt(x8, y8).unwrap(),
            evm::slt(a8, b8, Width::BYTE),
        ),
    ];
    for (name, expr, value) in comparisons {
        let value = pool.bool_const(value);
        out.push((name.into(), expr, value));
    }
    let expr = pool.bv_not(x).unwrap();
    let value = word(pool, evm::not(a, Width::WORD));
    out.push(("Not".into(), expr, value));
    let expr = pool.extract(200, 3, x).unwrap();
    let value = pool
        .bv_const(evm::extract(a, 200, 3), Width::new(198).unwrap())
        .unwrap();
    out.push(("Extract".into(), expr, value));
    let expr = pool.concat(x8, y8).unwrap();
    let value = pool
        .bv_const(evm::concat(a8, b8, Width::BYTE), Width::new(16).unwrap())
        .unwrap();
    out.push(("Concat".into(), expr, value));
    let expr = pool.zero_extend(8, x8).unwrap();
    let value = pool.bv_const(a8, Width::new(16).unwrap()).unwrap();
    out.push(("ZeroExtend".into(), expr, value));
    let less = pool.ult(x, y).unwrap();
    let expr = pool.ite(less, x, y).unwrap();
    let value = word(pool, if a < b { a } else { b });
    out.push(("Ite".into(), expr, value));
    // Boolean structure over two comparisons, which `cuts.rs` has no case for.
    let (lt, gt) = (pool.ult(x, y).unwrap(), pool.ult(y, x).unwrap());
    let either = pool.or(lt, gt).unwrap();
    let value = pool.bool_const(a != b);
    out.push(("BoolOr".into(), either, value));
    let chosen = pool.ite(lt, gt, lt).unwrap();
    let value = pool.bool_const(false);
    out.push(("BoolIte".into(), chosen, value));
    let same = pool.eq(lt, gt).unwrap();
    let value = pool.bool_const(a == b);
    out.push(("BoolEq".into(), same, value));
    // A sum as the high half: its constant is scaled with it.
    let one8 = pool.bv_const(w(1), Width::BYTE).unwrap();
    let sum8 = pool.bin(BinOp::Add, x8, one8).unwrap();
    let expr = pool.concat(sum8, y8).unwrap();
    let high = evm::bin(BinOp::Add, a8, w(1), Width::BYTE);
    let value = pool
        .bv_const(evm::concat(high, b8, Width::BYTE), Width::new(16).unwrap())
        .unwrap();
    out.push(("Concat sum".into(), expr, value));
    let mut pins = Vec::new();
    for (var, value, width) in [
        (x, a, Width::WORD),
        (y, b, Width::WORD),
        (x8, a8, Width::BYTE),
        (y8, b8, Width::BYTE),
    ] {
        let value = pool.bv_const(value, width).unwrap();
        pins.push(pool.eq(var, value).unwrap());
    }
    (pins, out)
}

/// Whether the encoding of `name` is meant to be exact at these operands. Products, quotients
/// and remainders of two unknowns are exact through the solver's product lemmas.
fn exact(name: &str) -> bool {
    let op = name.split([' ', '/']).next().unwrap_or(name);
    let amount_constant = name.contains(" const ");
    match op {
        "Add" | "Sub" | "Ult" | "Slt" | "Not" | "Extract" | "Concat" | "ZeroExtend" | "Ite"
        | "BoolOr" | "BoolIte" | "BoolEq" | "Mul" | "Div" | "SDiv" | "Mod" | "SMod" => true,
        "Shl" | "Shr" | "SignExtend" => amount_constant,
        "And" | "Or" | "Xor" => {
            name.contains(" disjoint ")
                || name.contains(" low mask ")
                || name.contains(" sparse mask ")
        }
        _ => false,
    }
}

/// Solidity's checked fourth powers of `x` and `x + 1` (Test77): `MAX / y ≥ y` keeps each square
/// below 2^256, so `(x + 1)⁴` can't wrap to zero and `MAX / (x + 1)⁴ < 1` is impossible.
#[test]
fn a_checked_fourth_power_cannot_overflow() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let max = pool.word(U256::MAX);
    let one = pool.word(w(1));
    let mut query = Vec::new();
    for k in [0, 1, 2, u64::MAX] {
        let k = if k == u64::MAX { max } else { pool.word(w(k)) };
        let is = pool.eq(x, k).unwrap();
        query.push(pool.not(is).unwrap());
    }
    let next = pool.bin(BinOp::Add, x, one).unwrap();
    for (base, wraps) in [(x, false), (next, true)] {
        let small = pool.word(w(307));
        let below = pool.ult(base, small).unwrap();
        query.push(pool.not(below).unwrap());
        let square = pool.bin(BinOp::Mul, base, base).unwrap();
        let fourth = pool.bin(BinOp::Mul, square, square).unwrap();
        for y in [base, square] {
            let q = pool.bin(BinOp::Div, max, y).unwrap();
            let below = pool.ult(q, y).unwrap();
            query.push(pool.not(below).unwrap());
        }
        let q = pool.bin(BinOp::Div, max, fourth).unwrap();
        let below = pool.ult(q, one).unwrap();
        query.push(if wraps {
            below
        } else {
            pool.not(below).unwrap()
        });
    }
    let at_least = pool.word(w(65535));
    let fourth = {
        let square = pool.bin(BinOp::Mul, x, x).unwrap();
        pool.bin(BinOp::Mul, square, square).unwrap()
    };
    let below = pool.ult(fourth, at_least).unwrap();
    query.push(pool.not(below).unwrap());
    // Within the shadow runs' 16 rounds: `x + 1` is one variable in every product, so
    // `(x + 1)·(x + 1)` is a square, and its bound `≤ MAX` gives `x + 1 ≤ ⌊√MAX⌋` at once.
    // Dividing by the factor's own lower bound instead took 40 rounds, and with a fresh
    // variable per product, more.
    let limits = Limits {
        lemmas: 16,
        ..LIMITS
    };
    assert_eq!(check(&pool, &query, limits).0, Lifted::Unsat);
}

/// TestReturnBomb's refuted pin: `68 + 32·(x − 1536) = 80` for `x = y / 2 ≥ 1536` has no solution
/// mod 2^256, since 12 is no multiple of 32. Each wrapped step is a sum over `x` and the wrap counts, so the pin is
/// one constraint the gcd check rejects before the simplex runs.
#[test]
fn a_pin_no_multiple_of_the_scale_is_refuted_without_search() {
    let mut pool = ExprPool::new();
    let y = pool.var("y", WORD).unwrap();
    let two = pool.word(w(2));
    let x = pool.bin(BinOp::Div, y, two).unwrap();
    let offset = pool.word(w(1536));
    let below = pool.ult(x, offset).unwrap();
    let shifted = pool.bin(BinOp::Sub, x, offset).unwrap();
    let scale = pool.word(w(32));
    let scaled = pool.bin(BinOp::Mul, scale, shifted).unwrap();
    let base = pool.word(w(68));
    let sum = pool.bin(BinOp::Add, base, scaled).unwrap();
    let pin = pool.word(w(80));
    let query = [pool.not(below).unwrap(), pool.eq(pin, sum).unwrap()];
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert_eq!((work.conflicts, work.pivots), (0, 0));
}

/// `x >> 32` is `(x >> 16) >> 16` by construction, not by search.
#[test]
fn a_shift_is_the_composition_of_smaller_shifts() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (sixteen, thirty_two) = (pool.word(w(16)), pool.word(w(32)));
    let once = pool.bin(BinOp::Shr, thirty_two, x).unwrap();
    let half = pool.bin(BinOp::Shr, sixteen, x).unwrap();
    let twice = pool.bin(BinOp::Shr, sixteen, half).unwrap();
    let same = pool.eq(once, twice).unwrap();
    let query = [pool.not(same).unwrap()];
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert_eq!((work.conflicts, work.pivots), (0, 0));
}

/// One step of a random signed computation: the operation, which earlier values it takes, a
/// constant for its other operand, and what a comparison with it says of the result.
type Step = (usize, usize, usize, U256, usize);

/// Terms built by `steps` from `x` and `y`, and conditions on them that hold where `x` is `a`
/// and `y` is `b`: signed and unsigned comparisons with constants and with each other, which the
/// encoding takes ranges and signs from.
fn signed_steps(pool: &mut ExprPool, a: U256, b: U256, steps: &[Step]) -> Vec<ExprId> {
    let mut model = Model::new();
    let mut terms = Vec::new();
    for (name, value) in [("x", a), ("y", b)] {
        let var = pool.var(name, WORD).unwrap();
        let Node::Var(id) = *pool.node(var) else {
            panic!("a variable");
        };
        let width = Width::WORD;
        model.assign(pool, id, Value::Bv { value, width }).unwrap();
        let byte = pool.word(w(15));
        terms.push(pool.bin(BinOp::SignExtend, byte, var).unwrap());
    }
    let mut held = Vec::new();
    for &(op, i, j, constant, compare) in steps {
        let (p, q) = (terms[i % terms.len()], terms[j % terms.len()]);
        let small = pool.word(constant % w(260));
        let constant = pool.word(constant);
        let zero = pool.word(U256::ZERO);
        let term = match op {
            0 => pool.bin(BinOp::Add, p, q),
            1 => pool.bin(BinOp::Sub, p, q),
            2 => pool.bin(BinOp::Mul, p, q),
            3 => pool.bin(BinOp::SDiv, p, q),
            4 => pool.bin(BinOp::SMod, p, q),
            5 => pool.bin(BinOp::Sar, small, p),
            6 => pool.bin(BinOp::SignExtend, small, p),
            7 => pool.bin(BinOp::SDiv, constant, p),
            8 => pool.bin(BinOp::SDiv, p, constant),
            9 => pool.bin(BinOp::SMod, p, constant),
            10 => pool.bin(BinOp::Mul, p, constant),
            11 => pool.bin(BinOp::Sub, zero, p),
            _ => {
                let less = pool.slt(p, q).unwrap();
                pool.ite(less, p, q)
            }
        }
        .unwrap();
        terms.push(term);
        let compared = match compare {
            0 => pool.slt(term, zero),
            1 => pool.slt(zero, term),
            2 => pool.slt(term, constant),
            3 => pool.slt(constant, term),
            4 => pool.ult(term, constant),
            5 => pool.eq(term, zero),
            6 => pool.slt(p, term),
            7 => pool.ult(term, q),
            _ => pool.eq(term, q),
        }
        .unwrap();
        let holds = Evaluator::new(pool, &model).eval(compared) == Value::Bool(true);
        held.push(if holds {
            compared
        } else {
            pool.not(compared).unwrap()
        });
    }
    held
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// Chains of signed operations, with the ranges and signs that comparisons give their
    /// results, are never refuted by conditions that hold at some input.
    #[test]
    fn signed_values_within_known_ranges_are_never_refuted(
        a in word(),
        b in word(),
        steps in prop::collection::vec((0usize..13, 0usize..8, 0usize..8, word(), 0usize..9), 1..7),
    ) {
        let mut pool = ExprPool::new();
        let held = signed_steps(&mut pool, a, b, &steps);
        prop_assert!(!refuted(&pool, &held));
        let answer = race(&pool, &held, Racer::Default, &Stop::default());
        prop_assert!(!matches!(answer, Some(Answer::Unsat(_))), "{answer:?}");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// No encoding refutes a value the operation really takes, exact or not.
    #[test]
    fn real_values_are_never_refuted(a in word(), b in word()) {
        let mut pool = ExprPool::new();
        let (pins, cases) = cases(&mut pool, a, b);
        let mut wrong = Vec::new();
        for (name, expr, value) in cases {
            let mut query = pins.clone();
            query.push(pool.eq(expr, value).unwrap());
            if refuted(&pool, &query) {
                wrong.push(name);
            }
        }
        prop_assert!(wrong.is_empty(), "the encoding refutes real values of {wrong:?}");
    }

    /// Shifts of one word by several amounts share their divisions, so together they still
    /// take their real values, and the composed one no other.
    #[test]
    fn shared_shifts_take_their_real_values(
        a in word(),
        s in 0u64..260,
        t in 0u64..260,
        u in 0u64..260,
    ) {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let value = pool.word(a);
        let mut query = vec![pool.eq(x, value).unwrap()];
        let shr = |amount: u64, x: U256| evm::bin(BinOp::Shr, w(amount), x, Width::WORD);
        let real = [
            shr(s, a),
            shr(t, a),
            evm::bin(BinOp::Shl, w(u), a, Width::WORD),
            shr(u, shr(s, a)),
        ];
        let (s, t, u) = (pool.word(w(s)), pool.word(w(t)), pool.word(w(u)));
        let first = pool.bin(BinOp::Shr, s, x).unwrap();
        let shifts = [
            first,
            pool.bin(BinOp::Shr, t, x).unwrap(),
            pool.bin(BinOp::Shl, u, x).unwrap(),
            pool.bin(BinOp::Shr, u, first).unwrap(),
        ];
        for (shift, value) in shifts.iter().zip(real) {
            let v = pool.word(value);
            query.push(pool.eq(*shift, v).unwrap());
        }
        prop_assert!(!refuted(&pool, &query), "real values {real:?} refuted");
        let composed = shifts[3];
        let wrong = pool.word(real[3].wrapping_add(w(1)));
        let last = query.len() - 1;
        query[last] = pool.eq(composed, wrong).unwrap();
        prop_assert!(refuted(&pool, &query), "a wrong value of the composed shift is admitted");
    }

    /// The exact encodings refute every other value.
    #[test]
    fn exact_encodings_refute_other_values(a in word(), b in word()) {
        let mut pool = ExprPool::new();
        let (pins, cases) = cases(&mut pool, a, b);
        let mut admitted = Vec::new();
        for (name, expr, value) in cases {
            if !exact(&name) {
                continue;
            }
            let mut query = pins.clone();
            let same = pool.eq(expr, value).unwrap();
            query.push(pool.not(same).unwrap());
            if !refuted(&pool, &query) {
                admitted.push(name);
            }
        }
        prop_assert!(admitted.is_empty(), "exact encodings admit wrong values of {admitted:?}");
    }
}

/// A test of one bit, as Solidity's packed flags read it (113 sandbox queries Bitwuzla refutes):
/// `x & 4` is `(x mod 8) − (x mod 4)`, so it is 0 below 4. With bounds only, any value up to 3 fit.
#[test]
fn a_bit_test_is_exact_below_the_bit() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (four, zero) = (pool.word(w(4)), pool.word(U256::ZERO));
    let bit = pool.bin(BinOp::And, x, four).unwrap();
    let is_zero = pool.eq(bit, zero).unwrap();
    let query = [pool.not(is_zero).unwrap(), pool.ult(x, four).unwrap()];
    assert!(refuted(&pool, &query));
}

/// `x ^ 1 = x` has no solution: with a constant, `x ^ m = x + m − 2·(x & m)`, here
/// `x & 1 = 1/2`. Unlifted, `^` was a fresh value and the query undecided.
#[test]
fn a_constant_xor_changes_its_operand() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(w(1));
    let flipped = pool.bin(BinOp::Xor, x, one).unwrap();
    let query = [pool.eq(flipped, x).unwrap()];
    assert!(refuted(&pool, &query));
}

/// SafeCast's range check `signextend(15, x) ^ x = 0` is `signextend(15, x) = x`, which fails
/// for `2^127 ≤ x < 2^255`. Unlifted, `^` was a fresh value that could be 0.
#[test]
fn a_xor_against_zero_is_an_equality() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    // As the engine writes it: bit 127 set gives `x | ¬low`, else `x & low`, `low = 2^128 − 1`.
    let low_bits = (U256::from(1u8) << 128) - w(1);
    let (low_mask, high_mask) = (pool.word(low_bits), pool.word(!low_bits));
    let amount = pool.word(w(127));
    let shifted = pool.bin(BinOp::Shr, amount, x).unwrap();
    let bit = pool.extract(0, 0, shifted).unwrap();
    let set = pool.bv_const(w(1), Width::new(1).unwrap()).unwrap();
    let negative = pool.eq(bit, set).unwrap();
    let (ones, kept) = (
        pool.bin(BinOp::Or, x, high_mask).unwrap(),
        pool.bin(BinOp::And, x, low_mask).unwrap(),
    );
    let extended = pool.ite(negative, ones, kept).unwrap();
    let flipped = pool.bin(BinOp::Xor, extended, x).unwrap();
    let zero = pool.word(U256::ZERO);
    let (low, high) = (
        pool.word(U256::from(1u8) << 127),
        pool.word(U256::from(1u8) << 255),
    );
    let below = pool.ult(x, low).unwrap();
    let query = [
        pool.eq(zero, flipped).unwrap(),
        pool.not(below).unwrap(),
        pool.ult(x, high).unwrap(),
    ];
    assert!(refuted(&pool, &query));
}

/// halmos's regression test of `x·(x·(x·x)) = (x·x)·(x·x)` and of its eighth powers: one word
/// for each monomial, however it is bracketed, as Z3 normalizes them. With a product variable per
/// multiplication, the two sides were unrelated after 17 lemma rounds.
#[test]
fn products_of_the_same_factors_are_one_word() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let cube = pool.bin(BinOp::Mul, x, square).unwrap();
    let fourth = pool.bin(BinOp::Mul, x, cube).unwrap();
    let squared = pool.bin(BinOp::Mul, square, square).unwrap();
    let same = pool.eq(fourth, squared).unwrap();
    let unequal = pool.not(same).unwrap();
    assert!(refuted(&pool, &[unequal]));
    let eighth = pool.bin(BinOp::Mul, squared, squared).unwrap();
    let sixth = pool.bin(BinOp::Mul, square, squared).unwrap();
    let other = pool.bin(BinOp::Mul, square, sixth).unwrap();
    let equal = pool.eq(eighth, other).unwrap();
    let differ = pool.not(equal).unwrap();
    assert!(refuted(&pool, &[same, differ]));
}

/// No square is 2 or 3 mod 4, which only Z3's integer encoding refuted before. Over bytes,
/// every value some square takes is never refuted.
#[test]
fn a_square_is_its_root_s_parity_mod_four() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    for c in [2, 3, 6, 7] {
        let target = pool.word(w(c));
        let equal = pool.eq(square, target).unwrap();
        assert!(refuted(&pool, &[equal]), "x·x = {c}");
    }
    let b = pool.var("b", BYTE).unwrap();
    let square = pool.bin(BinOp::Mul, b, b).unwrap();
    let squares: Vec<u64> = (0..256u64).map(|v| v * v % 256).collect();
    for c in 0..256u64 {
        let target = pool.bv_const(U256::from(c), Width::BYTE).unwrap();
        let equal = pool.eq(square, target).unwrap();
        if squares.contains(&c) {
            assert!(!refuted(&pool, &[equal]), "{c} is a square");
        } else if c % 4 >= 2 {
            assert!(refuted(&pool, &[equal]), "b·b = {c}");
        }
    }
}

/// A halmos-solady SqrtEquivalence query: Solady's sqrt and its reference both shift `x` right by
/// 32 once the bit-length branches are fixed, `x` in `[2^40, 2^56)`. With a quotient per shift,
/// equating them was still open after 1,000 lemma rounds; Z3 refutes it in 17 ms.
#[test]
fn shifts_of_one_word_by_one_amount_share_their_quotient() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let c = |pool: &mut ExprPool, v: &str| pool.word(v.parse::<U256>().unwrap());
    let (one, zero) = (c(&mut pool, "1"), c(&mut pool, "0"));
    let k = c(&mut pool, "87112285931760246646623899502532662132736");
    let e145 = pool.ult(x, k).unwrap();
    let k = c(&mut pool, "87112285931760246646623899502532662132735");
    let e303 = pool.ult(k, x).unwrap();
    let e304 = pool.ite(e303, one, zero).unwrap();
    let seven = c(&mut pool, "7");
    let e306 = pool.bin(BinOp::Shl, seven, e304).unwrap();
    let e307 = pool.bin(BinOp::Shr, e306, x).unwrap();
    let k = c(&mut pool, "4722366482869645213695");
    let e309 = pool.ult(k, e307).unwrap();
    let e310 = pool.ite(e309, one, zero).unwrap();
    let six = c(&mut pool, "6");
    let e312 = pool.bin(BinOp::Shl, six, e310).unwrap();
    let e313 = pool.bin(BinOp::Or, e306, e312).unwrap();
    let e314 = pool.bin(BinOp::Shr, e313, x).unwrap();
    let k = c(&mut pool, "1099511627775");
    let e316 = pool.ult(k, e314).unwrap();
    let e317 = pool.ite(e316, one, zero).unwrap();
    let five = c(&mut pool, "5");
    let e319 = pool.bin(BinOp::Shl, five, e317).unwrap();
    let e320 = pool.bin(BinOp::Or, e313, e319).unwrap();
    let e321 = pool.bin(BinOp::Shr, e320, x).unwrap();
    let k = c(&mut pool, "16777215");
    let e323 = pool.ult(k, e321).unwrap();
    let e324 = pool.ite(e323, one, zero).unwrap();
    let four = c(&mut pool, "4");
    let e326 = pool.bin(BinOp::Shl, four, e324).unwrap();
    let e327 = pool.bin(BinOp::Or, e320, e326).unwrap();
    let e328 = pool.bin(BinOp::Shr, one, e327).unwrap();
    let k = c(&mut pool, "181");
    let e330 = pool.bin(BinOp::Shl, e328, k).unwrap();
    let e331 = pool.bin(BinOp::Shr, e327, x).unwrap();
    let k = c(&mut pool, "65536");
    let e332 = pool.bin(BinOp::Add, k, e331).unwrap();
    let e333 = pool.bin(BinOp::Mul, e330, e332).unwrap();
    let k = c(&mut pool, "18");
    let e334 = pool.bin(BinOp::Shr, k, e333).unwrap();
    let k = c(&mut pool, "4722366482869645213696");
    let e1114 = pool.ult(x, k).unwrap();
    let k = c(&mut pool, "1099511627776");
    let e1514 = pool.ult(x, k).unwrap();
    let e1516 = pool.not(e1514).unwrap();
    let k = c(&mut pool, "32");
    let e1517 = pool.bin(BinOp::Shr, k, x).unwrap();
    let k = c(&mut pool, "16777216");
    let e1518 = pool.ult(e1517, k).unwrap();
    let k = c(&mut pool, "65536");
    let e1618 = pool.bin(BinOp::Add, k, e1517).unwrap();
    let k = c(&mut pool, "11862016");
    let e1620 = pool.bin(BinOp::Mul, e1618, k).unwrap();
    let k = c(&mut pool, "18");
    let e1621 = pool.bin(BinOp::Shr, k, e1620).unwrap();
    let e1711 = pool.eq(e334, e1621).unwrap();
    let e1713 = pool.not(e1711).unwrap();
    let query = [e145, e1114, e1516, e1518, e1713];
    let (answer, work) = check(
        &pool,
        &query,
        Limits {
            lemmas: 16,
            ..LIMITS
        },
    );
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 16);
}

/// A halmos-solady MulWad query: `y·b ≠ 0` for a flag `b` forces `MAX / y < x`, impossible for
/// `x, y < 2^128`. Product bounds alone crept a bound down one unit a round; the refutation needs
/// `q < x` from a row.
#[test]
fn a_quotient_below_a_half_word_needs_a_row_bound() {
    let mut pool = ExprPool::new();
    let half = Sort::BitVec(Width::new(128).unwrap());
    let v9 = pool.var("x", half).unwrap();
    let v10 = pool.var("y", half).unwrap();
    let x = pool.zero_extend(128, v9).unwrap();
    let y = pool.zero_extend(128, v10).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let max = pool.word(U256::MAX);
    let y_zero = pool.eq(y, zero).unwrap();
    let div = pool.bin(BinOp::Div, max, y).unwrap();
    let e583 = pool.ite(y_zero, zero, div).unwrap();
    let e584 = pool.ult(e583, x).unwrap();
    let e585 = pool.ite(e584, one, zero).unwrap();
    let (a, b) = (
        pool.extract(127, 0, y).unwrap(),
        pool.extract(127, 0, e585).unwrap(),
    );
    let m = pool.bin(BinOp::Mul, a, b).unwrap();
    let e586 = pool.zero_extend(128, m).unwrap();
    let e587 = pool.eq(zero, e586).unwrap();
    let e588 = pool.ite(e587, one, zero).unwrap();
    let wad = pool.word(w(1_000_000_000_000_000_000));
    let (a, b) = (
        pool.extract(59, 0, wad).unwrap(),
        pool.extract(59, 0, e588).unwrap(),
    );
    let m = pool.bin(BinOp::Mul, a, b).unwrap();
    let e589 = pool.zero_extend(196, m).unwrap();
    let e590 = pool.eq(zero, e589).unwrap();
    let (answer, work) = check(
        &pool,
        &[e590],
        Limits {
            lemmas: 16,
            ..LIMITS
        },
    );
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 16);
}

/// Solady's `sqrt` for `x < 2^24` (the shadow query 27eb8b7a): every shift flag is 0, so the
/// estimate is `(181 << 0)·(x + 65536) >> 18`, the same as with the constant. Bounds fix the
/// factor `181 << s` at 181, and that makes its product linear; as a product, the solver
/// branched through the shifted product's values one bisection at a time.
#[test]
fn a_product_with_a_factor_its_bounds_fix_is_linear() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let pow = |pool: &mut ExprPool, bits: usize| pool.word(U256::from(1u8) << bits);
    let below =
        |pool: &mut ExprPool, bits: usize| pool.word((U256::from(1u8) << bits) - U256::from(1u8));
    let flag = |pool: &mut ExprPool, bits: usize, value: ExprId, at: u64| {
        let limit = below(pool, bits);
        let over = pool.ult(limit, value).unwrap();
        let bit = pool.ite(over, one, zero).unwrap();
        let by = pool.word(w(at));
        pool.bin(BinOp::Shl, by, bit).unwrap()
    };
    let s7 = flag(&mut pool, 136, x, 7);
    let x7 = pool.bin(BinOp::Shr, s7, x).unwrap();
    let f6 = flag(&mut pool, 72, x7, 6);
    let s6 = pool.bin(BinOp::Or, s7, f6).unwrap();
    let x6 = pool.bin(BinOp::Shr, s6, x).unwrap();
    let f5 = flag(&mut pool, 40, x6, 5);
    let s5 = pool.bin(BinOp::Or, s6, f5).unwrap();
    let x5 = pool.bin(BinOp::Shr, s5, x).unwrap();
    let f4 = flag(&mut pool, 24, x5, 4);
    let s4 = pool.bin(BinOp::Or, s5, f4).unwrap();
    let half = pool.bin(BinOp::Shr, one, s4).unwrap();
    let c181 = pool.word(w(181));
    let scale = pool.bin(BinOp::Shl, half, c181).unwrap();
    let shifted = pool.bin(BinOp::Shr, s4, x).unwrap();
    let offset = pool.word(w(65_536));
    let sum = pool.bin(BinOp::Add, offset, shifted).unwrap();
    let product = pool.bin(BinOp::Mul, scale, sum).unwrap();
    let eighteen = pool.word(w(18));
    let estimate = pool.bin(BinOp::Shr, eighteen, product).unwrap();
    let plain_sum = pool.bin(BinOp::Add, x, offset).unwrap();
    let plain_product = pool.bin(BinOp::Mul, c181, plain_sum).unwrap();
    let plain = pool.bin(BinOp::Shr, eighteen, plain_product).unwrap();
    let mut query = Vec::new();
    for bits in [136, 72, 40, 24] {
        let limit = pow(&mut pool, bits);
        query.push(pool.ult(x, limit).unwrap());
    }
    let same = pool.eq(estimate, plain).unwrap();
    query.push(pool.not(same).unwrap());
    let (answer, work) = check(
        &pool,
        &query,
        Limits {
            lemmas: 16,
            ..LIMITS
        },
    );
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 16);
}

/// A step of OpenZeppelin's `invMod(seed, 17)` (the shadow query 0d942e0e): for a seed in
/// `[1, 16]` with `r = seed mod 17`, `t = 17 − r·⌊17/r⌋` divides `r` only when it is 1. The
/// refutation is a case search through small factors by product bounds, 20 rounds of them,
/// each fixing or halving a range of a few values. `MUL` and the divisions' `y·q` share their
/// products: as separate variables, each bound reached the other a round later, and the
/// search took 210 conflicts instead of 96.
#[test]
fn an_inverse_mod_seventeen_step_is_searched_by_product_bounds() {
    let mut pool = ExprPool::new();
    let seed = pool.var("seed", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let sixteen = pool.word(w(16));
    let p = pool.word(w(17));
    let below_one = pool.ult(seed, one).unwrap();
    let above = pool.ult(sixteen, seed).unwrap();
    let r = pool.bin(BinOp::Mod, seed, p).unwrap();
    let r_zero = pool.eq(zero, r).unwrap();
    let q = pool.bin(BinOp::Div, p, r).unwrap();
    let m = pool.bin(BinOp::Mul, r, q).unwrap();
    let t = pool.bin(BinOp::Sub, p, m).unwrap();
    let exact = pool.eq(p, m).unwrap();
    let q2 = pool.bin(BinOp::Div, r, t).unwrap();
    let m2 = pool.bin(BinOp::Mul, t, q2).unwrap();
    let divides = pool.eq(r, m2).unwrap();
    let unit = pool.eq(one, t).unwrap();
    let query = [
        pool.not(below_one).unwrap(),
        pool.not(above).unwrap(),
        pool.not(r_zero).unwrap(),
        pool.not(exact).unwrap(),
        divides,
        pool.not(unit).unwrap(),
    ];
    let (answer, work) = check(
        &pool,
        &query,
        Limits {
            lemmas: 16,
            ..LIMITS
        },
    );
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 16);
    assert!(work.conflicts <= 150, "{work:?}");
}

/// OpenZeppelin's `ceilDiv(a, b) = a == 0 ? 0 : (a − 1) / b + 1` equals `a / b` when `b`
/// divides `a` exactly (the shadow query 84f8fb95). The refutation needs
/// `a/b − (a−1)/b ≥ 2 → b·(a/b) − b·((a−1)/b) ≥ 2b`; with order lemmas for a gap of one only,
/// pins walked `b` up one unit a round past every lemma limit.
#[test]
fn a_ceiling_division_of_an_exact_quotient_is_the_quotient() {
    let mut pool = ExprPool::new();
    let a = pool.var("a", WORD).unwrap();
    let b = pool.var("b", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let b_zero = pool.eq(zero, b).unwrap();
    let a_zero = pool.eq(zero, a).unwrap();
    let below = pool.bin(BinOp::Sub, a, one).unwrap();
    let q_below = pool.bin(BinOp::Div, below, b).unwrap();
    let up = pool.bin(BinOp::Add, one, q_below).unwrap();
    let nonzero = pool.ite(a_zero, zero, one).unwrap();
    let ceil = pool.bin(BinOp::Mul, up, nonzero).unwrap();
    let q = pool.bin(BinOp::Div, a, b).unwrap();
    let product = pool.bin(BinOp::Mul, b, q).unwrap();
    let q_zero = pool.eq(zero, q).unwrap();
    let back = pool.bin(BinOp::Div, product, q).unwrap();
    let no_wrap = pool.eq(b, back).unwrap();
    let ceil_zero = pool.eq(zero, ceil).unwrap();
    let short = pool.ult(product, a).unwrap();
    let same = pool.eq(ceil, q).unwrap();
    let query = [
        pool.not(b_zero).unwrap(),
        pool.not(ceil_zero).unwrap(),
        pool.or(q_zero, no_wrap).unwrap(),
        pool.not(short).unwrap(),
        pool.not(same).unwrap(),
    ];
    let (answer, work) = check(
        &pool,
        &query,
        Limits {
            lemmas: 16,
            ..LIMITS
        },
    );
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 16);
}

/// `1 ≤ x ≤ 10` and `x·10^18 sdiv x ≠ 10^18`, as Solady's `int8` checks (corpus 3c2039e9):
/// the product never wraps, so the signed quotient is `10^18`.
#[test]
fn a_signed_quotient_of_a_product_is_its_other_factor() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (zero, ten, wad) = (
        pool.word(w(0)),
        pool.word(w(10)),
        pool.word(w(10u64.pow(18))),
    );
    let positive = pool.ult(zero, x).unwrap();
    let above_ten = pool.ult(ten, x).unwrap();
    let at_most_ten = pool.not(above_ten).unwrap();
    let scaled = pool.bin(BinOp::Mul, x, wad).unwrap();
    let quotient = pool.bin(BinOp::SDiv, scaled, x).unwrap();
    let same = pool.eq(quotient, wad).unwrap();
    let query = [positive, at_most_ten, pool.not(same).unwrap()];
    assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Unsat);
}

/// `−10 ≤ x ≤ −1`, `y ≤ 10` and `(x·y) sdiv x ≠ y`: Solidity's overflow check on a signed
/// product (MiniVat, corpus 7d40c8e1), with operands of both signs.
#[test]
fn a_signed_overflow_check_holds_for_negative_factors() {
    let mut pool = ExprPool::new();
    let (x, y) = (pool.var("x", WORD).unwrap(), pool.var("y", WORD).unwrap());
    let (minus_eleven, ten) = (pool.word(U256::MAX - w(10)), pool.word(w(10)));
    let negative = pool.ult(minus_eleven, x).unwrap();
    let above_ten = pool.ult(ten, y).unwrap();
    let small = pool.not(above_ten).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let quotient = pool.bin(BinOp::SDiv, product, x).unwrap();
    let same = pool.eq(quotient, y).unwrap();
    let query = [negative, small, pool.not(same).unwrap()];
    assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Unsat);
}

/// `0 < x < 2^255`, `0 < y < 2^255` and `(x·y) sdiv y ≠ x`: the signed product overflows, as
/// MiniVat's check asks (corpus b69e8665). The search ends at its lemma limit, and a model it
/// rejected for a wrong product satisfies the query, as its words stand or after witness repair
/// moves one variable to a signed extreme.
#[test]
fn a_rejected_model_whose_words_satisfy_the_query_is_sat() {
    let mut pool = ExprPool::new();
    let (x, y) = (pool.var("x", WORD).unwrap(), pool.var("y", WORD).unwrap());
    let (zero, top) = (pool.word(w(0)), pool.word((U256::from(1u8) << 255) - w(1)));
    let mut query = Vec::new();
    for v in [x, y] {
        query.push(pool.ult(zero, v).unwrap());
        let above = pool.ult(top, v).unwrap();
        query.push(pool.not(above).unwrap());
    }
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let quotient = pool.bin(BinOp::SDiv, product, y).unwrap();
    let same = pool.eq(quotient, x).unwrap();
    query.push(pool.not(same).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert!(matches!(answer, Lifted::Sat(_)), "{answer:?} {work:?}");
}

/// `1 ≤ x ≤ 10` and `x·10^18 smod x ≠ 0`, and the same for `−x`: a multiple's signed remainder
/// is zero, whatever the divisor's sign.
#[test]
fn a_signed_remainder_of_a_multiple_is_zero() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (zero, ten, wad) = (
        pool.word(w(0)),
        pool.word(w(10)),
        pool.word(w(10u64.pow(18))),
    );
    let positive = pool.ult(zero, x).unwrap();
    let above_ten = pool.ult(ten, x).unwrap();
    let at_most_ten = pool.not(above_ten).unwrap();
    let scaled = pool.bin(BinOp::Mul, x, wad).unwrap();
    let negated = pool.bin(BinOp::Sub, zero, x).unwrap();
    for divisor in [x, negated] {
        let remainder = pool.bin(BinOp::SMod, scaled, divisor).unwrap();
        let divides = pool.eq(remainder, zero).unwrap();
        let query = [positive, at_most_ten, pool.not(divides).unwrap()];
        assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Unsat);
    }
}

/// `x ≤ 10` and `x >>s y > 10`: unsatisfiable, but the shift is a fresh value in the lifting,
/// whose model the query rejects. That model must not come back as `Sat`.
#[test]
fn a_model_of_the_lifting_that_fails_the_query_is_spurious() {
    let mut pool = ExprPool::new();
    let (x, y) = (pool.var("x", WORD).unwrap(), pool.var("y", WORD).unwrap());
    let ten = pool.word(w(10));
    let above_ten = pool.ult(ten, x).unwrap();
    let shifted = pool.bin(BinOp::Sar, y, x).unwrap();
    let query = [
        pool.not(above_ten).unwrap(),
        pool.ult(ten, shifted).unwrap(),
    ];
    assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Spurious);
}

/// `slots(keccak(x)) = 5` with `x = 3`: the lifting leaves both the hash and the read
/// free, and the model gives the unknown function its value at the real hash of 3, so it
/// satisfies the query. Keyed at the lifting's free value for the hash it read zero.
#[test]
fn a_model_gives_an_unknown_function_its_value_at_the_real_arguments() {
    let mut pool = ExprPool::new();
    let slots = pool.declare_fun("slots", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let input: Vec<ExprId> = (0..32u16)
        .rev()
        .map(|byte| pool.extract(byte * 8 + 7, byte * 8, x).unwrap())
        .collect();
    let key = pool.keccak(&input).unwrap();
    let read = pool.apply(slots, &[key]).unwrap();
    let (three, five) = (pool.word(w(3)), pool.word(w(5)));
    let query = [pool.eq(x, three).unwrap(), pool.eq(read, five).unwrap()];
    let (answer, work) = check(&pool, &query, LIMITS);
    assert!(matches!(answer, Lifted::Sat(_)), "{answer:?} {work:?}");
}

/// `x·x = 49` with `x ≤ 10`: the solver's model, read back as a word, satisfies the query.
#[test]
fn a_model_that_satisfies_the_query_is_sat() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let ten = pool.word(w(10));
    let above_ten = pool.ult(ten, x).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let forty_nine = pool.word(w(49));
    let query = [
        pool.not(above_ten).unwrap(),
        pool.eq(square, forty_nine).unwrap(),
    ];
    let Lifted::Sat(model) = check(&pool, &query, LIMITS).0 else {
        panic!("x = 7 satisfies it");
    };
    for conjunct in query {
        assert_eq!(
            ouroboros_expr::eval(&pool, &model, conjunct),
            ouroboros_expr::Value::Bool(true)
        );
    }
}

/// `a[x] = 5` with `x < 3`: the read's index and value, from the solver, make the array's
/// model, and the query holds under it.
#[test]
fn a_read_of_an_array_variable_is_its_model() {
    let mut pool = ExprPool::new();
    let array = Sort::Array {
        index: Width::WORD,
        value: Width::WORD,
    };
    let a = pool.var("a", array).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let read = pool.select(a, x).unwrap();
    let (three, five) = (pool.word(w(3)), pool.word(w(5)));
    let query = [pool.ult(x, three).unwrap(), pool.eq(read, five).unwrap()];
    let Lifted::Sat(model) = check(&pool, &query, LIMITS).0 else {
        panic!("a[0] = 5 satisfies it");
    };
    for conjunct in query {
        assert_eq!(
            ouroboros_expr::eval(&pool, &model, conjunct),
            ouroboros_expr::Value::Bool(true)
        );
    }
}

/// `x · (4152811 · y) = 22807517369` for `x, y < 2^32`, as SyntheticManyBranch's byte checks
/// (corpus 43c51cf6): the constant comes out of the product, which 4152811 then has to divide,
/// and doesn't. Kept inside the product, it left the solver searching to its lemma limit.
#[test]
fn a_product_s_constant_factor_must_divide_its_value() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let bound = pool.word(w(1 << 32));
    let factor = pool.word(w(4_152_811));
    let target = pool.word(w(22_807_517_369));
    let scaled = pool.bin(BinOp::Mul, factor, y).unwrap();
    let product = pool.bin(BinOp::Mul, x, scaled).unwrap();
    let query = [
        pool.ult(x, bound).unwrap(),
        pool.ult(y, bound).unwrap(),
        pool.eq(product, target).unwrap(),
    ];
    assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Unsat);
}

/// `x`, `y` and `z` below `2^bits`, with the sum masked to `mask` bits when it is `Some`, and
/// the conjuncts bounding them; returns `x`, the masked sum, `x·y`, `x·z` and the bounds.
fn distributed(
    pool: &mut ExprPool,
    bits: usize,
    mask: Option<usize>,
) -> (ExprId, ExprId, ExprId, ExprId, Vec<ExprId>) {
    let [x, y, z] = ["x", "y", "z"].map(|name| pool.var(name, WORD).unwrap());
    let bound = pool.word(U256::from(1u8) << bits);
    let mut path: Vec<ExprId> = [x, y, z].map(|v| pool.ult(v, bound).unwrap()).to_vec();
    let mut sum = pool.bin(BinOp::Add, y, z).unwrap();
    if let Some(bits) = mask {
        let mask = pool.word((U256::from(1u8) << bits) - U256::from(1u8));
        let above = pool.ult(mask, sum).unwrap();
        path.push(pool.not(above).unwrap());
        sum = pool.bin(BinOp::And, mask, sum).unwrap();
    }
    let xy = pool.bin(BinOp::Mul, x, y).unwrap();
    let xz = pool.bin(BinOp::Mul, x, z).unwrap();
    (x, sum, xy, xz, path)
}

/// `x·(y + z) ≠ x·y + x·z` without wrapping: distributivity between the query's products
/// refutes it, which their bounds and pins alone don't.
#[test]
fn products_distribute_over_a_sum() {
    let mut pool = ExprPool::new();
    let (x, sum, xy, xz, mut query) = distributed(&mut pool, 60, None);
    let whole = pool.bin(BinOp::Mul, x, sum).unwrap();
    let parts = pool.bin(BinOp::Add, xy, xz).unwrap();
    let same = pool.eq(whole, parts).unwrap();
    query.push(pool.not(same).unwrap());
    assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Unsat);
}

/// The same through a mask the path already satisfies, as Test32 writes it (corpus
/// 585b93b3): the masked sum is the sum, and distributivity sees through it.
#[test]
fn products_distribute_over_a_masked_sum_the_path_bounds() {
    let mut pool = ExprPool::new();
    let (x, sum, xy, xz, mut query) = distributed(&mut pool, 60, Some(70));
    let whole = pool.bin(BinOp::Mul, x, sum).unwrap();
    let parts = pool.bin(BinOp::Add, xy, xz).unwrap();
    let same = pool.eq(whole, parts).unwrap();
    query.push(pool.not(same).unwrap());
    assert_eq!(check(&pool, &query, LIMITS).0, Lifted::Unsat);
}

/// `x·((y + z) & mask)` past the mask, with the sum within it, is satisfiable (Test32, corpus
/// 65017a5b): the masked sum keeps its bounds as a variable of its own, and the solver's model
/// holds. Lifted as the bare sum, it ran to the lemma limit.
#[test]
fn a_masked_sum_the_path_bounds_keeps_its_models() {
    let mut pool = ExprPool::new();
    let (x, sum, _, _, mut query) = distributed(&mut pool, 120, Some(120));
    let whole = pool.bin(BinOp::Mul, x, sum).unwrap();
    let mask = pool.word((U256::from(1u8) << 120) - U256::from(1u8));
    let masked = pool.bin(BinOp::And, mask, whole).unwrap();
    let fits = pool.eq(whole, masked).unwrap();
    query.push(pool.not(fits).unwrap());
    assert!(matches!(check(&pool, &query, LIMITS).0, Lifted::Sat(_)));
}

/// Words `x` and `y` below `2^bits`, as path conditions, so their products never wrap.
fn small_words(pool: &mut ExprPool, bits: usize) -> (ExprId, ExprId, Vec<ExprId>) {
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let bound = pool.word(U256::from(1) << bits);
    let path = vec![pool.ult(x, bound).unwrap(), pool.ult(y, bound).unwrap()];
    (x, y, path)
}

/// `x / y > x` for a variable `y`: impossible, but the encoding's `y·q ≤ x` says so only
/// once `y·q` is right. The product axiom `y ≥ 1 → y·q ≥ q` refutes it at the first model that
/// breaks it.
#[test]
fn a_quotient_is_at_most_its_dividend() {
    let mut pool = ExprPool::new();
    let (x, y, mut query) = small_words(&mut pool, 200);
    let q = pool.bin(BinOp::Div, x, y).unwrap();
    query.push(pool.ult(x, q).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 2, "{work:?}");
}

/// `x < y` and `x / y ≠ 0`: the product axiom `q ≥ 1 → y·q ≥ y` against `y·q ≤ x < y`
/// refutes it in one round.
#[test]
fn a_quotient_below_its_divisor_is_zero() {
    let mut pool = ExprPool::new();
    let (x, y, mut query) = small_words(&mut pool, 200);
    query.push(pool.ult(x, y).unwrap());
    let q = pool.bin(BinOp::Div, x, y).unwrap();
    let zero = pool.word(w(0));
    let is_zero = pool.eq(q, zero).unwrap();
    query.push(pool.not(is_zero).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert_eq!(work.lemmas, 1, "{work:?}");
}

/// `y ≥ 1` and `x·y < x`: the product's bounds give only `x·y ≥ 0`, and each pin excludes
/// one point; the axiom `y ≥ 1 → x·y ≥ x` refutes it.
#[test]
fn a_product_by_a_positive_factor_is_at_least_the_other() {
    let mut pool = ExprPool::new();
    let (x, y, mut query) = small_words(&mut pool, 120);
    let zero = pool.word(w(0));
    query.push(pool.ult(zero, y).unwrap());
    let p = pool.bin(BinOp::Mul, x, y).unwrap();
    query.push(pool.ult(p, x).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 2, "{work:?}");
}

/// `x·y = 0` with `x` and `y` above a variable `z`: each factor is at least 1, which the
/// product's bounds turn into `x·y ≥ 1` without a lemma round.
#[test]
fn a_zero_product_has_a_zero_factor() {
    let mut pool = ExprPool::new();
    let (x, y, mut query) = small_words(&mut pool, 120);
    let z = pool.var("z", WORD).unwrap();
    query.push(pool.ult(z, x).unwrap());
    query.push(pool.ult(z, y).unwrap());
    let p = pool.bin(BinOp::Mul, x, y).unwrap();
    let zero = pool.word(w(0));
    query.push(pool.eq(p, zero).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert_eq!(work.lemmas, 0, "{work:?}");
}

/// `x₁ ≥ x₂`, `1 ≤ y₁ ≤ y₂` and `x₁ / y₁ < x₂ / y₂`: the division pair axiom refutes it.
#[test]
fn a_larger_dividend_over_a_smaller_divisor_has_the_larger_quotient() {
    let mut pool = ExprPool::new();
    let (x1, y1, mut query) = small_words(&mut pool, 200);
    let (x2, y2) = (pool.var("x2", WORD).unwrap(), pool.var("y2", WORD).unwrap());
    let zero = pool.word(w(0));
    let below = pool.ult(x1, x2).unwrap();
    query.push(pool.not(below).unwrap());
    query.push(pool.ult(zero, y1).unwrap());
    let above = pool.ult(y2, y1).unwrap();
    query.push(pool.not(above).unwrap());
    let q1 = pool.bin(BinOp::Div, x1, y1).unwrap();
    let q2 = pool.bin(BinOp::Div, x2, y2).unwrap();
    query.push(pool.ult(q1, q2).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat);
    assert!(work.lemmas <= 2, "{work:?}");
}

/// `x < z`, `y < z`, `z < 2^100`, `y ≠ 0` and `x·y / y ≠ x`: the product can't reach `2^256`,
/// so its wrap count is 0. The integer encoding says so without an axiom: `s = p − 2^256·k`
/// with `s` a word and `p` below the modulus leaves no integer `k` but 0.
#[test]
fn a_product_below_the_modulus_does_not_wrap() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let bound = pool.word(U256::from(1) << 100);
    let zero = pool.word(w(0));
    let y_zero = pool.eq(y, zero).unwrap();
    let mut query = vec![
        pool.ult(x, z).unwrap(),
        pool.ult(y, z).unwrap(),
        pool.ult(z, bound).unwrap(),
        pool.not(y_zero).unwrap(),
    ];
    let p = pool.bin(BinOp::Mul, x, y).unwrap();
    let q = pool.bin(BinOp::Div, p, y).unwrap();
    let same = pool.eq(q, x).unwrap();
    query.push(pool.not(same).unwrap());
    let (answer, work) = check(&pool, &query, LIMITS);
    assert_eq!(answer, Lifted::Unsat, "{work:?}");
}

/// `x ** k` for `x` pinned to the largest word and a large constant `k` takes its real value.
/// The eliminations it runs form a long chain, whose premise lists once compounded with repeats
/// until the process ran out of memory.
#[test]
fn a_large_power_of_the_largest_word_takes_its_real_value() {
    let (a, b) = (
        U256::MAX,
        "65947051904039788850899762763014046162495485948027706465913482762430536514972"
            .parse::<U256>()
            .unwrap(),
    );
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (pin, k) = (pool.word(a), pool.word(b));
    let power = pool.bin(BinOp::Exp, x, k).unwrap();
    let value = pool.word(evm::bin(BinOp::Exp, a, b, Width::WORD));
    let query = [pool.eq(x, pin).unwrap(), pool.eq(power, value).unwrap()];
    assert!(!refuted(&pool, &query));
}

/// spark-psm's `x·10^27 / r₁ < x·10^27 / r₂` with `0 < r₁ ≤ r₂`: one dividend over two rates,
/// refuted by the pairing axiom for divisions by a variable. Its clause has `x₁ − x₂ < 0`, a
/// constant when the dividends are one sum; the solver dropped the whole axiom for that, and
/// the query came back unknown.
#[test]
fn a_larger_divisor_of_one_dividend_gives_no_larger_quotient() {
    for scaled in [false, true] {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let r1 = pool.var("r1", WORD).unwrap();
        let r2 = pool.var("r2", WORD).unwrap();
        let zero = pool.word(U256::ZERO);
        let max128 = pool.word(U256::from(u128::MAX));
        let ray = pool.word(U256::from(10u128.pow(27)));
        let r1_zero = pool.eq(zero, r1).unwrap();
        let unordered = pool.ult(r2, r1).unwrap();
        let x_big = pool.ult(max128, x).unwrap();
        let r2_big = pool.ult(max128, r2).unwrap();
        let mut query = vec![
            pool.not(r1_zero).unwrap(),
            pool.not(unordered).unwrap(),
            pool.not(x_big).unwrap(),
            pool.not(r2_big).unwrap(),
        ];
        let dividend = pool.bin(BinOp::Mul, x, ray).unwrap();
        let q1 = pool.bin(BinOp::Div, dividend, r1).unwrap();
        let q2 = pool.bin(BinOp::Div, dividend, r2).unwrap();
        if scaled {
            // PSM3's conversion of both quotients: `·10^18 / 10^6`, with no wrap.
            let wad = pool.word(U256::from(10u128.pow(18)));
            let mil = pool.word(w(1_000_000));
            let limit = pool.word(U256::MAX / U256::from(10u128.pow(18)));
            for q in [q1, q2] {
                let wraps = pool.ult(limit, q).unwrap();
                query.push(pool.not(wraps).unwrap());
            }
            let a = pool.bin(BinOp::Mul, q1, wad).unwrap();
            let a = pool.bin(BinOp::Div, a, mil).unwrap();
            let b = pool.bin(BinOp::Mul, q2, wad).unwrap();
            let b = pool.bin(BinOp::Div, b, mil).unwrap();
            query.push(pool.ult(a, b).unwrap());
        } else {
            query.push(pool.ult(q1, q2).unwrap());
        }
        let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
        assert_eq!(answer, Lifted::Unsat, "scaled {scaled}: {work:?}");
    }
}

/// spark-psm's `previewSwapExactOut`: `q = (p − 1) / 10^27 + 1` for `p = amountOut·rate ≠ 0`,
/// then `amountIn = (q·10^18 − 1) / 10^18 + 1`, never more than one above `p / 10^27` (13
/// queries of `ProveSwapOutUsdsOriginal`). The refutation needs `(p − 1) / 10^27 ≤ p / 10^27`,
/// monotonicity of a division by a constant; without its pairing axiom, bound propagation crept
/// toward it by halving a gap each round and spent every lemma round with no conflict.
#[test]
fn a_ceiling_division_by_a_constant_is_at_most_one_above_the_floor() {
    let mut pool = ExprPool::new();
    let amount = pool.var("amountOut", WORD).unwrap();
    let rate = pool.var("rate", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let wad = pool.word(U256::from(10u128.pow(18)));
    let ray = pool.word(U256::from(10u128.pow(27)));
    let rate_min = pool.word(U256::from(10u128.pow(23)));
    let rate_max = pool.word(U256::from(10u128.pow(30)));
    let p = pool.bin(BinOp::Mul, amount, rate).unwrap();
    let floor = pool.bin(BinOp::Div, p, ray).unwrap();
    let below = pool.bin(BinOp::Sub, p, one).unwrap();
    let q = pool.bin(BinOp::Div, below, ray).unwrap();
    let q = pool.bin(BinOp::Add, one, q).unwrap();
    let scaled = pool.bin(BinOp::Mul, wad, q).unwrap();
    let scaled_below = pool.bin(BinOp::Sub, scaled, one).unwrap();
    let amount_in = pool.bin(BinOp::Div, scaled_below, wad).unwrap();
    let amount_in = pool.bin(BinOp::Add, one, amount_in).unwrap();
    let gap = pool.bin(BinOp::Sub, amount_in, floor).unwrap();
    let amount_zero = pool.eq(zero, amount).unwrap();
    let amount_big = pool.ult(wad, amount).unwrap();
    let rate_small = pool.ult(rate, rate_min).unwrap();
    let rate_big = pool.ult(rate_max, rate).unwrap();
    let p_zero = pool.eq(zero, p).unwrap();
    let underflow = pool.ult(amount_in, floor).unwrap();
    let query = [
        pool.not(amount_zero).unwrap(),
        pool.not(amount_big).unwrap(),
        pool.not(rate_small).unwrap(),
        pool.not(rate_big).unwrap(),
        pool.not(p_zero).unwrap(),
        pool.not(underflow).unwrap(),
        pool.ult(one, gap).unwrap(),
    ];
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert_eq!(answer, Lifted::Unsat, "{work:?}");
}

/// `x / 3 < x / 2` and `x·y = 7` hold at `x = 7, y = 1`: the pairing axiom for divisions by a
/// constant relates quotients by one divisor only, since `x₁ ≥ x₂` gives nothing across two.
/// The product makes the solver refine, where the axioms are checked.
#[test]
fn quotients_by_different_constants_are_not_paired() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let two = pool.word(w(2));
    let three = pool.word(w(3));
    let by_three = pool.bin(BinOp::Div, x, three).unwrap();
    let by_two = pool.bin(BinOp::Div, x, two).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let seven = pool.word(w(7));
    let query = [
        pool.ult(by_three, by_two).unwrap(),
        pool.eq(product, seven).unwrap(),
    ];
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert!(matches!(answer, Lifted::Sat(_)), "{answer:?} {work:?}");
}

/// OpenZeppelin's `ceilDiv` (MathTest, `check_SymbolicCeilDiv`): `b·(a / b) < a` with no
/// overflow and `a / b + 1` wrapping can't hold, since `a / b = 2^256 − 1` forces `b = 1`. The
/// pairing axiom of `(a − 1) / b` and `a / b` breaks most models here, so checking axioms in
/// each split round must not cost the refutation.
#[test]
fn a_ceiling_division_that_wraps_is_refuted() {
    let mut pool = ExprPool::new();
    let a = pool.var("a", WORD).unwrap();
    let b = pool.var("b", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let b_zero = pool.eq(zero, b).unwrap();
    let below = pool.bin(BinOp::Sub, a, one).unwrap();
    let q_below = pool.bin(BinOp::Div, below, b).unwrap();
    let up = pool.bin(BinOp::Add, one, q_below).unwrap();
    let a_zero = pool.eq(zero, a).unwrap();
    let nonzero = pool.ite(a_zero, zero, one).unwrap();
    let ceil = pool.bin(BinOp::Mul, up, nonzero).unwrap();
    let ceil_zero = pool.eq(zero, ceil).unwrap();
    let q = pool.bin(BinOp::Div, a, b).unwrap();
    let product = pool.bin(BinOp::Mul, b, q).unwrap();
    // solc's checked multiplication: `b·q / b == q` for a nonzero `b`.
    let back = pool.bin(BinOp::Div, product, b).unwrap();
    let no_overflow = pool.eq(back, q).unwrap();
    let short = pool.ult(product, a).unwrap();
    let next = pool.bin(BinOp::Add, one, q).unwrap();
    let wraps = pool.ult(next, q).unwrap();
    let query = [
        pool.not(b_zero).unwrap(),
        pool.not(ceil_zero).unwrap(),
        no_overflow,
        short,
        wraps,
    ];
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert_eq!(answer, Lifted::Unsat, "{work:?}");
}

/// `z = x·y / d` and back, `x' = z·d / y`: how far below `x` it rounds. Uniswap's
/// `check_uni_mulDiv` without overflow, which only Z3's integer race proved before.
fn there_and_back(pool: &mut ExprPool, slack: u64) -> Vec<ExprId> {
    let [x, y, d] = ["x", "y", "d"].map(|name| pool.var(name, WORD).unwrap());
    let zero = pool.word(U256::ZERO);
    let mut query = Vec::new();
    for positive in [y, d] {
        let is_zero = pool.eq(positive, zero).unwrap();
        query.push(pool.not(is_zero).unwrap());
    }
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let high = pool.mul_high(x, y).unwrap();
    query.push(pool.eq(high, zero).unwrap());
    let quotient = pool.bin(BinOp::Div, product, d).unwrap();
    let floor = pool.bin(BinOp::Mul, d, quotient).unwrap();
    let back = pool.bin(BinOp::Div, floor, y).unwrap();
    let above = pool.ult(x, back).unwrap();
    query.push(pool.not(above).unwrap());
    let lost = pool.bin(BinOp::Sub, x, back).unwrap();
    let slack = pool.word(w(slack));
    let bound = pool.bin(BinOp::Sub, d, slack).unwrap();
    if slack != zero {
        query.push(pool.ult(slack, d).unwrap());
    }
    let small = pool.ult(lost, bound).unwrap();
    query.push(pool.not(small).unwrap());
    query
}

/// Rounding there and back loses less than `d`: `x − x' ≥ d` makes `x·y − x'·y` at least
/// `d + y − 1`, more than the two roundings lose.
#[test]
fn a_mul_div_there_and_back_loses_less_than_the_divisor() {
    let mut pool = ExprPool::new();
    let query = there_and_back(&mut pool, 0);
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert_eq!(answer, Lifted::Unsat, "{work:?}");
}

/// The bound is tight: at `y = 1` the loss reaches `d − 1`, so no racer refutes `≥ d − 1`.
#[test]
fn a_mul_div_there_and_back_can_lose_one_less_than_the_divisor() {
    let mut pool = ExprPool::new();
    let query = there_and_back(&mut pool, 1);
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert_ne!(answer, Lifted::Unsat, "{work:?}");
    let answer = race(&pool, &query, Racer::Default, &Stop::default());
    assert!(!matches!(answer, Some(Answer::Unsat(_))), "{answer:?}");
}

/// `z = ⌊x·y / d⌋ + 1` for an inexact division, and back: `z·d / y` is less than `d` above `x`.
/// Uniswap's `check_uni_mulDivRoundingUp`, whose `d·(q + 1)` is `d·q + d` only by distributing
/// over a sum of one variable and a constant, and only where `q + 1` doesn't wrap.
#[test]
fn a_mul_div_rounded_up_and_back_gains_less_than_the_divisor() {
    let mut pool = ExprPool::new();
    let [x, y, d] = ["x", "y", "d"].map(|name| pool.var(name, WORD).unwrap());
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let rest = pool.bin(BinOp::Mod, product, d).unwrap();
    let mut query = Vec::new();
    for positive in [y, d, rest] {
        let is_zero = pool.eq(positive, zero).unwrap();
        query.push(pool.not(is_zero).unwrap());
    }
    let high = pool.mul_high(x, y).unwrap();
    query.push(pool.eq(high, zero).unwrap());
    let quotient = pool.bin(BinOp::Div, product, d).unwrap();
    let up = pool.bin(BinOp::Add, quotient, one).unwrap();
    let high = pool.mul_high(d, up).unwrap();
    query.push(pool.ult(high, y).unwrap());
    let back = pool.mul_div(d, up, y).unwrap();
    let below = pool.ult(back, x).unwrap();
    query.push(pool.not(below).unwrap());
    let gained = pool.bin(BinOp::Sub, back, x).unwrap();
    let small = pool.ult(gained, d).unwrap();
    query.push(pool.not(small).unwrap());
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert_eq!(answer, Lifted::Unsat, "{work:?}");
}

/// The distribution holds only for a sum that doesn't wrap: `2·(x + 1)` is 0, not `2·x + 2`,
/// at the largest `x`, so the query stays satisfiable.
#[test]
fn a_product_of_a_wrapped_sum_is_not_distributed() {
    let mut pool = ExprPool::new();
    let [x, d] = ["x", "d"].map(|name| pool.var(name, WORD).unwrap());
    let one = pool.word(w(1));
    let two = pool.word(w(2));
    let largest = pool.word(U256::MAX);
    let up = pool.bin(BinOp::Add, x, one).unwrap();
    let whole = pool.bin(BinOp::Mul, d, up).unwrap();
    let part = pool.bin(BinOp::Mul, d, x).unwrap();
    let query = [
        pool.eq(x, largest).unwrap(),
        pool.ult(d, two).unwrap(),
        pool.ult(whole, part).unwrap(),
    ];
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert!(matches!(answer, Lifted::Sat(_)), "{answer:?} {work:?}");
}

/// `a_mul_div_there_and_back_loses_less_than_the_divisor` where `x·y` is past the word, as
/// Uniswap's 512-bit path. The other lemmas have something to say in every round, so the axioms
/// decide it only by joining their rounds.
#[test]
fn a_wide_mul_div_there_and_back_loses_less_than_the_divisor() {
    let mut pool = ExprPool::new();
    let [x, y, d] = ["x", "y", "d"].map(|name| pool.var(name, WORD).unwrap());
    let zero = pool.word(U256::ZERO);
    let high = pool.mul_high(x, y).unwrap();
    let mut query = Vec::new();
    for positive in [x, y, d, high] {
        let is_zero = pool.eq(positive, zero).unwrap();
        query.push(pool.not(is_zero).unwrap());
    }
    query.push(pool.ult(high, d).unwrap());
    let quotient = pool.mul_div(x, y, d).unwrap();
    let high = pool.mul_high(d, quotient).unwrap();
    for (factor, other) in [(y, x), (x, y)] {
        query.push(pool.ult(high, factor).unwrap());
        let back = pool.mul_div(d, quotient, factor).unwrap();
        let above = pool.ult(other, back).unwrap();
        query.push(pool.not(above).unwrap());
        if factor == y {
            let lost = pool.bin(BinOp::Sub, x, back).unwrap();
            let small = pool.ult(lost, d).unwrap();
            query.push(pool.not(small).unwrap());
        }
    }
    let (answer, work) = check(&pool, &query, exact_limits(&pool, &query));
    assert_eq!(answer, Lifted::Unsat, "{work:?}");
}
