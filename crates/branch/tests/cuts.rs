//! Cut proofs: the integer encoding, checked against `ouroboros_expr::evm` with the inputs
//! pinned, and Newton square roots, proved where they hold and not where they don't.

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

use std::thread;
use std::time::{Duration, Instant};

use alloy_primitives::U256;
use ouroboros_branch::cuts::{Outcome, Stop, beyond_caps, prove};
use ouroboros_branch::exact_limits;
use ouroboros_branch::nia::{Racer, race};
use ouroboros_expr::{BinOp, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, Width, evm};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);
const BYTE: Sort = Sort::BitVec(Width::BYTE);

/// Operations the encoding takes exactly, with a variable second operand.
const EXACT: [BinOp; 4] = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div];

/// Operations encoded exactly only with a constant second operand, or by fresh values
/// with bounds.
const BOUNDED: [BinOp; 12] = [
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
    BinOp::Mod,
    BinOp::SDiv,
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

fn proved(pool: &ExprPool, conjuncts: &[ExprId]) -> bool {
    matches!(
        prove(pool, conjuncts, &Stop::default()),
        Outcome::Proved { .. }
    )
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
    let shift = b & w(0x1ff);
    let amount = pool.word(shift);
    for op in [BinOp::Shl, BinOp::Shr] {
        let expr = pool.bin(op, amount, x).unwrap();
        let value = word(pool, evm::bin(op, shift, a, Width::WORD));
        out.push((format!("{op:?} const {shift}"), expr, value));
    }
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

/// Whether the encoding of `name` is meant to be exact at these operands.
fn exact(name: &str) -> bool {
    let op = name.split([' ', '/']).next().unwrap_or(name);
    let by_constant = name.contains(" by ");
    let amount_constant = name.contains(" const ");
    match op {
        "Add" | "Sub" | "Mul" | "Div" | "Ult" | "Slt" | "Not" | "Extract" | "Concat"
        | "ZeroExtend" | "Ite" => true,
        "Shl" | "Shr" => amount_constant,
        "Mod" => by_constant,
        "And" | "Or" | "Xor" => name.contains(" disjoint ") || name.contains(" low mask "),
        _ => false,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// No encoding refutes a value the operation really takes, exact or not.
    #[test]
    fn real_values_are_never_refuted(a in word(), b in word()) {
        let mut pool = ExprPool::new();
        let (pins, cases) = cases(&mut pool, a, b);
        let mut refuted = Vec::new();
        for (name, expr, value) in cases {
            let mut query = pins.clone();
            query.push(pool.eq(expr, value).unwrap());
            if proved(&pool, &query) {
                refuted.push(name);
            }
        }
        prop_assert!(refuted.is_empty(), "the encoding refutes real values of {refuted:?}");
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
            if !proved(&pool, &query) {
                admitted.push(name);
            }
        }
        prop_assert!(admitted.is_empty(), "exact encodings admit wrong values of {admitted:?}");
    }
}

/// Test77's path, where `(x + 1) ** 4` passes solc's overflow checks, `!(MAX / p < p)`
/// for `p = x + 1` and its square, but is below 65535 with `x >= 307` and `x + 1` not
/// wrapping. The exact encoding of the quotients proves it in one check, before any cut is
/// searched for: searching first took a cut at `x + 1` and 33 checks here, and on Test77's
/// whole path, where abstracting the cut terms lost the proof, two and a half minutes for
/// none.
#[test]
fn a_guarded_power_is_bounded_from_below() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let max = pool.word(U256::MAX);
    let mut conjuncts = Vec::new();
    let limit = pool.word(w(307));
    let small = pool.ult(x, limit).unwrap();
    conjuncts.push(pool.not(small).unwrap());
    let one = pool.word(w(1));
    let mut power = pool.bin(BinOp::Add, x, one).unwrap();
    let wrapped = pool.ult(power, one).unwrap();
    conjuncts.push(pool.not(wrapped).unwrap());
    for _ in 0..2 {
        let quotient = pool.bin(BinOp::Div, max, power).unwrap();
        let over = pool.ult(quotient, power).unwrap();
        conjuncts.push(pool.not(over).unwrap());
        power = pool.bin(BinOp::Mul, power, power).unwrap();
    }
    let cap = pool.word(w(65535));
    conjuncts.push(pool.ult(power, cap).unwrap());
    let outcome = prove(&pool, &conjuncts, &Stop::default());
    assert!(
        matches!(
            outcome,
            Outcome::Proved {
                cuts: 0,
                checks: 1,
                ..
            }
        ),
        "{outcome:?}"
    );
}

/// Where Newton's method starts from: twice the root, five eighths of it, below the
/// root, as `(i >> 1) + (i >> 3)`, or `40 + 2 * i`, 42 times a root of 1 and about twice
/// a large one.
#[derive(Clone, Copy)]
enum Seed {
    Twice,
    FiveEighths,
    Affine,
}

/// How far `x` is above `i * i`: an input `n` assumed below `i`, or `r % i` for an input
/// `r`, below `i` by the semantics of `%`.
#[derive(Clone, Copy)]
enum Excess {
    Below,
    Remainder,
}

/// [`newton_from`] with roots of at least 16 and an excess assumed below the root.
fn newton(pool: &mut ExprPool, bits: u16, seed: Seed, steps: usize) -> Vec<ExprId> {
    newton_from(pool, bits, 16, Excess::Below, seed, steps)
}

/// `x = i * i + excess` with `i` a `bits`-bit input of at least `least`, `steps` Newton
/// steps from `seed`, and the floor correction: the query that the result isn't `i`.
fn newton_from(
    pool: &mut ExprPool,
    bits: u16,
    least: u64,
    excess: Excess,
    seed: Seed,
    steps: usize,
) -> Vec<ExprId> {
    let narrow = Sort::BitVec(Width::new(bits).unwrap());
    let i = pool.var("i", narrow).unwrap();
    let n = pool.var("n", narrow).unwrap();
    let i = pool.zero_extend(256 - bits, i).unwrap();
    let n = pool.zero_extend(256 - bits, n).unwrap();
    let least = pool.word(w(least));
    let small = pool.ult(i, least).unwrap();
    let mut conjuncts = vec![pool.not(small).unwrap()];
    let n = match excess {
        Excess::Below => {
            conjuncts.push(pool.ult(n, i).unwrap());
            n
        }
        Excess::Remainder => pool.bin(BinOp::Mod, n, i).unwrap(),
    };
    let square = pool.bin(BinOp::Mul, i, i).unwrap();
    let x = pool.bin(BinOp::Add, square, n).unwrap();
    let one = pool.word(w(1));
    let mut z = match seed {
        Seed::Twice => {
            let two = pool.word(w(2));
            pool.bin(BinOp::Mul, i, two).unwrap()
        }
        Seed::FiveEighths => {
            let three = pool.word(w(3));
            let half = pool.bin(BinOp::Shr, one, i).unwrap();
            let eighth = pool.bin(BinOp::Shr, three, i).unwrap();
            pool.bin(BinOp::Add, half, eighth).unwrap()
        }
        Seed::Affine => {
            let two = pool.word(w(2));
            let forty = pool.word(w(40));
            let twice = pool.bin(BinOp::Mul, i, two).unwrap();
            pool.bin(BinOp::Add, twice, forty).unwrap()
        }
    };
    for _ in 0..steps {
        let quotient = pool.bin(BinOp::Div, x, z).unwrap();
        let sum = pool.bin(BinOp::Add, z, quotient).unwrap();
        z = pool.bin(BinOp::Shr, one, sum).unwrap();
    }
    let quotient = pool.bin(BinOp::Div, x, z).unwrap();
    let over = pool.ult(quotient, z).unwrap();
    let zero = pool.word(U256::ZERO);
    let correction = pool.ite(over, one, zero).unwrap();
    let root = pool.bin(BinOp::Sub, z, correction).unwrap();
    let right = pool.eq(root, i).unwrap();
    conjuncts.push(pool.not(right).unwrap());
    conjuncts
}

#[test]
fn six_newton_steps_from_twice_the_root_are_proved_exact() {
    let mut pool = ExprPool::new();
    let query = newton(&mut pool, 64, Seed::Twice, 6);
    let five_steps_wrong = [("i", w(u64::MAX)), ("n", U256::ZERO)];
    assert!(!holds_at(&mut pool, &query, 64, &five_steps_wrong));
    let outcome = prove(&pool, &query, &Stop::default());
    assert!(matches!(outcome, Outcome::Proved { .. }), "{outcome:?}");
}

/// Whether all of `query` holds with its `bits`-bit variables set to `values` by name.
fn holds_at(pool: &mut ExprPool, query: &[ExprId], bits: u16, values: &[(&str, U256)]) -> bool {
    let width = Width::new(bits).unwrap();
    let mut model = Model::new();
    for &(name, value) in values {
        let id = pool.var(name, Sort::BitVec(width)).unwrap();
        let &Node::Var(var) = pool.node(id) else {
            panic!("{name} isn't a variable");
        };
        model.assign(pool, var, Value::Bv { value, width }).unwrap();
    }
    let mut evaluator = Evaluator::new(pool, &model);
    query
        .iter()
        .all(|&c| evaluator.eval(c) == Value::Bool(true))
}

/// Five steps from twice the root leave the result off for large 64-bit roots: the query
/// holds at `i = 2^64 - 1`, `n = 0`, so nothing may prove it. It must also get past the
/// check without cuts and into the cut search, which unsatisfiable-looking bounds could
/// otherwise turn into a false proof.
#[test]
fn five_newton_steps_are_not_proved() {
    let mut pool = ExprPool::new();
    let query = newton(&mut pool, 64, Seed::Twice, 5);
    let witness = [("i", w(u64::MAX)), ("n", U256::ZERO)];
    assert!(
        holds_at(&mut pool, &query, 64, &witness),
        "no counterexample at {witness:?}"
    );
    let outcome = prove(&pool, &query, &Stop::default());
    assert!(
        matches!(outcome, Outcome::NotProved { cuts, .. } if cuts > 0),
        "{outcome:?}"
    );
}

/// From five eighths of a 128-bit root, the relative-error recurrence leaves six steps
/// within a twentieth of 1 of the root, so the bounds must be close to the tightest:
/// with the lower bound on the seed rounded to a power of two, 1/2, the first step's error
/// doubles and the sixth step's grows past 1.
#[test]
fn six_steps_from_below_the_root_need_tight_bounds() {
    let mut pool = ExprPool::new();
    let query = newton(&mut pool, 128, Seed::FiveEighths, 6);
    let outcome = prove(&pool, &query, &Stop::default());
    assert!(matches!(outcome, Outcome::Proved { .. }), "{outcome:?}");
}

#[test]
fn a_stopped_prover_proves_nothing() {
    let mut pool = ExprPool::new();
    let query = newton(&mut pool, 64, Seed::Twice, 6);
    let stop = Stop::default();
    stop.stop();
    let outcome = prove(&pool, &query, &stop);
    assert!(
        matches!(outcome, Outcome::NotProved { checks: 0, .. }),
        "{outcome:?}"
    );
}

/// The proof takes about 20 s, and its first check alone over a second, so ending well
/// within that needs Z3 interrupted, not only the checks after it skipped.
#[test]
fn a_stop_interrupts_the_check_running() {
    let mut pool = ExprPool::new();
    let query = newton(&mut pool, 64, Seed::Twice, 6);
    let stop = Stop::default();
    let started = Instant::now();
    let outcome = thread::scope(|scope| {
        scope.spawn(|| {
            thread::sleep(Duration::from_millis(100));
            stop.stop();
        });
        prove(&pool, &query, &stop)
    });
    let took = started.elapsed();
    assert!(
        matches!(outcome, Outcome::NotProved { checks: 1, .. }),
        "{outcome:?}"
    );
    assert!(took < Duration::from_millis(500), "{took:?}");
}

/// A race ends soon after it is stopped, whatever Z3 is doing then. Z3 forgets an interrupt
/// that comes as a check starts, and doesn't pass one on to a nested check that starts after
/// it: sent only once, about one in a hundred of these was lost, and the race ran on for 9 s or more.
#[test]
fn a_race_stopped_as_it_starts_ends() {
    let mut pool = ExprPool::new();
    let query = newton(&mut pool, 64, Seed::Affine, 5);
    let (pool, query) = (&pool, &query);
    thread::scope(|scope| {
        for first in 0..6 {
            scope.spawn(move || {
                for step in (first..600).step_by(6) {
                    let delay = Duration::from_micros(step * 10);
                    let late = stopped_after(pool, query, delay);
                    assert!(late < Duration::from_secs(5), "{delay:?}: {late:?}");
                }
            });
        }
    });
}

/// How long a race on `query` runs on once stopped, `delay` after it starts.
fn stopped_after(pool: &ExprPool, query: &[ExprId], delay: Duration) -> Duration {
    let stop = Stop::default();
    thread::scope(|scope| {
        let stopped = scope.spawn(|| {
            thread::sleep(delay);
            stop.stop();
            Instant::now()
        });
        race(pool, query, Racer::Smt, &stop);
        Instant::now().saturating_duration_since(stopped.join().unwrap())
    })
}

/// The input is `i * i + r % i`: the remainder needs bounds below the root, or the
/// definition of `x` can't be encoded and nothing about it is proved.
#[test]
fn a_remainder_by_the_root_is_bounded_by_it() {
    let mut pool = ExprPool::new();
    let query = newton_from(&mut pool, 64, 16, Excess::Remainder, Seed::Twice, 6);
    let outcome = prove(&pool, &query, &Stop::default());
    assert!(matches!(outcome, Outcome::Proved { .. }), "{outcome:?}");
}

/// From `40 + 2 * i` and roots from 1, bounds within 8 of `c * i` need `c` near 32 for a
/// root of 1, which seven steps don't bring within 1 of the root; within 64 they need only 2.
#[test]
fn a_seed_far_above_small_roots_needs_wide_slack() {
    let mut pool = ExprPool::new();
    let query = newton_from(&mut pool, 32, 1, Excess::Below, Seed::Affine, 7);
    let outcome = prove(&pool, &query, &Stop::default());
    assert!(matches!(outcome, Outcome::Proved { .. }), "{outcome:?}");
}

/// `x` squared `k` times, below 2^128: degree `2^k`.
fn squarings(pool: &mut ExprPool, k: usize) -> Vec<ExprId> {
    let x = pool.var("x", WORD).unwrap();
    let power = (0..k).fold(x, |p, _| pool.bin(BinOp::Mul, p, p).unwrap());
    let cap = pool.word(U256::from(1u8) << 128);
    vec![pool.ult(power, cap).unwrap()]
}

/// Past degree 8 a query is beyond Z3's caps, and the in-house solver gets fewer lemma
/// rounds on it; at degree 8 it gets the full budget.
#[test]
fn queries_past_the_degree_cap_get_fewer_lemma_rounds() {
    let mut pool = ExprPool::new();
    let within = squarings(&mut pool, 3);
    let beyond = squarings(&mut pool, 4);
    assert!(!beyond_caps(&pool, &within));
    assert!(beyond_caps(&pool, &beyond));
    assert!(exact_limits(&pool, &beyond).lemmas < exact_limits(&pool, &within).lemmas);
}
