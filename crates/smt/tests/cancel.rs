//! Giving up a check in flight: it answers unknown promptly, with workers and without, and the
//! solver answers the next query as before. Needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::thread;
use std::time::{Duration, Instant};

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};
use ouroboros_smt::{Cancel, Solver, Verdict, print};

const WORD: Sort = Sort::BitVec(Width::WORD);

/// `x * y == product` with both factors above 1 and below 2^128.
fn factoring(pool: &mut ExprPool, product: U256) -> ExprId {
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let times = pool.bin(BinOp::Mul, x, y).unwrap();
    let target = pool.word(product);
    let (one, bound) = (
        pool.word(U256::from(1u8)),
        pool.word(U256::from(1u8) << 128),
    );
    let mut query = pool.eq(times, target).unwrap();
    for var in [x, y] {
        let above = pool.ult(one, var).unwrap();
        let below = pool.ult(var, bound).unwrap();
        query = pool.and(query, above).unwrap();
        query = pool.and(query, below).unwrap();
    }
    query
}

/// The product of the Mersenne primes `2^89 - 1` and `2^107 - 1`: factoring it takes Bitwuzla
/// far longer than any test waits.
fn semiprime() -> U256 {
    let one = U256::from(1u8);
    ((one << 89) - one) * ((one << 107) - one)
}

/// The hard query checked by `solver`, cancelled from another thread after 200 ms; the verdict
/// and how long the check took.
fn cancelled_check(solver: &Solver) -> (Verdict, Duration) {
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, semiprime());
    let script = print(&pool, query).unwrap();
    let cancel = Cancel::default();
    let started = Instant::now();
    let checked = thread::scope(|scope| {
        scope.spawn(|| {
            thread::sleep(Duration::from_millis(200));
            cancel.cancel();
        });
        solver.check_until(&pool, &script, &cancel)
    });
    (checked.unwrap().verdict, started.elapsed())
}

fn assert_given_up(solver: &Solver) {
    let (verdict, took) = cancelled_check(solver);
    assert!(
        matches!(&verdict, Verdict::Unknown { reason } if reason.contains("given up")),
        "{verdict:?}"
    );
    assert!(took < Duration::from_secs(10), "{took:?}");
    // The solver is free for the next query.
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    assert!(matches!(solver.check(&pool, &script), Ok(Verdict::Sat(_))));
}

#[test]
fn a_cancel_gives_up_a_check_with_workers() {
    assert_given_up(&Solver::default().with_time_limit_ms(60_000).with_threads(3));
}

#[test]
fn a_cancel_gives_up_a_check_without_workers() {
    assert_given_up(&Solver::default().with_time_limit_ms(60_000));
}

/// Cancelled before it starts, a check asks no solver.
#[test]
fn a_check_cancelled_first_asks_nothing() {
    let solver = Solver::default().with_threads(3);
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    let cancel = Cancel::default();
    cancel.cancel();
    let checked = solver.check_until(&pool, &script, &cancel).unwrap();
    assert!(
        matches!(checked.verdict, Verdict::Unknown { .. }),
        "{:?}",
        checked.verdict
    );
    assert_eq!(solver.lookups().missed, 0);
}
