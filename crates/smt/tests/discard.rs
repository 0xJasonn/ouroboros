//! Discarding or releasing prefetched queries kills the solvers still on them and reaps
//! them: none is left running or as a zombie. In a file of their own because they count
//! this process's children, which other tests running at the same time would add to; the
//! test runner gives each test its own process. Needs `bitwuzla` on PATH, and Linux's
//! `/proc`.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::time::{Duration, Instant};

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprPool, Sort, Width};
use ouroboros_smt::{Script, Solver, print};

/// This process's child processes, running or zombie, by their state letter.
fn children() -> Vec<String> {
    let me = std::process::id().to_string();
    std::fs::read_dir("/proc")
        .unwrap()
        .filter_map(|entry| {
            let stat = std::fs::read_to_string(entry.ok()?.path().join("stat")).ok()?;
            // `pid (comm) state ppid ...`, where comm may hold spaces and parentheses.
            let (_, rest) = stat.rsplit_once(')')?;
            let mut fields = rest.split_whitespace();
            let state = fields.next()?;
            (fields.next()? == me).then(|| state.to_owned())
        })
        .collect()
}

/// Queries Bitwuzla takes far longer than a test to solve: factoring the 216-bit product
/// of the Mersenne primes 2^127 - 1 and 2^89 - 1, under different names.
fn slow_queries(pool: &mut ExprPool, count: usize) -> Vec<Script> {
    let word = Sort::BitVec(Width::WORD);
    let p = (U256::from(1u8) << 127) - U256::from(1u8);
    let q = (U256::from(1u8) << 89) - U256::from(1u8);
    (0..count)
        .map(|index| {
            let x = pool.var(&format!("x{index}"), word).unwrap();
            let y = pool.var(&format!("y{index}"), word).unwrap();
            let times = pool.bin(BinOp::Mul, x, y).unwrap();
            let target = pool.word(p * q);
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
            print(pool, query).unwrap()
        })
        .collect()
}

/// Waits until `count` children run, or fails after a while.
fn until_running(count: usize) {
    let start = Instant::now();
    while children().len() < count {
        assert!(
            start.elapsed() < Duration::from_secs(30),
            "children: {:?}",
            children()
        );
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn discarding_and_dropping_leave_no_solver_behind() {
    let mut pool = ExprPool::new();
    let queries = slow_queries(&mut pool, 3);
    // Two running and one queued: discard kills both and drops the third.
    let solver = Solver::default().with_threads(3);
    let tickets: Vec<_> = queries
        .iter()
        .map(|script| solver.prefetch(&pool, script).unwrap())
        .collect();
    until_running(2);
    solver.discard_prefetched();
    assert_eq!(children(), Vec::<String>::new());
    assert!(tickets.iter().all(|ticket| !solver.pending(ticket)));
    // Dropping the last clone discards too.
    let clone = solver.clone();
    drop(solver);
    clone.prefetch(&pool, &queries[0]).unwrap();
    until_running(1);
    drop(clone);
    assert_eq!(children(), Vec::<String>::new());
}

/// Waits until no child is left, running or zombie, or fails after a while.
fn until_reaped() {
    let start = Instant::now();
    while !children().is_empty() {
        assert!(
            start.elapsed() < Duration::from_secs(30),
            "children: {:?}",
            children()
        );
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn releasing_a_prefetch_stops_its_solvers_once_no_other_holds_it() {
    let mut pool = ExprPool::new();
    let queries = slow_queries(&mut pool, 1);
    let solver = Solver::default().with_threads(3);
    let first = solver.prefetch(&pool, &queries[0]).unwrap();
    let second = solver.prefetch(&pool, &queries[0]).unwrap();
    until_running(1);
    solver.release(first);
    // The abstracted query is easy: its race may already be answered, with the native query
    // chained after it now running for the second holder.
    // Between the race's answer and the chained query's start no solver runs, so wait for
    // either; a release that stopped the second holder's solvers leaves neither.
    let start = Instant::now();
    while children().is_empty() && !solver.answered(&second) {
        assert!(
            solver.pending(&second) || solver.answered(&second),
            "the second holder's query was dropped"
        );
        assert!(
            start.elapsed() < Duration::from_secs(30),
            "no solver runs for the second holder and it has no answer"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    solver.release(second.clone());
    assert!(!solver.pending(&second));
    until_reaped();
}
