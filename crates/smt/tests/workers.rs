//! Prefetched queries: a worker's answer is the one `check` gives without workers, and
//! the memory limit answers unknown. Needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};
use ouroboros_smt::{Solver, SolverError, SolverKind, Verdict, print, query_hash};

const WORD: Sort = Sort::BitVec(Width::WORD);

/// Aborts the test binary if the test that holds it runs past `seconds`: a waiting loop
/// that never ends then fails the run at once instead of hanging it.
struct Watchdog(Option<std::sync::mpsc::Sender<()>>);

impl Watchdog {
    fn new(seconds: u64) -> Self {
        let (done, wait) = std::sync::mpsc::channel::<()>();
        std::thread::spawn(move || {
            if wait.recv_timeout(std::time::Duration::from_secs(seconds))
                == Err(std::sync::mpsc::RecvTimeoutError::Timeout)
            {
                #[expect(clippy::print_stderr, reason = "abort says nothing about why")]
                {
                    eprintln!("a test ran past its {seconds} s watchdog; aborting");
                }
                std::process::abort();
            }
        });
        Self(Some(done))
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        // The watchdog thread may have ended already; then there is nothing to cancel.
        self.0.take().map(|done| done.send(()).ok());
    }
}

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

/// A verdict as text, to compare runs.
fn shown(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Sat(model) | Verdict::SatAbstracted(model) => format!("sat {model:?}"),
        Verdict::Unsat => String::from("unsat"),
        Verdict::Unknown { reason } => format!("unknown {reason}"),
    }
}

#[test]
fn races_are_recorded_once_asked_for_and_taken_once() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let sat = factoring(&mut pool, U256::from(143u8));
    let unsat = factoring(&mut pool, U256::from(13u8));
    let (sat, unsat) = (print(&pool, sat).unwrap(), print(&pool, unsat).unwrap());
    let solver = Solver::default().with_threads(3);
    solver.check(&pool, &sat).unwrap();
    assert!(solver.take_race_log().is_empty(), "not asked for yet");
    solver.log_races();
    for script in [&sat, &unsat] {
        solver.check(&pool, script).unwrap();
    }
    let records: Vec<(u64, usize, bool, &str, Option<SolverKind>)> = solver
        .take_race_log()
        .iter()
        .map(|race| (race.hash, race.bytes, race.wanted, race.outcome, race.by))
        .collect();
    // Each factoring is asked first with the product uninterpreted, where any factors do,
    // and then for real.
    let expected: Vec<(u64, usize, bool, &str, Option<SolverKind>)> =
        [(&sat, "sat"), (&unsat, "unsat")]
            .iter()
            .flat_map(|(script, outcome)| {
                [
                    (script.abstracted_text().unwrap(), "sat"),
                    (script.text(), *outcome),
                ]
            })
            .map(|(text, outcome)| {
                (
                    query_hash(text),
                    text.len(),
                    true,
                    outcome,
                    Some(SolverKind::Bitwuzla),
                )
            })
            .collect();
    assert_eq!(records, expected);
    assert!(solver.take_race_log().is_empty(), "taken already");
}

#[test]
fn a_workers_answer_is_the_one_check_gives_alone() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let sat = factoring(&mut pool, U256::from(143u8));
    // 13 is prime.
    let unsat = factoring(&mut pool, U256::from(13u8));
    let scripts = [print(&pool, sat).unwrap(), print(&pool, unsat).unwrap()];
    let alone = Solver::default();
    let ahead = Solver::default().with_threads(3);
    for (asked, script) in scripts.iter().enumerate() {
        let ticket = ahead.prefetch(&pool, script).unwrap();
        // Queued until a worker takes it, then running until answered.
        ahead.wait_any(&[&ticket]);
        assert!(ahead.answered(&ticket));
        let expected = shown(&alone.check(&pool, script).unwrap());
        assert_eq!(shown(&ahead.check(&pool, script).unwrap()), expected);
        // Taken: asked again, it is solved again.
        assert!(!ahead.answered(&ticket) && !ahead.pending(&ticket));
        assert_eq!(shown(&ahead.check(&pool, script).unwrap()), expected);
        // Each check asks the abstracted query, whose model fails, then the real one,
        // which the abstracted one's answer set going: only the abstracted one asked
        // again is a miss. Whether a worker has started on the real one by the time it is
        // asked for depends on the threads, so answered and unstarted count together.
        let lookups = ahead.lookups();
        assert_eq!(
            (lookups.answered + lookups.unstarted, lookups.missed),
            (3 * (asked + 1), asked + 1),
            "{lookups:?}"
        );
    }
}

#[test]
fn a_query_prefetched_twice_is_solved_once_and_answered_twice() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    let solver = Solver::default().with_threads(3);
    solver.log_races();
    let first = solver.prefetch(&pool, &script).unwrap();
    let second = solver.prefetch(&pool, &script).unwrap();
    solver.wait_any(&[&first]);
    for ticket in [&first, &second] {
        assert!(solver.answered(ticket));
        assert!(matches!(solver.check(&pool, &script), Ok(Verdict::Sat(_))));
    }
    assert!(!solver.answered(&second) && !solver.pending(&second));
    // The abstracted query and the real one it set going, each solved once and answered
    // twice; whether the real one had started when first asked for depends on the threads.
    let lookups = solver.lookups();
    assert_eq!(
        (lookups.answered + lookups.unstarted, lookups.missed),
        (4, 0),
        "{lookups:?}"
    );
    assert_eq!(solver.take_race_log().len(), 2);
}

#[test]
fn an_answer_not_started_takes_the_slot_kept_free() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    // Prefetched queries leave one of the two threads free, and the other is on a query
    // it takes long to solve, so check finds this one queued and it runs in the free one.
    let solver = Solver::default().with_threads(2);
    // The 216-bit product of the Mersenne primes 2^127 - 1 and 2^89 - 1.
    let p = (U256::from(1u8) << 127) - U256::from(1u8);
    let q = (U256::from(1u8) << 89) - U256::from(1u8);
    let blocker = factoring(&mut pool, p * q);
    let blocker = print(&pool, blocker).unwrap();
    solver.prefetch(&pool, &blocker).unwrap();
    let ticket = solver.prefetch(&pool, &script).unwrap();
    // Time for a worker to start the query, had the cap on speculative runs let it.
    // Checked at once, the check would almost always find it queued either way.
    std::thread::sleep(std::time::Duration::from_millis(300));
    assert!(matches!(solver.check(&pool, &script), Ok(Verdict::Sat(_))));
    assert!(!solver.pending(&ticket));
    assert_eq!(solver.lookups().unstarted, 1);
    solver.discard_prefetched();
}

#[test]
fn no_answer_outlives_a_discard() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    let solver = Solver::default().with_threads(3);
    // The job is queued, running or done when the discard comes, and a worker that
    // finishes during it must not leave its answer behind.
    for round in 1..=50 {
        let ticket = solver.prefetch(&pool, &script).unwrap();
        solver.discard_prefetched();
        assert!(!solver.answered(&ticket) && !solver.pending(&ticket));
        // Nothing left to wait for.
        solver.wait_any(&[&ticket]);
        assert!(matches!(solver.check(&pool, &script), Ok(Verdict::Sat(_))));
        assert_eq!(solver.lookups().missed, round);
    }
}

#[test]
fn without_workers_nothing_is_prefetched() {
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    assert!(Solver::default().prefetch(&pool, &script).is_none());
    assert!(
        Solver::default()
            .with_threads(1)
            .prefetch(&pool, &script)
            .is_none()
    );
}

#[test]
fn a_prefetched_error_is_reported_when_asked_for() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    let solver = Solver::new("/nonexistent/bitwuzla").with_threads(2);
    let ticket = solver.prefetch(&pool, &script).unwrap();
    solver.wait_any(&[&ticket]);
    assert!(matches!(
        solver.check(&pool, &script),
        Err(SolverError::Spawn { .. })
    ));
}

#[test]
fn the_memory_limit_answers_unknown() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let query = factoring(&mut pool, U256::from(143u8));
    let script = print(&pool, query).unwrap();
    assert!(matches!(
        Solver::default().check(&pool, &script),
        Ok(Verdict::Sat(_))
    ));
    // Factoring (2^61 - 1)(2^31 - 1) is hard: Bitwuzla 0.9.1 runs out of a 40 MB address
    // space, twice a 20 MB limit, within a second, where it would otherwise search on.
    let product = U256::from((1u128 << 61) - 1) * U256::from((1u128 << 31) - 1);
    let hard = factoring(&mut pool, product);
    let hard = print(&pool, hard).unwrap();
    for solver in [
        Solver::default().with_memory_limit_mb(Some(20)),
        Solver::default()
            .with_memory_limit_mb(Some(20))
            .with_threads(2),
    ] {
        if let Some(ticket) = solver.prefetch(&pool, &hard) {
            solver.wait_any(&[&ticket]);
        }
        let result = solver.check(&pool, &hard);
        let Ok(Verdict::Unknown { reason }) = &result else {
            panic!("expected unknown, got {result:?}");
        };
        assert!(reason.contains("memory limit 20 MB"), "{reason}");
    }
}

/// `x + 3 == target`: linear, so asked in one stage.
fn sum_is(pool: &mut ExprPool, target: u64) -> ExprId {
    let x = pool.var("x", WORD).unwrap();
    let three = pool.word(U256::from(3u8));
    let sum = pool.bin(BinOp::Add, x, three).unwrap();
    let target = pool.word(U256::from(target));
    pool.eq(sum, target).unwrap()
}

#[test]
fn a_prefetched_answer_carries_its_head_start_and_a_cold_one_none() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let solver = Solver::default().with_threads(3);
    let prefetched = sum_is(&mut pool, 10);
    let prefetched = print(&pool, prefetched).unwrap();
    let started = std::time::Instant::now();
    // Held twice, so the first answer is taken while the race is still held, and the
    // second as the race is dropped.
    let ticket = solver.prefetch(&pool, &prefetched).unwrap();
    solver.prefetch(&pool, &prefetched).unwrap();
    solver.wait_any(&[&ticket]);
    let answered = started.elapsed();
    // Asked for well after it ended: the head start stops at its end.
    std::thread::sleep(std::time::Duration::from_millis(500));
    for _ in 0..2 {
        let checked = solver.check_by(&pool, &prefetched).unwrap();
        assert!(matches!(checked.verdict, Verdict::Sat(_)));
        assert!(
            !checked.ahead.is_zero() && checked.ahead <= answered,
            "{:?} against {answered:?}",
            checked.ahead
        );
    }
    let cold = sum_is(&mut pool, 11);
    let cold = print(&pool, cold).unwrap();
    for solver in [&solver, &Solver::default()] {
        let checked = solver.check_by(&pool, &cold).unwrap();
        assert!(matches!(checked.verdict, Verdict::Sat(_)));
        assert!(checked.ahead.is_zero(), "{:?}", checked.ahead);
    }
}

/// A ticket is settled once nothing it asks is left to solve: a linear query when its one
/// stage is answered, a product's when the real query its abstracted answer chained is
/// answered too, so `check` then answers from the prefetch.
#[test]
fn a_ticket_is_settled_once_its_last_stage_is_answered() {
    let _watchdog = Watchdog::new(120);
    let mut pool = ExprPool::new();
    let solver = Solver::default().with_threads(3);
    let linear = sum_is(&mut pool, 10);
    let linear = print(&pool, linear).unwrap();
    let ticket = solver.prefetch(&pool, &linear).unwrap();
    solver.wait_any(&[&ticket]);
    assert!(solver.settled(&ticket));
    let product = factoring(&mut pool, U256::from(143u8));
    let product = print(&pool, product).unwrap();
    let ticket = solver.prefetch(&pool, &product).unwrap();
    while !solver.settled(&ticket) {
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    let checked = solver.check_by(&pool, &product).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)));
    assert!(!checked.ahead.is_zero(), "answered from the prefetch");
}
