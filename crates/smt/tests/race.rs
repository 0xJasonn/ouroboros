//! Racing solvers on a query: who decides, whose model is reported, disagreements, rivals
//! that fail, and stopping rivals for main runs. The rivals are stand-in scripts or cvc5.
//! Needs `bitwuzla` and `cvc5` on PATH.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprPool, Sort, Width};
use ouroboros_smt::{Script, Solver, SolverKind, Verdict, print};

const WORD: Sort = Sort::BitVec(Width::WORD);

/// A directory of this test process's own, so parallel runs never share a file.
fn scratch() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("race-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Writes `script` to `path` from a child process. Written from this process, a test thread
/// forking at that moment hands the open file to its child until it execs, and starting
/// the script meanwhile fails with ETXTBSY ("Text file busy").
fn write_executable(path: &Path, script: &str) {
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

/// A stand-in solver that reads the query up to `check-sat`, then runs `then`, a bash
/// snippet that sees the query in `$query`. `exec real "$@"` hands the query and the rest
/// of the conversation to the real solver `real`.
fn fake(name: &str, then: &str) -> PathBuf {
    let path = scratch().join(name);
    let script = format!(
        "#!/usr/bin/env bash\nquery=\"\"\nwhile IFS= read -r line; do\n  query+=\"$line\"$'\\n'\n  [[ $line == \"(check-sat)\" ]] && break\ndone\n{then}\n"
    );
    write_executable(&path, &script);
    path
}

/// Waits `seconds` in the shell itself: a `sleep` child would outlive a kill of the
/// script and hold its output open until it ended. Nothing arrives on stdin meanwhile.
fn pause(seconds: f64) -> String {
    format!("read -r -t {seconds} _")
}

/// Hands the conversation to `program` after `seconds`.
fn late(program: &str, seconds: f64) -> String {
    format!(
        "{}\nexec {program} \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
        pause(seconds)
    )
}

/// `x * y == product` with both factors above 1 and below 2^128, in variables named `name`.
fn factoring(pool: &mut ExprPool, name: &str, product: U256) -> Script {
    let x = pool.var(&format!("{name}_x"), WORD).unwrap();
    let y = pool.var(&format!("{name}_y"), WORD).unwrap();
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
    print(pool, query).unwrap()
}

fn sat(pool: &mut ExprPool, name: &str) -> Script {
    factoring(pool, name, U256::from(143u8))
}

/// 13 is prime.
fn unsat(pool: &mut ExprPool, name: &str) -> Script {
    factoring(pool, name, U256::from(13u8))
}

/// `2 * x == target`, in a variable named `name`: linear, so a race's other solvers wait
/// for its leader, where on a product of unknowns they start at once. Unsat for an odd
/// `target`.
fn doubling(pool: &mut ExprPool, name: &str, target: u8) -> Script {
    let x = pool.var(&format!("{name}_x"), WORD).unwrap();
    let two = pool.word(U256::from(2u8));
    let twice = pool.bin(BinOp::Mul, two, x).unwrap();
    let target = pool.word(U256::from(target));
    let query = pool.eq(twice, target).unwrap();
    print(pool, query).unwrap()
}

fn racing(bitwuzla: &Path, rivals: Vec<(SolverKind, PathBuf)>, threads: usize) -> Solver {
    Solver::new(bitwuzla)
        .with_time_limit_ms(60_000)
        .with_rivals(rivals)
        .with_threads(threads)
}

#[test]
fn a_rivals_unsat_decides() {
    let bitwuzla = fake("unsat-slow-bitwuzla", &late("bitwuzla", 30.0));
    let rival = fake("unsat-now", "echo unsat");
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let script = unsat(&mut pool, "a");
    let start = Instant::now();
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
    assert!(start.elapsed() < Duration::from_secs(20));
    assert_eq!(solver.decided().get(&SolverKind::Cvc5), Some(&1));
}

#[test]
fn a_rivals_sat_waits_for_bitwuzlas_model() {
    let bitwuzla = fake("sat-slow-bitwuzla", &late("bitwuzla", 1.0));
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, "cvc5".into())], 2);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
    assert!(!checked.fallback);
}

#[test]
fn with_bitwuzla_at_its_limit_the_rivals_model_is_the_answer() {
    let bitwuzla = fake("limit-bitwuzla", &format!("{}\necho unknown", pause(0.5)));
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, "cvc5".into())], 2);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    // Checked against the query like any model.
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
    assert!(checked.fallback);
}

#[test]
fn a_disagreement_is_unknown() {
    let bitwuzla = fake(
        "disagreeing-bitwuzla",
        &format!("{}\necho unsat", pause(1.0)),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, "cvc5".into())], 2);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    let Verdict::Unknown { reason } = &checked.verdict else {
        panic!("expected unknown, got {checked:?}");
    };
    assert_eq!(reason, "solvers disagree: cvc5 sat, bitwuzla unsat");
}

#[test]
fn under_fastest_the_first_sat_decides() {
    let bitwuzla = fake("fastest-slow-bitwuzla", &late("bitwuzla", 30.0));
    let solver =
        racing(&bitwuzla, vec![(SolverKind::Cvc5, "cvc5".into())], 2).with_race_fastest(true);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let start = Instant::now();
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
    // First in, not a stand-in for a Bitwuzla that gave up.
    assert!(!checked.fallback);
    assert!(start.elapsed() < Duration::from_secs(20));
}

#[test]
fn unknown_only_once_every_solver_gave_up_and_names_each() {
    let bitwuzla = fake("unknown-bitwuzla", "echo unknown");
    let rival = fake("unknown-later", &format!("{}\necho unknown", pause(0.5)));
    let solver = racing(&bitwuzla, vec![(SolverKind::Yices, rival)], 2);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    let Verdict::Unknown { reason } = &checked.verdict else {
        panic!("expected unknown, got {checked:?}");
    };
    assert_eq!(
        reason,
        "bitwuzla answered unknown (time limit 60000 ms); yices answered unknown (time limit 60 s)"
    );
}

#[test]
fn without_rivals_the_reason_is_bitwuzlas_alone() {
    let bitwuzla = fake("alone-unknown-bitwuzla", "echo unknown");
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    for threads in [1, 2] {
        let checked = racing(&bitwuzla, Vec::new(), threads)
            .check_by(&pool, &script)
            .unwrap();
        let Verdict::Unknown { reason } = &checked.verdict else {
            panic!("expected unknown, got {checked:?}");
        };
        assert_eq!(reason, "bitwuzla answered unknown (time limit 60000 ms)");
    }
}

#[test]
fn failing_rivals_are_left_out_with_one_warning_each() {
    let bitwuzla = fake("warn-slow-bitwuzla", &late("bitwuzla", 0.6));
    let garbage = fake("garbage", "echo banana");
    let missing = scratch().join("no-such-solver");
    let solver = racing(
        &bitwuzla,
        vec![(SolverKind::Cvc5, garbage), (SolverKind::Yices, missing)],
        3,
    );
    let mut pool = ExprPool::new();
    for name in ["a", "b"] {
        let script = sat(&mut pool, name);
        let checked = solver.check_by(&pool, &script).unwrap();
        assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
        assert_eq!(checked.by, SolverKind::Bitwuzla);
    }
    let warnings = solver.take_warnings();
    assert_eq!(warnings.len(), 2, "{warnings:?}");
    assert!(
        warnings.iter().any(
            |warning| warning.starts_with("cvc5 failed on a final query")
                && warning.contains("banana")
        ),
        "{warnings:?}"
    );
    assert!(
        warnings
            .iter()
            .any(|warning| warning
                .starts_with("yices is left out of the race for the rest of the run")),
        "{warnings:?}"
    );
    assert_eq!(solver.take_warnings(), Vec::<String>::new());
}

#[test]
fn a_main_run_stops_a_rival_for_its_slot() {
    // Bitwuzla is slow on the prefetched query, so its rival joins and takes the second
    // of two slots; the query asked for then needs that slot.
    let bitwuzla = fake(
        "preempt-bitwuzla",
        "[[ $query == *alpha* ]] && read -r -t 30 _\nexec bitwuzla \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
    );
    let rival = fake("preempt-rival", &format!("{}\necho unknown", pause(30.0)));
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let speculative = sat(&mut pool, "alpha");
    let asked = sat(&mut pool, "beta");
    solver.prefetch(&pool, &speculative).unwrap();
    std::thread::sleep(Duration::from_secs(1));
    let start = Instant::now();
    let checked = solver.check_by(&pool, &asked).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert!(start.elapsed() < Duration::from_secs(10));
    solver.discard_prefetched();
}

/// How many lines `log` has: how many times a stand-in logged a start there.
fn starts(log: &Path) -> usize {
    std::fs::read_to_string(log).map_or(0, |text| text.lines().count())
}

#[test]
fn a_query_asked_for_with_a_slot_free_stops_no_rival() {
    // Alpha's Bitwuzla and rival take two of four slots; beta's Bitwuzla takes a third. A
    // stopped rival would start again once beta's slot freed. Beta's rival gets the fourth:
    // with three slots, a Bitwuzla slowed past `ESCALATION` by load left that rival a main
    // run, which stops alpha's rival, as it should.
    let started = fresh("free-slot-started");
    let bitwuzla = fake(
        "free-slot-bitwuzla",
        &format!(
            "[[ $query == *alpha_x* ]] && {{ {}; echo unknown; exit 0; }}\nexec bitwuzla \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
            pause(30.0)
        ),
    );
    let rival = fake(
        "free-slot-rival",
        &format!(
            "{}\n{}; echo unknown",
            logged(&started, "cvc5", "alpha"),
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 4);
    let mut pool = ExprPool::new();
    let alpha = unsat(&mut pool, "alpha");
    let beta = sat(&mut pool, "beta");
    solver.prefetch(&pool, &alpha).unwrap();
    std::thread::sleep(Duration::from_millis(600));
    assert_eq!(starts(&started), 1);
    let checked = solver.check_by(&pool, &beta).unwrap();
    assert_eq!(checked.by, SolverKind::Bitwuzla, "{checked:?}");
    std::thread::sleep(Duration::from_millis(600));
    assert_eq!(starts(&started), 1);
    solver.discard_prefetched();
}

#[test]
fn a_query_asked_for_stops_a_rival_of_another_one_asked_for() {
    // Held's Bitwuzla and rival take both slots for 8 s; the query asked for next gets a
    // slot at once only by stopping held's rival.
    let bitwuzla = fake(
        "asked-asked-bitwuzla",
        &format!(
            "[[ $query == *held_x* ]] && {{ {}; echo unknown; exit 0; }}\nexec bitwuzla \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
            pause(8.0)
        ),
    );
    let rival = fake(
        "asked-asked-rival",
        &format!("{}; echo unknown", pause(8.0)),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let held = unsat(&mut pool, "held");
    let next = sat(&mut pool, "next");
    std::thread::scope(|scope| {
        let holding = scope.spawn(|| solver.check_by(&pool, &held).unwrap());
        std::thread::sleep(Duration::from_millis(600));
        let start = Instant::now();
        let checked = solver.check_by(&pool, &next).unwrap();
        assert_eq!(checked.by, SolverKind::Bitwuzla, "{checked:?}");
        let took = start.elapsed();
        assert!(took < Duration::from_secs(4), "{took:?}");
        holding.join().unwrap();
    });
}

#[test]
fn a_race_that_ends_leaves_the_others_rivals_due() {
    // Slow's Bitwuzla holds for 8 s, and its rival decides once it starts: at once, as a
    // product of unknowns has no race delay. Quick, asked for 50 ms in, is decided at once.
    let bitwuzla = fake(
        "ends-others-bitwuzla",
        &format!(
            "[[ $query == *slow_x* ]] && {{ {}; echo unknown; exit 0; }}\necho unsat",
            pause(8.0)
        ),
    );
    let rival = fake(
        "ends-others-rival",
        &format!(
            "[[ $query == *slow_x* ]] && {{ echo unsat; exit 0; }}\n{}; echo unknown",
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 3);
    let mut pool = ExprPool::new();
    let slow = unsat(&mut pool, "slow");
    let quick = unsat(&mut pool, "quick");
    std::thread::scope(|scope| {
        let start = Instant::now();
        let holding = scope.spawn(|| solver.check_by(&pool, &slow).unwrap());
        std::thread::sleep(Duration::from_millis(50));
        let checked = solver.check_by(&pool, &quick).unwrap();
        assert_eq!(checked.by, SolverKind::Bitwuzla, "{checked:?}");
        let checked = holding.join().unwrap();
        assert_eq!(checked.by, SolverKind::Cvc5, "{checked:?}");
        let took = start.elapsed();
        assert!(took < Duration::from_secs(4), "{took:?}");
    });
}

#[test]
fn a_main_run_stops_a_speculative_races_rival_before_one_asked_for() {
    // Four slots: the Bitwuzla runs and rivals of `wanted`, asked for, and of `spec`,
    // prefetched, in either order. A third query asked for stops spec's rival, the one
    // that starts again once that query's slot frees. Its Bitwuzla answers at once: one
    // still running when its own rival escalates would stop wanted's rival too.
    for spec_first in [false, true] {
        let (wanted_starts, spec_starts) = (fresh("victim-wanted"), fresh("victim-spec"));
        let bitwuzla = fake(
            "victim-bitwuzla",
            &format!(
                "[[ $query == *wanted_x* || $query == *spec_x* ]] && {{ {}; echo unknown; exit 0; }}\necho unsat",
                pause(6.0)
            ),
        );
        let rival = fake(
            "victim-rival",
            &format!(
                "{}\n{}\n{}; echo unknown",
                logged(&wanted_starts, "cvc5", "wanted"),
                logged(&spec_starts, "cvc5", "spec"),
                pause(6.0)
            ),
        );
        let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 4);
        let mut pool = ExprPool::new();
        let wanted = unsat(&mut pool, "wanted");
        let spec = unsat(&mut pool, "spec");
        let third = unsat(&mut pool, "third");
        std::thread::scope(|scope| {
            if spec_first {
                solver.prefetch(&pool, &spec).unwrap();
                std::thread::sleep(Duration::from_millis(600));
            }
            let holding = scope.spawn(|| solver.check_by(&pool, &wanted).unwrap());
            std::thread::sleep(Duration::from_millis(600));
            if !spec_first {
                solver.prefetch(&pool, &spec).unwrap();
                std::thread::sleep(Duration::from_millis(600));
            }
            let both = (starts(&wanted_starts), starts(&spec_starts));
            assert_eq!(both, (1, 1), "spec first: {spec_first}");
            let checked = solver.check_by(&pool, &third).unwrap();
            assert_eq!(checked.by, SolverKind::Bitwuzla, "{checked:?}");
            std::thread::sleep(Duration::from_millis(600));
            let both = (starts(&wanted_starts), starts(&spec_starts));
            assert_eq!(both, (1, 2), "spec first: {spec_first}");
            holding.join().unwrap();
        });
        solver.discard_prefetched();
    }
}

#[test]
fn where_bitwuzla_won_eight_races_a_rival_with_no_slot_still_escalates() {
    // As in a_rival_with_no_slot_starts_as_a_main_run_a_second_after_it_was_due, once
    // Bitwuzla has won 8 races of the class. A rival with no slot never
    // runs, so it never wins either: escalating only where a rival had won kept rivals out
    // for good once Bitwuzla won the first races.
    let bitwuzla = fake(
        "won-escalate-bitwuzla",
        &format!(
            "[[ $query == *train* ]] && {{ echo unsat; exit 0; }}\n[[ $query == *alpha* ]] && {{ {}; echo unknown; exit 0; }}\n{}\necho unsat",
            pause(8.0),
            pause(3.0)
        ),
    );
    let rival = fake(
        "won-escalate-rival",
        &format!(
            "[[ $query == *beta* ]] && {{ echo unsat; exit 0; }}\n{}\necho unknown",
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 3);
    let mut pool = ExprPool::new();
    for round in 0..8 {
        let train = unsat(&mut pool, &format!("train{round}"));
        assert_eq!(
            solver.check_by(&pool, &train).unwrap().by,
            SolverKind::Bitwuzla
        );
    }
    let alpha = unsat(&mut pool, "alpha");
    let beta = unsat(&mut pool, "beta");
    solver.prefetch(&pool, &alpha).unwrap();
    std::thread::sleep(Duration::from_millis(100));
    solver.prefetch(&pool, &beta).unwrap();
    let start = Instant::now();
    let checked = solver.check_by(&pool, &beta).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
    let took = start.elapsed();
    assert!(took < Duration::from_millis(2_500), "{took:?}");
    solver.discard_prefetched();
}

#[test]
fn a_freed_slot_goes_to_a_started_races_rival_before_a_new_race() {
    // Three slots. On a product of unknowns a rival is due as soon as the leader has
    // started, so the slot free after alpha's Bitwuzla goes to alpha's rival, which decides
    // at once, rather than to the Bitwuzla of beta, gamma or delta, the last two of which
    // would hold it for 30 s.
    let bitwuzla = fake(
        "freed-bitwuzla",
        &format!(
            "[[ $query == *beta_x* ]] && {{ {}; echo unsat; exit 0; }}\n{}; echo unknown",
            pause(0.6),
            pause(30.0)
        ),
    );
    let rival = fake(
        "freed-rival",
        &format!(
            "[[ $query == *alpha_x* ]] && {{ echo unsat; exit 0; }}\n{}; echo unknown",
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 3);
    let mut pool = ExprPool::new();
    let queries: Vec<Script> = ["alpha", "beta", "gamma", "delta"]
        .into_iter()
        .map(|name| unsat(&mut pool, name))
        .collect();
    for query in &queries {
        solver.prefetch(&pool, query).unwrap();
    }
    let start = Instant::now();
    let checked = solver.check_by(&pool, &queries[0]).unwrap();
    assert_eq!(checked.by, SolverKind::Cvc5, "{checked:?}");
    let took = start.elapsed();
    assert!(took < Duration::from_secs(5), "{took:?}");
    solver.discard_prefetched();
}

#[test]
fn a_new_prefetched_race_stops_no_rival() {
    // Three slots: Bitwuzla on held, asked for, and on alpha, prefetched, and alpha's rival
    // once held's has given up. Beta, prefetched then, has room for a speculative main run
    // but no free slot: it waits rather than stop alpha's rival.
    let started = fresh("no-stop-started");
    let bitwuzla = fake(
        "no-stop-bitwuzla",
        &format!(
            "{}\n[[ $query == *held_x* ]] && {{ {}; echo unsat; exit 0; }}\n{}; echo unknown",
            logged(&started, "bitwuzla", "beta"),
            pause(3.0),
            pause(30.0)
        ),
    );
    let rival = fake(
        "no-stop-rival",
        &format!(
            "[[ $query == *held_x* ]] && {{ echo unknown; exit 0; }}\n{}; echo unknown",
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 3);
    let mut pool = ExprPool::new();
    let held = unsat(&mut pool, "held");
    let alpha = unsat(&mut pool, "alpha");
    let beta = unsat(&mut pool, "beta");
    std::thread::scope(|scope| {
        solver.prefetch(&pool, &alpha).unwrap();
        let holding = scope.spawn(|| solver.check_by(&pool, &held).unwrap());
        std::thread::sleep(Duration::from_millis(600));
        solver.prefetch(&pool, &beta).unwrap();
        std::thread::sleep(Duration::from_millis(600));
        assert!(!started.exists(), "{:?}", std::fs::read_to_string(&started));
        assert_eq!(holding.join().unwrap().by, SolverKind::Bitwuzla);
    });
    solver.discard_prefetched();
}

#[test]
fn a_rival_with_no_slot_starts_as_a_main_run_a_second_after_it_was_due() {
    // Three slots: Bitwuzla on both prefetched queries, and alpha's rival, which joined
    // first. Beta's rival finds no idle slot; once it escalates it stops alpha's rival and
    // answers at once, long before beta's Bitwuzla would.
    let bitwuzla = fake("escalate-bitwuzla", &late("bitwuzla", 30.0));
    let rival = fake(
        "escalate-rival",
        &format!(
            "[[ $query == *beta* ]] && {{ echo unsat; exit 0; }}\n{}\necho unknown",
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 3);
    let mut pool = ExprPool::new();
    let alpha = unsat(&mut pool, "alpha");
    let beta = unsat(&mut pool, "beta");
    solver.prefetch(&pool, &alpha).unwrap();
    std::thread::sleep(Duration::from_millis(100));
    solver.prefetch(&pool, &beta).unwrap();
    let start = Instant::now();
    let checked = solver.check_by(&pool, &beta).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
    let took = start.elapsed();
    assert!(took >= Duration::from_millis(900), "{took:?}");
    assert!(took < Duration::from_secs(15), "{took:?}");
    solver.discard_prefetched();
}

#[test]
fn a_rivals_sat_stops_the_other_rivals_without_a_warning() {
    let bitwuzla = fake("stopped-slow-bitwuzla", &late("bitwuzla", 1.0));
    let slow = fake(
        "stopped-slow-rival",
        &format!("{}\necho unknown", pause(30.0)),
    );
    let solver = racing(
        &bitwuzla,
        vec![(SolverKind::Cvc5, "cvc5".into()), (SolverKind::Yices, slow)],
        3,
    );
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let start = Instant::now();
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
    assert!(start.elapsed() < Duration::from_secs(20));
    assert_eq!(solver.take_warnings(), Vec::<String>::new());
}

#[test]
fn a_rivals_sat_frees_the_other_rivals_slots_before_bitwuzla_answers() {
    // cvc5's sat at once waits for Bitwuzla's model, 2 s on; Yices, ticking into a log
    // every 0.1 s while it runs, has nothing left to add and stops then.
    let ticks = fresh("freed-ticks");
    let bitwuzla = fake("freed-bitwuzla", &late("bitwuzla", 2.0));
    let ticking = fake(
        "freed-ticking",
        &format!(
            "for _ in $(seq 300); do echo tick >> '{}'; {}; done\necho unknown",
            ticks.display(),
            pause(0.1)
        ),
    );
    let solver = racing(
        &bitwuzla,
        vec![
            (SolverKind::Cvc5, "cvc5".into()),
            (SolverKind::Yices, ticking),
        ],
        3,
    );
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
    // About 20 ticks a race if Yices ran until Bitwuzla answered.
    let ticked = starts(&ticks);
    assert!(ticked <= 8, "{ticked} ticks");
}

/// A bash line appending `name` to `log` when the query mentions `query`, for tests that
/// check which solver started on what, in which order.
fn logged(log: &Path, name: &str, query: &str) -> String {
    format!(
        "[[ $query == *{query}_x* ]] && echo {name} >> '{}'",
        log.display()
    )
}

/// The file `name` in this process's scratch directory, absent: left from an earlier run
/// of this process id otherwise.
fn fresh(name: &str) -> PathBuf {
    let path = scratch().join(name);
    std::fs::remove_file(&path).ok();
    path
}

#[test]
fn a_rival_that_won_leads_and_a_prefetched_race_still_leaves_a_slot_free() {
    // Bitwuzla is slow on everything; cvc5 decides `train` at once, waits on `alpha`, and
    // decides `beta` at once.
    let started = fresh("leader-started");
    let bitwuzla = fake(
        "leader-bitwuzla",
        &format!(
            "{}\n{}",
            logged(&started, "bitwuzla", "alpha"),
            late("bitwuzla", 1.0)
        ),
    );
    let rival = fake(
        "leader-rival",
        &format!(
            "[[ $query == *alpha* ]] && {{ {}; echo unknown; exit 0; }}\necho unsat",
            pause(30.0)
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    solver.begin("t");
    let mut pool = ExprPool::new();
    let train = unsat(&mut pool, "train");
    assert_eq!(solver.check_by(&pool, &train).unwrap().by, SolverKind::Cvc5);
    // cvc5 leads now. Alpha's cvc5 takes one slot, and the other stays free for a query
    // asked for: alpha's Bitwuzla, a main run of a race nobody asked for, may not take it.
    let alpha = unsat(&mut pool, "alpha");
    let ticket = solver.prefetch(&pool, &alpha).unwrap();
    std::thread::sleep(Duration::from_millis(1_500));
    assert!(solver.pending(&ticket) && !solver.answered(&ticket));
    // Bitwuzla is a main run of alpha's race even with cvc5 leading: it waits for a slot a
    // speculative main run may take, and doesn't take the free one as a rival would.
    assert!(!started.exists(), "{:?}", std::fs::read_to_string(&started));
    let beta = unsat(&mut pool, "beta");
    let start = Instant::now();
    let checked = solver.check_by(&pool, &beta).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
    // Led by cvc5, so not held up by Bitwuzla's second.
    assert!(
        start.elapsed() < Duration::from_millis(900),
        "{:?}",
        start.elapsed()
    );
    solver.discard_prefetched();
}

#[test]
fn a_rivals_unusable_model_is_unknown_not_an_error() {
    let bitwuzla = fake("unusable-bitwuzla", "echo unknown");
    let rival = fake(
        "unusable-rival",
        "echo sat\nread -r _\necho '((v0 banana))'",
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    let Verdict::Unknown { reason } = &checked.verdict else {
        panic!("expected unknown, got {checked:?}");
    };
    assert!(
        reason.starts_with("cvc5 answered sat, but its model is unusable"),
        "{reason}"
    );
}

#[test]
fn once_the_leader_gives_up_the_others_start_at_once() {
    let bitwuzla = fake("giving-up-bitwuzla", "echo unknown");
    let rival = fake("giving-up-rival", "echo unsat");
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let script = unsat(&mut pool, "a");
    let start = Instant::now();
    let checked = solver.check_by(&pool, &script).unwrap();
    assert_eq!(checked.by, SolverKind::Cvc5);
    // Not after the 250 ms race delay, though a product of unknowns has none anyway.
    assert!(
        start.elapsed() < Duration::from_millis(200),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn a_rival_that_wins_where_bitwuzla_gave_up_leads_next_time() {
    let order = fresh("leader-order");
    let bitwuzla = fake(
        "gave-up-bitwuzla",
        &format!(
            "{}\n{}\necho unknown",
            logged(&order, "bitwuzla", "b"),
            pause(2.0)
        ),
    );
    let rival = fake(
        "gave-up-rival",
        &format!(
            "{}\nexec cvc5 \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
            logged(&order, "cvc5", "b")
        ),
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let first = doubling(&mut pool, "a", 142);
    let checked = solver.check_by(&pool, &first).unwrap();
    assert!(
        checked.fallback && checked.by == SolverKind::Cvc5,
        "{checked:?}"
    );
    let next = doubling(&mut pool, "b", 142);
    assert_eq!(solver.check_by(&pool, &next).unwrap().by, SolverKind::Cvc5);
    let started = std::fs::read_to_string(&order).unwrap();
    assert_eq!(started.lines().next(), Some("cvc5"), "{started}");
}

#[test]
fn a_rival_leaders_sat_starts_bitwuzla_at_once() {
    // cvc5 wins `train` and leads. Its sat at once on `delta` needs Bitwuzla's model, so
    // Bitwuzla starts then at the latest: `delta` is a product of unknowns, with no race
    // delay to wait out.
    let started = fresh("rival-sat-started");
    let bitwuzla = fake(
        "rival-sat-bitwuzla",
        &format!(
            "[[ $query == *train_x* ]] && {{ {}; echo unknown; exit 0; }}\ndate +%s%N > '{}'\nexec bitwuzla \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
            pause(30.0),
            started.display(),
        ),
    );
    let rival = fake(
        "rival-sat-rival",
        "[[ $query == *train_x* ]] && { echo unsat; exit 0; }\nexec cvc5 \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
    );
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 2);
    let mut pool = ExprPool::new();
    let train = unsat(&mut pool, "train");
    assert_eq!(solver.check_by(&pool, &train).unwrap().by, SolverKind::Cvc5);
    let delta = sat(&mut pool, "delta");
    let asked = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap();
    let checked = solver.check_by(&pool, &delta).unwrap();
    assert!(matches!(checked.verdict, Verdict::Sat(_)), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
    let nanos: u64 = std::fs::read_to_string(&started)
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let waited = Duration::from_nanos(nanos).saturating_sub(asked);
    assert!(waited < Duration::from_millis(200), "{waited:?}");
}

#[test]
fn a_rival_that_could_not_start_is_left_out_of_later_races() {
    let started = fresh("left-out-started");
    let bitwuzla = fake(
        "left-out-bitwuzla",
        &format!(
            "[[ $query == *c_x* ]] && {{ {}; echo unknown; exit 0; }}\n{}",
            pause(0.5),
            late("bitwuzla", 0.5)
        ),
    );
    let rival = fresh("left-out-rival");
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival.clone())], 2);
    let mut pool = ExprPool::new();
    let first = sat(&mut pool, "a");
    assert_eq!(
        solver.check_by(&pool, &first).unwrap().by,
        SolverKind::Bitwuzla
    );
    // There now, it would start at once, with Bitwuzla still at work.
    write_executable(
        &rival,
        &format!(
            "#!/usr/bin/env bash\necho cvc5 >> '{}'\nread -r -t 30 _\necho unknown\n",
            started.display()
        ),
    );
    let second = sat(&mut pool, "b");
    assert_eq!(
        solver.check_by(&pool, &second).unwrap().by,
        SolverKind::Bitwuzla
    );
    assert!(!started.exists(), "{:?}", std::fs::read_to_string(&started));
    // Left out, it adds nothing to the reason when Bitwuzla gives up.
    let third = sat(&mut pool, "c");
    let checked = solver.check_by(&pool, &third).unwrap();
    let Verdict::Unknown { reason } = &checked.verdict else {
        panic!("expected unknown, got {checked:?}");
    };
    assert_eq!(reason, "bitwuzla answered unknown (time limit 60000 ms)");
}

#[test]
fn a_query_asked_for_while_it_is_solved_counts_as_answered() {
    let bitwuzla = fake("asked-while-solved-bitwuzla", &late("bitwuzla", 0.5));
    let solver = racing(&bitwuzla, Vec::new(), 2);
    let mut pool = ExprPool::new();
    // Linear, so asked once. A factoring is asked twice, and whether the real query its
    // abstraction's spurious model sets going has started when asked is a race between
    // threads: under load it was sometimes unstarted.
    let script = doubling(&mut pool, "a", 142);
    let ticket = solver.prefetch(&pool, &script).unwrap();
    // A slot is free, so Bitwuzla starts on it at once and is still at work when asked.
    std::thread::sleep(Duration::from_millis(200));
    assert!(solver.pending(&ticket));
    assert!(matches!(solver.check(&pool, &script), Ok(Verdict::Sat(_))));
    let lookups = solver.lookups();
    assert_eq!(
        (lookups.answered, lookups.unstarted, lookups.missed),
        (1, 0, 0),
        "{lookups:?}"
    );
}

/// A bash line that counts the calls of a stand-in in `counter` and sets `$call` to this
/// one's number, from 1.
fn count_calls(counter: &Path) -> String {
    let counter = counter.display();
    format!("call=$(( $(cat '{counter}' 2>/dev/null || echo 0) + 1 ))\necho $call > '{counter}'")
}

#[test]
fn a_stopped_run_reporting_late_leaves_a_new_race_for_the_same_query_alone() {
    let (bitwuzla_calls, rival_calls) = (fresh("late-bitwuzla-calls"), fresh("late-rival-calls"));
    // First call: stopped once cvc5 decides, but its `sleep` child holds its output open, so
    // its thread reports a second later. Second call: answers after 5 s.
    let bitwuzla = fake(
        "late-report-bitwuzla",
        &format!(
            "{}\n[[ $call == 1 ]] && {{ sleep 1; echo unknown; exit 0; }}\n{}",
            count_calls(&bitwuzla_calls),
            late("bitwuzla", 5.0)
        ),
    );
    // First call: unsat at once. Second call: unknown after 3 s.
    let rival = fake(
        "late-report-rival",
        &format!(
            "{}\n[[ $call == 1 ]] && {{ echo unsat; exit 0; }}\n{}\necho unknown",
            count_calls(&rival_calls),
            pause(3.0)
        ),
    );
    // Three threads: the first Bitwuzla's thread keeps one until it reports, and the new
    // race needs the other two.
    let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival)], 3);
    let mut pool = ExprPool::new();
    // Linear, so Bitwuzla, the leader, has counted its call before cvc5 starts.
    let script = doubling(&mut pool, "a", 13);
    assert_eq!(
        solver.check_by(&pool, &script).unwrap().by,
        SolverKind::Cvc5
    );
    // Asked again: a new race for the same query, whose Bitwuzla is at work when the first
    // one's report comes in. That report is the old race's, and changes nothing here.
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
}

/// `bitwuzla` raced against `rival` as cvc5, both with a 500 ms time limit.
fn overrunning(bitwuzla: &Path, rival: PathBuf) -> Solver {
    Solver::new(bitwuzla)
        .with_time_limit_ms(500)
        .with_rivals(vec![(SolverKind::Cvc5, rival)])
        .with_threads(2)
}

#[test]
fn a_rival_past_its_time_limit_is_stopped_and_answers_unknown() {
    // cvc5 1.4.2 checks --tlimit-per only as it spends resources, so a pass that spends
    // none runs on past it: on vault-bench's queries, minutes past a 60 s limit.
    let bitwuzla = fake("overrun-bitwuzla", "echo unknown");
    let rival = fake("overrun-rival", &format!("{}\necho unsat", pause(60.0)));
    let solver = overrunning(&bitwuzla, rival);
    let mut pool = ExprPool::new();
    let script = unsat(&mut pool, "a");
    let start = Instant::now();
    let verdict = solver.check(&pool, &script).unwrap();
    assert!(start.elapsed() < Duration::from_secs(20));
    let Verdict::Unknown { reason } = &verdict else {
        panic!("expected unknown, got {verdict:?}");
    };
    assert!(
        reason.contains("cvc5") && reason.contains("time limit 500 ms"),
        "{reason}"
    );
    // Stopped, not failed: no warning that it failed.
    assert_eq!(solver.take_warnings(), Vec::<String>::new());
}

#[test]
fn bitwuzla_past_its_time_limit_is_not_stopped() {
    // Its answer is the one it gives without workers, where nothing stops it.
    let bitwuzla = fake("overrun-main", &format!("{}\necho unsat", pause(3.5)));
    let rival = fake("overrun-main-rival", "echo unknown");
    let solver = overrunning(&bitwuzla, rival);
    let mut pool = ExprPool::new();
    let script = unsat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
}

#[test]
fn a_rivals_time_limit_runs_from_when_its_query_is_written() {
    // Larger than a pipe's buffer, so writing it waits until the rival reads.
    let mut pool = ExprPool::new();
    let bound = pool.word(U256::from(1u8) << 100);
    let mut query = pool.bool_const(true);
    for index in 0..3_000 {
        let var = pool.var(&format!("v{index}"), WORD).unwrap();
        let below = pool.ult(var, bound).unwrap();
        query = pool.and(query, below).unwrap();
    }
    let script = print(&pool, query).unwrap();
    assert!(script.text().len() > 1 << 17, "{}", script.text().len());
    let bitwuzla = fake("slow-reader-bitwuzla", "echo unknown");
    // Reads nothing for 3 s, past its 500 ms limit and the overrun from its start.
    let rival = scratch().join("slow-reader-rival");
    write_executable(
        &rival,
        "#!/usr/bin/env bash\nsleep 3\nwhile IFS= read -r line; do\n  [[ $line == \"(check-sat)\" ]] && break\ndone\necho unsat\n",
    );
    let solver = Solver::new(&bitwuzla)
        .with_time_limit_ms(500)
        .with_rivals(vec![(SolverKind::Cvc5, rival)])
        .with_threads(2);
    // Its `unsat` decides, true or not; stopped, it would have answered unknown.
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
}

#[test]
fn a_rival_within_its_time_limit_is_not_stopped() {
    let bitwuzla = fake("in-time-bitwuzla", "echo unknown");
    // Past the overrun alone, and past the limit less the overrun.
    let rival = fake("in-time-rival", &format!("{}\necho unsat", pause(3.0)));
    let solver = Solver::new(&bitwuzla)
        .with_time_limit_ms(4_000)
        .with_rivals(vec![(SolverKind::Cvc5, rival)])
        .with_threads(2);
    let mut pool = ExprPool::new();
    let script = unsat(&mut pool, "a");
    let checked = solver.check_by(&pool, &script).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Cvc5);
}

#[test]
fn cvc5_sits_out_array_queries_and_yices_those_with_a_constant_array() {
    // Each rival logs its name and answers unsat at once; Bitwuzla answers after a pause,
    // so a race a rival joined is the rival's.
    let log = fresh("array-starts");
    let rival = |name: &str| {
        fake(
            name,
            &format!("echo {name} >> '{}'\necho unsat", log.display()),
        )
    };
    let bitwuzla = fake("array-slow-bitwuzla", &late("bitwuzla", 3.0));
    let rivals = vec![
        (SolverKind::Cvc5, rival("array-cvc5")),
        (SolverKind::Yices, rival("array-yices")),
    ];
    let solver = racing(&bitwuzla, rivals, 3);
    let mut pool = ExprPool::new();
    let (byte, word) = (Sort::BitVec(Width::BYTE), WORD);
    let memory = Sort::Array {
        index: Width::WORD,
        value: Width::BYTE,
    };
    let (i, j) = (pool.var("i", word).unwrap(), pool.var("j", word).unwrap());
    let x = pool.var("x", byte).unwrap();
    let one = pool.bv_const(U256::from(1u8), Width::BYTE).unwrap();
    let same = pool.eq(i, j).unwrap();
    let apart = pool.not(same).unwrap();
    // `base`, written at `i` with `x` and read at `j`, is 1 although `j` isn't `i`: unsat
    // on zeroed memory, sat on unknown memory.
    let read_apart = |pool: &mut ExprPool, base| {
        let written = pool.store(base, i, x).unwrap();
        let read = pool.select(written, j).unwrap();
        let is_one = pool.eq(read, one).unwrap();
        let query = pool.and(is_one, apart).unwrap();
        print(pool, query).unwrap()
    };
    let unknown = pool.var("memory", memory).unwrap();
    let plain = read_apart(&mut pool, unknown);
    assert!(plain.class().arrays && !plain.const_arrays());
    let zero = pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
    let zeroed = pool.const_array(Width::WORD, zero).unwrap();
    let constant = read_apart(&mut pool, zeroed);
    assert!(constant.const_arrays());

    let checked = solver.check_by(&pool, &plain).unwrap();
    assert_eq!(checked.by, SolverKind::Yices, "{checked:?}");
    assert_eq!(std::fs::read_to_string(&log).unwrap(), "array-yices\n");
    let checked = solver.check_by(&pool, &constant).unwrap();
    assert!(matches!(checked.verdict, Verdict::Unsat), "{checked:?}");
    assert_eq!(checked.by, SolverKind::Bitwuzla);
    assert_eq!(std::fs::read_to_string(&log).unwrap(), "array-yices\n");
    assert_eq!(solver.take_warnings(), Vec::<String>::new());
}

#[test]
fn yices_gets_products_at_full_width_and_the_others_narrowed() {
    // Each solver saves the queries it was sent, the abstracted one apart, and answers
    // `unknown` to that one, which sends the real query. On it, Yices answers once the
    // others have had time to start; they wait it out.
    let sent = |name: &str| scratch().join(format!("encoding-{name}"));
    for name in ["bitwuzla", "cvc5", "yices"] {
        fresh(&format!("encoding-{name}"));
        fresh(&format!("encoding-{name}-abstracted"));
    }
    let saving = |name: &str, then: &str| {
        let path = sent(name).display().to_string();
        fake(
            &format!("encoding-{name}-solver"),
            &format!(
                "case \"$query\" in\n*ouro_bvmul*) printf \"%s\" \"$query\" > '{path}-abstracted'; echo unknown ;;\n*) printf \"%s\" \"$query\" > '{path}'\n{then} ;;\nesac"
            ),
        )
    };
    let bitwuzla = saving("bitwuzla", &pause(30.0));
    let rivals = vec![
        (SolverKind::Cvc5, saving("cvc5", &pause(30.0))),
        (
            SolverKind::Yices,
            saving("yices", &format!("{}\necho unsat", pause(1.0))),
        ),
    ];
    let solver = racing(&bitwuzla, rivals, 3);
    let mut pool = ExprPool::new();
    let byte = pool.word(U256::from(0xffu8));
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let xm = pool.bin(BinOp::And, x, byte).unwrap();
    let ym = pool.bin(BinOp::And, y, byte).unwrap();
    let product = pool.bin(BinOp::Mul, xm, ym).unwrap();
    let target = pool.word(U256::from(13u8));
    let query = pool.eq(product, target).unwrap();
    let script = print(&pool, query).unwrap();

    let checked = solver.check_by(&pool, &script).unwrap();
    assert_eq!(checked.by, SolverKind::Yices, "{checked:?}");
    let read = |name: &str| std::fs::read_to_string(sent(name)).unwrap();
    assert_eq!(read("bitwuzla"), script.text());
    assert_eq!(read("cvc5"), script.text());
    assert_eq!(Some(read("yices").as_str()), script.wide_text());
    assert_ne!(script.wide_text(), Some(script.text()));
    assert!(!checked.abstracted);
    let abstracted = |name: &str| read(&format!("{name}-abstracted"));
    for name in ["bitwuzla", "cvc5", "yices"] {
        assert_eq!(Some(abstracted(name).as_str()), script.abstracted_text());
    }
}

#[test]
fn rivals_start_at_once_on_a_product_of_unknowns_and_wait_out_the_delay_otherwise() {
    // Bitwuzla, the leader of a fresh solver, stalls; the rival answers as soon as it starts.
    let bitwuzla = fake("delay-bitwuzla", &pause(30.0));
    let rival = fake("delay-rival", "echo unsat");
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let target = pool.word(U256::from(13u8));
    let mut timed = |op: BinOp| {
        let solver = racing(&bitwuzla, vec![(SolverKind::Cvc5, rival.clone())], 2);
        let term = pool.bin(op, x, y).unwrap();
        let query = pool.eq(term, target).unwrap();
        let script = print(&pool, query).unwrap();
        let start = Instant::now();
        let checked = solver.check_by(&pool, &script).unwrap();
        assert_eq!(checked.by, SolverKind::Cvc5, "{checked:?}");
        start.elapsed()
    };
    let product = timed(BinOp::Mul);
    assert!(product < Duration::from_millis(200), "{product:?}");
    let sum = timed(BinOp::Add);
    assert!(sum >= Duration::from_millis(250), "{sum:?}");
}

#[test]
fn a_strict_limit_stops_bitwuzla_too() {
    let bitwuzla = fake("strict-bitwuzla", &pause(60.0));
    let solver = Solver::new(&bitwuzla)
        .with_time_limit_ms(60_000)
        .with_threads(2)
        .with_time_limit_at_most_ms(200);
    let mut pool = ExprPool::new();
    let script = sat(&mut pool, "a");
    let started = Instant::now();
    let checked = solver.check_by(&pool, &script).unwrap();
    let Verdict::Unknown { reason } = &checked.verdict else {
        panic!("expected unknown, got {checked:?}");
    };
    assert_eq!(reason, "bitwuzla answered unknown (time limit 200 ms)");
    assert!(started.elapsed() < Duration::from_secs(20));
}
