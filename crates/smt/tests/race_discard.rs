//! Racing never runs more solver processes than there are threads, and discarding stops
//! every run of a race, rivals included, leaving no child running or as a zombie. On its
//! own in this file because it counts this process's children. Needs `bitwuzla` on PATH,
//! and Linux's `/proc`.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprPool, Sort, Width};
use ouroboros_smt::{Script, Solver, SolverKind, print};

const WORD: Sort = Sort::BitVec(Width::WORD);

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

/// `x + y == sum` with both terms above 1 and below 2^128, in variables named `name`. Linear,
/// so the rivals wait out the race delay: on a product of unknowns they would start at once.
fn summing(pool: &mut ExprPool, name: &str, sum: U256) -> Script {
    let x = pool.var(&format!("{name}_x"), WORD).unwrap();
    let y = pool.var(&format!("{name}_y"), WORD).unwrap();
    let plus = pool.bin(BinOp::Add, x, y).unwrap();
    let target = pool.word(sum);
    let (one, bound) = (
        pool.word(U256::from(1u8)),
        pool.word(U256::from(1u8) << 128),
    );
    let mut query = pool.eq(plus, target).unwrap();
    for var in [x, y] {
        let above = pool.ult(one, var).unwrap();
        let below = pool.ult(var, bound).unwrap();
        query = pool.and(query, above).unwrap();
        query = pool.and(query, below).unwrap();
    }
    print(pool, query).unwrap()
}

#[test]
fn racing_stays_within_the_threads_and_a_discard_stops_every_run() {
    let starts = scratch().join("budget-starts");
    let _ = std::fs::remove_file(&starts);
    let bitwuzla = fake(
        "budget-bitwuzla",
        &format!(
            "echo bitwuzla >> {}\n{}\nexec bitwuzla \"$@\" < <(printf \"%s\" \"$query\"; exec cat)",
            starts.display(),
            pause(30.0)
        ),
    );
    let rival = fake("budget-rival", &format!("{}\necho unknown", pause(30.0)));
    let solver = Solver::new(&bitwuzla)
        .with_time_limit_ms(60_000)
        .with_rivals(vec![
            (SolverKind::Cvc5, rival.clone()),
            (SolverKind::Yices, rival),
        ])
        .with_threads(3);
    let mut pool = ExprPool::new();
    let sum = U256::from(143u8);
    for name in ["a", "b", "c", "d"] {
        let script = summing(&mut pool, name, sum);
        solver.prefetch(&pool, &script).unwrap();
    }
    // Two speculative Bitwuzla runs and a rival fill the slots within the race delay;
    // the others wait.
    let start = Instant::now();
    let mut most = 0;
    while start.elapsed() < Duration::from_secs(2) {
        most = most.max(children().len());
        std::thread::sleep(Duration::from_millis(10));
    }
    assert_eq!(most, 3, "children: {:?}", children());
    // Speculative main runs leave a slot free, which only a rival may take.
    let bitwuzla_runs = std::fs::read_to_string(&starts).unwrap().lines().count();
    assert_eq!(bitwuzla_runs, 2);
    solver.discard_prefetched();
    assert_eq!(children(), Vec::<String>::new());

    // A process whose `sleep` child holds its output after a kill: its thread reads until
    // the `sleep` ends, 2 s on, and only then reaps it, which the discard must wait for.
    // Killed before the `sleep` starts, it would be reaped at once, so the test waits for
    // the marker written after it.
    let sleeping = scratch().join("lingering-sleeping");
    let _ = std::fs::remove_file(&sleeping);
    let lingering = fake(
        "lingering-bitwuzla",
        &format!(
            "sleep 2 &\ntouch {}\nwait\necho unknown",
            sleeping.display()
        ),
    );
    let solver = Solver::new(&lingering)
        .with_time_limit_ms(60_000)
        .with_threads(2);
    let script = summing(&mut pool, "e", sum);
    solver.prefetch(&pool, &script).unwrap();
    let start = Instant::now();
    while !sleeping.exists() && start.elapsed() < Duration::from_secs(5) {
        std::thread::sleep(Duration::from_millis(10));
    }
    assert!(sleeping.exists());
    assert_eq!(children().len(), 1);
    solver.discard_prefetched();
    assert_eq!(children(), Vec::<String>::new());
}
