//! `ouroboros missed DIR`: which sides the branch checker left undecided in a `--diagnose`
//! run were in fact infeasible, asked of the solver race after the run, never during it. Each miss
//! is named by its fork's place and by the shapes of the conjuncts the solver's unsat core
//! needed, so misses that share a core shape point at one missing rule.
//!
//! Writes `DIR/missed.tsv`, one line per side: the query's hash, the fork's place, the
//! answer (`unsat`, `sat` or `unknown`), the solver that gave it, and for `unsat` the core's
//! shapes, the side's own condition marked `cond:`. Returns the summary: places by misses, then core shapes by
//! misses.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, mpsc};
use std::time::{Duration, Instant};

use ouroboros_smt::SolverKind;

/// How many places and core shapes the summary lists.
const LISTED: usize = 20;

/// How long past its time limit a solver may run before it is killed: cvc5 1.4.2 with
/// `--solve-bv-as-int` ran 10 minutes on a Solady query given `--tlimit-per=10000`, and
/// the race waited on it.
const LATE: Duration = Duration::from_secs(2);

/// One side as the `branch` events and the query files give it.
struct Side {
    hash: String,
    place: String,
}

/// What the solver said of one side's query.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Answer {
    /// Infeasible: the shapes of the conjuncts its unsat core needed.
    Unsat(Vec<String>),
    Sat,
    Unknown,
}

/// Races `solvers` on each side the `--diagnose` run in `dir` recorded, at most `limit_ms`
/// each, one query at a time on each of `threads` threads, and writes and returns the report.
pub fn report(
    dir: &Path,
    solvers: &[(SolverKind, PathBuf)],
    limit_ms: u64,
    threads: usize,
) -> io::Result<String> {
    let sides = sides(&fs::read_to_string(dir.join("events.tsv"))?);
    let mut hashes: Vec<&str> = sides.iter().map(|side| side.hash.as_str()).collect();
    hashes.sort_unstable();
    hashes.dedup();
    let answers = ask_all(dir, solvers, limit_ms, threads.max(1), &hashes)?;
    let mut tsv = String::new();
    let mut places: BTreeMap<&str, [usize; 4]> = BTreeMap::new();
    let mut cores: BTreeMap<String, (usize, BTreeSet<&str>)> = BTreeMap::new();
    let mut deciders: BTreeMap<&str, usize> = BTreeMap::new();
    for side in &sides {
        let (answer, solver) = answers
            .get(side.hash.as_str())
            .unwrap_or(&(Answer::Unknown, "-"));
        if *answer != Answer::Unknown {
            *deciders.entry(solver).or_default() += 1;
        }
        let counts = places.entry(side.place.as_str()).or_default();
        counts[0] += 1;
        let (word, core) = match answer {
            Answer::Unsat(core) => {
                counts[1] += 1;
                let core = core.join(" & ");
                let entry = cores.entry(core.clone()).or_default();
                entry.0 += 1;
                entry.1.insert(side.place.as_str());
                ("unsat", core)
            }
            Answer::Sat => {
                counts[2] += 1;
                ("sat", String::new())
            }
            Answer::Unknown => {
                counts[3] += 1;
                ("unknown", String::new())
            }
        };
        let _ = writeln!(
            tsv,
            "{}\t{}\t{word}\t{solver}\t{core}",
            side.hash, side.place
        );
    }
    fs::write(dir.join("missed.tsv"), tsv)?;

    let missed: usize = places.values().map(|counts| counts[1]).sum();
    let mut out = format!(
        "{} undecided sides, {missed} infeasible (missed), {} feasible, {} unknown\n\n",
        sides.len(),
        places.values().map(|counts| counts[2]).sum::<usize>(),
        places.values().map(|counts| counts[3]).sum::<usize>(),
    );
    out.push_str("decided by:");
    for (solver, count) in &deciders {
        let _ = write!(out, " {solver} {count}");
    }
    out.push_str("\n\n");
    let mut by_place: Vec<(&str, [usize; 4])> = places.into_iter().collect();
    by_place.sort_by(|a, b| b.1[1].cmp(&a.1[1]).then(a.0.cmp(b.0)));
    out.push_str("place\tsides\tmissed\tfeasible\tunknown\n");
    for (place, [all, unsat, sat, unknown]) in by_place.iter().take(LISTED) {
        let _ = writeln!(out, "{place}\t{all}\t{unsat}\t{sat}\t{unknown}");
    }
    let mut by_core: Vec<(String, (usize, BTreeSet<&str>))> = cores.into_iter().collect();
    by_core.sort_by(|a, b| b.1.0.cmp(&a.1.0).then(a.0.cmp(&b.0)));
    out.push_str("\nmissed\tplaces\tcore\n");
    for (core, (count, at)) in by_core.iter().take(LISTED) {
        let _ = writeln!(out, "{count}\t{}\t{core}", at.len());
    }
    Ok(out)
}

/// The sides the `branch` lines of `events` name.
fn sides(events: &str) -> Vec<Side> {
    events
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            // ms, kind, hash, depth, parent, target, bytes, class, place
            match fields.as_slice() {
                [_, "branch", hash, _, _, _, _, _, place] => Some(Side {
                    hash: (*hash).to_owned(),
                    place: (*place).to_owned(),
                }),
                _ => None,
            }
        })
        .collect()
}

/// Each query's answer, by hash, asked on `threads` threads.
fn ask_all<'a>(
    dir: &Path,
    solvers: &[(SolverKind, PathBuf)],
    limit_ms: u64,
    threads: usize,
    hashes: &[&'a str],
) -> io::Result<BTreeMap<&'a str, (Answer, &'static str)>> {
    let next = AtomicUsize::new(0);
    let answers = Mutex::new(Vec::with_capacity(hashes.len()));
    let failure = Mutex::new(None);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                while let Some(&hash) = hashes.get(next.fetch_add(1, Ordering::Relaxed)) {
                    match ask(dir, solvers, limit_ms, hash) {
                        Ok(answer) => lock(&answers).push((hash, answer)),
                        Err(error) => {
                            lock(&failure).get_or_insert(error);
                            return;
                        }
                    }
                }
            });
        }
    });
    let failed = lock(&failure).take();
    if let Some(error) = failed {
        return Err(error);
    }
    let answers = std::mem::take(&mut *lock(&answers));
    Ok(answers.into_iter().collect())
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// What the first of `solvers` to decide says of `DIR/branches/HASH.smt2`, with the core's
/// shapes from `HASH.shapes`, and that solver's name; the rest are killed. `unknown` and
/// `"-"` when none decides.
fn ask(
    dir: &Path,
    solvers: &[(SolverKind, PathBuf)],
    limit_ms: u64,
    hash: &str,
) -> io::Result<(Answer, &'static str)> {
    let branches = dir.join("branches");
    let query = branches.join(format!("{hash}.smt2"));
    let shapes = fs::read_to_string(branches.join(format!("{hash}.shapes")))?;
    let (sender, outputs) = mpsc::channel();
    let mut children = Vec::with_capacity(solvers.len());
    for (kind, program) in solvers {
        let mut child = Command::new(program)
            .args(kind.args_with_limit(Some(limit_ms)))
            .arg(&query)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|error| {
                io::Error::new(error.kind(), format!("{}: {error}", program.display()))
            })?;
        let mut stdout = child
            .stdout
            .take()
            .ok_or_else(|| io::Error::other("no stdout"))?;
        let sender = sender.clone();
        let name = kind.name();
        std::thread::spawn(move || {
            let mut output = String::new();
            let _ = stdout.read_to_string(&mut output);
            let _ = sender.send((name, output));
        });
        children.push(child);
    }
    drop(sender);
    let deadline = Instant::now() + Duration::from_millis(limit_ms) + LATE;
    let mut decided = (Answer::Unknown, "-");
    while let Ok((name, output)) =
        outputs.recv_timeout(deadline.saturating_duration_since(Instant::now()))
    {
        let answer = answer(&output, &shapes);
        if answer != Answer::Unknown {
            decided = (answer, name);
            break;
        }
    }
    for child in &mut children {
        let _ = child.kill();
        let _ = child.wait();
    }
    Ok(decided)
}

/// The answer in a solver's `output`: `unsat` then the core as `(c0 c3 ...)`, or `sat`.
/// `shapes` has one line per conjunct, the last the side's own condition.
fn answer(output: &str, shapes: &str) -> Answer {
    let mut lines = output.lines().map(str::trim);
    match lines.next() {
        Some("unsat") => {
            let shapes: Vec<&str> = shapes.lines().collect();
            let last = shapes.len().saturating_sub(1);
            // cvc5 prints the core one name per line, the others on one.
            let core: String = lines.collect::<Vec<_>>().join(" ");
            let mut named: Vec<String> = core
                .split(|c: char| c == '(' || c == ')' || c.is_whitespace())
                .filter_map(|name| name.strip_prefix('c')?.parse::<usize>().ok())
                .filter_map(|index| {
                    let shape = shapes.get(index)?;
                    Some(if index == last {
                        format!("cond:{shape}")
                    } else {
                        (*shape).to_owned()
                    })
                })
                .collect();
            named.sort_unstable();
            named.dedup();
            Answer::Unsat(named)
        }
        Some("sat") => Answer::Sat,
        Some(_) | None => Answer::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt as _;

    #[test]
    fn a_core_names_its_conjuncts_by_shape_and_marks_the_condition() {
        let shapes = "ult(x,k)\neq(f(_),k)\nult(x,k)\nnot(eq(x,k))";
        assert_eq!(
            answer("unsat\n(c3 c0 c2)\n", shapes),
            Answer::Unsat(vec!["cond:not(eq(x,k))".to_owned(), "ult(x,k)".to_owned()])
        );
        assert_eq!(answer("sat\n", shapes), Answer::Sat);
        assert_eq!(answer("unknown\n", shapes), Answer::Unknown);
        assert_eq!(answer("", shapes), Answer::Unknown);
    }

    #[test]
    fn a_core_printed_one_name_per_line_is_read_whole() {
        assert_eq!(
            answer("unsat\n(\nc0\nc1\n)\n", "ult(x,k)\nnot(eq(x,k))"),
            Answer::Unsat(vec!["cond:not(eq(x,k))".to_owned(), "ult(x,k)".to_owned()])
        );
    }

    #[test]
    fn every_solver_in_the_race_gives_the_core() {
        let dir = std::env::temp_dir().join(format!("missed-race-{}", std::process::id()));
        let branches = dir.join("branches");
        fs::create_dir_all(&branches).unwrap();
        fs::write(
            branches.join("7.smt2"),
            "(set-option :produce-unsat-cores true)\n(set-logic QF_BV)\n\
             (declare-fun x () (_ BitVec 8))\n(assert (! (bvult x #x02) :named c0))\n\
             (assert (= x x))\n(assert (! (bvugt x #x05) :named c1))\n\
             (check-sat)\n(get-unsat-core)\n",
        )
        .unwrap();
        fs::write(branches.join("7.shapes"), "ult(x,k)\nugt(x,k)").unwrap();
        let core = Answer::Unsat(vec!["cond:ugt(x,k)".to_owned(), "ult(x,k)".to_owned()]);
        for kind in [SolverKind::Bitwuzla, SolverKind::Cvc5, SolverKind::Yices] {
            let solvers = [(kind, PathBuf::from(kind.program()))];
            assert_eq!(
                ask(&dir, &solvers, 5_000, "7").unwrap(),
                (core.clone(), kind.name())
            );
        }
        let missing = [(SolverKind::Bitwuzla, dir.join("no-such-solver"))];
        assert!(ask(&dir, &missing, 5_000, "7").is_err());
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_solver_past_its_limit_is_killed_and_the_side_is_unknown() {
        let dir = std::env::temp_dir().join(format!("missed-late-{}", std::process::id()));
        let branches = dir.join("branches");
        fs::create_dir_all(&branches).unwrap();
        fs::write(branches.join("9.smt2"), "(check-sat)\n").unwrap();
        fs::write(branches.join("9.shapes"), "ult(x,k)").unwrap();
        // Ignores its limit, as cvc5 did.
        let stuck = dir.join("stuck-solver");
        fs::write(&stuck, "#!/bin/sh\nexec sleep 60\n").unwrap();
        fs::set_permissions(&stuck, fs::Permissions::from_mode(0o755)).unwrap();
        let started = Instant::now();
        let answer = ask(&dir, &[(SolverKind::Cvc5, stuck)], 100, "9").unwrap();
        assert_eq!(answer, (Answer::Unknown, "-"));
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn only_branch_lines_with_a_place_are_sides() {
        let events = "5\tbranch\t11\t-\t-\tT.check_x\t300\tn\t0xab@12\n\
                      6\tcall\t1\t2\n\
                      7\tbranch\t12\t1\t0\tT.f\t300\tn\n";
        let found = sides(events);
        assert_eq!(found.len(), 1);
        assert_eq!(
            (found[0].hash.as_str(), found[0].place.as_str()),
            ("11", "0xab@12")
        );
    }
}
