//! `--coverage DIR`: the source lines, branches and functions the run showed some input
//! reaches, as LCOV, and why the rest weren't.
//!
//! A path counts once it is confirmed: its witness reaches it with the real hash
//! functions, or the solver finds inputs that do. The solver leaves Keccak and the
//! precompiles uninterpreted under the axioms a PASS relies on too, and a model that holds
//! only with `EXP` uninterpreted doesn't count. A path the solver shows no input reaches,
//! or can't decide, is explored but not covered, and the report says which lines only such
//! paths reached. Only a path that would add coverage is checked, so most cost nothing,
//! and once an instruction has been on [`ATTEMPTS`] paths that weren't confirmed, a path
//! whose only new instructions are such ones isn't checked: code behind a branch the
//! engine can't rule out would otherwise cost a query on every path that reaches it. A
//! path shown unreachable counts as an attempt too, so a search that keeps many states no
//! input reaches can use up an instruction's attempts before a reachable state gets there.
//!
//! As with verdicts, a query near its time limit can answer `unsat` on one run and
//! `unknown` on another, so the report can differ between runs under different load.
//!
//! Recorded: `setUp()`, each `check…` or `prove…` test's call, and in an invariant search each
//! target call and each invariant check, but for `profit()`'s, which calls nothing. A fuzz
//! campaign's calls count as they ran, with no path to confirm ([`record_fuzz`]). Not the
//! deployment: its code is initcode, which the report doesn't map.
//!
//! Written once the run ends:
//!
//! - `DIR/lcov.info`: per source file, `DA` for each line an instruction maps to (1 if a
//!   confirmed path ran one of its instructions, else 0), `BRDA` for each side of each
//!   `JUMPI` (`-` when no path reached it), and `FN`/`FNDA` for each function defined there.
//! - `DIR/missed.txt`: per file, the functions and line ranges not covered, marking those
//!   that only unconfirmed paths reached, then where paths stopped short: the stuck paths
//!   by location and reason, such as a loop bound.
//! - `DIR/scope.json`: per source file, the lines standardized coverage counts.
//! - `DIR/index.html`: the totals, then each file's source with its lines marked.
//!
//! Code no artifact's deployed code matches, such as code a test assembled itself, isn't
//! in any of them; `missed.txt` counts it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path as FsPath;
use std::rc::Rc;
use std::sync::{Mutex, MutexGuard, PoisonError};

use fixedbitset::FixedBitSet;
use ouroboros_evm::{Opcode, Outcome, Path, Program, Stuck};
use ouroboros_expr::ExprPool;
use ouroboros_smt::SolverError;

use super::{Decision, decide, prefetch};
use crate::artifacts::{Artifact, BuildInfo, FunctionSpan, Index, build_infos};

/// One code the run executed: its bytes and what of it paths ran, by instruction index.
struct Code {
    bytes: Vec<u8>,
    jumpis: BTreeSet<usize>,
    /// Instructions confirmed paths or fuzzed calls ran.
    covered: FixedBitSet,
    /// Instructions any path or fuzzed call ran.
    explored: FixedBitSet,
    /// Instructions a confirmed path or a fuzzed call that succeeded ran; the rest of
    /// `covered` only calls that failed ran.
    ok: FixedBitSet,
    /// Unconfirmed paths each instruction not yet covered was on, compared with [`ATTEMPTS`].
    attempts: Vec<u32>,
    /// `JUMPI` sides, by index and whether the jump was taken, that confirmed paths took,
    /// that any path took, and unconfirmed paths that took each not yet covered.
    sides: BTreeSet<(usize, bool)>,
    explored_sides: BTreeSet<(usize, bool)>,
    side_attempts: BTreeMap<(usize, bool), u32>,
}

#[derive(Default)]
struct Collector {
    codes: Vec<Code>,
    by_bytes: BTreeMap<Vec<u8>, usize>,
    /// Stuck paths, by code, instruction index and reason.
    stops: BTreeMap<(usize, usize, String), usize>,
    confirmed: usize,
    unreachable: usize,
    unconfirmed: usize,
    /// A fuzz campaign's frames walked, and those whose walk stopped before the frame did.
    fuzzed: Option<(u64, u64)>,
    /// The code a campaign's setup deployed: what standardized coverage scores, when set.
    deployed: Vec<Vec<u8>>,
}

/// How many unconfirmed paths an instruction may be on before paths that would add only
/// it, or others like it, are no longer checked.
pub const ATTEMPTS: u32 = 64;

static COVERAGE: Mutex<Option<Collector>> = Mutex::new(None);

fn collector() -> MutexGuard<'static, Option<Collector>> {
    COVERAGE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Starts recording coverage for this process.
pub fn enable() {
    *collector() = Some(Collector::default());
}

/// Whether [`enable`] was called.
pub fn enabled() -> bool {
    collector().is_some()
}

/// What one path ran, each part once however often the path ran it: instruction ranges
/// `(code, first, last)` and `JUMPI` sides `(code, index, taken)`.
struct Ran {
    ranges: BTreeSet<(usize, usize, usize)>,
    sides: BTreeSet<(usize, usize, bool)>,
    stop: Option<(usize, usize, String)>,
}

impl Collector {
    /// The id of `program`'s code, added if it is new.
    fn code(&mut self, program: &Program) -> usize {
        if let Some(&id) = self.by_bytes.get(program.code()) {
            return id;
        }
        let instrs = program.instrs();
        let code = Code {
            bytes: program.code().to_vec(),
            jumpis: instrs
                .iter()
                .enumerate()
                .filter(|(_, instr)| instr.op == Opcode::JumpI)
                .map(|(index, _)| index)
                .collect(),
            covered: FixedBitSet::with_capacity(instrs.len()),
            explored: FixedBitSet::with_capacity(instrs.len()),
            ok: FixedBitSet::with_capacity(instrs.len()),
            attempts: vec![0; instrs.len()],
            sides: BTreeSet::new(),
            explored_sides: BTreeSet::new(),
            side_attempts: BTreeMap::new(),
        };
        let id = self.codes.len();
        self.codes.push(code);
        self.by_bytes.insert(program.code().to_vec(), id);
        id
    }

    /// What `path` ran, if it kept a trail.
    fn ran(&mut self, path: &Path) -> Option<Ran> {
        let segments = path.trail.as_ref()?.segments();
        // Programs are shared between segments, so each is looked up once.
        let mut ids: Vec<(Rc<Program>, usize)> = Vec::new();
        let mut ran = Ran {
            ranges: BTreeSet::new(),
            sides: BTreeSet::new(),
            stop: None,
        };
        let mut previous: Option<(usize, usize)> = None;
        for segment in &segments {
            let known = ids
                .iter()
                .find(|(program, _)| Rc::ptr_eq(program, &segment.program))
                .map(|&(_, id)| id);
            let id = if let Some(id) = known {
                id
            } else {
                let id = self.code(&segment.program);
                ids.push((Rc::clone(&segment.program), id));
                id
            };
            let code = self.codes.get(id)?;
            // A segment that ended at a `JUMPI` and the next, in the same code, tell which
            // side it took.
            if let Some((previous_id, last)) = previous
                && previous_id == id
                && code.jumpis.contains(&last)
            {
                ran.sides.insert((id, last, segment.first != last + 1));
            }
            if ran.ranges.insert((id, segment.first, segment.last)) {
                // One the segment runs past didn't jump.
                for &index in code.jumpis.range(segment.first..segment.last) {
                    ran.sides.insert((id, index, false));
                }
            }
            previous = Some((id, segment.last));
        }
        if let (Outcome::Stuck(Stuck { reason, .. }), Some((id, last))) = (&path.outcome, previous)
        {
            ran.stop = Some((id, last, format!("{reason:?}")));
        }
        Some(ran)
    }

    /// Whether `ran` would add coverage worth checking: instructions or `JUMPI` sides not
    /// covered and not yet on [`ATTEMPTS`] unconfirmed paths.
    fn adds(&self, ran: &Ran) -> bool {
        let code = |id: usize| self.codes.get(id);
        ran.ranges.iter().any(|&(id, first, last)| {
            code(id).is_some_and(|code| {
                (first..=last).any(|index| {
                    !code.covered.contains(index)
                        && code.attempts.get(index).is_some_and(|&n| n < ATTEMPTS)
                })
            })
        }) || ran.sides.iter().any(|&(id, index, taken)| {
            code(id).is_some_and(|code| {
                !code.sides.contains(&(index, taken))
                    && code
                        .side_attempts
                        .get(&(index, taken))
                        .is_none_or(|&n| n < ATTEMPTS)
            })
        })
    }

    /// `ran` wasn't confirmed: one more attempt for each part it would have added.
    fn attempted(&mut self, ran: &Ran) {
        for &(id, first, last) in &ran.ranges {
            if let Some(code) = self.codes.get_mut(id) {
                for index in first..=last {
                    if !code.covered.contains(index)
                        && let Some(attempts) = code.attempts.get_mut(index)
                    {
                        *attempts = attempts.saturating_add(1);
                    }
                }
            }
        }
        for &(id, index, taken) in &ran.sides {
            if let Some(code) = self.codes.get_mut(id)
                && !code.sides.contains(&(index, taken))
            {
                *code.side_attempts.entry((index, taken)).or_default() += 1;
            }
        }
    }

    fn explore(&mut self, ran: &Ran) {
        for &(id, first, last) in &ran.ranges {
            if let Some(code) = self.codes.get_mut(id) {
                code.explored.insert_range(first..last.saturating_add(1));
            }
        }
        for &(id, index, taken) in &ran.sides {
            if let Some(code) = self.codes.get_mut(id) {
                code.explored_sides.insert((index, taken));
            }
        }
        if let Some(stop) = &ran.stop {
            *self.stops.entry(stop.clone()).or_default() += 1;
        }
    }

    fn cover(&mut self, ran: &Ran) {
        for &(id, first, last) in &ran.ranges {
            if let Some(code) = self.codes.get_mut(id) {
                code.covered.insert_range(first..last.saturating_add(1));
                code.ok.insert_range(first..last.saturating_add(1));
            }
        }
        for &(id, index, taken) in &ran.sides {
            if let Some(code) = self.codes.get_mut(id) {
                code.sides.insert((index, taken));
            }
        }
    }
}

/// Records what `paths` ran, confirming those that add coverage. Does nothing unless
/// [`enable`] was called.
pub(super) fn record(
    pool: &mut ExprPool,
    paths: &[Path],
    solver: super::Asker<'_>,
) -> Result<(), SolverError> {
    let mut guard = collector();
    let Some(collector) = guard.as_mut() else {
        return Ok(());
    };
    let mut untried = Vec::new();
    for path in paths {
        let Some(ran) = collector.ran(path) else {
            continue;
        };
        collector.explore(&ran);
        untried.push((path, ran));
    }
    let reached = pool.bool_const(true);
    // In rounds: among a transaction's paths most share their code, so each round queries
    // only paths that add something the round's earlier ones don't, and the next round
    // tries the rest once those are decided.
    loop {
        untried.retain(|(_, ran)| collector.adds(ran));
        let mut planned = (BTreeSet::new(), BTreeSet::new());
        let mut round = Vec::new();
        let mut rest = Vec::new();
        for (path, ran) in untried {
            if !ran.ranges.is_subset(&planned.0) || !ran.sides.is_subset(&planned.1) {
                planned.0.extend(ran.ranges.iter().copied());
                planned.1.extend(ran.sides.iter().copied());
                round.push((path, ran));
            } else {
                rest.push((path, ran));
            }
        }
        untried = rest;
        if round.is_empty() {
            break;
        }
        // Every query first, so the solvers work on them together.
        for (path, _) in &round {
            prefetch(pool, path, reached, solver);
        }
        for (path, ran) in round {
            // An earlier path may have covered all it would add.
            if !collector.adds(&ran) {
                continue;
            }
            match decide(pool, path, reached, None, solver)? {
                Decision::Fails {
                    abstracted: None, ..
                } => {
                    collector.confirmed += 1;
                    collector.cover(&ran);
                }
                Decision::Holds => {
                    collector.unreachable += 1;
                    collector.attempted(&ran);
                }
                Decision::Fails {
                    abstracted: Some(_),
                    ..
                }
                | Decision::Unknown { .. } => {
                    collector.unconfirmed += 1;
                    collector.attempted(&ran);
                }
            }
        }
    }
    Ok(())
}

/// A source file's coverage, gathered from every code that maps into it.
#[derive(Default)]
struct File {
    /// Each line instructions map to: whether a confirmed path ran one, and whether any
    /// path did.
    lines: BTreeMap<usize, (bool, bool)>,
    /// Each `JUMPI` side, by line, code and index, and whether the jump is taken: confirmed
    /// and explored.
    branches: BTreeMap<(usize, usize, usize, bool), (bool, bool)>,
    /// Lines with an instruction a confirmed path or a fuzzed call that succeeded ran.
    ok_lines: BTreeSet<usize>,
    /// Byte offsets of instructions confirmed paths ran, and of all instructions.
    covered_offsets: BTreeSet<usize>,
    offsets: BTreeSet<usize>,
    stops: Vec<(usize, String, usize)>,
}

/// A source file's text, split into lines.
struct Source {
    text: Vec<u8>,
    line_starts: Vec<usize>,
}

impl Source {
    fn read(root: &FsPath, path: &str) -> Option<Self> {
        let text = std::fs::read(root.join(path)).ok()?;
        let line_starts = std::iter::once(0)
            .chain(
                text.iter()
                    .enumerate()
                    .filter(|&(_, &byte)| byte == b'\n')
                    .map(|(at, _)| at + 1),
            )
            .collect();
        Some(Self { text, line_starts })
    }

    /// The 1-based line holding byte `offset`.
    fn line(&self, offset: usize) -> usize {
        self.line_starts.partition_point(|&start| start <= offset)
    }
}

/// Each instruction's source location, `(file, start)`, from solc's source map; `None` for
/// one it maps to no file.
pub(super) fn locations(map: &str) -> Vec<Option<(u32, usize)>> {
    let mut start = 0i64;
    let mut file = -1i64;
    map.split(';')
        .map(|entry| {
            let mut fields = entry.split(':');
            if let Some(Ok(value)) = fields.next().filter(|s| !s.is_empty()).map(str::parse) {
                start = value;
            }
            // The length.
            fields.next();
            if let Some(Ok(value)) = fields.next().filter(|s| !s.is_empty()).map(str::parse) {
                file = value;
            }
            Some((u32::try_from(file).ok()?, usize::try_from(start).ok()?))
        })
        .collect()
}

/// The build info `artifact` was compiled in: the newest naming its source at its id.
pub(super) fn build_info<'a>(infos: &'a [BuildInfo], artifact: &Artifact) -> Option<&'a BuildInfo> {
    let id = artifact.source_id?;
    infos
        .iter()
        .find(|info| info.paths.get(&id) == Some(&artifact.source))
}

/// The source lines artifacts' instructions map to, each file read and each source map
/// parsed once.
pub struct SourceLines<'a> {
    infos: Vec<BuildInfo>,
    root: &'a FsPath,
    maps: BTreeMap<usize, Vec<Option<(u32, usize)>>>,
    sources: BTreeMap<String, Option<Source>>,
}

impl<'a> SourceLines<'a> {
    /// For the project at `root` built into `out`.
    ///
    /// # Errors
    ///
    /// When the build info can't be read.
    pub fn new(root: &'a FsPath, out: &FsPath) -> Result<Self, String> {
        Ok(Self {
            infos: build_infos(out).map_err(|error| error.to_string())?,
            root,
            maps: BTreeMap::new(),
            sources: BTreeMap::new(),
        })
    }

    /// The file, relative to the root, and 1-based line that instruction `instruction` of the
    /// deployed code of `index`'s artifact `artifact` maps to.
    pub fn line(
        &mut self,
        index: &Index,
        artifact: usize,
        instruction: usize,
    ) -> Option<(String, usize)> {
        let artifact_ref = index.artifacts().get(artifact)?;
        let info = build_info(&self.infos, artifact_ref)?;
        let map = artifact_ref.source_map.as_deref()?;
        let (file, start) = (*self
            .maps
            .entry(artifact)
            .or_insert_with(|| locations(map))
            .get(instruction)?)?;
        let path = info.paths.get(&file)?;
        let source = self
            .sources
            .entry(path.clone())
            .or_insert_with(|| Source::read(self.root, path))
            .as_ref()?;
        Some((path.clone(), source.line(start)))
    }

    /// The text of the source file at `path`, relative to the root, if it can be read.
    pub fn text(&mut self, path: &str) -> Option<String> {
        let source = self
            .sources
            .entry(path.to_owned())
            .or_insert_with(|| Source::read(self.root, path))
            .as_ref()?;
        Some(String::from_utf8_lossy(&source.text).into_owned())
    }
}

/// Writes the report to `dir` and returns a line summing it up, for the project at
/// `root` built into `out`. Nothing is written unless [`enable`] was called.
///
/// # Errors
///
/// When the build info can't be read or a report file can't be written.
pub fn write(
    dir: &FsPath,
    index: &Index,
    root: &FsPath,
    out: &FsPath,
) -> Result<Option<String>, String> {
    let guard = collector();
    let Some(collector) = guard.as_ref() else {
        return Ok(None);
    };
    let infos = build_infos(out).map_err(|error| error.to_string())?;
    let mut files: BTreeMap<String, File> = BTreeMap::new();
    let mut sources: BTreeMap<String, Option<Source>> = BTreeMap::new();
    let mut unmatched = 0;
    for (id, code) in collector.codes.iter().enumerate() {
        let Some((info, map)) = index.deployed_as(&code.bytes).find_map(|artifact| {
            Some((
                build_info(&infos, artifact)?,
                artifact.source_map.as_deref()?,
            ))
        }) else {
            unmatched += 1;
            continue;
        };
        let locations = locations(map);
        for (index, location) in locations.iter().enumerate() {
            let Some((file, start)) = *location else {
                continue;
            };
            let Some(path) = info.paths.get(&file) else {
                continue;
            };
            let Some(source) = sources
                .entry(path.clone())
                .or_insert_with(|| Source::read(root, path))
            else {
                continue;
            };
            let line = source.line(start);
            let entry = files.entry(path.clone()).or_default();
            let covered = code.covered.contains(index);
            let explored = code.explored.contains(index);
            let seen = entry.lines.entry(line).or_default();
            seen.0 |= covered;
            seen.1 |= explored;
            if code.ok.contains(index) {
                entry.ok_lines.insert(line);
            }
            entry.offsets.insert(start);
            if covered {
                entry.covered_offsets.insert(start);
            }
            if code.jumpis.contains(&index) {
                for taken in [false, true] {
                    let side = entry.branches.entry((line, id, index, taken)).or_default();
                    side.0 |= code.sides.contains(&(index, taken));
                    side.1 |= code.explored_sides.contains(&(index, taken));
                }
            }
        }
        for ((stop_id, stop_index, reason), count) in &collector.stops {
            if *stop_id != id {
                continue;
            }
            let Some(Some((file, start))) = locations.get(*stop_index) else {
                continue;
            };
            let Some(path) = info.paths.get(file) else {
                continue;
            };
            if let (Some(Some(source)), Some(entry)) = (sources.get(path), files.get_mut(path)) {
                entry
                    .stops
                    .push((source.line(*start), reason.clone(), *count));
            }
        }
    }
    // The functions defined in each file the report has, from every artifact's AST.
    let mut functions: BTreeMap<String, BTreeMap<usize, Defined>> = BTreeMap::new();
    for artifact in index.artifacts() {
        let Some(info) = build_info(&infos, artifact) else {
            continue;
        };
        for span in &artifact.functions {
            let Some(path) = info.paths.get(&span.file) else {
                continue;
            };
            if files.contains_key(path) {
                functions.entry(path.clone()).or_default().insert(
                    span.start,
                    Defined {
                        name: format!("{}.{}", span.contract, span.name),
                        mutability: span.mutability.clone(),
                        length: span.length,
                    },
                );
            }
        }
    }
    std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    let mut lcov = String::new();
    let mut missed = String::new();
    let (mut lines_found, mut lines_hit) = (0, 0);
    let (mut functions_found, mut functions_hit) = (0, 0);
    let _ = writeln!(
        missed,
        "Paths confirmed: {}; shown unreachable: {}; undecided: {}. Code no artifact matches: \
         {unmatched}.",
        collector.confirmed, collector.unreachable, collector.unconfirmed
    );
    if let Some((frames, lost)) = collector.fuzzed {
        let _ = writeln!(
            missed,
            "Fuzzed frames walked: {frames}; walks that stopped before their frame did, whose \
             later lines aren't counted: {lost}."
        );
    }
    let scope = standard_scope(index, &infos, root, &mut sources, &collector.deployed);
    for (path, file) in &files {
        let source = sources.get(path).and_then(Option::as_ref);
        let _ = writeln!(lcov, "TN:\nSF:{path}");
        let defined = functions.get(path);
        let mut missed_functions = Vec::new();
        let (mut found, mut hit) = (0, 0);
        // A function no instruction maps into isn't in the code: never called internally,
        // or a constructor, whose initcode isn't mapped.
        for (&start, function) in defined.into_iter().flatten().filter(|&(&start, function)| {
            file.offsets
                .range(start..start + function.length)
                .next()
                .is_some()
        }) {
            let Defined {
                name,
                mutability,
                length,
                ..
            } = function;
            let line = source.map_or(0, |source| source.line(start));
            let covered = file
                .covered_offsets
                .range(start..start + length)
                .next()
                .is_some();
            let _ = writeln!(lcov, "FN:{line},{name}");
            let _ = writeln!(lcov, "FNDA:{},{name}", u8::from(covered));
            found += 1;
            if covered {
                hit += 1;
            } else {
                missed_functions.push(format!("{name} ({mutability}, line {line})"));
            }
        }
        let _ = writeln!(lcov, "FNF:{found}\nFNH:{hit}");
        functions_found += found;
        functions_hit += hit;
        let (mut branches_found, mut branches_hit) = (0, 0);
        for (&(line, id, index, taken), &(covered, explored)) in &file.branches {
            let block = id * 1_000_000 + index;
            let count = if !explored && !covered {
                String::from("-")
            } else {
                u8::from(covered).to_string()
            };
            let _ = writeln!(lcov, "BRDA:{line},{block},{},{count}", u8::from(taken));
            branches_found += 1;
            branches_hit += usize::from(covered);
        }
        let _ = writeln!(lcov, "BRF:{branches_found}\nBRH:{branches_hit}");
        let mut uncovered: Vec<(usize, bool)> = Vec::new();
        for (&line, &(covered, explored)) in &file.lines {
            let _ = writeln!(lcov, "DA:{line},{}", u8::from(covered));
            if !covered {
                uncovered.push((line, explored));
            }
        }
        let found = file.lines.len();
        let hit = found - uncovered.len();
        let _ = writeln!(lcov, "LF:{found}\nLH:{hit}\nend_of_record");
        lines_found += found;
        lines_hit += hit;
        if uncovered.is_empty() && missed_functions.is_empty() && file.stops.is_empty() {
            continue;
        }
        let _ = writeln!(missed, "\n{path}: {hit} of {found} lines covered");
        for function in &missed_functions {
            let _ = writeln!(missed, "  function not covered: {function}");
        }
        for (range, explored) in ranges(&uncovered) {
            let note = if explored {
                " (reached only on paths not confirmed)"
            } else {
                ""
            };
            let noun = if range.contains('-') { "lines" } else { "line" };
            let _ = writeln!(missed, "  {noun} {range}{note}");
        }
        let mut stops = file.stops.clone();
        stops.sort();
        for (line, reason, count) in stops {
            let _ = writeln!(missed, "  {count} path(s) stopped at line {line}: {reason}");
        }
    }
    let (mut standard_found, mut standard_hit) = (0, 0);
    for (path, lines) in &scope {
        let file = files.get(path);
        let hit = lines
            .iter()
            .filter(|line| {
                file.and_then(|file| file.lines.get(line))
                    .is_some_and(|seen| seen.0)
            })
            .count();
        standard_found += lines.len();
        standard_hit += hit;
        if file.is_none() {
            let _ = writeln!(
                missed,
                "\n{path}: in standardized scope, {} lines, none run",
                lines.len()
            );
        }
    }
    let scope_json = serde_json::to_string_pretty(&scope).map_err(|error| error.to_string())?;
    let totals = Totals {
        lines: (lines_hit, lines_found),
        standard: (standard_hit, standard_found),
        functions: (functions_hit, functions_found),
    };
    let html = html(&files, &sources, &scope, &totals);
    for (name, text) in [
        ("lcov.info", &lcov),
        ("missed.txt", &missed),
        ("scope.json", &scope_json),
        ("index.html", &html),
    ] {
        let path = dir.join(name);
        std::fs::write(&path, text).map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(Some(format!(
        "coverage: {lines_hit} of {lines_found} lines ({standard_hit} of {standard_found} \
         standardized) and {functions_hit} of {functions_found} functions, in {}",
        dir.display()
    )))
}

/// Consecutive uncovered lines as ranges, split where whether paths reached them changes.
fn ranges(lines: &[(usize, bool)]) -> Vec<(String, bool)> {
    let mut ranges: Vec<(usize, usize, bool)> = Vec::new();
    for &(line, explored) in lines {
        match ranges.last_mut() {
            Some((_, end, same)) if *end + 1 == line && *same == explored => *end = line,
            _ => ranges.push((line, line, explored)),
        }
    }
    ranges
        .into_iter()
        .map(|(start, end, explored)| {
            let text = if start == end {
                start.to_string()
            } else {
                format!("{start}-{end}")
            };
            (text, explored)
        })
        .collect()
}

/// A function a source file defines, as the report lists it.
struct Defined {
    name: String,
    mutability: String,
    length: usize,
}

/// Whether standardized coverage counts `function`'s lines (Recon's "standardized line
/// coverage"): a function a call can change state through. A `view` or `pure` function a
/// call enters on its own changes nothing, so an external or public one is left out; an
/// internal one runs only inside the call that uses it, so it stays.
fn standard(function: &FunctionSpan) -> bool {
    let reads_only = matches!(function.mutability.as_str(), "view" | "pure");
    let entered = matches!(function.visibility.as_str(), "external" | "public");
    !(reads_only && entered)
}

/// The lines standardized coverage counts, by file, whatever a run ran: in code under test
/// (not [`harness`] files), the lines an instruction of code the setup `deployed` (of any
/// artifact's, if none is given) maps to inside a [`standard`] function. Every tool's report
/// is scored against the same lines.
fn standard_scope(
    index: &Index,
    infos: &[BuildInfo],
    root: &FsPath,
    sources: &mut BTreeMap<String, Option<Source>>,
    deployed: &[Vec<u8>],
) -> BTreeMap<String, BTreeSet<usize>> {
    let scored: Vec<&Artifact> = if deployed.is_empty() {
        index.artifacts().iter().collect()
    } else {
        let mut scored: Vec<&Artifact> = Vec::new();
        for artifact in deployed.iter().flat_map(|code| index.deployed_as(code)) {
            if !scored.iter().any(|seen| std::ptr::eq(*seen, artifact)) {
                scored.push(artifact);
            }
        }
        scored
    };
    // Each file's mapped offsets, then the functions defined over them.
    let mut offsets: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for &artifact in &scored {
        let (Some(info), Some(map)) = (build_info(infos, artifact), artifact.source_map.as_deref())
        else {
            continue;
        };
        if artifact.deployed.as_deref().is_none_or(<[u8]>::is_empty) {
            continue;
        }
        for (file, start) in locations(map).into_iter().flatten() {
            if let Some(path) = info.paths.get(&file)
                && !harness(path)
            {
                offsets.entry(path.clone()).or_default().insert(start);
            }
        }
    }
    let mut scope: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for artifact in index.artifacts() {
        let Some(info) = build_info(infos, artifact) else {
            continue;
        };
        for function in artifact
            .functions
            .iter()
            .filter(|function| standard(function))
        {
            let Some(path) = info.paths.get(&function.file) else {
                continue;
            };
            let Some(mapped) = offsets.get(path) else {
                continue;
            };
            let Some(source) = sources
                .entry(path.clone())
                .or_insert_with(|| Source::read(root, path))
            else {
                continue;
            };
            let mut lines = mapped
                .range(function.start..function.start + function.length)
                .map(|&offset| source.line(offset))
                .peekable();
            if lines.peek().is_some() {
                scope.entry(path.clone()).or_default().extend(lines);
            }
        }
    }
    scope
}

/// Whether the file at `path` is the test harness's rather than code under test: test and
/// script files and the test libraries, which standardized coverage leaves out.
fn harness(path: &str) -> bool {
    path.ends_with(".t.sol")
        || path.ends_with(".s.sol")
        || path.split('/').any(|part| {
            matches!(
                part,
                "test" | "tests" | "script" | "forge-std" | "chimera" | "setup-helpers"
            )
        })
}

/// The report's totals, hit and found: lines, lines in standardized scope, functions.
struct Totals {
    lines: (usize, usize),
    standard: (usize, usize),
    functions: (usize, usize),
}

/// The report as one page: totals, a row per file, then each file's source with each line
/// marked as Echidna's report marks it: run by a call that succeeded (`*`), only by calls
/// that failed (`r`), or not run (`·`) for lines code maps to, nothing for the rest. Lines
/// in standardized scope have a bar at the left.
fn html(
    files: &BTreeMap<String, File>,
    sources: &BTreeMap<String, Option<Source>>,
    scope: &BTreeMap<String, BTreeSet<usize>>,
    totals: &Totals,
) -> String {
    let percent = |(hit, found): (usize, usize)| {
        (hit * 1000).checked_div(found).map_or_else(
            || String::from("-"),
            |tenths| format!("{}.{}%", tenths / 10, tenths % 10),
        )
    };
    let mut page = String::from(
        "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
         <title>Coverage report</title><style>\
         :root{--bg:#fff;--fg:#1b1b1b;--muted:#6b6b6b;--line:#e3e3e3;--hit:#d9f2dc;\
         --rev:#fbe7c6;--miss:#f8d4d4;--scope:#3b6fd8}\
         @media (prefers-color-scheme:dark){:root{--bg:#161616;--fg:#e6e6e6;--muted:#9a9a9a;\
         --line:#2c2c2c;--hit:#1f3d24;--rev:#4a3a17;--miss:#4a1f1f;--scope:#7aa2f7}}\
         body{background:var(--bg);color:var(--fg);font:14px/1.45 system-ui,sans-serif;\
         margin:0 auto;max-width:1200px;padding:16px}\
         table{border-collapse:collapse;width:100%}td,th{padding:2px 8px;text-align:left}\
         .files td,.files th{border-bottom:1px solid var(--line)}.num{text-align:right}\
         .src{font:12px/1.4 ui-monospace,monospace;overflow-x:auto;display:block}\
         .src td{white-space:pre;padding:0 6px}.ln,.mk{color:var(--muted);text-align:right}\
         .e{background:var(--hit)}.r{background:var(--rev)}.u{background:var(--miss)}\
         .s .ln{box-shadow:inset 3px 0 var(--scope)}h2{font-size:15px;margin-top:28px}\
         .muted{color:var(--muted)}</style></head><body>\n<h1>Coverage report</h1>\n",
    );
    let _ = writeln!(
        page,
        "<p>Lines: {} of {} ({}). Standardized (code under test, without external or public \
         view and pure functions): {} of {} ({}). Functions: {} of {}.</p>",
        totals.lines.0,
        totals.lines.1,
        percent(totals.lines),
        totals.standard.0,
        totals.standard.1,
        percent(totals.standard),
        totals.functions.0,
        totals.functions.1
    );
    page.push_str(
        "<table class=\"files\"><tr><th>File</th><th class=\"num\">Lines</th>\
         <th class=\"num\">Standardized</th></tr>\n",
    );
    let in_scope =
        |path: &str, line: usize| scope.get(path).is_some_and(|lines| lines.contains(&line));
    for (n, (path, file)) in files.iter().enumerate() {
        let hit = file.lines.values().filter(|&&(covered, _)| covered).count();
        let standard = file
            .lines
            .iter()
            .filter(|&(&line, _)| in_scope(path, line))
            .fold((0, 0), |(hit, found), (_, &(covered, _))| {
                (hit + usize::from(covered), found + 1)
            });
        let _ = writeln!(
            page,
            "<tr><td><a href=\"#f{n}\">{}</a></td><td class=\"num\">{hit} / {} ({})</td>\
             <td class=\"num\">{}</td></tr>",
            escape(path),
            file.lines.len(),
            percent((hit, file.lines.len())),
            if standard.1 == 0 {
                String::from("<span class=\"muted\">-</span>")
            } else {
                format!("{} / {} ({})", standard.0, standard.1, percent(standard))
            }
        );
    }
    page.push_str("</table>\n");
    for (n, (path, file)) in files.iter().enumerate() {
        let Some(Some(source)) = sources.get(path) else {
            continue;
        };
        let _ = writeln!(
            page,
            "<h2 id=\"f{n}\">{}</h2>\n<table class=\"src\">",
            escape(path)
        );
        for (i, &start) in source.line_starts.iter().enumerate() {
            let end = source
                .line_starts
                .get(i + 1)
                .map_or(source.text.len(), |&next| next.saturating_sub(1));
            let line = i + 1;
            let text = String::from_utf8_lossy(source.text.get(start..end).unwrap_or_default());
            let (class, marker) = match file.lines.get(&line) {
                Some(&(true, _)) if file.ok_lines.contains(&line) => ("e", "*"),
                Some(&(true, _)) => ("r", "r"),
                Some(&(false, _)) => ("u", "\u{b7}"),
                None => ("", ""),
            };
            let scope = if in_scope(path, line) { " s" } else { "" };
            let _ = writeln!(
                page,
                "<tr class=\"{class}{scope}\"><td class=\"ln\">{line}</td>\
                 <td class=\"mk\">{marker}</td><td>{}</td></tr>",
                escape(text.trim_end_matches('\r'))
            );
        }
        page.push_str("</table>\n");
    }
    page.push_str("</body></html>\n");
    page
}

/// `text` with the characters HTML gives meaning escaped.
pub(crate) fn escape(text: &str) -> String {
    let mut escaped = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => escaped.push_str("&amp;"),
            '<' => escaped.push_str("&lt;"),
            '>' => escaped.push_str("&gt;"),
            '"' => escaped.push_str("&quot;"),
            other => escaped.push(other),
        }
    }
    escaped
}

/// Records the code a campaign's setup deployed, so that standardized coverage scores that
/// code and no other artifact's. Does nothing unless [`enable`] was called.
pub fn deployed<'a>(codes: impl Iterator<Item = &'a [u8]>) {
    if let Some(collector) = collector().as_mut() {
        collector
            .deployed
            .extend(codes.filter(|code| !code.is_empty()).map(<[u8]>::to_vec));
    }
}

/// Records what a fuzz campaign's calls ran ([`ouroboros_concrete::Coverage::lines`]): each
/// block a call ran counts as covered, as Echidna counts a line any transaction ran,
/// reverted ones included. Does nothing unless [`enable`] was called.
pub fn record_fuzz(ran: &ouroboros_concrete::Ran<'_>) {
    let mut guard = collector();
    let Some(collector) = guard.as_mut() else {
        return;
    };
    for (analysis, succeeded, failed) in &ran.programs {
        let id = collector.code(analysis.program());
        let Some(code) = collector.codes.get_mut(id) else {
            continue;
        };
        for (blocks, ok) in [(succeeded, true), (failed, false)] {
            for block in blocks.ones() {
                let instrs = analysis
                    .blocks()
                    .instrs(u32::try_from(block).unwrap_or(u32::MAX));
                code.covered.insert_range(instrs.clone());
                code.explored.insert_range(instrs.clone());
                if ok {
                    code.ok.insert_range(instrs);
                }
            }
        }
    }
    let (frames, lost) = collector.fuzzed.unwrap_or((0, 0));
    collector.fuzzed = Some((frames + ran.frames, lost + ran.lost));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_map_entries_repeat_the_fields_left_empty() {
        assert_eq!(
            locations("10:5:0:-:0;;20;:3:1;5:2:-1"),
            [
                Some((0, 10)),
                Some((0, 10)),
                Some((0, 20)),
                Some((1, 20)),
                None
            ]
        );
    }

    #[test]
    fn standardized_scope_leaves_out_view_and_pure_entry_points_and_the_harness() {
        let span = |mutability: &str, visibility: &str| FunctionSpan {
            contract: String::from("C"),
            name: String::from("f"),
            mutability: String::from(mutability),
            visibility: String::from(visibility),
            file: 0,
            start: 0,
            length: 1,
        };
        assert!(standard(&span("nonpayable", "external")));
        assert!(standard(&span("payable", "public")));
        assert!(!standard(&span("view", "external")));
        assert!(!standard(&span("pure", "public")));
        // Only a call that uses it runs an internal one.
        assert!(standard(&span("view", "internal")));
        assert!(standard(&span("pure", "private")));
        assert!(!harness("src/hub/Hub.sol"));
        assert!(!harness("src/testing/Pool.sol"));
        for path in [
            "test/Counter.t.sol",
            "tests/recon/Setup.sol",
            "script/Deploy.s.sol",
            "lib/forge-std/src/Test.sol",
            "lib/chimera/src/CryticAsserts.sol",
            "lib/setup-helpers/src/ActorManager.sol",
            "src/Mock.t.sol",
        ] {
            assert!(harness(path), "{path}");
        }
    }

    #[test]
    fn html_text_is_escaped() {
        assert_eq!(
            escape("if (a < b && c > \"d\")"),
            "if (a &lt; b &amp;&amp; c &gt; &quot;d&quot;)"
        );
    }

    #[test]
    fn uncovered_lines_group_into_ranges() {
        let lines = [(1, false), (2, false), (3, true), (5, true), (6, true)];
        assert_eq!(
            ranges(&lines),
            [
                (String::from("1-2"), false),
                (String::from("3"), true),
                (String::from("5-6"), true)
            ]
        );
    }
}
