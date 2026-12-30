//! `--flamegraph DIR`: where the run's paths went and where their instructions ran, as
//! flame graphs.
//!
//! Each stack starts at the contract and what ran: `setUp()`, a check test, an invariant
//! check, or a target call of the invariant search at its depth. Then comes one frame per
//! call the path was in, named after the deployed contract and the first public or external
//! function the call ran, `Contract.function`; just `Contract` when it ran none, such as a
//! fallback without a body, `Contract.constructor` for creation code, and `<code N>` for other
//! code no artifact's deployed code matches.
//! Code with no source map, such as a fork's, names the function by the selector whose
//! dispatcher entry the call reached (as evmole finds it), `0x<selector>`, or by its name
//! when an artifact's ABI has that selector.
//!
//! Written once the run ends, each as folded stacks (`.folded`) and as an SVG rendered by
//! inferno:
//!
//! - `DIR/paths`: every path once, under the calls it was in when it ended, topped by how
//!   it ended: `[return]`, `[revert]`, `[assertion failed]`, `[stuck: reason]` and so on.
//!   That is how the engine's transaction ended, not the test's verdict: a check that fails
//!   on a revert still shows `[revert]`.
//! - `DIR/instructions`: the instructions paths ran in each call. A path counts everything
//!   it ran, the part it shares with the paths it forked from too, so this is the work of
//!   running each path on its own rather than the engine's time, which runs a shared part
//!   once. It counts instructions rather than time so a run gives the same graph each time.
//!
//! Recorded at the same points as [`super::coverage`].

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path as FsPath;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use ouroboros_evm::{Halt, Outcome, Path, Program, Stuck, Trail};

use super::coverage::{build_info, locations};
use crate::artifacts::{BuildInfo, Index, build_infos};

/// One code paths ran: its contract's name and, for each instruction, the public or
/// external function whose source it maps into or, with no source map, whose entry it is.
struct Code {
    contract: String,
    functions: Vec<Option<Arc<str>>>,
}

struct Collector {
    infos: Vec<BuildInfo>,
    /// Public and external functions `(start, length, name)` by source path.
    entries: BTreeMap<String, Vec<(usize, usize, Arc<str>)>>,
    codes: Vec<Code>,
    by_bytes: BTreeMap<Vec<u8>, usize>,
    /// Folded stacks and their weights.
    paths: BTreeMap<String, u64>,
    instructions: BTreeMap<String, u64>,
}

static FLAMEGRAPH: Mutex<Option<Collector>> = Mutex::new(None);

fn collector() -> MutexGuard<'static, Option<Collector>> {
    FLAMEGRAPH.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Starts recording for this process, naming functions from the artifacts in `index` and
/// the build info in `out`.
///
/// # Errors
///
/// When the build info can't be read.
pub fn enable(index: &Index, out: &FsPath) -> Result<(), String> {
    let infos = build_infos(out).map_err(|error| error.to_string())?;
    let mut entries: BTreeMap<String, Vec<(usize, usize, Arc<str>)>> = BTreeMap::new();
    for artifact in index.artifacts() {
        let Some(info) = build_info(&infos, artifact) else {
            continue;
        };
        for span in artifact
            .functions
            .iter()
            .filter(|span| span.visibility == "public" || span.visibility == "external")
        {
            if let Some(path) = info.paths.get(&span.file) {
                entries.entry(path.clone()).or_default().push((
                    span.start,
                    span.length,
                    Arc::from(span.name.as_str()),
                ));
            }
        }
    }
    *collector() = Some(Collector {
        infos,
        entries,
        codes: Vec::new(),
        by_bytes: BTreeMap::new(),
        paths: BTreeMap::new(),
        instructions: BTreeMap::new(),
    });
    Ok(())
}

/// A call one path made, in the order the path entered them.
struct Frame {
    caller: Option<usize>,
    code: usize,
    function: Option<Arc<str>>,
    instructions: u64,
}

impl Collector {
    /// The id of `program`'s code, named from the artifact it is deployed as.
    fn code(&mut self, index: &Index, program: &Program) -> usize {
        if let Some(&id) = self.by_bytes.get(program.code()) {
            return id;
        }
        let id = self.codes.len();
        let mut code = Code {
            contract: format!("<code {id}>"),
            functions: vec![None; program.instrs().len()],
        };
        if let Some(artifact) = index.deployed_as(program.code()).next() {
            artifact.name.clone_into(&mut code.contract);
        } else if let Some(artifact) = index.artifacts().iter().find(|artifact| {
            artifact.bytecode.as_deref().is_some_and(|bytecode| {
                !bytecode.is_empty() && program.code().starts_with(bytecode)
            })
        }) {
            // Initcode: the creation code, then the constructor's arguments.
            code.contract = format!("{}.constructor", artifact.name);
        }
        let mapped = index.deployed_as(program.code()).find_map(|artifact| {
            Some((
                build_info(&self.infos, artifact)?,
                artifact.source_map.as_deref()?,
            ))
        });
        if mapped.is_none() {
            let abi = index
                .deployed_as(program.code())
                .next()
                .map(|artifact| &artifact.abi);
            for (selector, offset) in crate::bytecode::entries(program.code()) {
                let Some(at) = program.jump_dest(alloy_primitives::U256::from(offset)) else {
                    continue;
                };
                let named = abi.and_then(|abi| {
                    abi.functions()
                        .find(|function| crate::abi::real_selector(function) == selector)
                        .filter(|function| !function.name.starts_with(crate::bytecode::RECOVERED))
                        .map(|function| function.name.clone())
                });
                let name = named
                    .unwrap_or_else(|| format!("0x{}", alloy_primitives::hex::encode(selector)));
                if let Some(function) = code.functions.get_mut(at) {
                    *function = Some(Arc::from(name));
                }
            }
        }
        if let Some((info, map)) = mapped {
            for (function, location) in code.functions.iter_mut().zip(locations(map)) {
                let Some((file, start)) = location else {
                    continue;
                };
                *function = info
                    .paths
                    .get(&file)
                    .and_then(|path| self.entries.get(path))
                    .and_then(|entries| {
                        entries
                            .iter()
                            .find(|&&(from, length, _)| (from..from + length).contains(&start))
                    })
                    .map(|(_, _, name)| Arc::clone(name));
            }
        }
        self.codes.push(code);
        self.by_bytes.insert(program.code().to_vec(), id);
        id
    }

    /// `frame`'s stack under `root`, its callers first.
    fn stack(&self, root: &str, frames: &[Frame], frame: usize) -> String {
        let mut names = Vec::new();
        let mut at = Some(frame);
        while let Some(current) = at.and_then(|at| frames.get(at)) {
            let contract = self
                .codes
                .get(current.code)
                .map_or("", |code| code.contract.as_str());
            names.push(match &current.function {
                Some(function) => format!("{contract}.{function}"),
                None => contract.to_owned(),
            });
            at = current.caller;
        }
        names.push(root.to_owned());
        names.reverse();
        names.join(";")
    }
}

/// Records the calls `paths` made, under `root`: the contract and what ran, as
/// `Contract;what`. Does nothing unless [`enable`] was called.
pub(super) fn record(index: &Index, root: &str, paths: &[Path]) {
    let mut guard = collector();
    let Some(collector) = guard.as_mut() else {
        return;
    };
    for path in paths {
        // A path that ended before running an instruction has no trail, and ends at the
        // root.
        let segments = path.trail.as_ref().map_or_default(Trail::segments);
        let mut frames: Vec<Frame> = Vec::new();
        // The frames the path is in, outermost first.
        let mut stack: Vec<usize> = Vec::new();
        // Programs are shared between segments, so each is looked up once.
        let mut ids: Vec<(Rc<Program>, usize)> = Vec::new();
        for segment in segments {
            let known = ids
                .iter()
                .find(|(program, _)| Rc::ptr_eq(program, &segment.program))
                .map(|&(_, id)| id);
            let id = if let Some(id) = known {
                id
            } else {
                let id = collector.code(index, &segment.program);
                ids.push((Rc::clone(&segment.program), id));
                id
            };
            // A call or a return starts a segment, so one never spans two frames: a
            // shallower segment is back in a caller, a deeper one in a new call.
            stack.truncate(segment.depth + 1);
            while stack.len() <= segment.depth {
                stack.push(frames.len());
                frames.push(Frame {
                    caller: stack.iter().rev().nth(1).copied(),
                    code: id,
                    function: None,
                    instructions: 0,
                });
            }
            let Some(frame) = stack.last().and_then(|&at| frames.get_mut(at)) else {
                continue;
            };
            if frame.function.is_none() {
                frame.function = collector.codes.get(id).and_then(|code| {
                    code.functions
                        .get(segment.first..=segment.last)?
                        .iter()
                        .find_map(Clone::clone)
                });
            }
            frame.instructions += u64::try_from(segment.last - segment.first + 1).unwrap_or(0);
        }
        for (at, frame) in frames.iter().enumerate() {
            if frame.instructions > 0 {
                let stack = collector.stack(root, &frames, at);
                *collector.instructions.entry(stack).or_default() += frame.instructions;
            }
        }
        let mut ended = stack
            .last()
            .map_or_else(|| root.to_owned(), |&at| collector.stack(root, &frames, at));
        let _ = write!(ended, ";{}", ending(&path.outcome));
        *collector.paths.entry(ended).or_default() += 1;
    }
}

/// How a path ended, as its stack's top frame.
fn ending(outcome: &Outcome) -> String {
    let text = match outcome {
        Outcome::Halted(Halt::Stop) => String::from("stop"),
        Outcome::Halted(Halt::Return(_)) => String::from("return"),
        Outcome::Halted(Halt::Revert(_)) => String::from("revert"),
        Outcome::Halted(Halt::InvalidOpcode(byte)) => format!("invalid opcode 0x{byte:02x}"),
        Outcome::Halted(
            halt @ (Halt::InvalidJump
            | Halt::StackUnderflow
            | Halt::StackOverflow
            | Halt::MemoryLimit
            | Halt::StateChangeInStaticCall
            | Halt::ReturnDataOutOfBounds
            | Halt::InitCodeSizeLimit
            | Halt::InvalidDeployedCode
            | Halt::CreateCollision),
        ) => format!("{halt:?}"),
        Outcome::Stuck(Stuck { reason, .. }) => format!("stuck: {reason:?}"),
        Outcome::AssertionFailed { .. } => String::from("assertion failed"),
        Outcome::AssumedAway => String::from("assumed away"),
    };
    // A `;` would split the frame.
    format!("[{}]", text.replace(';', ","))
}

/// Writes the graphs to `dir` and returns a line saying where. Nothing is written unless
/// [`enable`] was called.
///
/// # Errors
///
/// When a file can't be written.
pub fn write(dir: &FsPath) -> Result<Option<String>, String> {
    let guard = collector();
    let Some(collector) = guard.as_ref() else {
        return Ok(None);
    };
    std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    for (name, stacks, count) in [
        ("paths", &collector.paths, "paths"),
        ("instructions", &collector.instructions, "instructions"),
    ] {
        let folded: Vec<String> = stacks
            .iter()
            .map(|(stack, weight)| format!("{stack} {weight}"))
            .collect();
        let path = dir.join(format!("{name}.folded"));
        let text: String = folded.iter().flat_map(|line| [line, "\n"]).collect();
        std::fs::write(&path, text).map_err(|error| format!("{}: {error}", path.display()))?;
        // inferno refuses a graph with nothing in it.
        if folded.is_empty() {
            continue;
        }
        let mut options = inferno::flamegraph::Options::default();
        options.title = format!("ouroboros: {name}");
        count.clone_into(&mut options.count_name);
        "call".clone_into(&mut options.name_type);
        // Colours from the frame's name, so a run draws the same graph each time.
        options.deterministic = true;
        let path = dir.join(format!("{name}.svg"));
        let file =
            std::fs::File::create(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        inferno::flamegraph::from_lines(
            &mut options,
            folded.iter().map(String::as_str),
            std::io::BufWriter::new(file),
        )
        .map_err(|error| format!("{}: {error}", path.display()))?;
    }
    let paths: u64 = collector.paths.values().sum();
    Ok(Some(format!(
        "flamegraphs: {paths} paths, in {}",
        dir.display()
    )))
}

#[cfg(test)]
mod tests {
    use ouroboros_evm::{Pc, ReturnData, StuckReason};

    use super::*;

    #[test]
    fn a_path_ends_under_a_frame_naming_how() {
        assert_eq!(
            ending(&Outcome::Halted(Halt::Return(ReturnData::empty()))),
            "[return]"
        );
        assert_eq!(
            ending(&Outcome::Halted(Halt::InvalidOpcode(0xfe))),
            "[invalid opcode 0xfe]"
        );
        assert_eq!(ending(&Outcome::Halted(Halt::InvalidJump)), "[InvalidJump]");
        assert_eq!(
            ending(&Outcome::Stuck(Stuck {
                pc: Pc::START,
                reason: StuckReason::SymbolicJumpTarget
            })),
            "[stuck: SymbolicJumpTarget]"
        );
    }
}
