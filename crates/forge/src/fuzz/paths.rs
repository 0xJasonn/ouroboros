//! `--coverage DIR` for a fuzz campaign: each function's path funnel, written to
//! `DIR/paths.json` and drawn in `DIR/paths.html`.
//!
//! Per function a campaign's calls entered, the stages its pruned path ids pass through, each
//! a subset of the one before: enumerated (every Ball–Larus id of its graph), relevant (the
//! ids left once branches that change no state are merged), non-reverting (relevant ids that
//! end other than at a guard), then reached (ids some call ran) and reached non-reverting.
//! Reverting ids leave the denominator. Reached ids come from the calls of states the
//! campaign still held when the directed calls last refreshed their targets: the reach of an
//! evicted state's calls is dropped with it. For a function with at most 4096 relevant ids,
//! each non-reverting id no call ran is listed with how it ends and, when a call came near,
//! the `JUMPI` where that call left it and the side it needs.
//!
//! The page is one file that opens from disk: the report and the source files its lines
//! name embedded as JSON, a tree of functions with their funnels, a tile per relevant id of
//! the selected one, and an unreached id's flip point and its lines highlighted in the
//! source.
//!
//! Each reached id is listed too, with the shortest sequence the campaign kept that ran it:
//! the calls from setUp's state that made the state a call ran it from, then that call, in
//! `--corpus`'s Medusa shape ([`crate::runner::corpus`]). It is the shortest of the calls
//! the frontier keeps for the id, the first from each of its 64 lowest states, whose states
//! the tree still held at the end; an id whose every such state was let go has none. The
//! sequences share their calls, as the states they run through do: `paths.json` holds every
//! call once in a top-level `calls` list, each with the index of the call before it, and an
//! id names its sequence's last call and length. The page draws a tile per reached
//! non-reverting id, which shows that sequence.
//!
//! Each reached id also names the sources of the calls that ran it (the labels of the
//! campaign's `coverage by source` line) and its side: `symbolic` if only a concrete run of an
//! answer of the engine's ran it, `fuzzer` if only the fuzzer's own calls did, else `both`. An
//! answer's run is the symbolic worker's call (`symbolic`, `gap`), run as the engine gave it,
//! or under `--domains` a witness's replay (`witnessed`); a call drawn from a domain is the
//! fuzzer's (`domain`), as its arguments are drawn. Nothing the engine explored that no
//! concrete run ran counts, and the reached non-reverting ids are counted by side.
//!
//! Under `--domains`, each function's ids also split by what the requests for it showed:
//! witnessed (a witness's replay ran it), refuted (an exit no witness ran, of a function
//! whose every request, from every state the campaign asked in, came back complete), and
//! unknown (the rest). Refuted holds only within the requests' bounds: the campaign's
//! senders, the most value it sends, and the states it asked in.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;

use alloy_primitives::B256;
use ouroboros_concrete::{Coverage, Frontier, PathId};
use ouroboros_evm::{EntryKind, Leaf, PathEnd, Program};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::abi::real_selector;
use crate::artifacts::Index;
use crate::fuzz::domains::Stages;
use crate::runner::corpus;
use crate::runner::coverage::SourceLines;

/// The page, with `/*DATA*/` where the report goes and `/*SOURCES*/` the source files.
const PAGE: &str = include_str!("paths.html");

/// Every campaign's funnels, gathered for one `paths.json`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Paths {
    functions: Vec<FunctionReport>,
    /// The calls of the reached ids' sequences.
    calls: Calls,
}

/// The calls of sequences as a tree: each call once after the one before it, so sequences
/// that start alike share those calls.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Calls {
    nodes: Vec<CallNode>,
    /// By the call before it and the call as JSON, a call's index in `nodes`.
    index: FxHashMap<(Option<usize>, String), usize>,
}

/// A call of `paths.json`'s `calls`: the index of the call before it, if any, and the call
/// in Medusa's shape.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CallNode {
    parent: Option<usize>,
    call: Value,
}

impl Calls {
    /// Adds the sequence `calls`: the index of its last call, `None` if it has none.
    fn add(&mut self, calls: impl IntoIterator<Item = Value>) -> Option<usize> {
        let mut last = None;
        for call in calls {
            let nodes = &mut self.nodes;
            let at = *self
                .index
                .entry((last, call.to_string()))
                .or_insert_with(|| {
                    nodes.push(CallNode { parent: last, call });
                    nodes.len() - 1
                });
            last = Some(at);
        }
        last
    }

    /// The sequence whose last call is at `last`, in order.
    fn sequence(&self, last: Option<usize>) -> Vec<Value> {
        let mut calls = Vec::new();
        let mut at = last;
        while let Some(node) = at.and_then(|at| self.nodes.get(at)) {
            calls.push(node.call.clone());
            at = node.parent;
        }
        calls.reverse();
        calls
    }
}

/// `paths.json`: the totals over every function, then each function's funnel.
#[derive(Debug, Serialize, Deserialize)]
struct Report {
    enumerated: u64,
    relevant: u64,
    non_reverting: u64,
    reached: u64,
    reached_non_reverting: u64,
    /// Summed over the functions that have them.
    #[serde(skip_serializing_if = "Option::is_none")]
    stages: Option<StageCounts>,
    #[serde(skip_serializing_if = "Option::is_none")]
    by_source: Option<BySource>,
    functions: Vec<FunctionReport>,
    /// The calls the reached ids' sequences run.
    calls: Vec<CallNode>,
}

/// Reached non-reverting ids by side: the fuzzer's own calls alone ran them, a run of an
/// answer of the engine's alone, or both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
struct BySource {
    fuzzer: u64,
    symbolic: u64,
    both: u64,
}

impl BySource {
    fn add(self, other: Self) -> Self {
        Self {
            fuzzer: self.fuzzer + other.fuzzer,
            symbolic: self.symbolic + other.symbolic,
            both: self.both + other.both,
        }
    }
}

/// The sources whose calls are answers of the engine's, run as it gave them.
const ANSWERS: [&str; 2] = ["symbolic", "gap"];

/// What the input domains showed of a function's non-reverting ids.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
struct StageCounts {
    /// Requests sent for it as a handler, and those that came back complete.
    asked: u64,
    complete: u64,
    /// Ids a witness's replay ran.
    witnessed: u64,
    /// Exits no witness ran, of a function listed whose every request came back complete.
    refuted: u64,
    /// The non-reverting ids no call and no witness ran and not refuted.
    unknown: u64,
}

impl StageCounts {
    fn add(self, other: Self) -> Self {
        Self {
            asked: self.asked + other.asked,
            complete: self.complete + other.complete,
            witnessed: self.witnessed + other.witnessed,
            refuted: self.refuted + other.refuted,
            unknown: self.unknown + other.unknown,
        }
    }
}

/// What a campaign knows of an id its calls ran, for [`Paths::of`]: the sources of those
/// calls, and the shortest kept sequence that ran it, if a state it ran from is still held.
#[derive(Default)]
pub(super) struct RanBy {
    pub(super) sources: Vec<&'static str>,
    pub(super) shortest: Option<Vec<corpus::Call>>,
}

/// A reached id.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Reached {
    id: u64,
    /// As [`Unreached::end`] names it.
    end: Option<String>,
    /// The sources of the calls that ran it, sorted.
    sources: Vec<String>,
    /// `fuzzer`, `symbolic` or `both`; `unknown` if no source was recorded.
    side: String,
    /// The shortest kept sequence that ran it, its last call the one that did: that call's
    /// index in `paths.json`'s `calls`, and how many calls it has.
    #[serde(skip_serializing_if = "Option::is_none")]
    sequence: Option<usize>,
    length: usize,
    /// Whether one of the fuzzer's own calls ran it, and whether an answer's run did.
    #[serde(skip)]
    fuzzer: bool,
    #[serde(skip)]
    symbolic: bool,
}

/// One function's funnel in one campaign. A function two campaigns entered has a line from
/// each, and counts in the totals twice.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct FunctionReport {
    /// The test contract whose campaign ran it.
    campaign: String,
    /// The contract whose code it is, if an artifact's deployed code matches.
    contract: Option<String>,
    /// The code's index among those the campaign's calls entered: tells apart codes no
    /// artifact names, and deployments of one contract that differ in more than immutables.
    code: u32,
    /// Its selector as 8 hex digits, or `receive` or `fallback`.
    entry: String,
    /// Its signature, if the contract's ABI has the selector.
    signature: Option<String>,
    /// The artifact's position in the index, for its source map.
    #[serde(skip)]
    artifact: Option<usize>,
    enumerated: u64,
    relevant: u64,
    non_reverting: u64,
    reached: u64,
    reached_non_reverting: u64,
    /// Under `--domains`.
    #[serde(skip_serializing_if = "Option::is_none")]
    stages: Option<StageCounts>,
    #[serde(skip_serializing_if = "Option::is_none")]
    by_source: Option<BySource>,
    /// The ids calls ran, by id.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    reached_ids: Vec<Reached>,
    /// The non-reverting ids no call ran, by id; absent for a function with more relevant ids
    /// than are listed.
    #[serde(skip_serializing_if = "Option::is_none")]
    unreached: Option<Vec<Unreached>>,
    /// Its program's hash ([`Coverage::program_hash`]), by which [`Paths::union`] knows it in
    /// another worker's funnels, whose code indexes differ.
    #[serde(skip)]
    hash: Option<B256>,
    /// The ids calls ran, and those of them that end other than at a guard.
    #[serde(skip)]
    ran: BTreeSet<u64>,
    #[serde(skip)]
    ran_non_reverting: BTreeSet<u64>,
    /// The ids a witness's replay ran, under `--domains`.
    #[serde(skip)]
    witnessed: BTreeSet<u64>,
}

impl FunctionReport {
    /// A copy whose reached ids' sequences, their calls in `theirs`, are added to `ours`.
    fn relocated(&self, (ours, theirs): (&mut Calls, &Calls)) -> Self {
        let mut copy = self.clone();
        for reached in &mut copy.reached_ids {
            reached.sequence = ours.add(theirs.sequence(reached.sequence));
        }
        copy
    }

    /// Counts the refuted and unknown ids again, from the unreached ids if they are listed.
    fn restage(&mut self) {
        let count = |name: &str| {
            self.unreached.as_ref().map(|unreached| {
                unreached
                    .iter()
                    .filter(|unreached| unreached.stage.as_deref() == Some(name))
                    .count() as u64
            })
        };
        let refuted = count("refuted").unwrap_or(0);
        let unseen = self.witnessed.difference(&self.ran).count() as u64;
        let unknown = count("unknown").unwrap_or_else(|| {
            self.non_reverting
                .saturating_sub(self.reached_non_reverting)
                .saturating_sub(unseen)
        });
        if let Some(stages) = &mut self.stages {
            stages.refuted = refuted;
            stages.unknown = unknown;
        }
    }

    /// Names each reached id's side again, and counts the non-reverting ones by side.
    fn resplit(&mut self) {
        let mut by_source = BySource::default();
        for reached in &mut self.reached_ids {
            let side = reached.side();
            side.clone_into(&mut reached.side);
            if !self.ran_non_reverting.contains(&reached.id) {
                continue;
            }
            match side {
                "fuzzer" => by_source.fuzzer += 1,
                "symbolic" => by_source.symbolic += 1,
                "both" => by_source.both += 1,
                _ => {}
            }
        }
        if let Some(counts) = &mut self.by_source {
            *counts = by_source;
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Unreached {
    id: u64,
    /// `exit`, `back` (a loop's back edge), `cut` (an edge cut at the path cap), `unresolved`
    /// or `collapsed`; null if the id didn't decode.
    end: Option<String>,
    /// Under `--domains`: `witnessed`, `refuted` or `unknown`.
    #[serde(skip_serializing_if = "Option::is_none")]
    stage: Option<String>,
    /// Where the closest call left it, if any call came near.
    flip: Option<FlipReport>,
    /// The source lines its blocks map to, as `path:first-last` ranges sorted by file and
    /// line, if its code's artifact maps them.
    lines: Vec<String>,
    /// The instructions it runs, block by block.
    #[serde(skip)]
    instrs: Vec<Range<usize>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct FlipReport {
    /// The pc of the `JUMPI`, and the side the id needs there: `jump` or `fall`.
    pc: u32,
    side: String,
    /// The id the closest call ran.
    from: u64,
    /// The `JUMPI`'s source file and line, as `path:line`, if its code's artifact maps it.
    line: Option<String>,
    /// The `JUMPI`'s index among its code's instructions.
    #[serde(skip)]
    instruction: Option<usize>,
}

impl Reached {
    fn side(&self) -> &'static str {
        match (self.fuzzer, self.symbolic) {
            (true, true) => "both",
            (true, false) => "fuzzer",
            (false, true) => "symbolic",
            (false, false) => "unknown",
        }
    }

    /// Its sequence's length, for comparing: past any when it has none.
    fn shortness(&self) -> usize {
        self.sequence.map_or(usize::MAX, |_| self.length)
    }

    /// Takes another worker's sources for the same id, and its sequence if it is shorter:
    /// `other`'s, whose calls are in `theirs`, into `ours`.
    fn merge(&mut self, other: &Self, (ours, theirs): (&mut Calls, &Calls)) {
        self.fuzzer |= other.fuzzer;
        self.symbolic |= other.symbolic;
        self.sources.extend(other.sources.iter().cloned());
        self.sources.sort_unstable();
        self.sources.dedup();
        if other.shortness() < self.shortness() {
            self.sequence = ours.add(theirs.sequence(other.sequence));
            self.length = other.length;
        }
    }
}

/// An entry as `--diagnose`'s frontier lines and `paths.json` name it.
pub(super) fn entry_name(kind: EntryKind) -> String {
    match kind {
        EntryKind::Function(selector) => format!("{selector:08x}"),
        EntryKind::Receive => String::from("receive"),
        EntryKind::Fallback => String::from("fallback"),
    }
}

/// How a path ending at `end` is named in `paths.json`.
fn end_name(end: PathEnd) -> &'static str {
    match end {
        PathEnd::Leaf(Leaf::Exit) => "exit",
        PathEnd::Leaf(Leaf::Guard) => "guard",
        PathEnd::Leaf(Leaf::Unresolved) => "unresolved",
        PathEnd::Leaf(Leaf::Collapsed) => "collapsed",
        PathEnd::Leaf(Leaf::Infeasible) => "infeasible",
        PathEnd::Back { .. } => "back",
        PathEnd::Cut { .. } => "cut",
    }
}

/// `lines` as `path:first-last` ranges of consecutive lines, `path:line` for a single one.
fn ranges(lines: &BTreeMap<String, BTreeSet<usize>>) -> Vec<String> {
    let mut out = Vec::new();
    for (path, lines) in lines {
        let mut run: Option<(usize, usize)> = None;
        for &line in lines {
            run = match run {
                Some((first, last)) if line == last + 1 => Some((first, line)),
                Some((first, last)) => {
                    out.push(range(path, first, last));
                    Some((line, line))
                }
                None => Some((line, line)),
            };
        }
        if let Some((first, last)) = run {
            out.push(range(path, first, last));
        }
    }
    out
}

fn range(path: &str, first: usize, last: usize) -> String {
    if first == last {
        format!("{path}:{first}")
    } else {
        format!("{path}:{first}-{last}")
    }
}

impl Paths {
    /// The funnels of `frontier`, the frontier over every state of the campaign of the test
    /// contract `campaign`, its codes named from `coverage` and `index`, each reached id's
    /// shortest sequence from `ran_by`, by code, function and id, and under `--domains` the
    /// stages its requests showed.
    pub(super) fn of(
        frontier: &[Frontier],
        (coverage, ran_by): (&Coverage, &BTreeMap<PathId, RanBy>),
        index: &Index,
        campaign: &str,
        stages: Option<&Stages>,
    ) -> Self {
        let mut calls = Calls::default();
        let functions = frontier
            .iter()
            .map(|function| {
                let artifact = coverage
                    .code(function.code)
                    .and_then(|code| index.deployed_as(code).next());
                let signature = match function.entry {
                    EntryKind::Function(selector) => artifact.and_then(|artifact| {
                        artifact
                            .abi
                            .functions()
                            .find(|abi| real_selector(abi) == selector.to_be_bytes())
                            .map(|abi| abi.signature())
                    }),
                    EntryKind::Receive | EntryKind::Fallback => None,
                };
                let program = coverage.code(function.code).map(Program::decode);
                let instruction = |pc: u32| {
                    let instrs = program.as_ref()?.instrs();
                    instrs
                        .binary_search_by_key(&(pc as usize), |instr| instr.pc.get())
                        .ok()
                };
                let witnessed: BTreeSet<u64> = stages
                    .into_iter()
                    .flat_map(|stages| {
                        stages
                            .witnessed
                            .range(
                                (function.code, function.function, 0)
                                    ..=(function.code, function.function, u64::MAX),
                            )
                            .map(|&(_, _, id)| id)
                    })
                    .collect();
                // The requests for this function as a handler, under any of its code's hashes.
                let asked = stages.map(|stages| {
                    let selector = match function.entry {
                        EntryKind::Function(selector) => Some(selector.to_be_bytes()),
                        EntryKind::Receive | EntryKind::Fallback => None,
                    };
                    stages
                        .asked
                        .iter()
                        .filter(|&(&(hash, of), _)| {
                            Some(of) == selector && coverage.code_index(hash) == Some(function.code)
                        })
                        .fold((0, 0), |(sent, complete), (_, asked)| {
                            (
                                sent + u64::from(asked.sent),
                                complete + u64::from(asked.complete),
                            )
                        })
                });
                let refutable = asked.is_some_and(|(sent, complete)| sent > 0 && complete == sent);
                let stage = |gap: &ouroboros_concrete::Gap| {
                    stages.map(|_| {
                        String::from(if witnessed.contains(&gap.target) {
                            "witnessed"
                        } else if refutable && gap.end == Some(PathEnd::Leaf(Leaf::Exit)) {
                            "refuted"
                        } else {
                            "unknown"
                        })
                    })
                };
                let unreached = function.listed.then(|| {
                    function
                        .gaps
                        .iter()
                        .filter(|gap| gap.end != Some(PathEnd::Leaf(Leaf::Guard)))
                        .map(|gap| Unreached {
                            id: gap.target,
                            end: gap.end.map(|end| end_name(end).to_owned()),
                            stage: stage(gap),
                            flip: gap.closest.map(|(run, flip)| FlipReport {
                                pc: flip.pc,
                                side: String::from(if flip.side == 0 { "jump" } else { "fall" }),
                                from: run.id,
                                line: None,
                                instruction: instruction(flip.pc),
                            }),
                            lines: Vec::new(),
                            instrs: coverage
                                .instrs(function.code, function.function, gap.target)
                                .unwrap_or_default(),
                        })
                        .collect()
                });
                let ran: BTreeSet<u64> = function.reached.iter().map(|run| run.id).collect();
                let ran_non_reverting: BTreeSet<u64> = ran
                    .iter()
                    .copied()
                    .filter(|&id| {
                        coverage
                            .end(function.code, function.function, id)
                            .is_some_and(|end| end != PathEnd::Leaf(Leaf::Guard))
                    })
                    .collect();
                let reached_ids = ran
                    .iter()
                    .map(|&id| {
                        let ran_by = ran_by.get(&(function.code, function.function, id));
                        let shortest = ran_by
                            .and_then(|ran_by| ran_by.shortest.as_deref())
                            .unwrap_or_default();
                        let mut sources: Vec<&str> =
                            ran_by.map_or_default(|ran_by| ran_by.sources.clone());
                        sources.sort_unstable();
                        sources.dedup();
                        Reached {
                            id,
                            end: coverage
                                .end(function.code, function.function, id)
                                .map(|end| end_name(end).to_owned()),
                            sources: sources.iter().map(|&source| source.to_owned()).collect(),
                            side: String::new(),
                            sequence: calls.add(shortest.iter().map(corpus::element)),
                            length: shortest.len(),
                            fuzzer: sources.iter().any(|source| !ANSWERS.contains(source)),
                            symbolic: witnessed.contains(&id)
                                || sources.iter().any(|source| ANSWERS.contains(source)),
                        }
                    })
                    .collect();
                let stages = asked.map(|(sent, complete)| StageCounts {
                    asked: sent,
                    complete,
                    witnessed: witnessed.len() as u64,
                    refuted: 0,
                    unknown: 0,
                });
                let mut report = FunctionReport {
                    campaign: campaign.to_owned(),
                    contract: artifact.map(|artifact| artifact.name.clone()),
                    code: function.code,
                    entry: entry_name(function.entry),
                    signature,
                    artifact: artifact.and_then(|artifact| {
                        index
                            .artifacts()
                            .iter()
                            .position(|other| std::ptr::eq(other, artifact))
                    }),
                    enumerated: function.enumerated,
                    relevant: function.total,
                    non_reverting: function.non_reverting,
                    reached: function.reached.len() as u64,
                    reached_non_reverting: function.reached_non_reverting,
                    stages,
                    by_source: Some(BySource::default()),
                    reached_ids,
                    unreached,
                    hash: coverage.program_hash(function.code),
                    ran,
                    ran_non_reverting,
                    witnessed,
                };
                report.restage();
                report.resplit();
                report
            })
            .collect();
        Self { functions, calls }
    }

    /// Adds another worker's funnels of the same campaign. A function both entered counts
    /// the ids either ran, and keeps this one's closest calls to the ids neither did.
    pub(crate) fn union(&mut self, other: &Self) {
        for theirs in &other.functions {
            let ours = self.functions.iter_mut().find(|ours| {
                ours.hash.is_some()
                    && (&ours.campaign, ours.hash, &ours.entry)
                        == (&theirs.campaign, theirs.hash, &theirs.entry)
            });
            let Some(ours) = ours else {
                self.functions
                    .push(theirs.relocated((&mut self.calls, &other.calls)));
                continue;
            };
            ours.ran.extend(&theirs.ran);
            ours.ran_non_reverting.extend(&theirs.ran_non_reverting);
            ours.reached = ours.ran.len() as u64;
            ours.reached_non_reverting = ours.ran_non_reverting.len() as u64;
            if let Some(unreached) = &mut ours.unreached {
                unreached.retain(|unreached| !ours.ran.contains(&unreached.id));
            }
            for reached in &theirs.reached_ids {
                match ours
                    .reached_ids
                    .binary_search_by_key(&reached.id, |ours| ours.id)
                {
                    Ok(at) => {
                        if let Some(ours) = ours.reached_ids.get_mut(at) {
                            ours.merge(reached, (&mut self.calls, &other.calls));
                        }
                    }
                    Err(at) => {
                        let mut reached = reached.clone();
                        reached.sequence = self.calls.add(other.calls.sequence(reached.sequence));
                        ours.reached_ids.insert(at, reached);
                    }
                }
            }
            ours.restage();
            ours.resplit();
        }
    }

    /// Adds another campaign's funnels.
    pub fn merge(&mut self, other: &Self) {
        for function in &other.functions {
            let function = function.relocated((&mut self.calls, &other.calls));
            self.functions.push(function);
        }
    }

    fn report(&self) -> Report {
        let mut functions = self.functions.clone();
        functions.sort_by(|a, b| {
            (&a.campaign, &a.contract, &a.entry, a.code).cmp(&(
                &b.campaign,
                &b.contract,
                &b.entry,
                b.code,
            ))
        });
        let sum = |stage: fn(&FunctionReport) -> u64| {
            functions.iter().map(stage).fold(0, u64::saturating_add)
        };
        Report {
            enumerated: sum(|function| function.enumerated),
            relevant: sum(|function| function.relevant),
            non_reverting: sum(|function| function.non_reverting),
            reached: sum(|function| function.reached),
            reached_non_reverting: sum(|function| function.reached_non_reverting),
            stages: functions
                .iter()
                .filter_map(|function| function.stages)
                .reduce(StageCounts::add),
            by_source: functions
                .iter()
                .filter_map(|function| function.by_source)
                .reduce(BySource::add),
            functions,
            calls: self.calls.nodes.clone(),
        }
    }

    /// Writes `paths.json` and `paths.html` to `dir` and returns a line summing them up.
    /// With `sources`, the project's source lines and the index whose artifacts the
    /// functions' positions name, each unreached id gets its lines and flip point's line, and
    /// the page the files they are in.
    ///
    /// # Errors
    ///
    /// When the directory or file can't be written, or the report can't be encoded.
    pub fn write(
        &self,
        dir: &Path,
        mut sources: Option<(&mut SourceLines<'_>, &Index)>,
    ) -> Result<String, String> {
        let mut report = self.report();
        let mut files: BTreeMap<String, String> = BTreeMap::new();
        if let Some((lines, index)) = &mut sources {
            for function in &mut report.functions {
                let Some(artifact) = function.artifact else {
                    continue;
                };
                for unreached in function.unreached.iter_mut().flatten() {
                    let mut at: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
                    for instruction in unreached.instrs.iter().flat_map(Clone::clone) {
                        if let Some((path, line)) = lines.line(index, artifact, instruction) {
                            at.entry(path).or_default().insert(line);
                        }
                    }
                    unreached.lines = ranges(&at);
                    if let Some(flip) = &mut unreached.flip {
                        flip.line = flip
                            .instruction
                            .and_then(|instruction| lines.line(index, artifact, instruction))
                            .map(|(path, line)| {
                                at.entry(path.clone()).or_default();
                                format!("{path}:{line}")
                            });
                    }
                    for path in at.into_keys() {
                        if let Entry::Vacant(entry) = files.entry(path)
                            && let Some(text) = lines.text(entry.key())
                        {
                            entry.insert(text);
                        }
                    }
                }
            }
        }
        let json = serde_json::to_string_pretty(&report).map_err(|error| error.to_string())?;
        std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
        // `<` appears in JSON only inside strings, where `\u003c` means the same: the data
        // can't close its script element.
        let embedded = serde_json::to_string(&files).map_err(|error| error.to_string())?;
        // Split, not replaced, so a source file holding a placeholder's text stays as it is.
        let (head, rest) = PAGE
            .split_once("/*SOURCES*/")
            .ok_or("no sources in the page")?;
        let (middle, tail) = rest.split_once("/*DATA*/").ok_or("no data in the page")?;
        let page = [
            head,
            &embedded.replace('<', "\\u003c"),
            middle,
            &json.replace('<', "\\u003c"),
            tail,
        ]
        .concat();
        for (name, text) in [("paths.json", &json), ("paths.html", &page)] {
            let path = dir.join(name);
            std::fs::write(&path, text).map_err(|error| format!("{}: {error}", path.display()))?;
        }
        Ok(format!(
            "paths: {} of {} non-reverting paths reached ({} relevant, {} enumerated), in {}",
            report.reached_non_reverting,
            report.non_reverting,
            report.relevant,
            report.enumerated,
            dir.display()
        ))
    }
}

#[cfg(test)]
impl Paths {
    /// A funnel of one function of code `hash`, with `ids` ids that all end at an exit, where
    /// calls ran `ran`.
    pub(super) fn ran(hash: B256, ids: u64, ran: &[u64]) -> Self {
        let ran: BTreeSet<u64> = ran.iter().copied().collect();
        Self {
            calls: Calls::default(),
            functions: vec![FunctionReport {
                campaign: String::from("Test"),
                contract: None,
                code: 0,
                entry: String::from("00000001"),
                signature: None,
                artifact: None,
                enumerated: ids,
                relevant: ids,
                non_reverting: ids,
                reached: ran.len() as u64,
                reached_non_reverting: ran.len() as u64,
                stages: None,
                by_source: None,
                reached_ids: Vec::new(),
                unreached: None,
                hash: Some(hash),
                ran_non_reverting: ran.clone(),
                ran,
                witnessed: BTreeSet::new(),
            }],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Scratch space under the system's temporary directory, removed when dropped.
    struct Scratch(std::path::PathBuf);

    impl Scratch {
        fn new(name: &str) -> Self {
            let dir =
                std::env::temp_dir().join(format!("ouroboros-paths-{name}-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn function(campaign: &str, entry: &str, stages: [u64; 5]) -> FunctionReport {
        let [
            enumerated,
            relevant,
            non_reverting,
            reached,
            reached_non_reverting,
        ] = stages;
        FunctionReport {
            campaign: campaign.to_owned(),
            contract: None,
            code: 0,
            entry: entry.to_owned(),
            signature: None,
            artifact: None,
            enumerated,
            relevant,
            non_reverting,
            reached,
            reached_non_reverting,
            stages: None,
            by_source: None,
            reached_ids: Vec::new(),
            unreached: None,
            hash: None,
            ran: BTreeSet::new(),
            ran_non_reverting: BTreeSet::new(),
            witnessed: BTreeSet::new(),
        }
    }

    /// A campaign that entered no function writes a file of zeros.
    #[test]
    fn no_functions_write_zero_totals() {
        let scratch = Scratch::new("empty");
        let line = Paths::default().write(&scratch.0, None).unwrap();
        assert!(line.starts_with("paths: 0 of 0 "), "{line}");
        let report: Report =
            serde_json::from_str(&std::fs::read_to_string(scratch.0.join("paths.json")).unwrap())
                .unwrap();
        assert_eq!(
            (report.enumerated, report.reached, report.functions.len()),
            (0, 0, 0)
        );
    }

    /// Merged campaigns' functions are sorted and summed, whatever order they came in.
    #[test]
    fn merged_campaigns_are_sorted_and_summed() {
        let mut paths = Paths {
            functions: vec![function("B", "00000001", [9, 5, 3, 2, 1])],
            calls: Calls::default(),
        };
        paths.merge(&Paths {
            calls: Calls::default(),
            functions: vec![
                function("A", "00000002", [4, 3, 2, 1, 1]),
                function("A", "00000001", [1, 1, 1, 0, 0]),
            ],
        });
        let report = paths.report();
        let order: Vec<(&str, &str)> = report
            .functions
            .iter()
            .map(|function| (function.campaign.as_str(), function.entry.as_str()))
            .collect();
        assert_eq!(
            order,
            [("A", "00000001"), ("A", "00000002"), ("B", "00000001")]
        );
        assert_eq!(
            (
                report.enumerated,
                report.relevant,
                report.non_reverting,
                report.reached,
                report.reached_non_reverting
            ),
            (14, 9, 6, 3, 2)
        );
    }

    fn unreached(id: u64, stage: &str) -> Unreached {
        Unreached {
            id,
            end: Some(String::from("exit")),
            stage: Some(stage.to_owned()),
            flip: None,
            lines: Vec::new(),
            instrs: Vec::new(),
        }
    }

    /// Two workers' funnels of one function count the ids either ran: an id one ran is no
    /// longer unreached, nor counted unknown. A function only one entered, or of another
    /// code, keeps a line of its own.
    #[test]
    fn workers_funnels_count_what_either_reached() {
        let code = Some(B256::repeat_byte(1));
        let mut ours = function("A", "00000001", [5, 5, 4, 2, 1]);
        ours.hash = code;
        ours.ran = BTreeSet::from([0, 1]);
        ours.ran_non_reverting = BTreeSet::from([1]);
        ours.witnessed = BTreeSet::from([3]);
        ours.unreached = Some(vec![
            unreached(2, "unknown"),
            unreached(3, "witnessed"),
            unreached(4, "refuted"),
        ]);
        ours.stages = Some(StageCounts {
            asked: 1,
            complete: 1,
            witnessed: 1,
            refuted: 1,
            unknown: 1,
        });
        let mut theirs = function("A", "00000001", [5, 5, 4, 2, 2]);
        theirs.hash = code;
        theirs.ran = BTreeSet::from([0, 2]);
        theirs.ran_non_reverting = BTreeSet::from([2]);
        let mut other_code = theirs.clone();
        other_code.hash = Some(B256::repeat_byte(2));
        let mut paths = Paths {
            calls: Calls::default(),
            functions: vec![ours],
        };
        paths.union(&Paths {
            calls: Calls::default(),
            functions: vec![theirs, other_code],
        });
        assert_eq!(paths.functions.len(), 2);
        let merged = &paths.functions[0];
        assert_eq!((merged.reached, merged.reached_non_reverting), (3, 2));
        let left: Vec<u64> = merged
            .unreached
            .iter()
            .flatten()
            .map(|unreached| unreached.id)
            .collect();
        assert_eq!(left, [3, 4]);
        let stages = merged.stages.unwrap();
        assert_eq!((stages.refuted, stages.unknown), (1, 0));
    }

    /// Reached id `id` with a sequence of `length` calls added to `calls`, each `id` and its
    /// place, so another id's sequence shares none of them.
    fn reached(calls: &mut Calls, id: u64, length: usize) -> Reached {
        Reached {
            id,
            end: Some(String::from("exit")),
            sources: vec![String::from("call")],
            side: String::from("fuzzer"),
            sequence: calls.add((0..length).map(|at| serde_json::json!([id, at]))),
            length,
            fuzzer: true,
            symbolic: false,
        }
    }

    /// Reached id `id` with a sequence of one call added to `calls`, run by an answer's
    /// `source` alone.
    fn answered(calls: &mut Calls, id: u64, source: &str) -> Reached {
        Reached {
            sources: vec![source.to_owned()],
            side: String::from("symbolic"),
            fuzzer: false,
            symbolic: true,
            ..reached(calls, id, 1)
        }
    }

    /// Sequences that start alike share those calls, each sequence read back as it was
    /// added; one with no calls has none.
    #[test]
    fn sequences_share_the_calls_they_start_with() {
        let mut calls = Calls::default();
        let call = |n: u64| serde_json::json!({ "n": n });
        let a = calls.add([call(1), call(2), call(3)]);
        let b = calls.add([call(1), call(2), call(4)]);
        let c = calls.add([call(2)]);
        assert_eq!(calls.add([]), None);
        assert_eq!(calls.nodes.len(), 5);
        assert_eq!(calls.sequence(b), [call(1), call(2), call(4)]);
        assert_eq!(calls.sequence(a), [call(1), call(2), call(3)]);
        assert_eq!(calls.sequence(c), [call(2)]);
        assert_eq!(calls.sequence(None), Vec::<Value>::new());
    }

    /// Reached non-reverting ids count by side, a reverting one not at all; an id the fuzzer
    /// ran in one worker and an answer's run in another is both, with both sources.
    #[test]
    fn reached_ids_split_by_the_sides_that_ran_them() {
        let code = Some(B256::repeat_byte(1));
        let mut ours = function("A", "00000001", [5, 5, 4, 4, 3]);
        let mut our_calls = Calls::default();
        ours.hash = code;
        ours.by_source = Some(BySource::default());
        ours.ran = BTreeSet::from([1, 2, 3, 4]);
        ours.ran_non_reverting = BTreeSet::from([1, 2, 3]);
        ours.reached_ids = vec![
            reached(&mut our_calls, 1, 1),
            answered(&mut our_calls, 2, "symbolic"),
            answered(&mut our_calls, 3, "gap"),
            answered(&mut our_calls, 4, "gap"),
        ];
        ours.resplit();
        assert_eq!(
            ours.by_source,
            Some(BySource {
                fuzzer: 1,
                symbolic: 2,
                both: 0
            })
        );
        let mut theirs = ours.clone();
        let mut their_calls = Calls::default();
        theirs.reached_ids = vec![reached(&mut their_calls, 2, 1)];
        let mut paths = Paths {
            functions: vec![ours],
            calls: our_calls,
        };
        paths.union(&Paths {
            functions: vec![theirs],
            calls: their_calls,
        });
        let merged = &paths.functions[0];
        let two = &merged.reached_ids[1];
        assert_eq!(
            (two.side.as_str(), two.sources.clone()),
            ("both", vec![String::from("call"), String::from("symbolic")])
        );
        assert_eq!(
            merged.by_source,
            Some(BySource {
                fuzzer: 1,
                symbolic: 1,
                both: 1
            })
        );
        let report = paths.report();
        assert_eq!(report.by_source, merged.by_source);
        let json = serde_json::to_value(&report).unwrap();
        assert_eq!(json["by_source"]["both"], 1);
        assert_eq!(json["functions"][0]["reached_ids"][1]["side"], "both");
        assert!(
            json["functions"][0]["reached_ids"][1]
                .get("fuzzer")
                .is_none()
        );
    }

    /// Two workers' reached ids merge by id, each keeping the shorter of their sequences, an
    /// id one alone reached in its place, with their calls moved into the merged list; a
    /// campaign merged in moves its calls too.
    #[test]
    fn workers_reached_ids_keep_the_shorter_sequence() {
        let code = Some(B256::repeat_byte(1));
        let mut ours = function("A", "00000001", [5, 5, 5, 3, 3]);
        let mut our_calls = Calls::default();
        ours.hash = code;
        ours.ran = BTreeSet::from([1, 4, 5]);
        ours.ran_non_reverting = ours.ran.clone();
        ours.reached_ids = vec![
            reached(&mut our_calls, 1, 3),
            reached(&mut our_calls, 4, 1),
            reached(&mut our_calls, 5, 2),
        ];
        let mut theirs = ours.clone();
        let mut their_calls = Calls::default();
        theirs.ran = BTreeSet::from([1, 2, 4]);
        theirs.ran_non_reverting = theirs.ran.clone();
        theirs.reached_ids = vec![
            reached(&mut their_calls, 1, 2),
            reached(&mut their_calls, 2, 4),
            reached(&mut their_calls, 4, 0),
        ];
        let mut paths = Paths {
            calls: our_calls,
            functions: vec![ours],
        };
        let other_campaign = Paths {
            functions: vec![FunctionReport {
                campaign: String::from("B"),
                ..theirs.clone()
            }],
            calls: their_calls.clone(),
        };
        paths.union(&Paths {
            calls: their_calls,
            functions: vec![theirs],
        });
        paths.merge(&other_campaign);
        let sequences = |function: &FunctionReport| -> Vec<(u64, usize, Vec<Value>)> {
            function
                .reached_ids
                .iter()
                .map(|reached| {
                    let calls = paths.calls.sequence(reached.sequence);
                    (reached.id, reached.length, calls)
                })
                .collect()
        };
        let calls = |id: u64, length: u64| -> Vec<Value> {
            (0..length).map(|at| serde_json::json!([id, at])).collect()
        };
        assert_eq!(
            sequences(&paths.functions[0]),
            [
                (1, 2, calls(1, 2)),
                (2, 4, calls(2, 4)),
                (4, 1, calls(4, 1)),
                (5, 2, calls(5, 2))
            ]
        );
        assert_eq!(
            sequences(&paths.functions[1]),
            [
                (1, 2, calls(1, 2)),
                (2, 4, calls(2, 4)),
                (4, 0, calls(4, 0))
            ]
        );
        let report = paths.report();
        assert_eq!(report.calls, paths.calls.nodes);
    }

    /// The page carries the report as its JSON says it, with markup in a name kept inert.
    #[test]
    fn the_page_embeds_the_report_with_markup_escaped() {
        let scratch = Scratch::new("page");
        let mut report = function("A", "00000001", [2, 2, 1, 1, 1]);
        report.signature = Some(String::from("f()</script><b>"));
        Paths {
            calls: Calls::default(),
            functions: vec![report],
        }
        .write(&scratch.0, None)
        .unwrap();
        let json = std::fs::read_to_string(scratch.0.join("paths.json")).unwrap();
        let page = std::fs::read_to_string(scratch.0.join("paths.html")).unwrap();
        assert!(
            !page.contains("/*DATA*/") && !page.contains("<b>"),
            "{page}"
        );
        let start = "<script id=\"data\" type=\"application/json\">";
        let embedded = &page[page.find(start).unwrap() + start.len()..];
        let embedded = &embedded[..embedded.find("</script>").unwrap()];
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(embedded).unwrap(),
            serde_json::from_str::<serde_json::Value>(&json).unwrap()
        );
    }

    /// A directory that can't be made is an error naming it.
    #[test]
    fn an_unwritable_directory_is_an_error() {
        let scratch = Scratch::new("unwritable");
        let file = scratch.0.join("file");
        std::fs::write(&file, "").unwrap();
        let error = Paths::default().write(&file.join("dir"), None).unwrap_err();
        assert!(error.contains("file"), "{error}");
    }

    /// Consecutive lines join into one range, per file.
    #[test]
    fn consecutive_lines_join_into_ranges() {
        let lines = BTreeMap::from([
            (String::from("a.sol"), BTreeSet::from([3, 4, 5, 9, 11, 12])),
            (String::from("b.sol"), BTreeSet::from([1])),
        ]);
        assert_eq!(
            ranges(&lines),
            ["a.sol:3-5", "a.sol:9", "a.sol:11-12", "b.sol:1"]
        );
        assert_eq!(ranges(&BTreeMap::new()), Vec::<String>::new());
    }

    /// A gap's end is named for scripts, not by its debug form.
    #[test]
    fn ends_are_named_in_words() {
        assert_eq!(end_name(PathEnd::Leaf(Leaf::Exit)), "exit");
        assert_eq!(end_name(PathEnd::Back { to: 3 }), "back");
        assert_eq!(end_name(PathEnd::Cut { to: 3 }), "cut");
        assert_eq!(entry_name(EntryKind::Function(0x1234)), "00001234");
        assert_eq!(entry_name(EntryKind::Fallback), "fallback");
    }
}
