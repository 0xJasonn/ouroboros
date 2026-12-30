//! `--coverage DIR` for a fuzz campaign: how often each target function's calls reverted
//! and why, as Medusa's revert report has it, written to `DIR/reverts.json` and
//! `DIR/reverts.html`.
//!
//! Per function: its calls, reverts and revert rate, the rate the `reverts.json` already in
//! `DIR` gave and the change, then each reason with its count and share of the reverts.
//! Medusa has none of the last two columns: the revert rates of calls drawn from an input
//! domain and of the other fresh calls, which say whether a domain's clamp keeps calls past
//! their function's guards. Calls that rerun a kept state's call, as it was or mutated,
//! count in the total and neither column.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use alloy_dyn_abi::DynSolType;
use alloy_primitives::U256;
use ouroboros_concrete::{Halt, Outcome};
use serde::{Deserialize, Serialize};

use crate::artifacts::Index;
use crate::replay::{Disagreement, unsupported};
use crate::runner::coverage::escape;

/// How a fuzzed call's arguments were chosen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Drawn from an input domain.
    Drawn,
    /// A fresh call not drawn from a domain.
    Undirected,
    /// A kept state's call again, as it was or mutated.
    Rerun,
}

/// Why a call failed.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reason {
    /// `REVERT` with no data.
    Empty,
    /// `Error(string)`, with its text.
    Error(String),
    /// `Panic(uint256)`, with its code.
    Panic(U256),
    /// Revert data that starts with any other selector: a custom error.
    Custom([u8; 4]),
    /// Revert data shorter than a selector.
    Short(Vec<u8>),
    /// The interpreter doesn't run what the call did, such as this cheat, which forge may.
    Unsupported(String),
    /// Any other way to fail: out of gas, an invalid opcode, a replay that left the
    /// interpreter's model.
    Other(String),
}

impl Reason {
    /// Why `outcome` failed, or `None` if it succeeded.
    pub fn of(outcome: &Result<Outcome, Disagreement>) -> Option<Self> {
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(Disagreement::Unsupported(what)) => return Some(Self::Unsupported(what.clone())),
            Err(disagreement) => return Some(Self::Other(disagreement.to_string())),
        };
        let data = match outcome {
            Outcome::Halted(Halt::Stop | Halt::Return(_)) => return None,
            Outcome::Halted(Halt::Revert(data)) => data,
            Outcome::Halted(halt) => return Some(Self::Other(format!("{halt:?}"))),
            Outcome::Unsupported { what, .. } => {
                return Some(Self::Unsupported(unsupported(*what)));
            }
            Outcome::JumpLimit => return Some(Self::Other(String::from("jump limit"))),
            Outcome::Rejected(rejected) => {
                return Some(Self::Other(format!("rejected: {rejected:?}")));
            }
            Outcome::AssertionFailed => return Some(Self::Other(String::from("vm.assert"))),
            Outcome::AssumedAway => return Some(Self::Other(String::from("vm.assume"))),
            Outcome::Diverged(_) => return Some(Self::Other(String::from("diverged"))),
            Outcome::Fork(error) => return Some(Self::Other(format!("fork: {error}"))),
        };
        Some(match data.split_first_chunk::<4>() {
            None if data.is_empty() => Self::Empty,
            None => Self::Short(data.clone()),
            Some((&[0x08, 0xc3, 0x79, 0xa0], rest)) => {
                match DynSolType::String.abi_decode(rest).ok() {
                    Some(text) => Self::Error(text.as_str().unwrap_or_default().to_owned()),
                    None => Self::Custom([0x08, 0xc3, 0x79, 0xa0]),
                }
            }
            Some((&[0x4e, 0x48, 0x7b, 0x71], rest)) if rest.len() == 32 => {
                Self::Panic(U256::from_be_slice(rest))
            }
            Some((&selector, _)) => Self::Custom(selector),
        })
    }

    /// How the report shows it, a custom error by its signature when `errors` has its
    /// selector.
    fn shown(&self, errors: &BTreeMap<[u8; 4], String>) -> String {
        match self {
            Self::Empty => String::from("empty revert"),
            Self::Error(text) => format!("Error({text:?})"),
            Self::Panic(code) => {
                let meaning = match code.to::<u64>() {
                    0x01 => " (assert)",
                    0x11 => " (arithmetic overflow or underflow)",
                    0x12 => " (division or modulo by zero)",
                    0x21 => " (enum conversion out of range)",
                    0x22 => " (bad storage byte array encoding)",
                    0x31 => " (pop from an empty array)",
                    0x32 => " (array index out of bounds)",
                    0x41 => " (too much memory)",
                    0x51 => " (zero function pointer)",
                    _ => "",
                };
                format!("Panic({code:#x}){meaning}")
            }
            Self::Custom(selector) => errors.get(selector).map_or_else(
                || format!("0x{}", alloy_primitives::hex::encode(selector)),
                Clone::clone,
            ),
            Self::Short(data) => format!("0x{}", alloy_primitives::hex::encode(data)),
            Self::Unsupported(what) => format!("unsupported: {what}"),
            Self::Other(what) => what.clone(),
        }
    }
}

/// One function's calls and how they failed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tally {
    pub calls: u64,
    pub reverts: u64,
    /// Calls drawn from a domain, and those that reverted.
    pub drawn: (u64, u64),
    /// Other fresh calls, and those that reverted.
    pub undirected: (u64, u64),
    pub reasons: BTreeMap<Reason, u64>,
}

impl Tally {
    /// Counts a call chosen as `kind` that ended in `outcome`.
    pub fn record(&mut self, kind: Kind, outcome: &Result<Outcome, Disagreement>) {
        let reason = Reason::of(outcome);
        let reverted = u64::from(reason.is_some());
        self.calls += 1;
        self.reverts += reverted;
        let column = match kind {
            Kind::Drawn => Some(&mut self.drawn),
            Kind::Undirected => Some(&mut self.undirected),
            Kind::Rerun => None,
        };
        if let Some((calls, reverts)) = column {
            *calls += 1;
            *reverts += reverted;
        }
        if let Some(reason) = reason {
            *self.reasons.entry(reason).or_default() += 1;
        }
    }

    fn add(&mut self, other: &Self) {
        self.calls += other.calls;
        self.reverts += other.reverts;
        self.drawn.0 += other.drawn.0;
        self.drawn.1 += other.drawn.1;
        self.undirected.0 += other.undirected.0;
        self.undirected.1 += other.undirected.1;
        for (reason, count) in &other.reasons {
            *self.reasons.entry(reason.clone()).or_default() += count;
        }
    }
}

/// Every campaign's tallies, by `Contract.function`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reverts {
    pub functions: BTreeMap<String, Tally>,
}

/// `reverts.json`: the stable form scripts read.
#[derive(Debug, Serialize, Deserialize)]
struct Report {
    calls: u64,
    reverts: u64,
    functions: Vec<FunctionReport>,
}

#[derive(Debug, Serialize, Deserialize)]
struct FunctionReport {
    function: String,
    calls: u64,
    reverts: u64,
    revert_rate: f64,
    /// The rate the `reverts.json` this one replaced gave, if it had the function.
    previous_revert_rate: Option<f64>,
    change: Option<f64>,
    drawn: Column,
    undirected: Column,
    reasons: Vec<ReasonReport>,
}

#[derive(Debug, Serialize, Deserialize)]
struct Column {
    calls: u64,
    reverts: u64,
    revert_rate: Option<f64>,
}

#[derive(Debug, Serialize, Deserialize)]
struct ReasonReport {
    reason: String,
    count: u64,
    share: f64,
}

/// `part / whole`, rounded to 4 places so the files don't carry float noise.
fn rate(part: u64, whole: u64) -> Option<f64> {
    #[expect(
        clippy::cast_precision_loss,
        reason = "call counts stay far below 2^52, and the rate is rounded anyway"
    )]
    let ratio = (whole != 0).then_some(part as f64 / whole as f64)?;
    Some((ratio * 10_000.0).round() / 10_000.0)
}

impl Reverts {
    /// Adds one campaign's tallies, `tallies[i]` being the function `names[i]`'s.
    pub fn add(&mut self, names: &[String], tallies: &[Tally]) {
        for (name, tally) in names.iter().zip(tallies) {
            self.functions.entry(name.clone()).or_default().add(tally);
        }
    }

    /// Adds another run's tallies.
    pub fn merge(&mut self, other: &Self) {
        for (name, tally) in &other.functions {
            self.functions.entry(name.clone()).or_default().add(tally);
        }
    }

    /// A line for each function some of whose calls the interpreter doesn't run: they changed
    /// nothing, so what they lead to was never looked at.
    pub fn unsupported(&self) -> Vec<String> {
        let line = |(name, tally): (&String, &Tally)| {
            let mut reasons: Vec<(&String, u64)> = tally
                .reasons
                .iter()
                .filter_map(|(reason, &count)| match reason {
                    Reason::Unsupported(what) => Some((what, count)),
                    Reason::Empty
                    | Reason::Error(_)
                    | Reason::Panic(_)
                    | Reason::Custom(_)
                    | Reason::Short(_)
                    | Reason::Other(_) => None,
                })
                .collect();
            let stopped: u64 = reasons.iter().map(|(_, count)| count).sum();
            reasons.sort_by_key(|&(_, count)| std::cmp::Reverse(count));
            let (what, _) = reasons.first()?;
            Some(format!(
                "{stopped} of {name}'s {} calls stopped at what the fuzzer doesn't run, and \
                 changed nothing: {what}",
                tally.calls
            ))
        };
        self.functions.iter().filter_map(line).collect()
    }

    /// The report, against `previous`, the `reverts.json` text it replaces.
    fn report(&self, previous: Option<&str>, errors: &BTreeMap<[u8; 4], String>) -> Report {
        let previous: BTreeMap<String, f64> = previous
            .and_then(|text| serde_json::from_str::<Report>(text).ok())
            .map_or_else(BTreeMap::new, |report| {
                report
                    .functions
                    .into_iter()
                    .map(|function| (function.function, function.revert_rate))
                    .collect()
            });
        let mut functions: Vec<FunctionReport> = self
            .functions
            .iter()
            .map(|(name, tally)| {
                let revert_rate = rate(tally.reverts, tally.calls).unwrap_or(0.0);
                let before = previous.get(name).copied();
                let mut reasons: Vec<ReasonReport> = tally
                    .reasons
                    .iter()
                    .map(|(reason, &count)| ReasonReport {
                        reason: reason.shown(errors),
                        count,
                        share: rate(count, tally.reverts).unwrap_or(0.0),
                    })
                    .collect();
                reasons.sort_by(|a, b| b.count.cmp(&a.count).then_with(|| a.reason.cmp(&b.reason)));
                let column = |(calls, reverts): (u64, u64)| Column {
                    calls,
                    reverts,
                    revert_rate: rate(reverts, calls),
                };
                FunctionReport {
                    function: name.clone(),
                    calls: tally.calls,
                    reverts: tally.reverts,
                    revert_rate,
                    previous_revert_rate: before,
                    change: before
                        .map(|before| ((revert_rate - before) * 10_000.0).round() / 10_000.0),
                    drawn: column(tally.drawn),
                    undirected: column(tally.undirected),
                    reasons,
                }
            })
            .collect();
        functions.sort_by(|a, b| {
            b.revert_rate
                .total_cmp(&a.revert_rate)
                .then_with(|| a.function.cmp(&b.function))
        });
        Report {
            calls: self.functions.values().map(|tally| tally.calls).sum(),
            reverts: self.functions.values().map(|tally| tally.reverts).sum(),
            functions,
        }
    }

    /// Writes `reverts.json` and `reverts.html` to `dir`, custom errors named from
    /// `index`'s ABIs, and returns a line summing them up.
    ///
    /// # Errors
    ///
    /// When a file can't be written or the report can't be encoded.
    pub fn write(&self, dir: &Path, index: &Index) -> Result<String, String> {
        let json_path = dir.join("reverts.json");
        let previous = std::fs::read_to_string(&json_path).ok();
        let errors: BTreeMap<[u8; 4], String> = index
            .artifacts()
            .iter()
            .flat_map(|artifact| artifact.abi.errors())
            .map(|error| (error.selector().0, error.signature()))
            .collect();
        let report = self.report(previous.as_deref(), &errors);
        let json = serde_json::to_string_pretty(&report).map_err(|error| error.to_string())?;
        std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
        for (name, text) in [("reverts.json", &json), ("reverts.html", &html(&report))] {
            let path = dir.join(name);
            std::fs::write(&path, text).map_err(|error| format!("{}: {error}", path.display()))?;
        }
        Ok(format!(
            "reverts: {} of {} calls reverted, in {}",
            report.reverts,
            report.calls,
            dir.display()
        ))
    }
}

/// `x` as a percentage with one decimal, or `-`.
fn percent(x: Option<f64>) -> String {
    x.map_or_else(|| String::from("-"), |x| format!("{:.1}%", x * 100.0))
}

fn html(report: &Report) -> String {
    let mut page = String::from(
        "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
         <title>Revert report</title><style>\
         :root{--bg:#fff;--fg:#1b1b1b;--muted:#6b6b6b;--line:#e3e3e3;--bar:#e05a4f;--good:#2f8f46}\
         @media (prefers-color-scheme:dark){:root{--bg:#161616;--fg:#e6e6e6;--muted:#9a9a9a;\
         --line:#2c2c2c;--bar:#e8766d;--good:#5cc47a}}\
         body{background:var(--bg);color:var(--fg);font:14px/1.45 system-ui,sans-serif;\
         margin:0 auto;max-width:1200px;padding:16px}\
         table{border-collapse:collapse;width:100%}td,th{padding:3px 8px;text-align:left;\
         border-bottom:1px solid var(--line)}.num{text-align:right;font-variant-numeric:tabular-nums}\
         .muted{color:var(--muted)}.meter{width:120px;height:8px;background:var(--line);\
         display:inline-block;vertical-align:middle}.meter i{display:block;height:100%;\
         background:var(--bar)}details td{border:0}summary{cursor:pointer}\
         .down{color:var(--good)}.up{color:var(--bar)}</style></head><body>\n\
         <h1>Revert report</h1>\n",
    );
    let total = rate(report.reverts, report.calls);
    let _ = writeln!(
        page,
        "<p>{} of {} calls reverted ({}). Drawn: calls whose arguments came from an input \
         domain; undirected: the other fresh calls. Reruns of a kept call count only in the \
         total.</p>",
        report.reverts,
        report.calls,
        percent(total)
    );
    page.push_str(
        "<table><thead><tr><th>Function</th><th class=\"num\">Calls</th>\
         <th class=\"num\">Reverts</th><th>Revert rate</th><th class=\"num\">Previous</th>\
         <th class=\"num\">Change</th><th class=\"num\">Drawn</th>\
         <th class=\"num\">Undirected</th></tr></thead><tbody>\n",
    );
    for function in &report.functions {
        let change = function.change.map_or_else(
            || String::from("<span class=\"muted\">-</span>"),
            |change| {
                let class = if change < 0.0 {
                    "down"
                } else if change > 0.0 {
                    "up"
                } else {
                    "muted"
                };
                format!("<span class=\"{class}\">{:+.1}%</span>", change * 100.0)
            },
        );
        let column = |column: &Column| {
            if column.calls == 0 {
                String::from("<span class=\"muted\">-</span>")
            } else {
                format!(
                    "{} <span class=\"muted\">of {}</span>",
                    percent(column.revert_rate),
                    column.calls
                )
            }
        };
        let _ =
            writeln!(
            page,
            "<tr><td><details><summary>{name}</summary><table>{reasons}</table></details></td>\
             <td class=\"num\">{calls}</td><td class=\"num\">{reverts}</td>\
             <td><span class=\"meter\"><i style=\"width:{width:.1}%\"></i></span> {rate}</td>\
             <td class=\"num\">{previous}</td><td class=\"num\">{change}</td>\
             <td class=\"num\">{drawn}</td><td class=\"num\">{undirected}</td></tr>",
            name = escape(&function.function),
            reasons = function.reasons.iter().fold(String::new(), |mut rows, reason| {
                let _ = write!(
                    rows,
                    "<tr><td>{}</td><td class=\"num\">{}</td><td class=\"num\">{}</td></tr>",
                    escape(&reason.reason),
                    reason.count,
                    percent(Some(reason.share))
                );
                rows
            }),
            calls = function.calls,
            reverts = function.reverts,
            width = function.revert_rate * 100.0,
            rate = percent(Some(function.revert_rate)),
            previous = percent(function.previous_revert_rate),
            drawn = column(&function.drawn),
            undirected = column(&function.undirected),
        );
    }
    page.push_str("</tbody></table>\n</body></html>\n");
    page
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloy_dyn_abi::DynSolValue;

    #[expect(
        clippy::unnecessary_wraps,
        reason = "what `Reason::of` takes: a replay's result"
    )]
    fn reverted(data: Vec<u8>) -> Result<Outcome, Disagreement> {
        Ok(Outcome::Halted(Halt::Revert(data)))
    }

    #[test]
    fn a_function_the_interpreter_does_not_run_is_named_with_its_first_reason() {
        let mut tally = Tally::default();
        let unsupported = |what: &str| Err(Disagreement::Unsupported(String::from(what)));
        for outcome in [
            unsupported("a"),
            unsupported("b"),
            unsupported("b"),
            reverted(Vec::new()),
            Ok(Outcome::Halted(Halt::Stop)),
        ] {
            tally.record(Kind::Rerun, &outcome);
        }
        let mut fine = Tally::default();
        fine.record(Kind::Rerun, &reverted(Vec::new()));
        let mut reverts = Reverts::default();
        reverts.add(&[String::from("A.f"), String::from("A.g")], &[tally, fine]);
        assert_eq!(
            reverts.unsupported(),
            ["3 of A.f's 5 calls stopped at what the fuzzer doesn't run, and changed nothing: b"]
        );
    }

    #[test]
    fn a_revert_is_classified_by_its_data_and_a_success_has_no_reason() {
        let mut error = vec![0x08, 0xc3, 0x79, 0xa0];
        error.extend(
            DynSolValue::Tuple(vec![DynSolValue::String("too low".into())]).abi_encode_params(),
        );
        let mut panic = vec![0x4e, 0x48, 0x7b, 0x71];
        panic.extend(U256::from(0x11).to_be_bytes::<32>());
        let custom = vec![0xde, 0xad, 0xbe, 0xef, 0, 0];
        assert_eq!(
            Reason::of(&reverted(error)),
            Some(Reason::Error("too low".into()))
        );
        assert_eq!(
            Reason::of(&reverted(panic)),
            Some(Reason::Panic(U256::from(0x11)))
        );
        assert_eq!(
            Reason::of(&reverted(custom)),
            Some(Reason::Custom([0xde, 0xad, 0xbe, 0xef]))
        );
        assert_eq!(Reason::of(&reverted(Vec::new())), Some(Reason::Empty));
        assert_eq!(
            Reason::of(&reverted(vec![1, 2])),
            Some(Reason::Short(vec![1, 2]))
        );
        // `Error(string)` whose text doesn't decode is shown by its selector.
        assert_eq!(
            Reason::of(&reverted(vec![0x08, 0xc3, 0x79, 0xa0, 1])),
            Some(Reason::Custom([0x08, 0xc3, 0x79, 0xa0]))
        );
        assert_eq!(
            Reason::of(&Ok(Outcome::Halted(Halt::OutOfGas))),
            Some(Reason::Other("OutOfGas".into()))
        );
        assert_eq!(Reason::of(&Ok(Outcome::Halted(Halt::Stop))), None);
        assert_eq!(
            Reason::of(&Ok(Outcome::Halted(Halt::Return(vec![1])))),
            None
        );
        let errors = BTreeMap::from([([0xde, 0xad, 0xbe, 0xef], String::from("TooLow(uint256)"))]);
        assert_eq!(
            Reason::Custom([0xde, 0xad, 0xbe, 0xef]).shown(&errors),
            "TooLow(uint256)"
        );
        assert_eq!(Reason::Custom([1, 2, 3, 4]).shown(&errors), "0x01020304");
        assert_eq!(
            Reason::Panic(U256::from(0x11)).shown(&errors),
            "Panic(0x11) (arithmetic overflow or underflow)"
        );
    }

    #[test]
    fn a_report_counts_each_column_and_reads_the_previous_rate() {
        let mut tally = Tally::default();
        tally.record(Kind::Drawn, &Ok(Outcome::Halted(Halt::Stop)));
        tally.record(Kind::Undirected, &reverted(Vec::new()));
        tally.record(Kind::Undirected, &reverted(Vec::new()));
        tally.record(Kind::Rerun, &reverted(vec![1]));
        assert_eq!((tally.calls, tally.reverts), (4, 3));
        assert_eq!((tally.drawn, tally.undirected), ((1, 0), (2, 2)));
        let mut reverts = Reverts::default();
        reverts.add(&[String::from("C.f")], &[tally]);
        let errors = BTreeMap::new();
        let first = reverts.report(None, &errors);
        let f = first.functions.first().unwrap();
        assert_eq!(
            (f.revert_rate, f.previous_revert_rate, f.change),
            (0.75, None, None)
        );
        assert_eq!(
            (f.drawn.revert_rate, f.undirected.revert_rate),
            (Some(0.0), Some(1.0))
        );
        let shares: Vec<_> = f
            .reasons
            .iter()
            .map(|r| (r.reason.as_str(), r.count, r.share))
            .collect();
        assert_eq!(shares, [("empty revert", 2, 0.6667), ("0x01", 1, 0.3333)]);
        let previous = serde_json::to_string(&first).unwrap();
        // Twice the calls, none reverting: the rate halves.
        let mut more = Tally::default();
        for _ in 0..4 {
            more.record(Kind::Rerun, &Ok(Outcome::Halted(Halt::Stop)));
        }
        reverts.add(&[String::from("C.f")], &[more]);
        let second = reverts.report(Some(&previous), &errors);
        let f = second.functions.first().unwrap();
        assert_eq!(
            (f.revert_rate, f.previous_revert_rate, f.change),
            (0.375, Some(0.75), Some(-0.375))
        );
        // A previous file that doesn't parse is no previous run.
        let third = reverts.report(Some("{"), &errors);
        assert_eq!(third.functions.first().unwrap().previous_revert_rate, None);
    }
}
