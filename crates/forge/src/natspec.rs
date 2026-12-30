//! The options `@custom:halmos` tags set for one contract or test: halmos's, such as the
//! loop bound, which panic codes fail a test, the solver's time limit and the lengths of
//! dynamic arguments, and the runner's own ([`Overrides`]). A function's tags override its
//! contract's. Options for features the runner doesn't have are ignored.
//!
//! Also forge's inline `forge-config:` lines, of which only `isolate` and
//! `symbolic.array_lengths` change what the runner does; the other `symbolic.*` settings
//! are named in a warning.

use std::collections::{BTreeMap, BTreeSet};

use alloy_primitives::U256;

/// Which `Panic(code)` reverts fail a test: halmos's default is `0x01`, a failing
/// `assert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PanicCodes {
    Any,
    Only(BTreeSet<U256>),
}

impl Default for PanicCodes {
    fn default() -> Self {
        Self::Only(BTreeSet::from([U256::from(1u8)]))
    }
}

impl PanicCodes {
    /// Whether `Panic(code)` fails a test.
    pub fn fails(&self, code: U256) -> bool {
        match self {
            Self::Any => true,
            Self::Only(codes) => codes.contains(&code),
        }
    }
}

/// Which parts of the data flow order an invariant search, from `--dataflow`, given as a
/// comma-separated list: see [`crate::runner::Options::dataflow`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Dataflow {
    /// States whose call left a token balance of an account that sends no call below its
    /// start and below its parent state's go first.
    pub value: bool,
    /// Then those whose call took a `JUMPI` side no call took before.
    pub novelty: bool,
    /// Then those whose call came closer than any before to a comparison's outcome no call
    /// has had.
    pub distance: bool,
    /// Then those whose call wrote storage more target functions read.
    pub raw: bool,
}

impl Dataflow {
    fn parse(value: &str) -> Result<Self, String> {
        let mut dataflow = Self::default();
        for part in value.split(',') {
            match part {
                "value" => dataflow.value = true,
                "novelty" => dataflow.novelty = true,
                "distance" => dataflow.distance = true,
                "raw" => dataflow.raw = true,
                other => {
                    return Err(format!(
                        "`--dataflow {value}`: `{other}` isn't `value`, `novelty`, `distance` or `raw`"
                    ));
                }
            }
        }
        Ok(dataflow)
    }
}

/// What a contract's or a function's tags, or the command line, set; `None` leaves an option as it
/// was.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Overrides {
    pub loop_bound: Option<Option<u32>>,
    pub panic_codes: Option<PanicCodes>,
    /// In milliseconds, `None` for no limit.
    pub solver_timeout: Option<Option<u64>>,
    /// Lengths by argument path, from `--array-lengths`.
    pub array_lengths: Option<BTreeMap<String, Vec<usize>>>,
    /// forge's, not halmos's: lengths for the dynamic arguments `array_lengths` doesn't
    /// name, in order, from `--array-lengths` with bare lengths.
    pub positional_lengths: Option<Vec<usize>>,
    pub default_array_lengths: Option<Vec<usize>>,
    pub default_bytes_lengths: Option<Vec<usize>>,
    /// Ours, not halmos's: how many combinations of lengths a test may have.
    pub max_length_combinations: Option<usize>,
    /// How many transactions an invariant's sequences take at most.
    pub invariant_depth: Option<usize>,
    /// Ours, not halmos's: how many distinct states an invariant search keeps.
    pub invariant_max_states: Option<usize>,
    /// Ours, not halmos's: how many `svm.executeFromHere` calls may run inside one another.
    pub reentry_depth: Option<u32>,
    /// Ours, not halmos's: how many times a counterexample the replay rejects is solved
    /// again with the real hash and signature values pinned, from `--refinements`.
    pub refinements: Option<usize>,
    /// Ours, not halmos's: how many instructions one path of a transaction may execute.
    pub step_limit: Option<u64>,
    /// halmos's `--width`: how many paths one transaction's exploration follows at most;
    /// `--width 0`, as in halmos, is no limit.
    pub width: Option<usize>,
    /// Ours, not halmos's: whether the branch checker's in-house solver (stage 2B) runs;
    /// `--no-branch-solver` turns it off.
    pub branch_solver: Option<bool>,
    /// Whether an invariant's search stops at its first confirmed failure, from
    /// `--early-exit`.
    pub early_exit: Option<bool>,
    /// Ours, not halmos's: whether early exit takes the failure the solvers answer first,
    /// from `--early-exit-fastest`.
    pub early_exit_fastest: Option<bool>,
    /// Ours, not halmos's: whether a check test reports its first failure in search order
    /// and a rival's sat waits for Bitwuzla's model, so every run gives the same verdict
    /// and counterexample: `Some(true)` from `--deterministic`.
    pub deterministic: Option<bool>,
    /// Ours, not halmos's: whether a target call's states that hold the same expressions
    /// are merged into one: `Some(false)` from `--no-merge-siblings`.
    pub merge_siblings: Option<bool>,
    /// Ours, not halmos's: whether a fork whose sides only compute stack words before they
    /// meet again goes on as one path: `Some(false)` from `--no-merge-diamonds`.
    pub merge_diamonds: Option<bool>,
    /// Ours, not halmos's: whether an invariant search extends one state at a time, the one
    /// with the fewest symbolic values and then the deepest, from `--concrete-first`.
    pub concrete_first: Option<bool>,
    /// Ours, not halmos's: which data flow orders an invariant search, from `--dataflow`.
    pub dataflow: Option<Dataflow>,
    /// Ours, not halmos's: whether a rival's `sat` waits for Bitwuzla's answer, from
    /// `--solver-race-deterministic`.
    pub solver_race_deterministic: Option<bool>,
    /// Ours, not halmos's: whether an invariant search also checks `profit()`, that the
    /// senders gain no native value, from `--profit`.
    pub profit: Option<bool>,
    /// Ours, not halmos's: the gain in wei `profit()` allows, from `--profit-threshold`.
    pub profit_threshold: Option<U256>,
    /// Ours, not halmos's: whether `profit()` searches on past its first FAIL for the most
    /// any sequence gains, from `--profit-max`, which implies `--profit`.
    pub profit_max: Option<bool>,
    /// Ours, not halmos's: how many argument draws a check test runs on the concrete
    /// interpreter before its symbolic run, from `--sample`.
    pub sample: Option<usize>,
    /// Ours, not halmos's: how many seconds an `optimize…` test may search, its draws included,
    /// from `--optimize-time`.
    pub optimize_time: Option<u64>,
}

impl Overrides {
    /// Parses tag text such as `--loop 3 --panic-error-codes 0x01,0x11`. An option's value is
    /// the next word or comes after `=`; flags like `--early-exit` take none. Options we don't
    /// read are skipped, with their value if they have one.
    pub fn parse(text: &str) -> Result<Self, String> {
        Self::parse_reporting(text).map(|(overrides, _)| overrides)
    }

    /// As `parse`, with the names of the options skipped, in order.
    pub fn parse_reporting(text: &str) -> Result<(Self, Vec<String>), String> {
        let mut overrides = Self::default();
        let mut skipped = Vec::new();
        let mut words = text.split_whitespace().peekable();
        while let Some(word) = words.next() {
            let Some(option) = word.strip_prefix("--") else {
                return Err(format!(
                    "`{word}` in `@custom:halmos {text}` isn't an option"
                ));
            };
            let (name, value) = if let Some((name, value)) = option.split_once('=') {
                (name, Some(value.to_owned()))
            } else {
                let value = words.next_if(|next| !next.starts_with("--"));
                (option, value.map(str::to_owned))
            };
            let given = value.is_some();
            let value = || {
                value
                    .clone()
                    .ok_or_else(|| format!("`--{name}` in `@custom:halmos {text}` has no value"))
            };
            match name {
                "loop" => {
                    let value = value()?;
                    let bound = value
                        .parse()
                        .map_err(|_| format!("`--loop {value}` isn't a count"))?;
                    overrides.loop_bound = Some(Some(bound));
                }
                "panic-error-codes" => overrides.panic_codes = Some(panic_codes(&value()?)?),
                "solver-timeout-assertion" => {
                    let value = value()?;
                    let ms = milliseconds(&value)?;
                    overrides.solver_timeout = Some((ms != 0).then_some(ms));
                }
                "array-lengths" => {
                    let value = value()?;
                    if value.contains('=') {
                        overrides.array_lengths = Some(array_lengths(&value)?);
                    } else {
                        // forge 1.8.6 reads bare lengths as its `symbolic.array_lengths`.
                        overrides.positional_lengths = Some(counts(&value, &value)?);
                    }
                }
                "default-array-lengths" => {
                    let value = value()?;
                    overrides.default_array_lengths = Some(counts(&value, &value)?);
                }
                "default-bytes-lengths" => {
                    let value = value()?;
                    overrides.default_bytes_lengths = Some(counts(&value, &value)?);
                }
                "max-length-combinations" => {
                    let value = value()?;
                    overrides.max_length_combinations = Some(count(&value, &value)?);
                }
                "invariant-depth" => {
                    let value = value()?;
                    overrides.invariant_depth = Some(count(&value, &value)?);
                }
                "sample" => {
                    let value = value()?;
                    let runs = value
                        .parse()
                        .map_err(|_| format!("`--sample {value}` isn't a count"))?;
                    overrides.sample = Some(runs);
                }
                "optimize-time" => {
                    let value = value()?;
                    let seconds = value.parse().map_err(|_| {
                        format!("`--optimize-time {value}` isn't a number of seconds")
                    })?;
                    overrides.optimize_time = Some(seconds);
                }
                "invariant-max-states" => {
                    let value = value()?;
                    overrides.invariant_max_states = Some(count(&value, &value)?);
                }
                "reentry-depth" => {
                    let value = value()?;
                    let depth = value
                        .parse()
                        .map_err(|_| format!("`--reentry-depth {value}` isn't a count"))?;
                    overrides.reentry_depth = Some(depth);
                }
                "refinements" => {
                    let value = value()?;
                    let rounds = value
                        .parse()
                        .map_err(|_| format!("`--refinements {value}` isn't a count"))?;
                    overrides.refinements = Some(rounds);
                }
                "step-limit" => {
                    let value = value()?;
                    let limit = value
                        .parse()
                        .map_err(|_| format!("`--step-limit {value}` isn't a count"))?;
                    overrides.step_limit = Some(limit);
                }
                "width" => {
                    let value = value()?;
                    let width: usize = value
                        .parse()
                        .map_err(|_| format!("`--width {value}` isn't a count"))?;
                    // halmos's spelling of no limit, so its annotations mean the same here.
                    overrides.width = Some(if width == 0 { usize::MAX } else { width });
                }
                "no-branch-solver" => {
                    if given {
                        return Err(format!(
                            "`--no-branch-solver` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.branch_solver = Some(false);
                }
                "early-exit" => {
                    if given {
                        return Err(format!(
                            "`--early-exit` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.early_exit = Some(true);
                }
                "profit" => {
                    if given {
                        return Err(format!(
                            "`--profit` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.profit = Some(true);
                }
                "profit-max" => {
                    if given {
                        return Err(format!(
                            "`--profit-max` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.profit = Some(true);
                    overrides.profit_max = Some(true);
                }
                "profit-threshold" => {
                    let value = value()?;
                    let threshold = value
                        .parse()
                        .map_err(|_| format!("`--profit-threshold {value}` isn't an amount"))?;
                    overrides.profit_threshold = Some(threshold);
                }
                "early-exit-fastest" => {
                    if given {
                        return Err(format!(
                            "`--early-exit-fastest` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.early_exit_fastest = Some(true);
                }
                "no-merge-siblings" => {
                    if given {
                        return Err(format!(
                            "`--no-merge-siblings` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.merge_siblings = Some(false);
                }
                "concrete-first" => {
                    if given {
                        return Err(format!(
                            "`--concrete-first` in `@custom:halmos {text}` takes no value"
                        ));
                    }
                    overrides.concrete_first = Some(true);
                }
                "dataflow" => overrides.dataflow = Some(Dataflow::parse(&value()?)?),
                "solver-race-deterministic" => {
                    if given {
                        return Err(format!(
                            "`--solver-race-deterministic` in `@custom:halmos {text}` takes no \
                             value"
                        ));
                    }
                    overrides.solver_race_deterministic = Some(true);
                }
                _ => skipped.push(name.to_owned()),
            }
        }
        Ok((overrides, skipped))
    }

    /// These overrides, then `later`'s on top.
    pub fn then(self, later: Self) -> Self {
        Self {
            loop_bound: later.loop_bound.or(self.loop_bound),
            panic_codes: later.panic_codes.or(self.panic_codes),
            solver_timeout: later.solver_timeout.or(self.solver_timeout),
            array_lengths: later.array_lengths.or(self.array_lengths),
            positional_lengths: later.positional_lengths.or(self.positional_lengths),
            default_array_lengths: later.default_array_lengths.or(self.default_array_lengths),
            default_bytes_lengths: later.default_bytes_lengths.or(self.default_bytes_lengths),
            max_length_combinations: later
                .max_length_combinations
                .or(self.max_length_combinations),
            invariant_depth: later.invariant_depth.or(self.invariant_depth),
            invariant_max_states: later.invariant_max_states.or(self.invariant_max_states),
            reentry_depth: later.reentry_depth.or(self.reentry_depth),
            refinements: later.refinements.or(self.refinements),
            step_limit: later.step_limit.or(self.step_limit),
            width: later.width.or(self.width),
            branch_solver: later.branch_solver.or(self.branch_solver),
            early_exit: later.early_exit.or(self.early_exit),
            early_exit_fastest: later.early_exit_fastest.or(self.early_exit_fastest),
            deterministic: later.deterministic.or(self.deterministic),
            merge_siblings: later.merge_siblings.or(self.merge_siblings),
            merge_diamonds: later.merge_diamonds.or(self.merge_diamonds),
            concrete_first: later.concrete_first.or(self.concrete_first),
            dataflow: later.dataflow.or(self.dataflow),
            solver_race_deterministic: later
                .solver_race_deterministic
                .or(self.solver_race_deterministic),
            profit: later.profit.or(self.profit),
            profit_threshold: later.profit_threshold.or(self.profit_threshold),
            profit_max: later.profit_max.or(self.profit_max),
            sample: later.sample.or(self.sample),
            optimize_time: later.optimize_time.or(self.optimize_time),
        }
    }
}

/// `*`, or codes separated by commas, each decimal or with a `0x`, `0o` or `0b` prefix.
fn panic_codes(value: &str) -> Result<PanicCodes, String> {
    if value == "*" {
        return Ok(PanicCodes::Any);
    }
    value
        .split(',')
        .map(|code| {
            let (digits, radix) = if let Some(hex) = code.strip_prefix("0x") {
                (hex, 16)
            } else if let Some(octal) = code.strip_prefix("0o") {
                (octal, 8)
            } else if let Some(binary) = code.strip_prefix("0b") {
                (binary, 2)
            } else {
                (code, 10)
            };
            U256::from_str_radix(digits, radix)
                .map_err(|_| format!("`{code}` in `--panic-error-codes {value}` isn't a code"))
        })
        .collect::<Result<_, _>>()
        .map(PanicCodes::Only)
}

/// A duration in milliseconds: a number, which counts milliseconds, with an optional
/// `ms`, `s`, `m` or `h` unit.
fn milliseconds(value: &str) -> Result<u64, String> {
    let (number, scale) = [("ms", 1), ("s", 1_000), ("m", 60_000), ("h", 3_600_000)]
        .into_iter()
        .find_map(|(unit, scale)| Some((value.strip_suffix(unit)?, scale)))
        .unwrap_or((value, 1));
    number
        .parse::<u64>()
        .ok()
        .and_then(|number| number.checked_mul(scale))
        .ok_or_else(|| format!("`{value}` isn't a duration"))
}

fn count(text: &str, value: &str) -> Result<usize, String> {
    text.trim()
        .parse()
        .map_err(|_| format!("`{text}` in `{value}` isn't a length"))
}

/// Lengths separated by commas.
fn counts(text: &str, value: &str) -> Result<Vec<usize>, String> {
    text.split(',').map(|length| count(length, value)).collect()
}

/// `NAME=SIZES,...`, where `SIZES` is a length or `{LENGTH,...}`.
fn array_lengths(value: &str) -> Result<BTreeMap<String, Vec<usize>>, String> {
    let mut entries = Vec::new();
    let (mut depth, mut start) = (0usize, 0);
    for (at, char) in value.char_indices() {
        match char {
            '{' => depth += 1,
            '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                entries.push(value.get(start..at).unwrap_or_default());
                start = at + 1;
            }
            _ => {}
        }
    }
    entries.push(value.get(start..).unwrap_or_default());
    entries
        .into_iter()
        .map(|entry| {
            let (name, sizes) = entry.split_once('=').ok_or_else(|| {
                format!("`{entry}` in `--array-lengths {value}` isn't NAME=SIZES")
            })?;
            let sizes = match sizes
                .strip_prefix('{')
                .and_then(|sizes| sizes.strip_suffix('}'))
            {
                Some(list) => counts(list, value)?,
                None => vec![count(sizes, value)?],
            };
            Ok((name.trim().to_owned(), sizes))
        })
        .collect()
}

/// The `isolate` that forge's inline config sets for `profile`, as `inline_value` finds
/// it. `None` if neither the function nor its contract sets it.
pub fn inline_isolate(
    function: &[String],
    contract: &[String],
    profile: &str,
) -> Result<Option<bool>, String> {
    inline_value(function, contract, profile, "isolate")?
        .map(|(line, value)| match value.as_str() {
            "true" => Ok(true),
            "false" => Ok(false),
            other => Err(format!("`forge-config: {line}`: `{other}` isn't a boolean")),
        })
        .transpose()
}

/// The lengths forge's inline `symbolic.array_lengths` sets for `profile`, as
/// `inline_value` finds it: one for each dynamic argument in order, as a bare
/// `--array-lengths` gives them.
pub fn inline_array_lengths(
    function: &[String],
    contract: &[String],
    profile: &str,
) -> Result<Option<Vec<usize>>, String> {
    inline_value(function, contract, profile, "symbolic.array_lengths")?
        .map(|(line, value)| {
            let list = value
                .strip_prefix('[')
                .and_then(|value| value.strip_suffix(']'))
                .ok_or_else(|| format!("`forge-config: {line}`: `{value}` isn't a list"))?;
            list.split(',')
                .map(str::trim)
                .filter(|length| !length.is_empty())
                .map(|length| {
                    length
                        .parse()
                        .map_err(|_| format!("`forge-config: {line}`: `{length}` isn't a length"))
                })
                .collect()
        })
        .transpose()
}

/// The keys of forge's inline `symbolic.*` settings in `lines` that the runner doesn't
/// read, all but `symbolic.array_lengths`, as their lines spell them (`-` read as `_`).
pub fn ignored_symbolic_keys<'a>(lines: impl IntoIterator<Item = &'a String>) -> BTreeSet<String> {
    lines
        .into_iter()
        .filter_map(|line| {
            let key = line.split_once('=')?.0.trim().replace('-', "_");
            let (_, rest) = key.split_once('.')?;
            (rest.starts_with("symbolic.") && rest != "symbolic.array_lengths").then_some(key)
        })
        .collect()
}

/// The value forge's inline config gives `key` for `profile`, with the line it came from,
/// from a function's `forge-config:` lines and then its contract's, as forge 1.8 merges
/// them: a value for `profile` wins over one for `default`, and a function's over its
/// contract's for the same profile. Other keys are ignored.
fn inline_value(
    function: &[String],
    contract: &[String],
    profile: &str,
    key: &str,
) -> Result<Option<(String, String)>, String> {
    let mut found = BTreeMap::new();
    // Contract first, so a function's value replaces it.
    for line in contract.iter().chain(function) {
        let Some((line_key, value)) = line.split_once('=') else {
            return Err(format!("`forge-config: {line}` has no `=`"));
        };
        // forge reads `-` in a key as `_`.
        let line_key = line_key.trim().replace('-', "_");
        let Some((line_profile, rest)) = line_key.split_once('.') else {
            continue;
        };
        if rest == key {
            found.insert(
                line_profile.to_owned(),
                (line.clone(), value.trim().to_owned()),
            );
        }
    }
    Ok(found.get(profile).or_else(|| found.get("default")).cloned())
}
