//! Chimera mode: a Recon/Chimera suite's `CryticTester` searched as Echidna and Medusa
//! fuzz it, with the settings in the project's `echidna.yaml`, else its `medusa.json`.
//! Echidna is the reference, and Medusa the second opinion, where the two differ.
//!
//! The tester is deployed by its constructor, which runs `setup()`; its own functions are
//! the targets, called from the configured senders; each call first moves the block on by
//! a delay and sends a payable function a value. In assertion mode a failed `assert` in
//! any call fails, credited to the function called. In property mode each property is
//! called from the property sender after every call and fails when it isn't `true`, or a
//! `revert_` property when it doesn't revert (`harness::chimera_properties`).
//!
//! Not yet followed: Echidna's minted values (a payable call's value is taken from its
//! sender, as Medusa and forge take it), and a deployer other than forge's sender, which
//! only `msg.sender` in the constructor would show.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use alloy_json_abi::Function;
use alloy_primitives::{Address, U256, address};
use libyaml_safer::{EventData, Parser, ScalarStyle};
use ouroboros_evm::forge_env::StartBlock;

use crate::artifacts::{Artifact, Index};
use crate::harness::DEFAULT_SENDERS;
use crate::natspec::PanicCodes;
use crate::runner;

/// The settings a Chimera-mode run takes from the fuzzers' configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chimera {
    /// The file they came from, or `None` for Echidna's defaults.
    pub source: Option<PathBuf>,
    /// Whether a failed `assert` in a target call fails, as in assertion mode.
    pub assertions: bool,
    /// The prefixes of functions that return a bool which must be `true`, as in property
    /// mode. They are checked at every state, not called as targets.
    pub property_prefixes: Vec<String>,
    /// The prefixes of functions that return an `int256` to maximize, as in Echidna's
    /// optimization mode.
    pub objective_prefixes: Vec<String>,
    /// Prefixes whose functions are never targets.
    pub excluded_prefixes: Vec<String>,
    /// Whether view and pure functions are targets too.
    pub view_targets: bool,
    /// Functions as `Contract.function(types)`, and whether they are the ones left out or
    /// the only ones called: Echidna's `filterFunctions` and `filterBlacklist`, or Medusa's
    /// `excludeFunctionSignatures` or `targetFunctionSignatures`.
    pub filter: (Vec<String>, bool),
    /// The name the fuzzers run the tester by, which `filter` names its functions with:
    /// [`fuzzed`]'s answer.
    pub fuzzed: String,
    pub deployer: Address,
    pub tester: Address,
    pub senders: Vec<Address>,
    /// What the deployer and each sender start with.
    pub sender_balance: U256,
    /// What the deployment sends the tester, through its constructor.
    pub tester_balance: U256,
    /// The most a payable call is sent.
    pub max_value: U256,
    /// Whether a call's value is credited without being taken from its sender, as Echidna
    /// does; Medusa moves it, as a transaction does.
    pub minted_value: bool,
    pub max_time_delay: u64,
    pub max_block_delay: u64,
    pub delay_link: DelayLink,
    pub panic_codes: PanicCodes,
    /// Where each library is linked, by name: crytic-compile's `--compile-libraries`, from
    /// Echidna's `cryticArgs`.
    pub libraries: Vec<(String, Address)>,
    /// Echidna's `deployContracts`: contracts, by name, deployed at fixed addresses before
    /// the tester, in this order.
    pub deployments: Vec<(Address, String)>,
    /// The calls a campaign makes, Echidna's and Medusa's `testLimit` (both count calls):
    /// `None` if unset, or for Medusa's 0, no limit, which `ouroboros fuzz` doesn't run.
    pub test_limit: Option<u64>,
    /// The replays shrinking a counterexample may run, `shrinkLimit`.
    pub shrink_limit: Option<u64>,
    /// Echidna's `seed`; Medusa's settings have none.
    pub seed: Option<u64>,
    /// Who calls a property: Echidna's `psender`, Medusa's first sender.
    pub property_sender: Address,
    /// The prefixes of properties that must revert rather than return `true`: Echidna's
    /// prefix then `revert_`. Medusa has none.
    pub revert_prefixes: Vec<String>,
    /// Whether a function with a property prefix that takes arguments or doesn't return one
    /// `bool` is an error, as is a property mode run with no property, as Echidna's
    /// `mkTests` makes them; Medusa's `IsPropertyTest` leaves such a function out.
    pub strict_properties: bool,
    /// Echidna's `seqLen`, Medusa's `callSequenceLength`: `None` if unset. They replay each
    /// sequence from the deployment, so it bounds how deep a failure can be; the fuzzer
    /// keeps states, so it caps the calls of one chain from a kept state instead.
    pub seq_len: Option<u64>,
    /// Libraries deployed before [`Chimera::deployments`], each at its address by the
    /// deployer: Echidna's `solcLibs`, then those [`Chimera::link`] places for crytic-compile's
    /// `--compile-autolink`.
    pub library_deployments: Vec<(Address, String)>,
    /// Whether `cryticArgs` has `--compile-autolink`, which [`Chimera::link`] carries out.
    pub autolink: bool,
    /// The block the tester is deployed in: Echidna's `initialVM`, or Medusa's first block.
    pub start: StartBlock,
}

impl Chimera {
    /// The fuzzers' delays.
    pub fn delays(&self) -> Delays {
        Delays {
            time: self.max_time_delay,
            blocks: self.max_block_delay,
            link: self.delay_link,
        }
    }

    /// Whether the settings let `contract`'s `function` be called.
    pub fn calls(&self, contract: &str, function: &Function) -> bool {
        let (listed, left_out) = &self.filter;
        let name = format!("{contract}.{}", function.signature());
        listed.contains(&name) != *left_out
    }

    /// What each account starts with once the tester is deployed: the deployer and the
    /// senders, then the tester.
    pub fn balances(&self) -> Vec<(Address, U256)> {
        std::iter::once(self.deployer)
            .chain(self.senders.iter().copied())
            .map(|address| (address, self.sender_balance))
            .chain([(self.tester, self.tester_balance)])
            .collect()
    }

    /// Carries out `--compile-autolink` as crytic-compile's `_apply_autolink` does: every
    /// library a contract of `index` needs gets an address from 0xa070 on, in the order of
    /// their names, unless `--compile-libraries` placed it, and is deployed after `solcLibs`'
    /// in an order where each comes after the libraries it needs. `Err` on a cycle.
    pub fn link(&mut self, index: &Index) -> Result<(), String> {
        if !self.autolink {
            return Ok(());
        }
        let needs = |artifact: &Artifact| -> BTreeSet<String> {
            artifact
                .unlinked
                .as_ref()
                .map_or_else(BTreeSet::new, |unlinked| {
                    unlinked
                        .libraries
                        .keys()
                        .map(|(_, name)| name.clone())
                        .collect()
                })
        };
        let needed: BTreeSet<String> = index.artifacts().iter().flat_map(needs).collect();
        let mut pending: Vec<(&String, Address)> = (0xa070u64..)
            .zip(&needed)
            .map(|(offset, name)| {
                let placed = self.libraries.iter().find(|(placed, _)| placed == name);
                let address = placed.map_or_else(
                    || Address::from_word(U256::from(offset).into()),
                    |&(_, address)| address,
                );
                (name, address)
            })
            .collect();
        let mut deployed = BTreeSet::new();
        while !pending.is_empty() {
            let ready = pending.iter().position(|(name, _)| {
                index
                    .artifacts()
                    .iter()
                    .filter(|artifact| artifact.name == **name)
                    .flat_map(needs)
                    .all(|dependency| deployed.contains(&dependency))
            });
            let Some(at) = ready else {
                return Err(format!(
                    "`--compile-autolink`: libraries {:?} need each other in a cycle",
                    pending.iter().map(|(name, _)| name).collect::<Vec<_>>()
                ));
            };
            let (name, address) = pending.remove(at);
            if !self.libraries.iter().any(|(placed, _)| placed == name) {
                self.libraries.push((name.clone(), address));
            }
            self.library_deployments.push((address, name.clone()));
            deployed.insert(name.clone());
        }
        self.autolink = false;
        Ok(())
    }
}

/// How a call's block delay depends on its time delay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DelayLink {
    /// Echidna: both are 0, or neither is.
    BothOrNeither,
    /// Medusa: the block delay is at most the time delay.
    BlockWithinTime,
    /// forge: each on its own.
    Independent,
    /// What Echidna and Medusa both allow: neither moves, or both do with the block delay
    /// at most the time delay.
    BothFuzzers,
}

/// How the chain moves on before each call of an invariant's sequence: time and blocks,
/// linked by `link`, each only if its maximum, `time` seconds or `blocks` blocks, isn't 0.
/// The search applies no maximum otherwise, and reports the ones it doesn't apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Delays {
    pub time: u64,
    pub blocks: u64,
    pub link: DelayLink,
}

impl Delays {
    /// The default for a forge invariant: what Echidna and Medusa both do by default, at
    /// most a week and 60480 blocks, moving neither or both.
    pub const FUZZERS: Self = Self {
        time: 604_800,
        blocks: 60_480,
        link: DelayLink::BothFuzzers,
    };

    /// The delays for a forge project's invariants: under forge's `invariant.max_time_delay`
    /// and `max_block_delay` if either is set, else [`Self::FUZZERS`]. `None` if the
    /// settings move nothing.
    pub fn of_project(max_time: Option<u64>, max_blocks: Option<u64>) -> Option<Self> {
        if max_time.is_none() && max_blocks.is_none() {
            return Some(Self::FUZZERS);
        }
        Self::forge(max_time, max_blocks)
    }

    /// forge's `invariant.max_time_delay` and `max_block_delay`: a delay below each
    /// maximum that is set and not 0, as forge's fuzzer draws `value % max`. `None` if
    /// neither moves the chain.
    pub fn forge(max_time: Option<u64>, max_blocks: Option<u64>) -> Option<Self> {
        let below = |max: Option<u64>| max.map_or(0, |max| max.saturating_sub(1));
        let delays = Self {
            time: below(max_time),
            blocks: below(max_blocks),
            link: DelayLink::Independent,
        };
        (delays.time > 0 || delays.blocks > 0).then_some(delays)
    }
}

/// Echidna's own defaults, for a project with no configuration.
impl Default for Chimera {
    fn default() -> Self {
        Self {
            source: None,
            assertions: false,
            property_prefixes: vec![String::from("echidna_")],
            objective_prefixes: Vec::new(),
            excluded_prefixes: vec![String::from("echidna_")],
            view_targets: true,
            filter: (Vec::new(), true),
            fuzzed: String::from("CryticTester"),
            deployer: address!("0x0000000000000000000000000000000000030000"),
            tester: address!("0x00a329c0648769a73afac7f9381e08fb43dbea72"),
            senders: DEFAULT_SENDERS.to_vec(),
            sender_balance: U256::from(0xffff_ffffu32),
            tester_balance: U256::ZERO,
            max_value: U256::from(100u8) * U256::from(10u8).pow(U256::from(18u8)),
            minted_value: true,
            max_time_delay: 604_800,
            max_block_delay: 60_480,
            delay_link: DelayLink::BothOrNeither,
            panic_codes: PanicCodes::default(),
            libraries: Vec::new(),
            deployments: Vec::new(),
            test_limit: None,
            shrink_limit: None,
            seed: None,
            property_sender: DEFAULT_SENDERS[0],
            revert_prefixes: vec![String::from("echidna_revert_")],
            strict_properties: true,
            seq_len: None,
            library_deployments: Vec::new(),
            autolink: false,
            start: StartBlock::ECHIDNA,
        }
    }
}

/// The tester Chimera mode runs: the contract `contract` names, else the project's
/// `OuroborosTester` when `has_own` says there is one, else Recon's `CryticTester`, the one
/// the fuzzers run. An `OuroborosTester` is a tester only ouroboros runs, typically
/// `CryticTester` with its clamps replaced by assumptions, which a symbolic search
/// explores as one path where a clamp forks. `ouroboros fuzz` passes `has_own` false: a
/// fuzzer takes the clamps as the fuzzers do.
pub fn tester(contract: Option<&str>, has_own: bool) -> &str {
    match contract {
        Some(name) => name,
        None if has_own => "OuroborosTester",
        None => "CryticTester",
    }
}

/// The name the fuzzers run the tester by, which their function filters use: the contract
/// `contract` names, else `CryticTester`. An `OuroborosTester`, named or not, is never what
/// they run: it stands in for the `CryticTester` it inherits, whose functions the same
/// entries name.
pub fn fuzzed(contract: Option<&str>) -> &str {
    match contract {
        None | Some("OuroborosTester") => "CryticTester",
        Some(name) => name,
    }
}

/// The settings for the project at `root`: from `echidna.yaml`, else `medusa.json`, else
/// `None`.
pub fn load(root: &Path) -> Result<Option<Chimera>, String> {
    let echidna = root.join("echidna.yaml");
    if echidna.is_file() {
        let text = read(&echidna)?;
        return echidna_config(&text)
            .map(|config| {
                Some(Chimera {
                    source: Some(echidna.clone()),
                    ..config
                })
            })
            .map_err(|error| format!("{}: {error}", echidna.display()));
    }
    let medusa = root.join("medusa.json");
    if medusa.is_file() {
        let text = read(&medusa)?;
        return medusa_config(&text)
            .map(|config| {
                Some(Chimera {
                    source: Some(medusa.clone()),
                    ..config
                })
            })
            .map_err(|error| format!("{}: {error}", medusa.display()));
    }
    Ok(None)
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

/// A YAML value as Echidna reads its config: Haskell's `yaml` package (`Data.Yaml`) over
/// libyaml, whose port `libyaml-safer` parses here, so the same files parse.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    Null,
    Bool(bool),
    /// As written, decimal, `0x` hex or scientific; `0o` octal comes in decimal, since the
    /// amounts read here don't take octal.
    Number(String),
    String(String),
    Array(Vec<Value>),
    /// Keys as written, in order; a key given twice is read at its last.
    Object(Vec<(String, Value)>),
}

/// A scalar's value, as `Data.Yaml.Internal.textToValue` gives it: quoted, folded or tagged
/// `!!str`, it is text; otherwise null, a bool (YAML 1.1's spellings, in lower, upper or
/// title case), a number, or text.
fn scalar(style: ScalarStyle, tag: Option<&str>, text: String) -> Value {
    let text_only = matches!(
        style,
        ScalarStyle::SingleQuoted | ScalarStyle::DoubleQuoted | ScalarStyle::Folded
    ) || tag == Some("tag:yaml.org,2002:str");
    if text_only {
        return Value::String(text);
    }
    let like = |word: &str| {
        let mut title = word.to_owned();
        title[..1].make_ascii_uppercase();
        text == word || text == word.to_ascii_uppercase() || text == title
    };
    if ["null", "Null", "NULL", "~", ""].contains(&text.as_str()) {
        Value::Null
    } else if ["y", "yes", "on", "true"].into_iter().any(like) {
        Value::Bool(true)
    } else if ["n", "no", "off", "false"].into_iter().any(like) {
        Value::Bool(false)
    } else if is_number(&text) {
        let octal = text
            .strip_prefix("0o")
            .and_then(|digits| U256::from_str_radix(digits, 8).ok());
        Value::Number(octal.map_or(text, |number| number.to_string()))
    } else {
        Value::String(text)
    }
}

/// Whether `text` is a number to `Data.Yaml.Internal.textToScientific`: `0x` and hex digits,
/// `0o` and octal digits, or attoparsec's `scientific` (a sign, digits, an optional fraction
/// and an optional exponent).
fn is_number(text: &str) -> bool {
    let digits =
        |text: &str, radix: u32| !text.is_empty() && text.chars().all(|c| c.is_digit(radix));
    if let Some(hex) = text.strip_prefix("0x") {
        return digits(hex, 16);
    }
    if let Some(octal) = text.strip_prefix("0o") {
        return digits(octal, 8);
    }
    let unsigned = text.strip_prefix(['+', '-']).unwrap_or(text);
    let (mantissa, exponent) = unsigned
        .split_once(['e', 'E'])
        .map_or((unsigned, None), |(mantissa, exponent)| {
            (mantissa, Some(exponent))
        });
    let (whole, fraction) = mantissa
        .split_once('.')
        .map_or((mantissa, None), |(whole, fraction)| {
            (whole, Some(fraction))
        });
    digits(whole, 10)
        && fraction.is_none_or(|fraction| digits(fraction, 10))
        && exponent.is_none_or(|exponent| {
            digits(exponent.strip_prefix(['+', '-']).unwrap_or(exponent), 10)
        })
}

/// A collection being read: its items, or its pairs and the key read last, and its anchor.
enum Open {
    Array(Vec<Value>, Option<String>),
    Object(Vec<(String, Value)>, Option<String>, Option<String>),
}

/// The first document in `text`, `None` if it has none.
fn yaml_document(text: &str) -> Result<Option<Value>, String> {
    let mut input = text.as_bytes();
    let mut parser = Parser::new();
    parser.set_input_string(&mut input);
    let mut stack: Vec<Open> = Vec::new();
    let mut anchors: std::collections::BTreeMap<String, Value> = std::collections::BTreeMap::new();
    for event in parser {
        let event = event.map_err(|error| error.to_string())?;
        let (value, anchor) = match event.data {
            EventData::StreamStart { .. }
            | EventData::DocumentStart { .. }
            | EventData::StreamEnd => continue,
            EventData::DocumentEnd { .. } => break,
            EventData::Alias { anchor } => {
                let value = anchors
                    .get(&anchor)
                    .cloned()
                    .ok_or_else(|| format!("alias `{anchor}` has no anchor"))?;
                (value, None)
            }
            EventData::Scalar {
                anchor,
                tag,
                value,
                style,
                ..
            } => {
                // A key is its text as written, whatever it would resolve to.
                if let Some(Open::Object(_, _, key @ None)) = stack.last_mut() {
                    *key = Some(value);
                    continue;
                }
                (scalar(style, tag.as_deref(), value), anchor)
            }
            EventData::SequenceStart { anchor, .. } => {
                stack.push(Open::Array(Vec::new(), anchor));
                continue;
            }
            EventData::MappingStart { anchor, .. } => {
                stack.push(Open::Object(Vec::new(), anchor, None));
                continue;
            }
            EventData::SequenceEnd | EventData::MappingEnd => match stack.pop() {
                Some(Open::Array(items, anchor)) => (Value::Array(items), anchor),
                Some(Open::Object(pairs, anchor, _)) => (Value::Object(pairs), anchor),
                None => return Err(String::from("a collection ends that never started")),
            },
        };
        if let Some(anchor) = anchor {
            anchors.insert(anchor, value.clone());
        }
        match stack.last_mut() {
            None => return Ok(Some(value)),
            Some(Open::Array(items, _)) => items.push(value),
            Some(Open::Object(pairs, _, key)) => match key.take() {
                Some(key) => pairs.push((key, value)),
                None => return Err(String::from("a key isn't text")),
            },
        }
    }
    Ok(None)
}

/// The settings in an `echidna.yaml`, Echidna's defaults for those it leaves out.
pub fn echidna_config(text: &str) -> Result<Chimera, String> {
    let mut config = Chimera::default();
    let pairs = match yaml_document(text)? {
        None | Some(Value::Null) => return Ok(config),
        Some(Value::Object(pairs)) => pairs,
        Some(Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_)) => {
            return Err(String::from("isn't a mapping of settings"));
        }
    };
    // As Aeson's `.:?`, which Echidna's parser uses: a null setting is a missing one.
    let field = |name: &str| {
        pairs
            .iter()
            .rev()
            .find(|(key, _)| key == name)
            .map(|(_, value)| value)
            .filter(|value| **value != Value::Null)
    };
    let prefix = match field("prefix") {
        Some(value) => text_of(value, "prefix")?,
        None => String::from("echidna_"),
    };
    let mode = match field("testMode") {
        Some(value) => text_of(value, "testMode")?,
        None => String::from("property"),
    };
    match mode.as_str() {
        "assertion" => {
            config.assertions = true;
            config.property_prefixes = Vec::new();
            config.revert_prefixes = Vec::new();
        }
        "property" => {
            config.property_prefixes = vec![prefix.clone()];
            config.revert_prefixes = vec![format!("{prefix}revert_")];
        }
        "optimization" => {
            config.objective_prefixes = vec![prefix.clone()];
            config.property_prefixes = Vec::new();
            config.revert_prefixes = Vec::new();
        }
        other => {
            return Err(format!(
                "testMode `{other}` isn't supported: only assertion, property and \
                 optimization are"
            ));
        }
    }
    config.excluded_prefixes = vec![prefix];
    if let Some(value) = field("excludeViewPure") {
        config.view_targets = !flag(value, "excludeViewPure")?;
    }
    if let Some(value) = field("filterFunctions") {
        config.filter.0 = list(value, "filterFunctions")?;
    }
    if let Some(value) = field("filterBlacklist") {
        config.filter.1 = flag(value, "filterBlacklist")?;
    }
    if let Some(value) = field("deployer") {
        config.deployer = address_of(&text_of(value, "deployer")?, "deployer")?;
    }
    if let Some(value) = field("contractAddr") {
        config.tester = address_of(&text_of(value, "contractAddr")?, "contractAddr")?;
    }
    if let Some(value) = field("sender") {
        config.senders = list(value, "sender")?
            .iter()
            .map(|text| address_of(text, "sender"))
            .collect::<Result<_, _>>()?;
    }
    if let Some(value) = field("balanceAddr") {
        config.sender_balance = amount(&text_of(value, "balanceAddr")?, "balanceAddr")?;
    }
    if let Some(value) = field("balanceContract") {
        config.tester_balance = amount(&text_of(value, "balanceContract")?, "balanceContract")?;
    }
    if let Some(value) = field("maxValue") {
        config.max_value = amount(&text_of(value, "maxValue")?, "maxValue")?;
    }
    if let Some(value) = field("maxTimeDelay") {
        config.max_time_delay = small(value, "maxTimeDelay")?;
    }
    if let Some(value) = field("maxBlockDelay") {
        config.max_block_delay = small(value, "maxBlockDelay")?;
    }
    if let Some(value) = field("cryticArgs") {
        let args = list(value, "cryticArgs")?;
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            let libraries = match arg.strip_prefix("--compile-libraries") {
                Some("") => args.next().map(String::as_str),
                Some(rest) => rest.strip_prefix('='),
                None => None,
            };
            if let Some(libraries) = libraries {
                config.libraries = compile_libraries(libraries)?;
            }
            if arg == "--compile-autolink" {
                config.autolink = true;
            }
        }
    }
    // Echidna's `linkLibraries` and `addrLibrary`: the libraries, each `file:Name`, linked
    // and deployed at 0xff on, in order.
    if let Some(value) = field("solcLibs") {
        for (offset, library) in (0xffu64..).zip(list(value, "solcLibs")?) {
            let address = Address::from_word(U256::from(offset).into());
            let name = library.rsplit(':').next().unwrap_or(&library).to_owned();
            config.libraries.push((name, address));
            config.library_deployments.push((address, library));
        }
    }
    if let Some(value) = field("testLimit") {
        config.test_limit = Some(small(value, "testLimit")?);
    }
    if let Some(value) = field("shrinkLimit") {
        config.shrink_limit = Some(small(value, "shrinkLimit")?);
    }
    if let Some(value) = field("seed") {
        config.seed = Some(small(value, "seed")?);
    }
    if let Some(value) = field("seqLen") {
        let length = small(value, "seqLen")?;
        if length == 0 {
            return Err(String::from("`seqLen` isn't a count above 0"));
        }
        config.seq_len = Some(length);
    }
    if let Some(value) = field("deployContracts") {
        let Value::Array(entries) = value else {
            return Err(String::from("`deployContracts` isn't a list"));
        };
        for entry in entries {
            let pair = list(entry, "deployContracts")?;
            let [address, name] = pair.as_slice() else {
                return Err(String::from(
                    "a `deployContracts` entry isn't an address and a contract name",
                ));
            };
            let address = address_of(address, "deployContracts")?;
            config.deployments.push((address, name.clone()));
        }
    }
    // Settings Echidna's campaign follows and the fuzzer doesn't, accepted only at Echidna's
    // default so that a file never asks for a campaign it doesn't get. Build, output and
    // search-tuning settings (`solcArgs`, `coverage`, `corpusDir`, `workers`, `dictFreq`, …)
    // change no verdict and are left unread.
    let off = |name| field(name).map_or(Ok(true), |value| flag(value, name).map(|on| !on));
    let at = |name, default: u64| {
        field(name).map_or(Ok(true), |value| {
            Ok(amount(&text_of(value, name)?, name)? == U256::from(default))
        })
    };
    let unfollowed = [
        ("propMaxGas", "12500000", at("propMaxGas", 12_500_000)),
        ("testMaxGas", "12500000", at("testMaxGas", 12_500_000)),
        ("maxGasprice", "0", at("maxGasprice", 0)),
        ("psender", "0x10000", at("psender", 0x1_0000)),
        ("codeSize", "0xffffffff", at("codeSize", 0xffff_ffff)),
        (
            "deployBytecodes",
            "[]",
            Ok(field("deployBytecodes")
                .is_none_or(|value| matches!(value, Value::Array(items) if items.is_empty()))),
        ),
        ("allContracts", "false", off("allContracts")),
        ("multi-abi", "false", off("multi-abi")),
        ("testDestruction", "false", off("testDestruction")),
        ("allowFFI", "false", off("allowFFI")),
        ("stopOnFail", "false", off("stopOnFail")),
        ("rpcUrl", "unset", Ok(field("rpcUrl").is_none())),
    ];
    for (name, default, at_default) in unfollowed {
        if !at_default? {
            return Err(format!(
                "`{name}` isn't supported but at Echidna's default, {default}"
            ));
        }
    }
    Ok(config)
}

/// The libraries in crytic-compile's `--compile-libraries` value, as its
/// `_extract_libraries` reads them: each `(Name, 0x…)`, with two to 40 hex digits.
fn compile_libraries(text: &str) -> Result<Vec<(String, Address)>, String> {
    let pattern = regex::Regex::new(r"\((\w+),\s*(0x[0-9a-fA-F]{2,40})\),?")
        .unwrap_or_else(|_| unreachable!("the pattern is valid"));
    let libraries: Vec<(String, Address)> = pattern
        .captures_iter(text)
        .map(|found| {
            let (_, [name, address]) = found.extract();
            address_of(address, "--compile-libraries").map(|address| (name.to_owned(), address))
        })
        .collect::<Result<_, _>>()?;
    if libraries.is_empty() {
        return Err(format!(
            "`--compile-libraries` value `{text}` names no library as `(Name, 0x…)`"
        ));
    }
    Ok(libraries)
}

/// A scalar setting's text, as written.
fn text_of(value: &Value, name: &str) -> Result<String, String> {
    match value {
        Value::String(text) | Value::Number(text) => Ok(text.clone()),
        Value::Bool(_) | Value::Array(_) | Value::Object(_) | Value::Null => {
            Err(format!("`{name}` isn't a number or a string"))
        }
    }
}

fn flag(value: &Value, name: &str) -> Result<bool, String> {
    match value {
        Value::Bool(flag) => Ok(*flag),
        Value::Null | Value::Number(_) | Value::String(_) | Value::Array(_) | Value::Object(_) => {
            Err(format!("`{name}` isn't true or false"))
        }
    }
}

fn list(value: &Value, name: &str) -> Result<Vec<String>, String> {
    match value {
        Value::Array(items) => items.iter().map(|item| text_of(item, name)).collect(),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Object(_) => {
            Err(format!("`{name}` isn't a list"))
        }
    }
}

fn small(value: &Value, name: &str) -> Result<u64, String> {
    let number = amount(&text_of(value, name)?, name)?;
    u64::try_from(number).map_err(|_| format!("`{name}` is too large"))
}

/// The settings in a `medusa.json`, Medusa's defaults for those it leaves out. Medusa
/// moves a call's value from its sender, who starts with 2^128 - 1 wei, and sends a
/// payable call less than 2^64.
pub fn medusa_config(text: &str) -> Result<Chimera, String> {
    let json: serde_json::Value = serde_json::from_str(text).map_err(|error| error.to_string())?;
    let fuzzing = json.get("fuzzing").unwrap_or(&serde_json::Value::Null);
    let testing = &fuzzing["testing"];
    let assertion = &testing["assertionTesting"];
    let property = &testing["propertyTesting"];
    let optimization = &testing["optimizationTesting"];
    let enabled = |section: &serde_json::Value, default: bool| {
        section["enabled"].as_bool().unwrap_or(default)
    };
    let prefixes = |section: &serde_json::Value, default: &str| -> Result<Vec<String>, String> {
        match section.get("testPrefixes") {
            None => Ok(vec![default.to_owned()]),
            Some(value) => strings(value, "testPrefixes"),
        }
    };
    let property_prefixes = prefixes(property, "property_")?;
    let objective_prefixes = prefixes(optimization, "optimize_")?;
    let mut excluded_prefixes = property_prefixes.clone();
    excluded_prefixes.extend(objective_prefixes.iter().cloned());
    let one = U256::from(1u8);
    let mut config = Chimera {
        start: StartBlock::FORGE,
        source: None,
        assertions: enabled(assertion, false),
        property_prefixes: if enabled(property, true) {
            property_prefixes
        } else {
            Vec::new()
        },
        objective_prefixes: if enabled(optimization, true) {
            objective_prefixes
        } else {
            Vec::new()
        },
        excluded_prefixes,
        view_targets: assertion["testViewMethods"].as_bool().unwrap_or(false),
        filter: (Vec::new(), true),
        fuzzed: String::from("CryticTester"),
        deployer: address!("0x0000000000000000000000000000000000030000"),
        tester: Address::ZERO,
        senders: DEFAULT_SENDERS.to_vec(),
        sender_balance: (one << 128) - one,
        tester_balance: U256::ZERO,
        max_value: (one << 64) - one,
        minted_value: false,
        max_time_delay: 604_800,
        max_block_delay: 60_480,
        delay_link: DelayLink::BlockWithinTime,
        panic_codes: medusa_panic_codes(&assertion["panicCodeConfig"]),
        libraries: Vec::new(),
        deployments: Vec::new(),
        test_limit: None,
        shrink_limit: None,
        seed: None,
        property_sender: Address::ZERO,
        revert_prefixes: Vec::new(),
        strict_properties: false,
        seq_len: None,
        library_deployments: Vec::new(),
        autolink: false,
    };
    let count = |key: &str| match fuzzing.get(key) {
        None => Ok(None),
        Some(value) => value
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("`{key}` isn't a whole number")),
    };
    config.test_limit = count("testLimit")?.filter(|&limit| limit > 0);
    config.shrink_limit = count("shrinkLimit")?;
    config.seq_len = count("callSequenceLength")?;
    if config.seq_len == Some(0) {
        return Err(String::from("`callSequenceLength` isn't a count above 0"));
    }
    let listed = |key: &str| match testing.get(key) {
        Some(value) => strings(value, key),
        None => Ok(Vec::new()),
    };
    match (
        listed("targetFunctionSignatures")?,
        listed("excludeFunctionSignatures")?,
    ) {
        (target, excluded) if target.is_empty() => config.filter = (excluded, true),
        (target, excluded) if excluded.is_empty() => config.filter = (target, false),
        (_, _) => {
            return Err(String::from(
                "`targetFunctionSignatures` and `excludeFunctionSignatures` are both set: \
                 the runner takes one or the other",
            ));
        }
    }
    if let Some(value) = fuzzing.get("deployerAddress") {
        config.deployer = address_of(&string(value, "deployerAddress")?, "deployerAddress")?;
    }
    if let Some(value) = fuzzing.get("senderAddresses") {
        config.senders = strings(value, "senderAddresses")?
            .iter()
            .map(|text| address_of(text, "senderAddresses"))
            .collect::<Result<_, _>>()?;
    }
    if let Some(value) = fuzzing.get("blockTimestampDelayMax") {
        config.max_time_delay = value
            .as_u64()
            .ok_or("`blockTimestampDelayMax` isn't a whole number")?;
    }
    if let Some(value) = fuzzing.get("blockNumberDelayMax") {
        config.max_block_delay = value
            .as_u64()
            .ok_or("`blockNumberDelayMax` isn't a whole number")?;
    }
    let targets = match fuzzing.get("targetContracts") {
        Some(value) => strings(value, "targetContracts")?,
        None => Vec::new(),
    };
    let [tester] = &targets[..] else {
        return Err(format!(
            "`targetContracts` names {} contracts: Chimera mode runs one tester",
            targets.len()
        ));
    };
    if let Some(balances) = fuzzing.get("targetContractsBalances") {
        let balances = strings(balances, "targetContractsBalances")?;
        if let Some(balance) = balances.first() {
            config.tester_balance = amount(balance, "targetContractsBalances")?;
        }
    }
    let predeployed = fuzzing
        .get("predeployedContracts")
        .and_then(|contracts| contracts.get(tester))
        .and_then(serde_json::Value::as_str);
    config.tester = match predeployed {
        Some(text) => address_of(text, "predeployedContracts")?,
        None => config.deployer.create(0),
    };
    // Medusa's `checkPropertyTestFailed` calls a property from `senders[0]`.
    config.property_sender = config.senders.first().copied().unwrap_or_default();
    Ok(config)
}

fn string(value: &serde_json::Value, name: &str) -> Result<String, String> {
    value
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| format!("`{name}` isn't a string"))
}

fn strings(value: &serde_json::Value, name: &str) -> Result<Vec<String>, String> {
    value
        .as_array()
        .ok_or_else(|| format!("`{name}` isn't a list"))?
        .iter()
        .map(|item| string(item, name))
        .collect()
}

/// The panics Medusa's `panicCodeConfig` fails on; by default only a failed `assert`.
fn medusa_panic_codes(config: &serde_json::Value) -> PanicCodes {
    let all = config["failOnCompilerInsertedPanic"]
        .as_bool()
        .unwrap_or(false);
    let codes = [
        ("failOnAssertion", 0x01u8, true),
        ("failOnArithmeticUnderflow", 0x11, false),
        ("failOnDivideByZero", 0x12, false),
        ("failOnEnumTypeConversionOutOfBounds", 0x21, false),
        ("failOnIncorrectStorageAccess", 0x22, false),
        ("failOnPopEmptyArray", 0x31, false),
        ("failOnOutOfBoundsArrayAccess", 0x32, false),
        ("failOnAllocateTooMuchMemory", 0x41, false),
        ("failOnCallUninitializedVariable", 0x51, false),
    ];
    PanicCodes::Only(
        codes
            .into_iter()
            .filter(|&(name, code, default)| {
                config[name].as_bool().unwrap_or(default) || (all && code != 0x01)
            })
            .map(|(_, code, _)| U256::from(code))
            .collect(),
    )
}

fn address_of(text: &str, name: &str) -> Result<Address, String> {
    let number = amount(text, name)?;
    if number >> 160 != U256::ZERO {
        return Err(format!("`{name}` value `{text}` isn't an address"));
    }
    Ok(Address::from_word(number.into()))
}

/// A whole number written in decimal, in hex after `0x`, or in scientific notation that
/// comes to a whole number (`1.2e18`), as both fuzzers take amounts.
fn amount(text: &str, name: &str) -> Result<U256, String> {
    let wrong = || format!("`{name}` value `{text}` isn't a whole number");
    let text = text.trim();
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        return U256::from_str_radix(hex, 16).map_err(|_| wrong());
    }
    let (mantissa, exponent) = match text.split_once(['e', 'E']) {
        Some((mantissa, exponent)) => (mantissa, exponent.parse::<usize>().map_err(|_| wrong())?),
        None => (text, 0),
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let shift = exponent.checked_sub(fraction.len()).ok_or_else(wrong)?;
    let digits = format!("{whole}{fraction}");
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(wrong());
    }
    let scale = U256::from(10u8)
        .checked_pow(U256::from(shift))
        .ok_or_else(wrong)?;
    U256::from_str_radix(&digits, 10)
        .ok()
        .and_then(|number| number.checked_mul(scale))
        .ok_or_else(wrong)
}

/// Whether `artifact` can be the tester the fuzzers deploy: a contract with code. In a
/// symbolic run it has no halmos-style `check` or `prove` tests either, which run as usual;
/// when `fuzzing`, those names are targets like any other, as Echidna and Medusa read no
/// meaning into them (Echidna's `FullMathEchidnaTest.checkMulDivRoundingUp`). A forge test
/// can be one, as the fuzzers don't look: Recon's `CryticTester` inherits forge-std's `Test`
/// when its `Setup` does, as Aave v4's does through `Base`.
#[must_use]
pub fn is_tester(artifact: &Artifact, fuzzing: bool) -> bool {
    artifact
        .bytecode
        .as_ref()
        .is_some_and(|code| !code.is_empty())
        && (fuzzing || !runner::has_checks(artifact))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Recon's create-chimera-app `echidna.yaml`, the settings it sets.
    const RECON_ECHIDNA: &str = r#"testMode: "assertion"
prefix: "optimize_"
coverage: true
corpusDir: "echidna"
balanceAddr: 0x1043561a8829300000
balanceContract: 0x1043561a8829300000
filterFunctions: []
cryticArgs: ["--foundry-compile-all"]
deployer: "0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38"
contractAddr: "0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496"
shrinkLimit: 100000
"#;

    fn ether(amount: u64) -> U256 {
        U256::from(amount) * U256::from(10u8).pow(U256::from(18u8))
    }

    #[test]
    fn recons_echidna_settings_are_read() {
        let config = echidna_config(RECON_ECHIDNA).unwrap();
        assert!(config.assertions);
        assert_eq!(config.property_prefixes, [] as [String; 0]);
        assert_eq!(config.revert_prefixes, [] as [String; 0]);
        assert_eq!(config.excluded_prefixes, ["optimize_"]);
        assert_eq!(
            config.deployer,
            address!("0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38")
        );
        assert_eq!(
            config.tester,
            address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496")
        );
        assert_eq!(config.sender_balance, ether(300));
        assert_eq!(config.tester_balance, ether(300));
        // Left to Echidna's defaults.
        assert_eq!(config.senders, DEFAULT_SENDERS);
        assert_eq!(config.max_value, ether(100));
        assert!(config.minted_value);
        assert_eq!(
            (config.max_time_delay, config.max_block_delay),
            (604_800, 60_480)
        );
        assert_eq!(config.delay_link, DelayLink::BothOrNeither);
        assert!(config.view_targets);
        assert_eq!(
            (config.test_limit, config.shrink_limit, config.seed),
            (None, Some(100_000), None)
        );
    }

    #[test]
    fn an_empty_echidna_file_is_echidnas_defaults() {
        assert_eq!(echidna_config("").unwrap(), Chimera::default());
    }

    #[test]
    fn echidnas_property_mode_checks_its_prefix() {
        let config = echidna_config("prefix: crytic_\nexcludeViewPure: true\n").unwrap();
        assert!(!config.assertions);
        assert_eq!(config.property_prefixes, ["crytic_"]);
        assert_eq!(config.revert_prefixes, ["crytic_revert_"]);
        assert_eq!(config.excluded_prefixes, ["crytic_"]);
        assert_eq!(config.objective_prefixes, [] as [String; 0]);
        let maximized = echidna_config("testMode: optimization\nprefix: gain_").unwrap();
        assert_eq!(maximized.objective_prefixes, ["gain_"]);
        assert_eq!(maximized.property_prefixes, [] as [String; 0]);
        assert_eq!(maximized.excluded_prefixes, ["gain_"]);
        assert!(!maximized.assertions);
        assert_eq!(
            config.property_sender,
            address!("0x0000000000000000000000000000000000010000")
        );
        assert!(config.strict_properties);
        assert!(!config.view_targets);
    }

    #[test]
    fn unsupported_echidna_settings_are_errors() {
        for (text, error) in [
            ("testMode: overflow", "testMode `overflow` isn't supported"),
            ("sender: 0x10000", "`sender` isn't a list"),
            (
                "balanceAddr: 1.5",
                "`balanceAddr` value `1.5` isn't a whole number",
            ),
            ("deployer: \"0x1\" \n contractAddr: [", ""),
            (
                "sender: [\"0x1000000000000000000000000000000000000000000\"]",
                "isn't an address",
            ),
            (
                "maxTimeDelay: 0x10000000000000000",
                "`maxTimeDelay` is too large",
            ),
            ("- 1", "isn't a mapping of settings"),
            ("seed: -1", "`seed`"),
            ("testLimit: many", "`testLimit`"),
            (
                "propMaxGas: 8000030",
                "`propMaxGas` isn't supported but at Echidna's default, 12500000",
            ),
            ("testMaxGas: 1e6", "`testMaxGas`"),
            ("maxGasprice: 1", "`maxGasprice`"),
            ("psender: \"0x20000\"", "`psender`"),
            ("codeSize: 0x6000", "`codeSize`"),
            (
                "deployBytecodes: [[\"0x1f\", \"0x00\"]]",
                "`deployBytecodes`",
            ),
            ("allContracts: true", "`allContracts`"),
            ("multi-abi: true", "`multi-abi`"),
            ("testDestruction: true", "`testDestruction`"),
            ("allowFFI: true", "`allowFFI`"),
            ("stopOnFail: true", "`stopOnFail`"),
            ("stopOnFail: yes please", "`stopOnFail` isn't true or false"),
            ("codeSize: [1]", "`codeSize` isn't a number"),
            ("seqLen: 0", "`seqLen` isn't a count above 0"),
            ("seqLen: [1]", "`seqLen` isn't a number"),
            ("rpcUrl: http://localhost:8545", "`rpcUrl`"),
        ] {
            let found = echidna_config(text).unwrap_err();
            assert!(found.contains(error), "{text}: {found}");
        }
    }

    /// Centrifuge's `echidna.yaml` closes a flow list at column 1, which libyaml, and so
    /// Echidna, accepts.
    #[test]
    fn a_flow_list_closed_at_column_one_parses_as_in_echidna() {
        let text = "testMode: assertion\ndeployContracts: [\n  [\"0xf01\", \"MathLib\"],\n  [\"0xf02\", \"CastLib\"]\n]\nsender: [\"0x10000\"]\n";
        let config = echidna_config(text).unwrap();
        assert!(config.assertions);
        assert_eq!(
            config.senders,
            [address!("0x0000000000000000000000000000000000010000")]
        );
        assert_eq!(
            config.deployments,
            [
                (
                    address!("0x0000000000000000000000000000000000000f01"),
                    String::from("MathLib")
                ),
                (
                    address!("0x0000000000000000000000000000000000000f02"),
                    String::from("CastLib")
                ),
            ]
        );
    }

    /// crytic-compile reads `--compile-libraries` by regex, as one argument or the next one.
    #[test]
    fn crytic_args_name_where_libraries_are_linked() {
        let math = (
            String::from("MathLib"),
            address!("0x0000000000000000000000000000000000000f01"),
        );
        let cast = (
            String::from("CastLib"),
            address!("0x0000000000000000000000000000000000000f02"),
        );
        for text in [
            "cryticArgs: [\"--foundry-compile-all\", \"--compile-libraries=(MathLib,0xf01),(CastLib, 0xf02)\"]",
            "cryticArgs: [\"--compile-libraries\", \"(MathLib,0xf01),(CastLib,0xf02)\"]",
        ] {
            assert_eq!(
                echidna_config(text).unwrap().libraries,
                [math.clone(), cast.clone()],
                "{text}"
            );
        }
        assert_eq!(
            echidna_config("cryticArgs: [\"--foundry-compile-all\"]")
                .unwrap()
                .libraries,
            Vec::new()
        );
        for (text, error) in [
            (
                "cryticArgs: [\"--compile-libraries=MathLib\"]",
                "names no library",
            ),
            (
                "deployContracts: [[\"0xf01\"]]",
                "isn't an address and a contract name",
            ),
            ("deployContracts: 3", "`deployContracts` isn't a list"),
            (
                "deployContracts: [[\"MathLib\", \"0xf01\"]]",
                "`MathLib` isn't a whole number",
            ),
        ] {
            let found = echidna_config(text).unwrap_err();
            assert!(found.contains(error), "{text}: {found}");
        }
    }

    /// Scalars are typed as `Data.Yaml` types them: YAML 1.1's bools in three cases, text when
    /// quoted or tagged `!!str`, and a null setting is a missing one.
    #[test]
    fn scalars_resolve_as_haskell_yaml_resolves_them() {
        for (text, view_targets) in [
            ("excludeViewPure: yes", false),
            ("excludeViewPure: On", false),
            ("excludeViewPure: FALSE", true),
            ("excludeViewPure: n", true),
            ("excludeViewPure: ~", true),
        ] {
            assert_eq!(
                echidna_config(text).unwrap().view_targets,
                view_targets,
                "{text}"
            );
        }
        for text in [
            "excludeViewPure: \"true\"",
            "excludeViewPure: !!str true",
            "excludeViewPure: tRue",
        ] {
            let found = echidna_config(text).unwrap_err();
            assert!(found.contains("isn't true or false"), "{text}: {found}");
        }
        assert_eq!(
            echidna_config("maxTimeDelay: 0o17").unwrap().max_time_delay,
            15
        );
        assert_eq!(
            echidna_config("deployer: &d \"0x2\"\ncontractAddr: *d")
                .unwrap()
                .tester,
            address!("0x0000000000000000000000000000000000000002")
        );
    }

    /// The settings of Recon's create-chimera-app `medusa.json` that Chimera mode reads.
    const RECON_MEDUSA: &str = r#"{
  "fuzzing": {
    "targetContracts": ["CryticTester"],
    "targetContractsBalances": ["0x27b46536c66c8e3000000"],
    "predeployedContracts": {"CryticTester": "0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496"},
    "deployerAddress": "0xf5e4fFeB7d2183B61753AA4074d72E51873C1D0a",
    "senderAddresses": ["0x10000", "0x20000", "0x30000"],
    "blockNumberDelayMax": 60480,
    "blockTimestampDelayMax": 604800,
    "testing": {
      "assertionTesting": {
        "enabled": true,
        "testViewMethods": true,
        "panicCodeConfig": {"failOnCompilerInsertedPanic": false, "failOnAssertion": true}
      },
      "propertyTesting": {"enabled": true, "testPrefixes": ["echidna_"]},
      "optimizationTesting": {"enabled": false, "testPrefixes": ["optimize_"]}
    }
  }
}"#;

    #[test]
    fn recons_medusa_settings_are_read() {
        let config = medusa_config(RECON_MEDUSA).unwrap();
        assert!(config.assertions);
        assert_eq!(config.property_prefixes, ["echidna_"]);
        assert_eq!(config.excluded_prefixes, ["echidna_", "optimize_"]);
        // `optimizationTesting` is off in this file; Medusa has it on by default.
        assert_eq!(config.objective_prefixes, [] as [String; 0]);
        let bare = r#"{"fuzzing": {"targetContracts": ["CryticTester"]}}"#;
        let maximized = medusa_config(bare).unwrap();
        assert_eq!(maximized.objective_prefixes, ["optimize_"]);
        assert!(config.view_targets);
        assert_eq!(
            config.tester,
            address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496")
        );
        assert_eq!(
            config.deployer,
            address!("0xf5e4fFeB7d2183B61753AA4074d72E51873C1D0a")
        );
        assert_eq!(config.tester_balance, ether(3_000_000));
        assert_eq!(config.max_value, U256::from(u64::MAX));
        assert!(!config.minted_value);
        assert_eq!(config.delay_link, DelayLink::BlockWithinTime);
        assert_eq!(
            config.panic_codes,
            PanicCodes::Only([U256::from(1u8)].into())
        );
    }

    #[test]
    fn the_function_filter_leaves_out_or_keeps_what_it_names() {
        let tear = Function::parse("tear((uint256,address[]))").unwrap();
        let reap = Function::parse("reap(uint256)").unwrap();
        let blacklist =
            echidna_config("filterFunctions: [\"T.tear((uint256,address[]))\"]\n").unwrap();
        assert!(!blacklist.calls("T", &tear));
        assert!(blacklist.calls("T", &reap));
        // Another contract's function of the same name isn't the one named.
        assert!(blacklist.calls("U", &tear));
        let whitelist =
            echidna_config("filterFunctions: [\"T.reap(uint256)\"]\nfilterBlacklist: false\n")
                .unwrap();
        assert!(!whitelist.calls("T", &tear));
        assert!(whitelist.calls("T", &reap));
        let medusa = |testing: &str| {
            medusa_config(&format!(
                r#"{{"fuzzing": {{"targetContracts": ["T"], "testing": {{{testing}}}}}}}"#
            ))
        };
        let excluded = medusa(r#""excludeFunctionSignatures": ["T.reap(uint256)"]"#).unwrap();
        assert!(!excluded.calls("T", &reap));
        assert!(excluded.calls("T", &tear));
        let targeted = medusa(r#""targetFunctionSignatures": ["T.reap(uint256)"]"#).unwrap();
        assert!(targeted.calls("T", &reap));
        assert!(!targeted.calls("T", &tear));
        assert!(
            medusa(
                r#""targetFunctionSignatures": ["T.reap(uint256)"],
                   "excludeFunctionSignatures": ["T.tear((uint256,address[]))"]"#
            )
            .is_err()
        );
        // Without a filter, everything is called.
        assert!(echidna_config("").unwrap().calls("T", &tear));
    }

    #[test]
    fn medusa_deploys_a_tester_not_predeployed_at_the_deployers_first_address() {
        let config = medusa_config(
            r#"{"fuzzing": {"targetContracts": ["T"], "deployerAddress": "0x30000"}}"#,
        )
        .unwrap();
        assert_eq!(config.tester, config.deployer.create(0));
    }

    #[test]
    fn medusa_fails_on_the_panics_its_config_names() {
        let codes = |config: &str| medusa_panic_codes(&serde_json::from_str(config).unwrap());
        assert_eq!(
            codes(r#"{"failOnAssertion": false, "failOnDivideByZero": true}"#),
            PanicCodes::Only([U256::from(0x12u8)].into())
        );
        let PanicCodes::Only(all) = codes(r#"{"failOnCompilerInsertedPanic": true}"#) else {
            panic!("a list of codes")
        };
        assert_eq!(all.len(), 9);
    }

    #[test]
    fn medusa_runs_one_tester() {
        let error = medusa_config(r#"{"fuzzing": {"targetContracts": ["A", "B"]}}"#).unwrap_err();
        assert!(error.contains("names 2 contracts"), "{error}");
        assert!(medusa_config("{").is_err());
    }

    #[test]
    fn amounts_are_decimal_hex_or_scientific() {
        for (text, value) in [
            ("1234", U256::from(1234u16)),
            ("0x1234", U256::from(0x1234u16)),
            (
                "1.2e18",
                U256::from(12u8) * U256::from(10u8).pow(U256::from(17u8)),
            ),
            ("1e18", ether(1)),
        ] {
            assert_eq!(amount(text, "x"), Ok(value), "{text}");
        }
        for text in ["", "1.25e1", "-1", "0xg", "1e", "1e100", "abc"] {
            assert!(amount(text, "x").is_err(), "{text}");
        }
    }

    #[test]
    fn the_tester_is_the_named_one_else_ouroboros_own_else_crytic() {
        assert_eq!(tester(Some("Mine"), true), "Mine");
        assert_eq!(tester(None, true), "OuroborosTester");
        assert_eq!(tester(None, false), "CryticTester");
    }

    #[test]
    fn the_filters_name_crytic_tester_for_an_ouroboros_tester() {
        assert_eq!(fuzzed(None), "CryticTester");
        assert_eq!(fuzzed(Some("OuroborosTester")), "CryticTester");
        assert_eq!(fuzzed(Some("Mine")), "Mine");
    }

    #[test]
    fn a_project_without_either_file_has_no_settings() {
        let dir = std::env::temp_dir().join(format!("chimera-none-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        assert_eq!(load(&dir), Ok(None));
        std::fs::write(dir.join("medusa.json"), RECON_MEDUSA).unwrap();
        let medusa = load(&dir).unwrap().unwrap();
        assert_eq!(medusa.source, Some(dir.join("medusa.json")));
        // Echidna's settings win when both are there.
        std::fs::write(dir.join("echidna.yaml"), RECON_ECHIDNA).unwrap();
        let echidna = load(&dir).unwrap().unwrap();
        assert_eq!(echidna.source, Some(dir.join("echidna.yaml")));
        std::fs::write(dir.join("echidna.yaml"), "testMode: exploration").unwrap();
        assert!(load(&dir).unwrap_err().contains("echidna.yaml"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn the_call_and_shrink_limits_and_the_seed_are_read() {
        let echidna = echidna_config("testLimit: 1e3\nshrinkLimit: 20\nseed: 7\n").unwrap();
        assert_eq!(
            (echidna.test_limit, echidna.shrink_limit, echidna.seed),
            (Some(1000), Some(20), Some(7))
        );
        let medusa = |fuzzing: &str| {
            let one = r#""targetContracts": ["CryticTester"]"#;
            let comma = if fuzzing.is_empty() { "" } else { ", " };
            medusa_config(&format!(r#"{{"fuzzing": {{{one}{comma}{fuzzing}}}}}"#))
        };
        let limits = medusa(r#""testLimit": 300, "shrinkLimit": 40"#).unwrap();
        assert_eq!(
            (limits.test_limit, limits.shrink_limit, limits.seed),
            (Some(300), Some(40), None)
        );
        // Medusa's 0 is no limit, which isn't one to run by.
        assert_eq!(medusa(r#""testLimit": 0"#).unwrap().test_limit, None);
        assert_eq!(medusa("").unwrap().test_limit, None);
        assert!(
            medusa(r#""testLimit": -1"#)
                .unwrap_err()
                .contains("`testLimit` isn't a whole number")
        );
    }

    /// The settings the fuzzer doesn't follow are harmless at Echidna's defaults, and so are
    /// those that change no verdict at any value.
    #[test]
    fn echidna_settings_at_their_default_are_accepted() {
        let text = "seqLen: 1\npropMaxGas: 12500000\ntestMaxGas: 1.25e7\nmaxGasprice: 0\npsender: \"0x10000\"\ncodeSize: 0xffffffff\ndeployBytecodes: []\nallContracts: false\nmulti-abi: false\ntestDestruction: false\nallowFFI: false\nstopOnFail: false\nrpcUrl: null\ncoverage: true\ncorpusDir: corpus\nworkers: 8\ndictFreq: 0.9\nsolcArgs: --optimize\n";
        assert_eq!(
            echidna_config(text).unwrap(),
            Chimera {
                seq_len: Some(1),
                ..Chimera::default()
            }
        );
    }

    /// Medusa calls a property from its first sender, has no `revert_` properties, and leaves
    /// out a function its prefix names that isn't one.
    #[test]
    fn medusa_calls_a_property_from_its_first_sender() {
        let config = medusa_config(
            r#"{"fuzzing": {"targetContracts": ["CryticTester"], "senderAddresses": ["0x50000", "0x10000"]}}"#,
        )
        .unwrap();
        assert_eq!(
            config.property_sender,
            address!("0x0000000000000000000000000000000000050000")
        );
        assert_eq!(config.revert_prefixes, [] as [String; 0]);
        assert!(!config.strict_properties);
    }

    /// Echidna's `seqLen` and Medusa's `callSequenceLength`, each above 0 as both require.
    #[test]
    fn the_sequence_length_is_read() {
        assert_eq!(echidna_config("seqLen: 2\n").unwrap().seq_len, Some(2));
        assert_eq!(echidna_config("").unwrap().seq_len, None);
        let medusa = |length: &str| {
            medusa_config(&format!(
                r#"{{"fuzzing": {{"targetContracts": ["CryticTester"]{length}}}}}"#
            ))
        };
        assert_eq!(
            medusa(r#", "callSequenceLength": 3"#).unwrap().seq_len,
            Some(3)
        );
        assert_eq!(medusa("").unwrap().seq_len, None);
        assert_eq!(
            medusa(r#", "callSequenceLength": 0"#).unwrap_err(),
            "`callSequenceLength` isn't a count above 0"
        );
    }

    /// Echidna links `solcLibs` at 0xff on, in their order, and deploys them there first;
    /// `--compile-autolink` leaves their places to [`Chimera::link`].
    #[test]
    fn solc_libs_are_placed_from_0xff_and_autolink_is_read() {
        let config = echidna_config(
            "solcLibs: [\"src/L.sol:Beta\", \"Alpha\"]\ncryticArgs: [\"--compile-autolink\"]\n",
        )
        .unwrap();
        let beta = address!("0x00000000000000000000000000000000000000ff");
        let alpha = address!("0x0000000000000000000000000000000000000100");
        assert_eq!(
            config.libraries,
            [(String::from("Beta"), beta), (String::from("Alpha"), alpha)]
        );
        assert_eq!(
            config.library_deployments,
            [
                (beta, String::from("src/L.sol:Beta")),
                (alpha, String::from("Alpha"))
            ]
        );
        assert!(config.autolink);
        assert!(!echidna_config("").unwrap().autolink);
        assert!(
            echidna_config("solcLibs: 3")
                .unwrap_err()
                .contains("solcLibs")
        );
    }

    /// Echidna deploys at its `initialTimestamp` and `initialBlockNumber`, Medusa in the
    /// first block after its genesis, which is forge's.
    #[test]
    fn echidna_starts_in_byzantiums_block_and_medusa_in_forges() {
        assert_eq!(echidna_config("").unwrap().start, StartBlock::ECHIDNA);
        let medusa = medusa_config(r#"{"fuzzing": {"targetContracts": ["CryticTester"]}}"#);
        assert_eq!(medusa.unwrap().start, StartBlock::FORGE);
        assert_eq!(
            (StartBlock::ECHIDNA.timestamp, StartBlock::ECHIDNA.number),
            (U256::from(1_524_785_992u64), U256::from(4_370_000u64))
        );
    }
}
