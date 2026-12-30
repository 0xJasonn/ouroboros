//! What a test contract's invariant run is made of, whichever engine runs it: which
//! functions are properties and which are targets, the forge filters its getters give, the
//! senders, and the target contracts. The symbolic search (`runner/invariant.rs`) takes
//! these as they are, and only turns them into constraints of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::LazyLock;

use alloy_dyn_abi::{DynSolValue, FunctionExt};
use alloy_json_abi::{Function, JsonAbi, Param, StateMutability};
use alloy_primitives::{Address, U256, address};
use ouroboros_evm::abi::{ArgValue, Type};
use ouroboros_evm::forge_env::{CHEATCODES, CONSOLE, CREATE2_DEPLOYER, SVM, TEST_CONTRACT};
use ouroboros_evm::precompiles;

use crate::abi::real_selector;
use crate::artifacts::{Artifact, Index};
use crate::chimera::Chimera;
use crate::replay;
use crate::runner::Options;

/// Whether `function` is an invariant, by forge's names or Recon's `property`. A `property`
/// function that takes parameters is a handler instead, as Recon writes properties that
/// check what the fuzzer passes them.
pub(crate) fn is_invariant(function: &Function) -> bool {
    let name = function.name.as_str();
    ["invariant", "statefulFuzz"]
        .iter()
        .any(|prefix| name.starts_with(prefix))
        || (name.starts_with("property") && function.inputs.is_empty())
}

/// Whether `function` is an objective a fuzz campaign maximizes: an `optimize…` function, or
/// an invariant as forge's optimization mode takes them, with no arguments and one `int256`
/// returned.
pub(crate) fn is_objective(function: &Function) -> bool {
    (function.name.starts_with("optimize") || is_invariant(function)) && returns_value(function)
}

/// Whether `function` takes nothing and returns one `int256`.
fn returns_value(function: &Function) -> bool {
    function.inputs.is_empty() && matches!(&function.outputs[..], [output] if output.ty == "int256")
}

/// A Chimera tester's objectives: its functions named with one of the settings' objective
/// prefixes that take no arguments and return one `int256`, as Echidna's optimization mode
/// and Medusa's optimization testing take them.
pub(crate) fn chimera_objectives<'a>(
    artifact: &'a Artifact,
    chimera: &Chimera,
) -> Vec<&'a Function> {
    artifact
        .abi
        .functions()
        .filter(|function| {
            returns_value(function)
                && chimera
                    .objective_prefixes
                    .iter()
                    .any(|prefix| function.name.starts_with(prefix.as_str()))
        })
        .collect()
}

/// A Chimera tester's target functions: its own functions but for `setup` and `IS_TEST`, those with
/// a prefix the settings exclude, those their function filter leaves out and, unless they say
/// otherwise, view and pure ones, as Echidna and Medusa call them in assertion mode. Its
/// `invariant_` and `property_` functions are targets too, as Recon writes them: assertions
/// the fuzzer calls between other calls, not checks after every call.
pub(crate) fn chimera_targets<'a>(artifact: &'a Artifact, chimera: &Chimera) -> Vec<&'a Function> {
    artifact
        .abi
        .functions()
        .filter(|function| {
            let name = function.name.as_str();
            name != "setup"
                && name != "IS_TEST"
                && !chimera
                    .excluded_prefixes
                    .iter()
                    .any(|prefix| name.starts_with(prefix.as_str()))
                && (chimera.view_targets || mutable(function))
                && chimera.calls(&chimera.fuzzed, function)
        })
        .collect()
}

/// A Chimera tester's properties, each with the goal its name sets: its functions named with
/// one of the settings' property prefixes that take no arguments and return one `bool`, as
/// Echidna's `mkTests` and Medusa's `IsPropertyTest` take them. Under
/// [`Chimera::strict_properties`] one that doesn't is an error, as is a run with property
/// prefixes and no property.
pub(crate) fn chimera_properties<'a>(
    artifact: &'a Artifact,
    chimera: &Chimera,
) -> Result<Vec<(&'a Function, replay::Goal)>, String> {
    let named = |prefixes: &[String], name: &str| {
        prefixes
            .iter()
            .any(|prefix| name.starts_with(prefix.as_str()))
    };
    let mut properties = Vec::new();
    for function in artifact.abi.functions() {
        let name = function.name.as_str();
        if !named(&chimera.property_prefixes, name) {
            continue;
        }
        let returns_bool = matches!(&function.outputs[..], [output] if output.ty == "bool");
        if !function.inputs.is_empty() || !returns_bool {
            if chimera.strict_properties {
                return Err(format!(
                    "property `{}` must take no arguments and return a bool",
                    function.signature()
                ));
            }
            continue;
        }
        let goal = if named(&chimera.revert_prefixes, name) {
            replay::Goal::Revert
        } else {
            replay::Goal::True
        };
        properties.push((function, goal));
    }
    if let [prefix, ..] = &chimera.property_prefixes[..]
        && chimera.strict_properties
        && properties.is_empty()
    {
        return Err(format!(
            "property mode, but `{}` has no function named `{prefix}…`",
            artifact.name
        ));
    }
    Ok(properties)
}

/// The filters a Chimera tester's run takes from the settings rather than from getters:
/// the tester's own target functions, called from the configured senders.
pub(crate) fn chimera_filters(artifact: &Artifact, chimera: &Chimera) -> Filters {
    let selectors = chimera_targets(artifact, chimera)
        .iter()
        .map(|function| function.selector().0)
        .collect();
    Filters {
        contracts: vec![TEST_CONTRACT],
        senders: chimera.senders.clone(),
        selectors: vec![(TEST_CONTRACT, selectors)],
        tester_of_views: true,
        ..Filters::default()
    }
}

/// Whether forge never fuzzes `function` on the test contract, nor `executeFromHere` on a
/// handler: its tests, fixtures and setup hooks, nor, here, its objectives. `check*` and `prove*` are reserved too,
/// since they are tests here.
pub(crate) fn is_reserved(function: &Function) -> bool {
    let name = function.name.as_str();
    [
        "test",
        "invariant",
        "statefulFuzz",
        "property",
        "table",
        "fixture",
        "check",
        "prove",
    ]
    .iter()
    .any(|prefix| name.starts_with(prefix))
        || is_objective(function)
        || ["setUp", "beforeTestSetup", "afterInvariant"].contains(&name)
}

/// `FuzzSelector`s: addresses with the selectors to target or exclude on each.
type Selectors = Vec<(Address, Vec<[u8; 4]>)>;

/// What the test contract's target and exclude getters return, each empty if it has none.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Filters {
    contracts: Vec<Address>,
    excluded_contracts: Vec<Address>,
    senders: Vec<Address>,
    excluded_senders: Vec<Address>,
    selectors: Selectors,
    excluded_selectors: Selectors,
    /// The test contract and the addresses `setUp` labelled, such as `makeAddr`'s: senders
    /// beside [`DEFAULT_SENDERS`] when the test names none.
    named: Vec<Address>,
    /// Whether the test contract is a target even if all its functions are view or pure, as
    /// Echidna and Medusa call a Chimera tester's; forge leaves such a contract out.
    tester_of_views: bool,
}

impl Filters {
    /// The test contract and the addresses `setUp` labelled.
    pub(crate) fn named(&self) -> &[Address] {
        &self.named
    }
}

/// The world a run reads its targets from once `setUp()` has run, whichever engine holds it.
pub(crate) trait Views {
    /// What the test contract's view function `name` returns, called from forge's sender
    /// with `selector` alone as its calldata, or why it returns nothing to decode.
    fn call(&mut self, name: &str, selector: [u8; 4]) -> Result<Vec<u8>, String>;

    /// The addresses `vm.label` named, such as `makeAddr`'s.
    fn labels(&self) -> Vec<Address>;
}

/// Calls the test contract's getter `name`, which must return one concrete value; `None`
/// if the contract has no such function.
fn getter(
    views: &mut impl Views,
    artifact: &Artifact,
    name: &str,
) -> Result<Option<DynSolValue>, String> {
    let Some(function) = artifact
        .abi
        .function(name)
        .and_then(|overloads| overloads.first())
    else {
        return Ok(None);
    };
    let bytes = views.call(name, function.selector().0)?;
    let mut values = function
        .abi_decode_output(&bytes)
        .map_err(|error| format!("{name}() returns data that doesn't decode: {error}"))?;
    Ok(values.pop())
}

fn addresses(name: &str, value: Option<DynSolValue>) -> Result<Vec<Address>, String> {
    let Some(value) = value else {
        return Ok(Vec::new());
    };
    value
        .as_array()
        .ok_or_else(|| format!("{name}() doesn't return address[]"))?
        .iter()
        .map(|item| {
            item.as_address()
                .ok_or_else(|| format!("{name}() doesn't return address[]"))
        })
        .collect()
}

/// A `FuzzSelector[]`: `(address addr, bytes4[] selectors)[]`.
fn selectors(name: &str, value: Option<DynSolValue>) -> Result<Selectors, String> {
    let Some(value) = value else {
        return Ok(Vec::new());
    };
    let wrong = || format!("{name}() doesn't return (address,bytes4[])[]");
    value
        .as_array()
        .ok_or_else(wrong)?
        .iter()
        .map(|item| {
            let [DynSolValue::Address(address), DynSolValue::Array(list)] =
                item.as_tuple().ok_or_else(wrong)?
            else {
                return Err(wrong());
            };
            let list = list
                .iter()
                .map(|selector| match selector {
                    DynSolValue::FixedBytes(word, 4) => {
                        word.first_chunk::<4>().copied().ok_or_else(wrong)
                    }
                    DynSolValue::Bool(_)
                    | DynSolValue::Int(..)
                    | DynSolValue::Uint(..)
                    | DynSolValue::FixedBytes(..)
                    | DynSolValue::Address(_)
                    | DynSolValue::Function(_)
                    | DynSolValue::Bytes(_)
                    | DynSolValue::String(_)
                    | DynSolValue::Array(_)
                    | DynSolValue::FixedArray(_)
                    | DynSolValue::Tuple(_) => Err(wrong()),
                })
                .collect::<Result<_, _>>()?;
            Ok((*address, list))
        })
        .collect()
}

/// The filters the test contract's getters give.
pub(crate) fn read_filters(views: &mut impl Views, artifact: &Artifact) -> Result<Filters, String> {
    for name in [
        "targetInterfaces",
        "targetArtifacts",
        "targetArtifactSelectors",
        "excludeArtifacts",
    ] {
        let value = getter(views, artifact, name)?;
        if value
            .as_ref()
            .and_then(DynSolValue::as_array)
            .is_some_and(|list| !list.is_empty())
        {
            return Err(format!("{name}() isn't supported"));
        }
    }
    let labels = views.labels();
    let mut get = |name: &str| getter(views, artifact, name);
    let filters = Filters {
        contracts: addresses("targetContracts", get("targetContracts")?)?,
        excluded_contracts: addresses("excludeContracts", get("excludeContracts")?)?,
        senders: addresses("targetSenders", get("targetSenders")?)?,
        excluded_senders: addresses("excludeSenders", get("excludeSenders")?)?,
        selectors: selectors("targetSelectors", get("targetSelectors")?)?,
        excluded_selectors: selectors("excludeSelectors", get("excludeSelectors")?)?,
        named: std::iter::once(TEST_CONTRACT)
            .chain(labels)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        tester_of_views: false,
    };
    if sender_pool(&filters).is_empty() {
        return Err(String::from("excludeSenders() rules out every sender"));
    }
    Ok(filters)
}

/// The senders when the test names none: Echidna's and Medusa's, with the named actors of
/// [`Filters::named`]. forge's fuzzer then sends from any address, often one it read from
/// the state, such as an owner `makeAddr` made; these are the ones a counterexample can
/// name as a sender someone can act as.
pub(crate) const DEFAULT_SENDERS: [Address; 3] = [
    address!("0x0000000000000000000000000000000000010000"),
    address!("0x0000000000000000000000000000000000020000"),
    address!("0x0000000000000000000000000000000000030000"),
];

/// The senders a sequence's calls come from: `targetSenders()` less `excludeSenders()`,
/// address 0, the cheat and console addresses, the CREATE2 deployer and the precompiles, as
/// forge leaves those out. If that leaves none, [`DEFAULT_SENDERS`] and the named actors less
/// the same, as forge then picks senders of its own.
pub(crate) fn sender_pool(filters: &Filters) -> Vec<Address> {
    let targets = allowed_senders(filters, &filters.senders);
    if targets.is_empty() {
        let defaults: Vec<Address> = DEFAULT_SENDERS
            .iter()
            .chain(
                filters
                    .named
                    .iter()
                    .filter(|named| !DEFAULT_SENDERS.contains(named)),
            )
            .copied()
            .collect();
        allowed_senders(filters, &defaults)
    } else {
        targets
    }
}

/// Whether the senders are the defaults: the test names none `excludeSenders()` leaves.
pub(crate) fn default_senders(filters: &Filters) -> bool {
    allowed_senders(filters, &filters.senders).is_empty()
}

/// `senders` less `excludeSenders()` and the addresses forge never sends from.
fn allowed_senders(filters: &Filters, senders: &[Address]) -> Vec<Address> {
    let mut excluded = filters.excluded_senders.clone();
    excluded.extend([Address::ZERO, CHEATCODES, CONSOLE, CREATE2_DEPLOYER]);
    excluded.extend(precompiles());
    senders
        .iter()
        .copied()
        .filter(|address| !excluded.contains(address))
        .collect()
}

/// The raw call a target [`has_raw`] picks is sent: any
/// calldata up to [`RAW_MAX`] bytes, whose first 4, if it has them, are none of the target's
/// selectors. It is called with one `bytes` argument, sent as the calldata itself: no selector,
/// no encoding. Its name is a Solidity keyword, so no function of a contract has it.
///
/// A target's function with a dynamic input also gets a raw call that keeps its selector
/// ([`Target::tail_of`]): the bytes after the selector are free, so the solver can send
/// encodings Solidity never writes, such as an offset that points past a gap.
pub(crate) static RAW: LazyLock<Function> = LazyLock::new(|| Function {
    name: String::from("fallback"),
    inputs: vec![Param {
        ty: String::from("bytes"),
        name: String::from("data"),
        components: Vec::new(),
        internal_type: None,
    }],
    outputs: Vec::new(),
    state_mutability: StateMutability::Payable,
});

/// The most bytes a raw call sends: a selector and 1024 bytes, the most halmos and forge
/// give a fallback.
pub(crate) const RAW_MAX: usize = 1028;

/// Whether `function` is [`RAW`].
pub(crate) fn is_raw(function: &Function) -> bool {
    function.name == RAW.name && function.inputs == RAW.inputs
}

/// How a [`RAW`] call with `calldata` is shown: `receive()` when it is empty, a function's
/// raw call `name(raw 0x…)` with the bytes after its selector, else `fallback(0x…)`.
pub(crate) fn raw_shown<'a>(
    calldata: &[u8],
    tail_of: Option<&'a Function>,
) -> (&'a str, Vec<String>) {
    if let Some(function) = tail_of {
        let tail = calldata.get(4..).unwrap_or_default();
        (
            function.name.as_str(),
            vec![format!("raw 0x{}", alloy_primitives::hex::encode(tail))],
        )
    } else if calldata.is_empty() {
        ("receive", Vec::new())
    } else {
        (
            "fallback",
            vec![format!("0x{}", alloy_primitives::hex::encode(calldata))],
        )
    }
}

/// The calldata a [`RAW`] call with `args`, its one `bytes` argument, sends: those bytes,
/// after the selector of the function it is a raw call of, if any.
pub(crate) fn raw_calldata(args: &[ArgValue<U256>], tail_of: Option<&Function>) -> Vec<u8> {
    let mut calldata: Vec<u8> = tail_of.map(real_selector).map_or_default(Vec::from);
    let [ArgValue::Bytes { chunks, .. }] = args else {
        return calldata;
    };
    calldata.extend(chunks.iter().flat_map(|&(value, size)| {
        value
            .to_be_bytes::<32>()
            .get(32 - size..)
            .unwrap_or_default()
            .to_vec()
    }));
    calldata
}

/// Whether `function` takes a dynamic input, whose offsets and lengths a raw call that keeps
/// its selector can set to values Solidity's encoder never writes.
pub(crate) fn has_dynamic_input(function: &Function) -> bool {
    function
        .inputs
        .iter()
        .any(|input| Type::of(input).is_ok_and(|ty| dynamic(&ty)))
}

/// Whether a value of `ty` is encoded in the tail, with an offset in the head.
fn dynamic(ty: &Type) -> bool {
    match ty {
        Type::Scalar(_) => false,
        Type::Bytes { .. } | Type::Array { length: None, .. } => true,
        Type::Array {
            element,
            length: Some(_),
        } => dynamic(element),
        Type::Tuple(members) => members.iter().any(|(_, member)| dynamic(member)),
    }
}

/// Whether a contract with `abi` from `source` gets a [`RAW`] call: only one known by its
/// address and code (`--target`, or code no artifact matches), whose ABI declares a fallback
/// or `receive` or was recovered from bytecode, which never shows either. A project's own
/// contracts are called as forge calls them, by their functions: forge never calls a
/// fallback or `receive`, which in a test project is mostly a callback, such as one that
/// runs `executeFromHere`.
pub(crate) fn has_raw(source: &str, abi: &JsonAbi) -> bool {
    source == crate::runner::TARGET_SOURCE
        && (abi.fallback.is_some()
            || abi.receive.is_some()
            || abi
                .functions()
                .all(|function| function.name.starts_with(crate::bytecode::RECOVERED)))
}

pub(crate) fn mutable(function: &Function) -> bool {
    !matches!(
        function.state_mutability,
        StateMutability::View | StateMutability::Pure
    )
}

/// A contract a sequence may call, and the selectors forge's filters target or exclude.
struct Chosen<'a> {
    artifact: &'a Artifact,
    targeted: Vec<[u8; 4]>,
    excluded: Vec<[u8; 4]>,
}

impl<'a> Chosen<'a> {
    fn new(artifact: &'a Artifact) -> Self {
        Self {
            artifact,
            targeted: Vec::new(),
            excluded: Vec::new(),
        }
    }

    fn add(
        &mut self,
        address: Address,
        selectors: &[[u8; 4]],
        exclude: bool,
    ) -> Result<(), String> {
        for selector in selectors {
            if !self
                .artifact
                .abi
                .functions()
                .any(|function| real_selector(function) == *selector)
            {
                return Err(format!(
                    "{} at {address} has no function with selector 0x{}",
                    self.artifact.name,
                    alloy_primitives::hex::encode(selector)
                ));
            }
            if exclude {
                self.excluded.push(*selector);
            } else {
                self.targeted.push(*selector);
            }
        }
        Ok(())
    }

    /// The functions forge fuzzes: the targeted ones, or else every one that isn't view
    /// or pure, but for the excluded ones; then [`RAW`], unless selectors are targeted. Each
    /// comes with the function it is a raw call of: for a contract known by its address and
    /// code, every function picked that takes a dynamic input gets one, after itself.
    fn functions(self) -> impl Iterator<Item = (&'a Function, Option<&'a Function>)> {
        let Self {
            artifact,
            targeted,
            excluded,
        } = self;
        let known_by_code = artifact.source == crate::runner::TARGET_SOURCE;
        let raw = (targeted.is_empty() && has_raw(&artifact.source, &artifact.abi))
            .then_some((&*RAW, None));
        artifact
            .abi
            .functions()
            .filter(move |function| {
                let selector = real_selector(function);
                let picked = if targeted.is_empty() {
                    mutable(function)
                } else {
                    targeted.contains(&selector)
                };
                picked && !excluded.contains(&selector)
            })
            .flat_map(move |function| {
                let tail = (known_by_code && has_dynamic_input(function))
                    .then_some((&*RAW, Some(function)));
                std::iter::once((function, None)).chain(tail)
            })
            .chain(raw)
    }
}

/// A function a transaction calls, at the address of a contract that has it.
pub(crate) struct Target<'a> {
    pub(crate) address: Address,
    pub(crate) contract: &'a str,
    pub(crate) function: &'a Function,
    /// The contract's ABI, whose selectors a [`RAW`] call's calldata avoids.
    pub(crate) abi: &'a JsonAbi,
    /// For a [`RAW`] call that keeps a function's selector: that function.
    pub(crate) tail_of: Option<&'a Function>,
}

impl Target<'_> {
    /// `Contract.function`, by the name of the function a raw call keeps the selector of.
    pub(crate) fn name(&self) -> String {
        let function = self.tail_of.unwrap_or(self.function);
        format!("{}.{}", self.contract, function.name)
    }
}

/// The targets among `accounts`, each an address and its code, by forge's rules: the contracts deployed since genesis that
/// have an artifact and a function that isn't view or pure, all of them or those
/// `targetContracts()` names, but for the test contract unless named, the cheat and console
/// addresses and `excludeContracts()`; then the contracts `targetSelectors()` and
/// `excludeSelectors()` name.
pub(crate) fn targets<'a, 's>(
    accounts: impl IntoIterator<Item = (Address, &'s [u8])>,
    at_symbolic_address: impl Fn(Address) -> bool,
    filters: &Filters,
    index: &'a Index,
    in_genesis: &BTreeSet<Address>,
) -> Result<Vec<Target<'a>>, String> {
    let deployed: BTreeMap<Address, &'a Artifact> = accounts
        .into_iter()
        .filter(|(address, code)| !code.is_empty() && !in_genesis.contains(address))
        .filter_map(|(address, code)| {
            let found: Vec<&Artifact> = index.deployed_as(code).collect();
            match found[..] {
                [first, ref rest @ ..] if rest.iter().all(|other| other.abi == first.abi) => {
                    Some((address, first))
                }
                [..] => None,
            }
        })
        .filter(|(address, artifact)| {
            artifact.abi.functions().any(mutable)
                || has_raw(&artifact.source, &artifact.abi)
                || (filters.tester_of_views && *address == TEST_CONTRACT)
        })
        .collect();
    let mut chosen: BTreeMap<Address, Chosen<'a>> = deployed
        .iter()
        .filter(|&(&address, _)| {
            if address == TEST_CONTRACT {
                return filters.contracts.contains(&address);
            }
            address != CHEATCODES
                && address != CONSOLE
                && (filters.contracts.is_empty() || filters.contracts.contains(&address))
                && !filters.excluded_contracts.contains(&address)
        })
        .map(|(&address, &artifact)| (address, Chosen::new(artifact)))
        .collect();
    // A target is called at its address, which for these isn't known, and the replay
    // needs it.
    if let Some((_, target)) = chosen
        .iter()
        .find(|&(&address, _)| at_symbolic_address(address))
    {
        return Err(format!(
            "a target {} was created at a symbolic address, which can't be called as a target",
            target.artifact.name
        ));
    }
    let mut test_selectors = (Vec::new(), Vec::new());
    for (list, exclude, getter) in [
        (&filters.selectors, false, "targetSelectors"),
        (&filters.excluded_selectors, true, "excludeSelectors"),
    ] {
        for (address, selectors) in list {
            if *address == TEST_CONTRACT {
                let kept = if exclude {
                    &mut test_selectors.1
                } else {
                    &mut test_selectors.0
                };
                kept.clone_from(selectors);
            }
            if selectors.is_empty() {
                continue;
            }
            let contract = match chosen.entry(*address) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let artifact = deployed.get(address).ok_or_else(|| {
                        format!(
                            "[{getter}] address does not have an associated contract: {address}"
                        )
                    })?;
                    entry.insert(Chosen::new(artifact))
                }
            };
            contract.add(*address, selectors, exclude)?;
        }
    }
    if test_selectors.0.is_empty()
        && let Some(test) = chosen.get_mut(&TEST_CONTRACT)
    {
        let selectors: Vec<[u8; 4]> = test
            .artifact
            .abi
            .functions()
            .filter(|function| mutable(function) && !is_reserved(function))
            .map(|function| function.selector().0)
            .filter(|selector| !test_selectors.1.contains(selector))
            .collect();
        test.add(TEST_CONTRACT, &selectors, false)?;
    }
    if chosen.is_empty() {
        return Err(String::from("No contracts to fuzz."));
    }
    let targets: Vec<Target<'a>> = chosen
        .into_iter()
        .flat_map(|(address, contract)| {
            let name = contract.artifact.name.as_str();
            let abi = &contract.artifact.abi;
            contract.functions().map(move |(function, tail_of)| Target {
                address,
                contract: name,
                function,
                abi,
                tail_of,
            })
        })
        .collect();
    if targets.is_empty() {
        return Err(String::from("No functions to fuzz."));
    }
    Ok(targets)
}

/// Where address arguments come from, as Echidna and Medusa draw them from the accounts
/// a run knows: the senders, the test contract, address 0, every account with code but the
/// cheat, console, svm and CREATE2-deployer addresses, the precompiles and the addresses
/// `vm.label` named, such as `makeAddr`'s. One fresh address, unequal to every account that
/// exists and every address above, stands for all the others; an unconstrained address
/// would stand for nothing more, and splits each call that uses it over every account.
pub(crate) struct AddressPool {
    pub(crate) members: BTreeSet<Address>,
    /// What a fresh address is unequal to: the members, every account and the excluded.
    pub(crate) known: BTreeSet<Address>,
}

impl AddressPool {
    /// The pool where `accounts` exist, in address order with whether each has code.
    pub(crate) fn new(
        senders: &[Address],
        accounts: impl IntoIterator<Item = (Address, bool)>,
        labels: impl IntoIterator<Item = Address>,
    ) -> Self {
        let excluded = [CHEATCODES, CONSOLE, SVM, CREATE2_DEPLOYER];
        let mut members: BTreeSet<Address> = senders.iter().copied().collect();
        members.extend([TEST_CONTRACT, Address::ZERO]);
        members.extend(precompiles());
        members.extend(labels);
        let mut known = BTreeSet::new();
        for (address, has_code) in accounts {
            known.insert(address);
            if has_code {
                members.insert(address);
            }
        }
        members.retain(|address| !excluded.contains(address));
        known.extend(excluded);
        known.extend(members.iter().copied());
        Self { members, known }
    }
}

/// One call of a sequence as a counterexample shows it, as Medusa shows one:
/// `Contract.function(args) sender=0x10000`, then `value=v`, `time=+N`, `block=+M` and
/// `reverted` only when they apply.
pub(crate) fn call_line(
    call: &replay::Call,
    contract: &str,
    function: &str,
    args: &[String],
) -> String {
    let mut line = format!(
        "{contract}.{function}({}) sender={}",
        args.join(", "),
        ouroboros_evm::abi::show_address(call.sender)
    );
    if !call.value.is_zero() {
        let _ = write!(line, " value={}", call.value);
    }
    let (time, blocks) = call.delay;
    if !time.is_zero() {
        let _ = write!(line, " time=+{time}");
    }
    if !blocks.is_zero() {
        let _ = write!(line, " block=+{blocks}");
    }
    if call.reverts {
        line.push_str(" reverted");
    }
    line
}

/// The calls an invariant run makes from setUp's state: each target function at its address,
/// as `Contract.signature`, the senders, and the named addresses (the test contract and what
/// setUp labelled), which join the pool address arguments come from. Both engines take them
/// from the same rules, so they must agree on a contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub targets: Vec<(Address, String)>,
    pub senders: Vec<Address>,
    pub named: Vec<Address>,
}

impl Plan {
    pub(crate) fn new(targets: &[Target<'_>], filters: &Filters) -> Self {
        Self {
            targets: targets
                .iter()
                .map(|target| {
                    let signature = match target.tail_of {
                        Some(function) => {
                            format!("{}.{} raw", target.contract, function.signature())
                        }
                        None => format!("{}.{}", target.contract, target.function.signature()),
                    };
                    (target.address, signature)
                })
                .collect(),
            senders: sender_pool(filters),
            named: filters.named.clone(),
        }
    }
}

/// The addresses `targetContracts()` and `targetSelectors()` name, each once. On a fork, one
/// that setUp never touched is no account of its state yet, and is fetched to be a target.
pub(crate) fn named_targets(filters: &Filters) -> BTreeSet<Address> {
    filters
        .contracts
        .iter()
        .copied()
        .chain(filters.selectors.iter().map(|(address, _)| *address))
        .collect()
}

/// `index` with an artifact for each contract `targetContracts()` or `targetSelectors()`
/// names whose code among `accounts` no artifact matches; `None` when there is none. Only
/// named contracts: as in forge, code with no artifact isn't a target unless the test names
/// it. A contract is named by its address, as `--target` names one. On a fork its ABI is the
/// one `--target` takes, by [`crate::runner::fork_abi`]: a proxy's is its implementation's.
/// Without a fork it is recovered from the bytecode (see [`crate::bytecode`]). `Err` when
/// the fork can't be read.
pub(crate) fn recovered<'s>(
    index: &Index,
    accounts: impl IntoIterator<Item = (Address, &'s [u8])>,
    filters: &Filters,
    options: &Options,
) -> Result<Option<Index>, String> {
    let mut made: Vec<Artifact> = Vec::new();
    for (address, code) in accounts {
        if code.is_empty()
            || !(filters.contracts.contains(&address)
                || filters.selectors.iter().any(|(named, _)| *named == address))
            || index.deployed_as(code).next().is_some()
            || made
                .iter()
                .any(|artifact| artifact.deployed.as_deref() == Some(code))
        {
            continue;
        }
        let abi = match options.fork.as_deref() {
            Some(fork) => crate::runner::fork_abi(fork, address, code, options)?,
            None => crate::bytecode::recover(code),
        };
        // Even with no function recovered: it gets a raw call.
        made.push(crate::runner::target_artifact(
            address.to_string(),
            code.to_vec(),
            abi,
        ));
    }
    Ok((!made.is_empty()).then(|| index.with_artifacts(made)))
}
