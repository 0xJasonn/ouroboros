//! The words a campaign's draws favour (`fuzzer-tasks.md` 5.1): the values its storage holds
//! where the campaign starts, and the constants the code of the contracts deployed there can
//! reach ([`crate::reach`]), each with its neighbours as Echidna expands Slither's constants
//! (`makeNumAbiValues`: n-3 to n+3 and -n-3 to -n+3). The bytecode's `PUSH` constants are
//! left out: selectors and masks outnumber the literals, and on the fixture they found a
//! strict subset of the failures (`fuzzer-tasks.md` 5.1).
//!
//! As the campaign runs it adds what calls show, as Echidna does after each sequence
//! (`returnValues` and `extractEventValues`) and Foundry does typed: the values a target
//! call returns, and those of each event it emits that some contract of the project
//! declares, indexed ones too, each by its ABI type. Integers go to the words, at most
//! [`MAX_SEEN`] of them, since each word added makes every other one rarer; addresses,
//! `bytesN`, `bytes` and `string` values to pools of their own kind, each with its own
//! budget ([`input::MAX_LEARNED`]), so no kind crowds out another. Echidna adds them without
//! bound. The structs among them, and those setUp's events show, go to [`Domain::tuples`]
//! whole.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use alloy_dyn_abi::{DynSolEvent, DynSolType, DynSolValue, Specifier};
use alloy_json_abi::Function;
use alloy_primitives::{B256, U256};
use ouroboros_concrete::input::{self, Domain, Rng};
use ouroboros_concrete::{Log, World};
use ouroboros_evm::abi::{ArgValue, Scalar, Type};
use ouroboros_evm::{Blocks, EntryKind, Program, dispatch};

use crate::artifacts::{Index, Project};
use crate::reach::{self, Constants};

/// Every value in the storage of an account in `world`, and every constant the artifacts in
/// `index` deployed there can reach with its neighbours, as `words`; their strings, and
/// calls to the functions of code no artifact describes ([`calls_to`]), as `strings`. Each
/// sorted, each once. A project's sources Solar parses but can't analyse give
/// their literals instead, and its diagnostics in `literals_only`. `Err` if Solar can't parse
/// them.
pub(crate) fn constants(world: &World, index: &Index) -> Result<Constants, String> {
    let (mut words, mut strings) = (BTreeSet::new(), BTreeSet::new());
    let mut unanalysed = Vec::new();
    // By project, in the order the accounts first deploy one, each deployed contract once.
    let mut deployed: Vec<(&Arc<Project>, Contracts<'_>)> = Vec::new();
    for account in world.accounts.values() {
        words.extend(account.storage.iter().map(|(_, &value)| value));
        if index.deployed_as(account.code.bytes()).next().is_none() {
            calls_to(account.code.bytes(), world, &mut strings);
        }
        for artifact in index.deployed_as(account.code.bytes()) {
            let at = deployed
                .iter()
                .position(|(project, _)| Arc::ptr_eq(project, &artifact.project))
                .unwrap_or_else(|| {
                    deployed.push((&artifact.project, BTreeSet::new()));
                    deployed.len() - 1
                });
            if let Some((_, contracts)) = deployed.get_mut(at) {
                contracts.insert((&artifact.source, &artifact.name));
            }
        }
    }
    for (project, contracts) in deployed {
        let contracts: Vec<(&str, &str)> = contracts.into_iter().collect();
        let constants = reach::constants(project, &contracts)?;
        for number in constants.words {
            near(number, &mut words);
        }
        strings.extend(constants.strings);
        unanalysed.extend(constants.literals_only);
    }
    Ok(Constants {
        words: words.into_iter().collect(),
        strings: strings.into_iter().collect(),
        literals_only: (!unanalysed.is_empty()).then(|| unanalysed.join("\n")),
    })
}

/// Calldata for each function `code`'s dispatcher hands calls to: the selector alone, then
/// with a zero word, then with each account of `world` as an address argument. Code no
/// artifact describes, as a fork's or code etched, has no ABI to target, but a target that
/// forwards `bytes` to it reaches its functions through these.
fn calls_to(code: &[u8], world: &World, calls: &mut BTreeSet<Vec<u8>>) {
    let program = Program::decode(code);
    let blocks = Blocks::new(&program);
    for entry in dispatch(&program, &blocks).entries {
        let EntryKind::Function(selector) = entry.kind else {
            continue;
        };
        let selector = selector.to_be_bytes();
        calls.insert(selector.to_vec());
        calls.insert([&selector[..], &[0; 32]].concat());
        for address in world.accounts.keys() {
            calls.insert(
                [
                    &selector[..],
                    B256::left_padding_from(address.as_slice()).as_slice(),
                ]
                .concat(),
            );
        }
    }
}

/// The most integers a campaign adds to its dictionary from what its calls return and emit:
/// its own budget, beside each other kind's [`input::MAX_LEARNED`].
pub(crate) const MAX_SEEN: usize = 256;

/// How to read what calls show: the outputs of each target function, and the project's
/// events by their first topic, resolved once for the campaign.
pub(crate) struct Seen {
    outputs: Vec<Option<DynSolType>>,
    events: BTreeMap<B256, DynSolEvent>,
}

impl Seen {
    /// Reading the outputs of `functions`, by their index, and the events of `index`'s
    /// artifacts: the first artifact's where two declare one with the same topic.
    pub(crate) fn new<'a>(functions: impl Iterator<Item = &'a Function>, index: &Index) -> Self {
        let outputs = functions
            .map(|function| {
                let types: Result<Vec<DynSolType>, _> =
                    function.outputs.iter().map(Specifier::resolve).collect();
                types.ok().map(DynSolType::Tuple)
            })
            .collect();
        let mut events = BTreeMap::new();
        for artifact in index.artifacts() {
            for event in artifact.abi.events().filter(|event| !event.anonymous) {
                if let Ok(resolved) = event.resolve() {
                    events.entry(event.selector()).or_insert(resolved);
                }
            }
        }
        Self { outputs, events }
    }

    /// Adds to `domain` what function `function` returned as `returned` and the events among
    /// `logs` show, indexed values too: each integer to its words (sorted, each once) while
    /// they are fewer than `limit`; each address, `bytesN`, `bytes` and `string` to its pool
    /// of that kind, `rng` picking what a full one drops; and the structs to its tuples.
    pub(crate) fn add(
        &self,
        domain: &mut Domain,
        limit: usize,
        (function, returned): (usize, &[u8]),
        logs: &[Log],
        rng: &mut Rng,
    ) {
        let mut values = self.values(logs);
        if let Some(Some(outputs)) = self.outputs.get(function)
            && let Ok(value) = outputs.abi_decode_sequence(returned)
        {
            values.insert(0, value);
        }
        let mut seen = Vec::new();
        for value in &values {
            leaves(value, &mut seen, domain, rng);
            structs(value, domain);
        }
        let words = &mut domain.words;
        for word in seen {
            if words.len() >= limit {
                break;
            }
            if let Err(at) = words.binary_search(&word) {
                words.insert(at, word);
            }
        }
    }

    /// Adds to `domain`'s tuples the structs the events among `logs` show: those setUp
    /// emitted, such as a market it created.
    pub(crate) fn add_structs(&self, domain: &mut Domain, logs: &[Log]) {
        for value in self.values(logs) {
            structs(&value, domain);
        }
    }

    /// The values of each event among `logs` some contract of the project declares, in
    /// order: its indexed ones (a dynamic one as the hash its topic holds), then the rest.
    fn values(&self, logs: &[Log]) -> Vec<DynSolValue> {
        let mut out = Vec::new();
        for log in logs {
            let Some(event) = log.topics.first().and_then(|topic| self.events.get(topic)) else {
                continue;
            };
            if let Ok(decoded) = event.decode_log_parts(log.topics.iter().copied(), &log.data) {
                out.extend(decoded.indexed);
                out.extend(decoded.body);
            }
        }
        out
    }
}

/// Adds each struct in `value`, nested ones too, to the tuples of `domain` of each type it
/// is a value of.
fn structs(value: &DynSolValue, domain: &mut Domain) {
    match value {
        DynSolValue::Tuple(items) => {
            if !domain.tuples.is_empty() {
                let types: Vec<Type> = domain.tuples.iter().map(|(ty, _)| ty.clone()).collect();
                for ty in &types {
                    if let Some(arg) = arg_of(value, ty) {
                        domain.add_tuple(ty, arg);
                    }
                }
            }
            for item in items {
                structs(item, domain);
            }
        }
        DynSolValue::Array(items) | DynSolValue::FixedArray(items) => {
            for item in items {
                structs(item, domain);
            }
        }
        DynSolValue::Bool(_)
        | DynSolValue::Int(..)
        | DynSolValue::Uint(..)
        | DynSolValue::FixedBytes(..)
        | DynSolValue::Address(_)
        | DynSolValue::Function(_)
        | DynSolValue::Bytes(_)
        | DynSolValue::String(_) => {}
    }
}

/// `value` as an argument of type `ty`, if it is a value of it.
pub(super) fn arg_of(value: &DynSolValue, ty: &Type) -> Option<ArgValue<U256>> {
    let scalar = |scalar: Scalar, leaf: U256| Some(ArgValue::Scalar(scalar, leaf));
    let bits = |scalar: Scalar| usize::from(scalar.width().bits());
    match (value, ty) {
        (&DynSolValue::Uint(number, size), &Type::Scalar(kind @ Scalar::Uint(_)))
            if size == bits(kind) =>
        {
            scalar(kind, number)
        }
        (&DynSolValue::Int(number, size), &Type::Scalar(kind @ Scalar::Int(width)))
            if size == bits(kind) =>
        {
            scalar(kind, number.into_raw() & width.mask())
        }
        (&DynSolValue::Address(address), &Type::Scalar(Scalar::Address)) => {
            scalar(Scalar::Address, U256::from_be_slice(address.as_slice()))
        }
        (&DynSolValue::Bool(flag), &Type::Scalar(Scalar::Bool)) => {
            scalar(Scalar::Bool, U256::from(flag))
        }
        (&DynSolValue::FixedBytes(word, size), &Type::Scalar(kind @ Scalar::FixedBytes(n)))
            if size == usize::from(n) =>
        {
            scalar(kind, U256::from_be_bytes(word.0) >> (256 - 8 * size))
        }
        (DynSolValue::Tuple(items), Type::Tuple(members)) if items.len() == members.len() => items
            .iter()
            .zip(members)
            .map(|(item, (_, member))| arg_of(item, member))
            .collect::<Option<_>>()
            .map(ArgValue::Tuple),
        (
            DynSolValue::FixedArray(items),
            Type::Array {
                element,
                length: Some(length),
            },
        ) if items.len() == *length => items
            .iter()
            .map(|item| arg_of(item, element))
            .collect::<Option<_>>()
            .map(|items| ArgValue::Array {
                dynamic: false,
                items,
            }),
        (
            DynSolValue::Array(items),
            Type::Array {
                element,
                length: None,
            },
        ) => items
            .iter()
            .map(|item| arg_of(item, element))
            .collect::<Option<_>>()
            .map(|items| ArgValue::Array {
                dynamic: true,
                items,
            }),
        (DynSolValue::Bytes(data), &Type::Bytes { text: false }) => Some(ArgValue::Bytes {
            text: false,
            chunks: input::chunks(data),
        }),
        (DynSolValue::String(text), &Type::Bytes { text: true }) => Some(ArgValue::Bytes {
            text: true,
            chunks: input::chunks(text.as_bytes()),
        }),
        _ => None,
    }
}

/// Pushes each integer in `value` to `words`, a signed one as its two's complement word, and
/// adds each address, `bytesN` (as its leaf), `bytes` and `string` in it to `domain`'s pool
/// of its kind.
fn leaves(value: &DynSolValue, words: &mut Vec<U256>, domain: &mut Domain, rng: &mut Rng) {
    match value {
        &DynSolValue::Uint(number, _) => words.push(number),
        &DynSolValue::Int(number, _) => words.push(number.into_raw()),
        &DynSolValue::Address(address) => domain.learn_address(address, rng),
        &DynSolValue::FixedBytes(word, size) => {
            let leaf = U256::from_be_bytes(word.0) >> (256 - 8 * size.min(32));
            domain.learn_fixed(size, leaf, rng);
        }
        DynSolValue::Bytes(data) => domain.learn_bytes(false, data.clone(), rng),
        DynSolValue::String(text) => domain.learn_bytes(true, text.as_bytes().to_vec(), rng),
        DynSolValue::Array(items) | DynSolValue::FixedArray(items) | DynSolValue::Tuple(items) => {
            for item in items {
                leaves(item, words, domain, rng);
            }
        }
        DynSolValue::Bool(_) | DynSolValue::Function(_) => {}
    }
}

/// Adds `number`, its negation, and the three words on each side of either to `words`.
fn near(number: U256, words: &mut BTreeSet<U256>) {
    for center in [number, U256::ZERO.wrapping_sub(number)] {
        for step in 0..=3u8 {
            words.insert(center.wrapping_add(U256::from(step)));
            words.insert(center.wrapping_sub(U256::from(step)));
        }
    }
}

/// Contracts by source path and name.
type Contracts<'a> = BTreeSet<(&'a str, &'a str)>;

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;

    use alloy_json_abi::JsonAbi;
    use alloy_primitives::Address;
    use ouroboros_concrete::{Account, Code};
    use ouroboros_evm::Hardfork;

    use crate::artifacts::{Artifact, Natspec};
    use crate::layout::Layout;

    /// Contract `name` of `project`, deployed as `deployed`.
    fn artifact(project: &Arc<Project>, name: &str, deployed: &[u8]) -> Artifact {
        Artifact {
            source: format!("src/{name}.sol"),
            name: name.to_owned(),
            abi: JsonAbi::new(),
            bytecode: Some(Vec::new()),
            deployed: Some(deployed.to_vec()),
            immutables: Vec::new(),
            natspec: Natspec::default(),
            source_id: None,
            source_map: None,
            functions: Vec::new(),
            literals: Vec::new(),
            numbers: Vec::new(),
            project: Arc::clone(project),
            unlinked: None,
            layout: Layout::default(),
        }
    }

    /// The gate of the `rawcode` fixture (`RawGateTest`): `setOwner(address)`, `unlock()`
    /// and `open()`.
    const GATE: &str = "6080604052348015600e575f5ffd5b5060043610603a575f3560e01c806313af403514603e578063a69df4b514606c578063fcfff16f146072575b5f5ffd5b606a604936600460c0565b5f80546001600160a01b0319166001600160a01b0392909216919091179055565b005b606a6098565b5f54608490600160a01b900460ff1681565b604051901515815260200160405180910390f35b5f546001600160a01b0316331460ac575f5ffd5b5f805460ff60a01b1916600160a01b179055565b5f6020828403121560cf575f5ffd5b81356001600160a01b038116811460e4575f5ffd5b939250505056fea26469706673582212200b4270f1be10ccf4dd7d5b96bd079fe25c5dcd074c6de3f1ccc1e665a0cf597b64736f6c634300081c0033";

    /// Code no artifact describes gives calldata for each of its functions: the selector
    /// alone, with a zero word, and with each account's address. Code an artifact describes
    /// gives none: its functions are targeted through its ABI.
    #[test]
    fn code_no_artifact_describes_gives_calls_to_its_functions() {
        let gate = alloy_primitives::hex::decode(GATE).unwrap();
        let source = "contract Gate { address owner; bool public open; function setOwner(address o) external { owner = o; } function unlock() external { require(msg.sender == owner); open = true; } }";
        let project = Arc::new(Project {
            remappings: Vec::new(),
            sources: [(String::from("src/Gate.sol"), Arc::from(source))].into(),
        });
        let mut world = World::default();
        let (raw, other) = (Address::with_last_byte(1), Address::with_last_byte(2));
        for address in [raw, other] {
            world.accounts.insert(
                address,
                Account::with_code(Rc::new(Code::new(&gate, Hardfork::Osaka))),
            );
        }
        let none = constants(&world, &Index::new(Vec::new())).unwrap();
        let mut expected = Vec::new();
        for selector in [0x13af_4035_u32, 0xa69d_f4b5, 0xfcff_f16f] {
            let selector = selector.to_be_bytes();
            expected.push(selector.to_vec());
            expected.push([&selector[..], &[0; 32]].concat());
            for address in [raw, other] {
                expected.push(
                    [
                        &selector[..],
                        B256::left_padding_from(address.as_slice()).as_slice(),
                    ]
                    .concat(),
                );
            }
        }
        expected.sort();
        assert_eq!(none.strings, expected);
        let described = Index::new(vec![artifact(&project, "Gate", &gate)]);
        assert_eq!(
            constants(&world, &described).unwrap().strings,
            Vec::<Vec<u8>>::new()
        );
    }

    #[test]
    fn storage_values_and_deployed_literals_with_neighbours_sorted_and_each_once() {
        let (first, second) = (vec![0x60, 0x07, 0x60, 0x2a], vec![0x60, 0x05]);
        let sources = [("A", 1000), ("B", 5000)]
            .map(|(name, number)| {
                let text = format!("contract {name} {{ function f(uint x) external pure returns (bool) {{ return x == {number}; }} }}");
                (format!("src/{name}.sol"), Arc::from(text))
            })
            .into();
        let project = Arc::new(Project {
            remappings: Vec::new(),
            sources,
        });
        // The pushed 7, 0x2a and 5 are left out, and so is B's constant: nothing is deployed
        // as B.
        let index = Index::new(vec![
            artifact(&project, "A", &first),
            artifact(&project, "B", &[0x60, 0x06]),
        ]);
        let mut world = World::default();
        for (n, code, slots) in [
            (1u8, &first, vec![(1u8, 9u8), (2, 0x2a)]),
            (2, &second, vec![(0, 3), (1, 9)]),
        ] {
            let mut account = Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka)));
            for (key, value) in slots {
                account.storage.insert(U256::from(key), U256::from(value));
            }
            world.accounts.insert(Address::with_last_byte(n), account);
        }
        let mut expected: Vec<U256> = [3u16, 9, 0x2a].map(U256::from).to_vec();
        expected.extend((997u16..=1003).map(U256::from));
        expected.extend(
            (997u16..=1003)
                .rev()
                .map(|n| U256::ZERO.wrapping_sub(U256::from(n))),
        );
        let found = constants(&world, &index).unwrap();
        assert_eq!(found.words, expected);
    }

    #[test]
    fn returned_and_emitted_integers_are_added_each_once_up_to_the_limit() {
        let function = Function::parse(
            "f() returns (uint8, int16, bool, uint256[2], bytes, (address, uint64))",
        )
        .unwrap();
        let mut events = artifact(&Arc::default(), "A", &[]);
        events.abi = JsonAbi::parse([
            "event E(address indexed who, uint256 amount, int8 delta)",
            "event Hidden(uint256 secret) anonymous",
        ])
        .unwrap();
        // The same signature, named here: the anonymous one first takes no topic from it.
        let mut named = artifact(&Arc::default(), "B", &[]);
        named.abi = JsonAbi::parse(["event Hidden(uint256 secret)"]).unwrap();
        let index = Index::new(vec![events, named]);
        let seen = Seen::new([&function].into_iter(), &index);
        let returned = DynSolValue::Tuple(vec![
            DynSolValue::Uint(U256::from(7u8), 8),
            DynSolValue::Int(alloy_primitives::I256::MINUS_ONE, 16),
            DynSolValue::Bool(true),
            DynSolValue::FixedArray(vec![
                DynSolValue::Uint(U256::from(40u8), 256),
                DynSolValue::Uint(U256::from(7u8), 256),
            ]),
            DynSolValue::Bytes(vec![0x63; 40]),
            DynSolValue::Tuple(vec![
                DynSolValue::Address(Address::with_last_byte(0x99)),
                DynSolValue::Uint(U256::from(64u8), 64),
            ]),
        ])
        .abi_encode_params();
        let event = |topics: Vec<B256>, data: &[DynSolValue]| Log {
            address: Address::with_last_byte(1),
            topics,
            data: DynSolValue::Tuple(data.to_vec()).abi_encode_params(),
        };
        let selector = |name: &str| index.artifacts()[0].abi.event(name).unwrap()[0].selector();
        let logs = [
            event(
                vec![selector("E"), Address::with_last_byte(0x55).into_word()],
                &[
                    DynSolValue::Uint(U256::from(500u16), 256),
                    DynSolValue::Int(alloy_primitives::I256::try_from(-2).unwrap(), 8),
                ],
            ),
            // A topic no event has.
            event(
                vec![B256::with_last_byte(1)],
                &[DynSolValue::Uint(U256::from(10u8), 256)],
            ),
            // Hidden's topic reads as B's named event: A's anonymous one has no topic.
            event(
                vec![selector("Hidden")],
                &[DynSolValue::Uint(U256::from(11u8), 256)],
            ),
        ];
        let with = |words: Vec<U256>| Domain {
            words,
            ..Domain::new(Vec::new())
        };
        let mut domain = with(vec![U256::from(7u8)]);
        seen.add(&mut domain, usize::MAX, (0, &returned), &logs, &mut rng());
        // The bool, the bytes and the addresses, indexed or not, give no word: the addresses
        // and the bytes go to their own pools.
        assert_eq!(
            domain.addresses,
            [Address::with_last_byte(0x99), Address::with_last_byte(0x55)]
        );
        assert_eq!(domain.learned_bytes, [vec![vec![0x63; 40]], Vec::new()]);
        let minus = |n: u8| U256::ZERO.wrapping_sub(U256::from(n));
        let expected = [7u16, 11, 40, 64, 500].map(U256::from).to_vec();
        assert_eq!(
            domain.words,
            [expected.as_slice(), &[minus(2), minus(1)]].concat()
        );
        // What isn't a function's output, or doesn't decode as its outputs, gives nothing.
        let mut few = with(Vec::new());
        seen.add(&mut few, usize::MAX, (1, &returned), &[], &mut rng());
        seen.add(&mut few, usize::MAX, (0, &returned[..32]), &[], &mut rng());
        assert!(few.words.is_empty(), "{:?}", few.words);
        // At the limit nothing more is added.
        let mut capped = with(vec![U256::from(7u8)]);
        seen.add(&mut capped, 3, (0, &returned), &logs, &mut rng());
        assert_eq!(capped.words.len(), 3);
    }

    /// The campaign's seeded generator.
    fn rng() -> Rng {
        Rng::new(1)
    }

    /// Returned and emitted values go to the pool of their ABI type, indexed event values too
    /// (an indexed `string` as the hash its topic holds): integers to the words, `bytesN` as
    /// leaves by N, `bytes` and `string` apart. Each kind has its own budget: words at their
    /// limit still let the others in, and a full pool of another kind doesn't stop integers.
    #[test]
    fn returned_and_emitted_values_go_to_typed_pools_each_with_its_own_budget() {
        let function = Function::parse("f() returns (bytes4, string, address[2])").unwrap();
        let mut events = artifact(&Arc::default(), "A", &[]);
        events.abi = JsonAbi::parse([
            "event K(address indexed who, uint64 indexed n, string indexed name, bytes32 id, bytes2 tag)",
        ])
        .unwrap();
        let index = Index::new(vec![events]);
        let seen = Seen::new([&function].into_iter(), &index);
        let (one, two) = (Address::with_last_byte(1), Address::with_last_byte(2));
        let returned = DynSolValue::Tuple(vec![
            DynSolValue::FixedBytes(B256::right_padding_from(&[0xde, 0xad, 0xbe, 0xef]), 4),
            DynSolValue::String(String::from("hello")),
            DynSolValue::FixedArray(vec![DynSolValue::Address(one), DynSolValue::Address(two)]),
        ])
        .abi_encode_params();
        let id = B256::repeat_byte(0x11);
        let name = alloy_primitives::keccak256("name");
        let log = Log {
            address: Address::with_last_byte(1),
            topics: vec![
                index.artifacts()[0].abi.event("K").unwrap()[0].selector(),
                Address::with_last_byte(3).into_word(),
                B256::from(U256::from(77u8).to_be_bytes::<32>()),
                name,
            ],
            data: DynSolValue::Tuple(vec![
                DynSolValue::FixedBytes(id, 32),
                DynSolValue::FixedBytes(B256::right_padding_from(&[0xab, 0xcd]), 2),
            ])
            .abi_encode_params(),
        };
        let mut domain = Domain::new(vec![one]);
        seen.add(
            &mut domain,
            usize::MAX,
            (0, &returned),
            std::slice::from_ref(&log),
            &mut rng(),
        );
        assert_eq!(domain.words, [U256::from(77u8)]);
        assert_eq!(domain.addresses, [one, two, Address::with_last_byte(3)]);
        assert_eq!(domain.fixed[3], [U256::from(0xdead_beef_u32)]);
        assert_eq!(domain.fixed[1], [U256::from(0xabcd_u16)]);
        assert_eq!(
            domain.fixed[31],
            [U256::from_be_bytes(name.0), U256::from_be_bytes(id.0)]
        );
        assert_eq!(domain.learned_bytes, [Vec::new(), vec![b"hello".to_vec()]]);
        // Words at their limit: the other kinds still come in.
        let mut capped = Domain::new(Vec::new());
        seen.add(
            &mut capped,
            0,
            (0, &returned),
            std::slice::from_ref(&log),
            &mut rng(),
        );
        assert_eq!(capped.words, Vec::<U256>::new());
        assert_eq!(capped.addresses.len(), 3);
        // Addresses at their budget: integers still come in, and the newest address too.
        let mut full = Domain::new(Vec::new());
        let mut generator = rng();
        for n in 0..input::MAX_LEARNED {
            let address = Address::left_padding_from(&(0x1000 + n).to_be_bytes());
            full.learn_address(address, &mut generator);
        }
        seen.add(
            &mut full,
            usize::MAX,
            (0, &returned),
            &[log],
            &mut generator,
        );
        assert_eq!(full.words, [U256::from(77u8)]);
        assert_eq!(full.addresses.len(), input::MAX_LEARNED);
        assert!(full.addresses.contains(&Address::with_last_byte(3)));
    }

    /// Structs a call returns or an event shows, setUp's too, go whole to each favoured type
    /// they are a value of, nested ones too: a signed member as its leaf, a `bytesN` one
    /// right-aligned. One whose member widths differ from a type's isn't a value of it.
    #[test]
    fn returned_and_emitted_structs_go_whole_to_the_types_they_are_values_of() {
        let function = Function::parse("f() returns ((address,uint64))").unwrap();
        let mut events = artifact(&Arc::default(), "A", &[]);
        events.abi =
            JsonAbi::parse(["event S(bytes32 indexed id, ((int8,bytes2),address) s)"]).unwrap();
        let index = Index::new(vec![events]);
        let seen = Seen::new([&function].into_iter(), &index);
        let mut domain = Domain::new(Vec::new());
        let taken = Function::parse("g((address,uint64),(int8,bytes2)[2],uint256)").unwrap();
        let types: Vec<Type> = taken.inputs.iter().map(|p| Type::of(p).unwrap()).collect();
        domain.favour_tuples(&types);
        let pair = |width| {
            DynSolValue::Tuple(vec![
                DynSolValue::Address(Address::with_last_byte(0x99)),
                DynSolValue::Uint(U256::from(64u8), width),
            ])
        };
        let returned = DynSolValue::Tuple(vec![pair(64)]).abi_encode_params();
        let signed = DynSolValue::Tuple(vec![
            DynSolValue::Int(alloy_primitives::I256::try_from(-2).unwrap(), 8),
            DynSolValue::FixedBytes(B256::right_padding_from(&[0xab, 0xcd]), 2),
        ]);
        let topic = index.artifacts()[0].abi.event("S").unwrap()[0].selector();
        let log = |inner: &DynSolValue| Log {
            address: Address::with_last_byte(1),
            topics: vec![topic, B256::ZERO],
            data: DynSolValue::Tuple(vec![DynSolValue::Tuple(vec![
                inner.clone(),
                DynSolValue::Address(Address::with_last_byte(5)),
            ])])
            .abi_encode_params(),
        };
        let leaf = |ty: &str, n: u64| ArgValue::Scalar(Scalar::parse(ty).unwrap(), U256::from(n));
        // setUp's event, then a call returning a pair and showing it again.
        seen.add_structs(&mut domain, &[log(&signed)]);
        seen.add(
            &mut domain,
            usize::MAX,
            (0, &returned),
            &[log(&signed)],
            &mut rng(),
        );
        let values = |at: usize| domain.tuples[at].1.clone();
        assert_eq!(
            values(0),
            [ArgValue::Tuple(vec![
                leaf("address", 0x99),
                leaf("uint64", 64)
            ])]
        );
        assert_eq!(
            values(1),
            [ArgValue::Tuple(vec![
                leaf("int8", 0xfe),
                leaf("bytes2", 0xabcd)
            ])]
        );
        // A uint256 member isn't a uint64 one.
        let wide = DynSolValue::Tuple(vec![pair(256)]).abi_encode_params();
        let mut other = Domain::new(Vec::new());
        other.favour_tuples(&types);
        let wide_function = Function::parse("f() returns ((address,uint256))").unwrap();
        Seen::new([&wide_function].into_iter(), &index).add(
            &mut other,
            usize::MAX,
            (0, &wide),
            &[],
            &mut rng(),
        );
        assert!(other.tuples.iter().all(|(_, values)| values.is_empty()));
    }
}
