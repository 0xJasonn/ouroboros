//! The concrete interpreter's setup (`ouroboros_concrete::setup`) against the symbolic
//! runner's `set_up` on the same artifacts: every account's code, nonce, balance and storage
//! must be the same. A `setUp()` the engine leaves with more than one state, or with
//! anything symbolic or a call's gas assumed, is reported and not compared; so is one that stops the concrete side
//! on a cheat it doesn't answer, tallied by selector.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use alloy_primitives::{Address, U256, hex, keccak256};
use ouroboros_concrete::setup::{Deployment, SetUpError, set_up};
use ouroboros_concrete::{Halt, Outcome, To, Tx, TxLists, Unsupported};
use ouroboros_evm::cheats::cheatcode_error;
use ouroboros_evm::expect::NOT_EMITTED;
use ouroboros_evm::forge_env::{GAS_LIMIT, SENDER, StartBlock, TEST_CONTRACT};
use ouroboros_evm::{ConcreteAccount, Config};
use ouroboros_expr::ExprPool;
use ouroboros_forge::artifacts::{self, Artifact, Index};
use ouroboros_forge::runner::{self, Limit, Options};
use ouroboros_forge::{chimera, fuzz};

use common::build_fixture;

mod common;

/// What the comparison found over a suite.
#[derive(Debug, Default)]
struct Tally {
    /// Contracts whose worlds were compared and are the same.
    equal: Vec<String>,
    /// The engine left more than one state, or a symbolic one, or assumed a call's gas.
    not_compared: Vec<String>,
    /// Both sides refused or failed the setup.
    both_failed: Vec<(String, String)>,
    /// The concrete side stopped on a cheat it doesn't answer, in a constructor or
    /// `setUp()`, by selector.
    cheats: BTreeMap<String, Vec<String>>,
    /// One side set up and the other didn't, or the worlds differ.
    disagreements: Vec<(String, String)>,
}

/// The cheats the engine's host runs, run the same way.
fn host(
    env: &ouroboros_forge::env::Vars,
    root: &Path,
) -> std::rc::Rc<ouroboros_concrete::HostCheat<'static>> {
    let (env, root) = (env.clone(), root.to_path_buf());
    std::rc::Rc::new(move |selector, args| {
        ouroboros_forge::env::host_cheat(&env, &root, selector, args)
    })
}

/// The creation code `getCode` and `deployCode` take from `index`, as the engine's host does.
fn artifacts(index: &std::rc::Rc<Index>) -> std::rc::Rc<ouroboros_concrete::ArtifactCode<'static>> {
    let index = std::rc::Rc::clone(index);
    std::rc::Rc::new(move |id| index.creation_code(id))
}

/// Compares the setup of every contract the CLI would run in the project at `root`, built
/// into `index`, with `options` from the project's settings, and the Chimera tester
/// `contract` names, as `--contract` does.
fn check_project(
    root: &Path,
    index: &Index,
    options: &Options,
    contract: Option<&str>,
    tally: &mut Tally,
) {
    for (artifact, options) in contracts(root, index, options, contract) {
        check_contract(index, artifact, &options, tally);
    }
}

/// The contracts the CLI runs in the project at `root`, each with the options it runs them
/// under: its Chimera tester in Chimera mode, and every contract with tests.
fn contracts<'i>(
    root: &Path,
    index: &'i Index,
    options: &Options,
    contract: Option<&str>,
) -> Vec<(&'i Artifact, Options)> {
    let chimera = chimera::load(root).unwrap();
    let has_own = index
        .artifacts()
        .iter()
        .any(|artifact| artifact.name == "OuroborosTester" && chimera::is_tester(artifact, false));
    let tester = chimera::tester(contract, has_own);
    index
        .artifacts()
        .iter()
        .filter_map(|artifact| {
            let options = match &chimera {
                Some(chimera) if artifact.name == tester && chimera::is_tester(artifact, false) => {
                    Options {
                        chimera: Some(chimera.clone()),
                        config: Config {
                            isolate: false,
                            ..options.config
                        },
                        ..options.clone()
                    }
                }
                Some(_) | None if runner::runs_tests(artifact, options) => options.clone(),
                Some(_) | None => return None,
            };
            Some((artifact, options))
        })
        .collect()
}

fn check_contract(index: &Index, artifact: &Artifact, options: &Options, tally: &mut Tally) {
    let name = artifact.id();
    let mut pool = ExprPool::new();
    let engine = runner::set_up(&mut pool, artifact, index, options)
        .map(|(_, states, limits)| (states, limits));
    let installs = options.chimera.as_ref().map_or_else(
        || Ok(Vec::new()),
        |chimera| runner::chimera_installs(index, chimera),
    );
    let initcode = runner::initcode(artifact, options);
    let built = initcode.ok().zip(installs.ok());
    let concrete = built.map(|(initcode, installs)| {
        let balances = runner::balances(artifact, options);
        let deployment = Deployment {
            initcode: &initcode,
            libraries: index.libraries(),
            chimera: options.chimera.is_some(),
            start: options
                .chimera
                .as_ref()
                .map_or(StartBlock::FORGE, |chimera| chimera.start),
            installs: &installs,
            deployer: options
                .chimera
                .as_ref()
                .map_or(Address::ZERO, |chimera| chimera.deployer),
            balances: &balances,
            set_up: artifact.abi.function("setUp").is_some(),
            host: Some(host(&options.env, index.root())),
            // `index` is borrowed, so the interpreter's setup leaves `deployCode` unsupported.
            artifacts: None,
        };
        let config = ouroboros_concrete::Config {
            memory_limit: options.config.memory_limit.get(),
            hardfork: options.config.hardfork,
            code_size_limit: options.config.code_size_limit,
            cheatcodes: true,
            isolate: options.config.isolate,
            ..ouroboros_concrete::Config::default()
        };
        set_up(&deployment, config, ())
    });
    let concrete = match concrete {
        // The engine refuses a contract its libraries can't be linked into, or a
        // `deployContracts` it can't find, as here.
        None => Err(None),
        Some(Ok(interp)) => Ok(interp),
        Some(Err(
            SetUpError::Library(
                _,
                Outcome::Unsupported {
                    what: Unsupported::Cheatcode(selector) | Unsupported::Svm(selector),
                    ..
                },
            )
            | SetUpError::Install(
                _,
                Outcome::Unsupported {
                    what: Unsupported::Cheatcode(selector) | Unsupported::Svm(selector),
                    ..
                },
            )
            | SetUpError::Deployment(Outcome::Unsupported {
                what: Unsupported::Cheatcode(selector) | Unsupported::Svm(selector),
                ..
            })
            | SetUpError::SetUp(Outcome::Unsupported {
                what: Unsupported::Cheatcode(selector) | Unsupported::Svm(selector),
                ..
            }),
        )) => {
            let selector = alloy_primitives::hex::encode(selector);
            tally.cheats.entry(selector).or_default().push(name);
            return;
        }
        Some(Err(error)) => Err(Some(error)),
    };
    let states = match (engine, concrete) {
        (Ok(states), Ok(interp)) => (states, interp),
        (Err(engine), Err(concrete)) => {
            tally
                .both_failed
                .push((name, format!("engine: {engine}; concrete: {concrete:?}")));
            return;
        }
        (Ok(_), Err(concrete)) => {
            let reason = format!("only the concrete setup fails: {concrete:?}");
            tally.disagreements.push((name, reason));
            return;
        }
        (Err(engine), Ok(_)) => {
            let reason = format!("only the engine's setup fails: {engine}");
            tally.disagreements.push((name, reason));
            return;
        }
    };
    let ((states, limits), interp) = states;
    // The engine ran on as if a call's gas were enough, so it needn't agree.
    if limits
        .iter()
        .any(|limit| matches!(limit, Limit::CallGas(_)))
    {
        tally.not_compared.push(name);
        return;
    }
    let [state] = states.as_slice() else {
        tally.not_compared.push(name);
        return;
    };
    let Some(theirs) = state.concrete_accounts() else {
        tally.not_compared.push(name);
        return;
    };
    let ours: BTreeMap<Address, ConcreteAccount> = interp
        .world
        .accounts
        .iter()
        .map(|(&address, account)| {
            let storage = account
                .storage
                .iter()
                .filter(|(_, value)| !value.is_zero())
                .map(|(&key, &value)| (key, value))
                .collect();
            let account = ConcreteAccount {
                code: account.code.bytes().to_vec(),
                nonce: account.nonce,
                balance: account.balance,
                storage,
            };
            (address, account)
        })
        .collect();
    let mut differences = String::new();
    let addresses: std::collections::BTreeSet<&Address> =
        ours.keys().chain(theirs.keys()).collect();
    for address in addresses {
        let _ = match (ours.get(address), theirs.get(address)) {
            (Some(mine), Some(engine)) if mine != engine => {
                writeln!(differences, "  {address}: {}", difference(mine, engine))
            }
            (Some(_), Some(_)) => Ok(()),
            (mine, engine) => writeln!(
                differences,
                "  {address}: concrete {}, engine {}",
                mine.map_or_else(|| String::from("absent"), summary),
                engine.map_or_else(|| String::from("absent"), summary),
            ),
        };
    }
    if differences.is_empty() {
        tally.equal.push(name);
    } else {
        tally.disagreements.push((name, differences));
    }
}

/// An account in a line: its code by length and hash, and the rest in full.
fn summary(account: &ConcreteAccount) -> String {
    format!(
        "code {} bytes {}, nonce {}, balance {}, storage {:?}",
        account.code.len(),
        alloy_primitives::keccak256(&account.code),
        account.nonce,
        account.balance,
        account.storage
    )
}

/// The fields in which two accounts differ.
fn difference(mine: &ConcreteAccount, engine: &ConcreteAccount) -> String {
    let mut fields = Vec::new();
    if mine.code != engine.code {
        fields.push(format!(
            "code {} vs {} bytes",
            mine.code.len(),
            engine.code.len()
        ));
    }
    if mine.nonce != engine.nonce {
        fields.push(format!("nonce {} vs {}", mine.nonce, engine.nonce));
    }
    if mine.balance != engine.balance {
        fields.push(format!("balance {} vs {}", mine.balance, engine.balance));
    }
    if mine.storage != engine.storage {
        let keys: std::collections::BTreeSet<_> =
            mine.storage.keys().chain(engine.storage.keys()).collect();
        for key in keys {
            let (a, b) = (mine.storage.get(key), engine.storage.get(key));
            if a != b {
                fields.push(format!("slot {key:#x}: {a:?} vs {b:?}"));
            }
        }
    }
    format!("(concrete vs engine) {}", fields.join("; "))
}

fn report(tally: &Tally) -> String {
    let mut text = format!(
        "equal {} {:?}, not compared {:?}, both failed {:?}\n",
        tally.equal.len(),
        tally.equal,
        tally.not_compared,
        tally.both_failed
    );
    for (selector, contracts) in &tally.cheats {
        let _ = writeln!(
            text,
            "cheat {selector} unanswered in the setUp of {contracts:?}"
        );
    }
    for (contract, reason) in &tally.disagreements {
        let _ = writeln!(text, "DISAGREE {contract}:\n{reason}");
    }
    text
}

/// Echidna's `deployContracts` in both: `LinkedTest`'s libraries linked by name, each
/// installed at its address before the tester, with Echidna's 320 zero bytes after its
/// creation code.
#[test]
fn chimera_installs_set_up_the_same_world_concretely_and_symbolically() {
    let (_, index) = build_fixture("basic", "basic-installs");
    let chimera_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/chimera");
    let mut chimera = chimera::load(&chimera_root).unwrap().unwrap();
    let doubling = alloy_primitives::address!("0x0000000000000000000000000000000000000f01");
    let quadrupling = alloy_primitives::address!("0x0000000000000000000000000000000000000f02");
    chimera.libraries = vec![
        (String::from("Doubling"), doubling),
        (String::from("Quadrupling"), quadrupling),
    ];
    // `Motiv`'s constructor stores its `msg.sender`, Echidna's `deployer`: its default, as
    // the fixture's settings make it forge's sender, which the runner's own calls come from.
    chimera.deployer = alloy_primitives::address!("0x0000000000000000000000000000000000030000");
    // `Motiv`'s constructor stores its `msg.sender`, Echidna's `deployer`.
    let motiv = alloy_primitives::address!("0x0000000000000000000000000000000000000f03");
    chimera.deployments = vec![
        (doubling, String::from("Doubling")),
        (quadrupling, String::from("Quadrupling")),
        (motiv, String::from("Motiv")),
    ];
    let installs = runner::chimera_installs(&index, &chimera).unwrap();
    let doubling_code = index
        .by_echidna_name("Doubling")
        .unwrap()
        .bytecode
        .clone()
        .unwrap();
    let [(_, first), _, _] = installs.as_slice() else {
        panic!("{installs:?}");
    };
    assert_eq!(first.len(), doubling_code.len() + 320);
    assert!(
        first.starts_with(&doubling_code)
            && first[doubling_code.len()..].iter().all(|&byte| byte == 0)
    );
    let options = Options {
        chimera: Some(chimera),
        ..Options::default()
    };
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "LinkedTest")
        .unwrap();
    let mut tally = Tally::default();
    check_contract(&index, artifact, &options, &mut tally);
    assert_eq!(
        tally.equal,
        ["test/Linked.t.sol:LinkedTest"],
        "{}",
        report(&tally)
    );
}

#[test]
fn the_fixtures_set_up_the_same_world_concretely_and_symbolically() {
    let mut tally = Tally::default();
    // `import-cycle` is there to show a forge build failure, so it has no artifacts.
    for fixture in ["basic", "cancun", "chimera"] {
        let (root, index) = build_fixture(fixture, fixture);
        let mut options = Options::default();
        ouroboros_forge::settings::load(&root, &mut options).unwrap();
        check_project(&root, &index, &options, None, &mut tally);
    }
    eprintln!("{}", report(&tally));
    assert!(tally.disagreements.is_empty(), "{:?}", tally.disagreements);
    assert!(!tally.equal.is_empty(), "nothing was compared: {tally:?}");
}

/// The projects in `OUROBOROS_SETUP_PROJECTS` (separated by `:`), each already built into
/// its `out/` with an AST, as the CLI reads them. `OUROBOROS_SETUP_TESTER` names their
/// Chimera tester when it isn't `CryticTester`.
#[test]
#[ignore = "needs OUROBOROS_SETUP_PROJECTS: built projects outside the repository"]
fn external_projects_set_up_the_same_world_concretely_and_symbolically() {
    let projects = std::env::var("OUROBOROS_SETUP_PROJECTS")
        .expect("OUROBOROS_SETUP_PROJECTS names no projects");
    let contract = std::env::var("OUROBOROS_SETUP_TESTER").ok();
    let mut tally = Tally::default();
    for root in projects.split(':').map(Path::new) {
        let index = Index::new(artifacts::load(&root.join("out"), root).unwrap()).with_root(root);
        let mut options = Options::default();
        ouroboros_forge::settings::load(root, &mut options).unwrap();
        eprintln!("project {}", root.display());
        check_project(root, &index, &options, contract.as_deref(), &mut tally);
    }
    eprintln!("{}", report(&tally));
    assert!(tally.disagreements.is_empty(), "{:?}", tally.disagreements);
}

/// The `deltas` and `values` arrays the `isolate` fixture's `setUp()` leaves, at slots 0 and 1.
fn recorded(interp: &ouroboros_concrete::Interp<'_, ()>, test: Address) -> [Vec<u64>; 2] {
    let storage = &interp.world.accounts[&test].storage;
    let read = |slot: U256| storage.get(&slot).copied().unwrap_or_default();
    [0u8, 1].map(|array| {
        let slot = U256::from(array);
        let start = U256::from_be_bytes(keccak256(slot.to_be_bytes::<32>()).0);
        (0..read(slot).to::<u64>())
            .map(|i| read(start + U256::from(i)).to::<u64>())
            .collect()
    })
}

/// The gas the `isolate` fixture's `setUp()` measures for each call, create and static call,
/// what it reads back, and the gas forge reports for each test after it, under both settings:
/// as forge 1.9.0 prints them (the `Recorded` event of `forge test -vvvv`), with and without
/// `FOUNDRY_ISOLATE=false`. forge reports a test's gas as its transaction's gas used, after
/// the refund, less the intrinsic gas.
#[test]
fn the_concrete_setup_pays_what_forge_does_with_and_without_isolate() {
    let (root, index) = build_fixture("isolate", "isolate");
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    assert!(options.config.isolate);
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == "IsolateGasTest")
        .unwrap();
    let initcode = artifact.bytecode.as_deref().unwrap();
    let balances = runner::balances(artifact, &options);
    let deployment = Deployment {
        initcode,
        libraries: index.libraries(),
        chimera: false,
        start: StartBlock::FORGE,
        installs: &[],
        deployer: Address::ZERO,
        balances: &balances,
        set_up: true,
        host: None,
        artifacts: None,
    };
    // `test_show()`, `test_refund()` and `test_original()`, from `cast sig`.
    let tests = [
        (hex!("e8816aaa"), [62_751, 62_751]),
        (hex!("996f129b"), [81_980, 240_214]),
        (hex!("87cfd18b"), [19_448, 121_936]),
    ];
    let forge: [[&[u64]; 2]; 2] = [
        [
            &[
                314_715, 23_780, 1780, 1779, 1701, 119, 1257, 1583, 3091, 867, 23_783, 88_752, 962,
                88_801,
            ],
            &[7, 3, 9, 1, 0, 9],
        ],
        [
            &[
                388_731, 45_124, 28_024, 28_011, 3701, 2119, 26_961, 67_679, 64_091, 61_756,
                45_127, 144_974, 22_026, 88_801,
            ],
            &[7, 0, 9, 1, 0, 0],
        ],
    ];
    for (setting, (isolate, [deltas, values])) in [false, true].into_iter().zip(forge).enumerate() {
        let config = ouroboros_concrete::Config {
            hardfork: options.config.hardfork,
            cheatcodes: true,
            isolate,
            ..ouroboros_concrete::Config::default()
        };
        let interp = set_up(&deployment, config, ()).unwrap();
        let [ours, read] = recorded(&interp, TEST_CONTRACT);
        assert_eq!(
            (ours.as_slice(), read.as_slice()),
            (deltas, values),
            "isolate {isolate}"
        );
        for (selector, gas) in tests {
            let mut interp = set_up(&deployment, config, ()).unwrap();
            let tx = Tx {
                caller: SENDER,
                origin: SENDER,
                to: To::Call(TEST_CONTRACT),
                value: U256::ZERO,
                input: selector.to_vec(),
                gas_price: U256::ZERO,
                gas_limit: GAS_LIMIT,
                lists: TxLists::default(),
            };
            let outcome = interp.transact(&tx);
            assert_eq!(outcome, Outcome::Halted(Halt::Stop), "isolate {isolate}");
            let intrinsic: u64 = 21_000
                + selector
                    .iter()
                    .map(|&byte| if byte == 0 { 4 } else { 16 })
                    .sum::<u64>();
            assert_eq!(
                interp.gas_used - intrinsic,
                gas[setting],
                "{} with isolate {isolate}",
                alloy_primitives::hex::encode(selector)
            );
        }
    }
}

/// The `cheats` fixture's tests, each checking its own results, and the gas forge 1.10.1
/// reports for each (`forge test` in the fixture), with isolate on and off: the concrete
/// interpreter passes them too and pays the same, which checks what each cheat warms.
#[test]
fn the_concrete_interpreter_runs_the_cheat_fixture_as_forge_does() {
    on_cheat_fixture("cheats", the_cheat_fixture_at_forge_gas);
}

/// Runs `f` on the `cheats` fixture's `CheatParityTest`, built into `dir`, with the
/// fixture's settings.
fn on_cheat_fixture(dir: &str, f: impl FnOnce(&Deployment<'_, '_>, &Options)) {
    on_cheat_contract(dir, "CheatParityTest", f);
}

/// Runs `f` on the `cheats` fixture's test contract `contract`, built into `dir`, with the
/// fixture's settings.
fn on_cheat_contract(dir: &str, contract: &str, f: impl FnOnce(&Deployment<'_, '_>, &Options)) {
    let (root, index) = build_fixture("cheats", dir);
    let index = std::rc::Rc::new(index);
    let mut options = Options::default();
    ouroboros_forge::settings::load(&root, &mut options).unwrap();
    let artifact = index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap();
    let balances = runner::balances(artifact, &options);
    let deployment = Deployment {
        initcode: artifact.bytecode.as_deref().unwrap(),
        libraries: index.libraries(),
        chimera: false,
        start: StartBlock::FORGE,
        installs: &[],
        deployer: Address::ZERO,
        balances: &balances,
        set_up: true,
        host: Some(host(&options.env, index.root())),
        artifacts: Some(artifacts(&index)),
    };
    assert!(options.config.isolate);
    f(&deployment, &options);
}

/// A prank `setUp` left applies in the test, as forge 1.9.0 keeps its cheats' state from one
/// transaction to the next: `PrankFromSetUp.t.sol` at the gas `forge test` reports, with
/// isolate on and off.
#[test]
fn a_prank_set_up_left_applies_in_the_test() {
    for (contract, gas) in [
        ("StartPrankFromSetUpTest", [14_841, 10_341]),
        ("PrankFromSetUpTest", [14_840, 10_340]),
    ] {
        on_cheat_contract(
            &format!("cheats-{contract}"),
            contract,
            |deployment, options| {
                for (setting, isolate) in [true, false].into_iter().enumerate() {
                    let mut interp =
                        set_up(deployment, cheat_config(options, isolate), ()).unwrap();
                    let selector = keccak256("test_carried()");
                    let input = selector[..4].to_vec();
                    let intrinsic: u64 = 21_000
                        + input
                            .iter()
                            .map(|&byte| if byte == 0 { 4 } else { 16 })
                            .sum::<u64>();
                    let outcome = interp.transact(&Tx {
                        caller: SENDER,
                        origin: SENDER,
                        to: To::Call(TEST_CONTRACT),
                        value: U256::ZERO,
                        input,
                        gas_price: U256::ZERO,
                        gas_limit: GAS_LIMIT,
                        lists: TxLists::default(),
                    });
                    assert_eq!(
                        outcome,
                        Outcome::Halted(Halt::Stop),
                        "{contract}, isolate {isolate}"
                    );
                    assert_eq!(
                        interp.gas_used - intrinsic,
                        gas[setting],
                        "{contract}, isolate {isolate}"
                    );
                }
            },
        );
    }
}

/// `accessList`, `noAccessList`, `blobhashes` and `getBlobhashes` (`EnvCheats.t.sol`) at the
/// gas forge 1.10.1 reports, with isolate on and off: no call sees an access list, in its gas
/// or its warm accounts.
#[test]
fn the_access_list_and_blob_hash_cheats_run_as_forge_does() {
    on_cheat_contract("cheats-env", "EnvCheatsTest", |deployment, options| {
        // From `cast sig`, and forge 1.10.1's `forge test` with isolate on and off.
        for (name, selector, gas) in [
            ("test_access_lists", hex!("7ef07813"), [88_215, 35_715]),
            ("test_blob_hashes", hex!("64197467"), [67_157, 28_157]),
        ] {
            for (setting, isolate) in [true, false].into_iter().enumerate() {
                let mut interp = set_up(deployment, cheat_config(options, isolate), ()).unwrap();
                let intrinsic: u64 = 21_000
                    + selector
                        .iter()
                        .map(|&byte| if byte == 0 { 4 } else { 16 })
                        .sum::<u64>();
                let outcome = interp.transact(&Tx {
                    caller: SENDER,
                    origin: SENDER,
                    to: To::Call(TEST_CONTRACT),
                    value: U256::ZERO,
                    input: selector.to_vec(),
                    gas_price: U256::ZERO,
                    gas_limit: GAS_LIMIT,
                    lists: TxLists::default(),
                });
                assert_eq!(
                    outcome,
                    Outcome::Halted(Halt::Stop),
                    "{name}, isolate {isolate}"
                );
                assert_eq!(
                    interp.gas_used - intrinsic,
                    gas[setting],
                    "{name}, isolate {isolate}"
                );
            }
        }
    });
}

/// The concrete interpreter's config for the `cheats` fixture.
fn cheat_config(options: &Options, isolate: bool) -> ouroboros_concrete::Config {
    ouroboros_concrete::Config {
        hardfork: options.config.hardfork,
        cheatcodes: true,
        isolate,
        code_size_limit: options.config.code_size_limit,
        ..ouroboros_concrete::Config::default()
    }
}

/// A call from forge's sender to the test contract's `function`.
fn test_call(function: &str) -> Tx {
    Tx {
        caller: SENDER,
        origin: SENDER,
        to: To::Call(TEST_CONTRACT),
        value: U256::ZERO,
        input: keccak256(function)[..4].to_vec(),
        gas_price: U256::ZERO,
        gas_limit: GAS_LIMIT,
        lists: TxLists::default(),
    }
}

/// An emit still expected when a transaction ends fails it with forge's message, and one a
/// reverted transaction left is still expected in the next, as forge's executor keeps its
/// cheats' state.
#[test]
fn the_concrete_interpreter_judges_emits_still_expected_as_forge_does() {
    on_cheat_fixture("cheats-root-emits", |deployment, options| {
        let not_emitted = Outcome::Halted(Halt::Revert(cheatcode_error(NOT_EMITTED)));
        for isolate in [true, false] {
            let mut interp = set_up(deployment, cheat_config(options, isolate), ()).unwrap();
            assert_eq!(
                interp.transact(&test_call("unmet_root_emit()")),
                not_emitted,
                "isolate {isolate}"
            );
            let mut interp = set_up(deployment, cheat_config(options, isolate), ()).unwrap();
            assert_eq!(
                interp.transact(&test_call("quiet_root()")),
                Outcome::Halted(Halt::Stop),
                "isolate {isolate}"
            );
            assert!(
                matches!(
                    interp.transact(&test_call("expect_emit_then_revert()")),
                    Outcome::Halted(Halt::Revert(_))
                ),
                "isolate {isolate}"
            );
            assert_eq!(
                interp.transact(&test_call("quiet_root()")),
                not_emitted,
                "isolate {isolate}"
            );
        }
    });
}

/// A call or create still expected when a transaction ends fails it with forge's message (from
/// `forge test` on these functions). An expected call's count carries over to later
/// transactions, as forge never forgets it: a second call exceeds a count of one.
#[test]
fn the_concrete_interpreter_judges_calls_and_creates_still_expected_as_forge_does() {
    const CALL: &str = "expected call to 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f with data \
        0x9507d39a0000000000000000000000000000000000000000000000000000000000000005";
    const THIS: &str = "0x7fa9385be102ac3eac297483dd6233d62b3e1496";
    const EARLY: &str = "0x5615deb798bb3e4dfa0139dfa1b3d433cc23b72f";
    on_cheat_fixture("cheats-root-calls", |deployment, options| {
        let reverts = |message: &str| Outcome::Halted(Halt::Revert(cheatcode_error(message)));
        for isolate in [true, false] {
            let fresh = || set_up(deployment, cheat_config(options, isolate), ()).unwrap();
            for (function, message) in [
                (
                    "unmet_root_call()",
                    format!("{CALL} to be called 1 time, but was called 0 times"),
                ),
                (
                    "expected_twice_called_once()",
                    format!("{CALL} to be called 2 times, but was called 1 time"),
                ),
                (
                    "delegate_expected_called()",
                    format!(
                        "{CALL}, call type DelegateCall to be called 1 time, but was called 0 \
                         times"
                    ),
                ),
            ] {
                assert_eq!(
                    fresh().transact(&test_call(function)),
                    reverts(&message),
                    "{function}, isolate {isolate}"
                );
            }
            // The bytecode, `Made`'s, carries a metadata hash that changes with the fixture.
            for (function, kind, deployer) in [
                ("unmet_root_create()", "CREATE", THIS),
                ("create_by_another()", "CREATE", EARLY),
                ("create_of_another_kind()", "CREATE2", THIS),
                ("create_of_other_code()", "CREATE", THIS),
            ] {
                let Outcome::Halted(Halt::Revert(data)) = fresh().transact(&test_call(function))
                else {
                    panic!("{function}, isolate {isolate}: the create was not judged");
                };
                let message = String::from_utf8_lossy(&data);
                let start =
                    format!("expected {kind} call by address {deployer} for bytecode 0x6080604052");
                assert!(
                    data.starts_with(&cheatcode_error("")[..4])
                        && message.contains(&start)
                        && message.trim_end_matches('\0').ends_with(" but not found"),
                    "{function}, isolate {isolate}: {message}"
                );
            }
            let mut interp = fresh();
            assert_eq!(
                interp.transact(&test_call("counted_call()")),
                Outcome::Halted(Halt::Stop),
                "isolate {isolate}"
            );
            assert_eq!(
                interp.transact(&test_call("call_early()")),
                reverts(&format!(
                    "{CALL} to be called 1 time, but was called 2 times"
                )),
                "isolate {isolate}"
            );
        }
    });
}

/// What the concrete interpreter can't run of forge's snapshots, where forge swaps its
/// whole journal: a revert from a nested frame, or to a snapshot taken in a call `isolate`
/// runs as a transaction of its own. Without `isolate` that call is an ordinary one.
#[test]
fn the_concrete_interpreter_refuses_snapshot_reverts_it_cannot_follow() {
    on_cheat_fixture("cheats-refusals", |deployment, options| {
        let revert_to_state = keccak256("revertToState(uint256)");
        for (function, isolate, refused) in [
            ("nested_snapshot_revert()", true, true),
            ("nested_snapshot_revert()", false, true),
            ("isolated_snapshot_revert()", true, true),
            ("isolated_snapshot_revert()", false, false),
        ] {
            let mut interp = set_up(deployment, cheat_config(options, isolate), ()).unwrap();
            let outcome = interp.transact(&test_call(function));
            if refused {
                assert!(
                    matches!(
                        outcome,
                        Outcome::Unsupported { what: Unsupported::Cheatcode(selector), .. }
                            if selector[..] == revert_to_state[..4]
                    ),
                    "{function}, isolate {isolate}: {outcome:?}"
                );
            } else {
                assert_eq!(
                    outcome,
                    Outcome::Halted(Halt::Stop),
                    "{function}, isolate {isolate}"
                );
            }
        }
    });
}

fn the_cheat_fixture_at_forge_gas(deployment: &Deployment<'_, '_>, options: &Options) {
    // From `cast sig`, and forge 1.10.1's `forge test` with isolate on and with
    // `FOUNDRY_ISOLATE=false`; `test_mocks` and `test_clone_and_copy` at forge 1.9.0's gas,
    // whose behaviour the interpreter keeps there (the fixture's `foundry.toml`).
    let tests = [
        ("test_asserts", hex!("9db48622"), [12_562, 12_562]),
        (
            "test_assume_false_reverts_with_the_marker",
            hex!("90d1584a"),
            [3_877, 3_877],
        ),
        (
            "test_assumed_no_reverts",
            hex!("9d9ed514"),
            [1_057_077_028, 1_056_994_565],
        ),
        ("test_block_cheats", hex!("d1de47c8"), [214_995, 131_137]),
        (
            "test_cheat_account_hashes",
            hex!("77bfc81b"),
            [5_508, 5_508],
        ),
        (
            "test_cheat_calls_with_a_gas_allowance",
            hex!("b9bdf005"),
            [9_050, 9_050],
        ),
        ("test_clone_and_copy", hex!("2d1a7e28"), [859_231, 551_315]),
        (
            "test_copy_keeps_other_slots",
            hex!("3d26f6c5"),
            [325_895, 180_481],
        ),
        (
            "test_create_addresses",
            hex!("a925bde8"),
            [341_718, 280_236],
        ),
        ("test_delegations", hex!("086a7834"), [615_399, 433_759]),
        (
            "test_deploy_code_out_of_gas",
            hex!("8987ee82"),
            [24_296, 24_296],
        ),
        (
            "test_deploy_code_revert_meets_expected",
            hex!("052620fb"),
            [92_095, 36_739],
        ),
        (
            "test_deploy_codes",
            hex!("deb44d7c"),
            [2_523_007, 1_418_411],
        ),
        (
            "test_expected_calls",
            hex!("c1905f79"),
            [1_800_602, 1_120_000],
        ),
        (
            "test_expected_emits",
            hex!("3f6c98b0"),
            [2_585_780, 1_552_204],
        ),
        (
            "test_expected_revert_halts",
            hex!("f39d53fe"),
            [2_613_149, 2_523_403],
        ),
        (
            "test_expected_reverts",
            hex!("1bc746bd"),
            [1_057_046_980, 1_057_014_253],
        ),
        ("test_failed_asserts", hex!("427ffee4"), [49_329, 49_329]),
        ("test_load_and_deal_warm", hex!("f42c4120"), [9_587, 9_587]),
        ("test_mocks", hex!("043758d8"), [752_561, 501_702]),
        ("test_nonces", hex!("f1a404de"), [20_110, 20_110]),
        ("test_prank_delegate", hex!("399c4422"), [683_596, 578_454]),
        (
            "test_prank_in_flight",
            hex!("6c55029b"),
            [1_315_540, 951_996],
        ),
        ("test_prank_refusals", hex!("ffd414f6"), [654_336, 549_194]),
        (
            "test_prank_sender_and_origin",
            hex!("54d866fd"),
            [1_025_107, 748_531],
        ),
        ("test_prank_spending", hex!("5978ec05"), [943_512, 654_099]),
        ("test_read_callers", hex!("2512043c"), [7_900, 7_900]),
        ("test_recorded_logs", hex!("a71fe896"), [1_044_303, 684_319]),
        (
            "test_records",
            hex!("00b8aa04"),
            [1_057_332_216, 1_057_209_656],
        ),
        (
            "test_records_out_of_gas",
            hex!("437da7db"),
            [29_154_266, 6_549_870],
        ),
        (
            "test_refused_deploy_code_ends_expected",
            hex!("e4fc3382"),
            [693_992, 525_924],
        ),
        (
            "test_roll_and_blockhash",
            hex!("f3348268"),
            [68_777, 48_777],
        ),
        ("test_set_up_records", hex!("9f23d6f9"), [6_977, 6_977]),
        ("test_sign", hex!("cd371a0a"), [15_819, 13_319]),
        (
            "test_snapshot_from_set_up",
            hex!("6d9fd547"),
            [307_055, 175_441],
        ),
        ("test_snapshots", hex!("0e7e574e"), [366_654, 128_102]),
    ];
    for (setting, isolate) in [true, false].into_iter().enumerate() {
        let config = cheat_config(options, isolate);
        for (name, selector, gas) in tests {
            let mut interp = set_up(deployment, config, ()).unwrap();
            let outcome = interp.transact(&Tx {
                caller: SENDER,
                origin: SENDER,
                to: To::Call(TEST_CONTRACT),
                value: U256::ZERO,
                input: selector.to_vec(),
                gas_price: U256::ZERO,
                gas_limit: GAS_LIMIT,
                lists: TxLists::default(),
            });
            assert_eq!(
                outcome,
                Outcome::Halted(Halt::Stop),
                "{name}, isolate {isolate}"
            );
            let intrinsic: u64 = 21_000
                + selector
                    .iter()
                    .map(|&byte| if byte == 0 { 4 } else { 16 })
                    .sum::<u64>();
            assert_eq!(
                interp.gas_used - intrinsic,
                gas[setting],
                "{name}, isolate {isolate}"
            );
        }
    }
}

/// Both engines take the same targets, senders and named addresses from each fixture
/// contract's setUp state: the target and exclude getters return on the concrete world what
/// they return on the symbolic state, and the labelled actors are the same. A contract whose setup the
/// concrete side can't run, on a cheat it doesn't answer, is reported and not compared.
#[test]
fn the_fixtures_give_both_engines_the_same_invariant_plan() {
    let (mut equal, mut both_failed, mut unsupported, mut disagreements) =
        (0, Vec::new(), Vec::new(), Vec::new());
    for fixture in ["basic", "cancun", "chimera"] {
        let (root, index) = build_fixture(fixture, &format!("plan_{fixture}"));
        let mut options = Options::default();
        ouroboros_forge::settings::load(&root, &mut options).unwrap();
        for (artifact, options) in contracts(&root, &index, &options, None) {
            let mut pool = ExprPool::new();
            let symbolic = runner::plan(&mut pool, artifact, &index, &options);
            let concrete = fuzz::plan(artifact, &index, &options);
            match (symbolic, concrete) {
                (Ok(symbolic), Ok(concrete)) if symbolic == concrete => equal += 1,
                (Err(symbolic), Err(concrete)) => {
                    both_failed.push((artifact.name.clone(), symbolic, concrete));
                }
                (Ok(_), Err(concrete)) if concrete.contains("needs a cheat it doesn't run") => {
                    unsupported.push((artifact.name.clone(), concrete));
                }
                (symbolic, concrete) => disagreements.push((
                    artifact.name.clone(),
                    format!("engine {symbolic:?}, concrete {concrete:?}"),
                )),
            }
        }
    }
    eprintln!("equal {equal}, both failed {both_failed:?}, unsupported cheats {unsupported:?}");
    // Its getter's call runs out of gas on the concrete world, and the engine assumes it doesn't,
    // which bounds its verdict.
    let names: Vec<_> = (disagreements.iter())
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(names, ["AssumedGasGetterTest"], "{disagreements:#?}");
    assert!(equal > 0, "nothing was compared");
}
