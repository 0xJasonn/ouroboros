//! The setup driver: deployment, libraries, balances and `setUp()` as the symbolic runner
//! does them. Equality with the runner's states on real artifacts is checked apart.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::{Address, U256, address, hex};
use ouroboros_concrete::setup::{Deployment, SetUpError, genesis, set_up};
use ouroboros_concrete::{Config, Halt, Interp, Outcome, Semantics, To, Tx, TxLists, Unsupported};
use ouroboros_evm::HISTORY;
use ouroboros_evm::forge_env::{
    CHEATCODES, CREATE2_DEPLOYER, INITIAL_BALANCE, LIBRARY_DEPLOYER, SENDER, StartBlock,
    TEST_CONTRACT,
};

/// `PUSH1 1 PUSH0 SSTORE STOP`: any call sets slot 0 to 1.
const RUNTIME: [u8; 5] = hex!("60015f5500");

/// Copies the code after its 10-byte prefix to memory and returns `len` bytes of it.
fn initcode(runtime: &[u8]) -> Vec<u8> {
    let len = u8::try_from(runtime.len()).unwrap();
    let mut code = vec![0x60, len, 0x60, 0x0a, 0x5f, 0x39, 0x60, len, 0x5f, 0xf3];
    code.extend_from_slice(runtime);
    code
}

/// Where the CREATE2 deployer puts `initcode(&RUNTIME)` with salt 0, from `cast create2`.
const LIBRARY: Address = address!("0x4559Ae4ec36a0E28eFCB9eA50e37130d42C3e293");

fn deployment<'a>(initcode: &'a [u8], libraries: &'a [Vec<u8>]) -> Deployment<'a, 'static> {
    Deployment {
        initcode,
        libraries,
        chimera: false,
        start: StartBlock::FORGE,
        installs: &[],
        deployer: Address::ZERO,
        balances: &[],
        set_up: true,
        host: None,
        artifacts: None,
    }
}

fn run<'h>(deployment: &Deployment<'_, 'h>) -> Result<Interp<'h, ()>, SetUpError> {
    let config = Config {
        cheatcodes: true,
        ..Config::default()
    };
    set_up(deployment, config, ())
}

fn slot0(interp: &Interp<'_, ()>, at: Address) -> Option<U256> {
    interp.world.accounts[&at].storage.get(&U256::ZERO).copied()
}

#[test]
fn the_test_contract_lands_at_its_address_and_set_up_runs_there() {
    let initcode = initcode(&RUNTIME);
    let interp = run(&deployment(&initcode, &[])).unwrap();
    let test = &interp.world.accounts[&TEST_CONTRACT];
    assert_eq!(test.code.bytes(), RUNTIME);
    // EIP-161's nonce, and genesis's balance, which the create kept.
    assert_eq!((test.nonce, test.balance), (1, INITIAL_BALANCE));
    assert_eq!(slot0(&interp, TEST_CONTRACT), Some(U256::from(1u8)));
    // The create bumped the sender's nonce, and `setUp()`, a call, left it.
    let sender = &interp.world.accounts[&SENDER];
    assert_eq!((sender.nonce, sender.balance), (2, INITIAL_BALANCE));
    // `setUp()` ran with forge's 2^30 gas at Osaka: the cap is off from here on.
    assert!(!interp.config.tx_gas_cap);
}

#[test]
fn without_set_up_the_contract_is_only_deployed() {
    let initcode = initcode(&RUNTIME);
    let interp = run(&Deployment {
        set_up: false,
        ..deployment(&initcode, &[])
    })
    .unwrap();
    assert_eq!(slot0(&interp, TEST_CONTRACT), None);
}

#[test]
fn balances_follow_the_sender_s_and_make_accounts() {
    let initcode = initcode(&RUNTIME);
    let fresh = address!("0x0000000000000000000000000000000000010000");
    let balances = [(fresh, U256::from(7u8)), (SENDER, U256::from(5u8))];
    let interp = run(&Deployment {
        balances: &balances,
        ..deployment(&initcode, &[])
    })
    .unwrap();
    assert_eq!(interp.world.accounts[&fresh].balance, U256::from(7u8));
    // Set after `INITIAL_BALANCE`, so it wins.
    assert_eq!(interp.world.accounts[&SENDER].balance, U256::from(5u8));
}

#[test]
fn libraries_go_through_the_create2_deployer_and_leave_their_deployer_untouched() {
    let initcode = initcode(&RUNTIME);
    let libraries = [initcode.clone()];
    let interp = run(&deployment(&initcode, &libraries)).unwrap();
    assert_eq!(interp.world.accounts[&LIBRARY].code.bytes(), RUNTIME);
    // Its nonce was put back, and with nothing else in it the account is gone.
    assert!(!interp.world.accounts.contains_key(&LIBRARY_DEPLOYER));
    // The deployer's own nonce counts the create, as a CREATE2 does.
    assert_eq!(interp.world.accounts[&CREATE2_DEPLOYER].nonce, 2);
}

#[test]
fn a_library_deployer_with_a_balance_keeps_nonce_zero() {
    let initcode = initcode(&RUNTIME);
    let libraries = [initcode.clone()];
    let balances = [(LIBRARY_DEPLOYER, INITIAL_BALANCE)];
    let interp = run(&Deployment {
        balances: &balances,
        ..deployment(&initcode, &libraries)
    })
    .unwrap();
    let deployer = &interp.world.accounts[&LIBRARY_DEPLOYER];
    assert_eq!((deployer.nonce, deployer.balance), (0, INITIAL_BALANCE));
}

/// Nor the EIP-2935 history contract, which Echidna and Medusa don't deploy.
#[test]
fn chimera_mode_has_no_create2_deployer_and_deploys_no_library() {
    let initcode = initcode(&RUNTIME);
    let libraries = [initcode.clone()];
    let interp = run(&Deployment {
        chimera: true,
        start: StartBlock::FORGE,
        ..deployment(&initcode, &libraries)
    })
    .unwrap();
    assert!(!interp.world.accounts.contains_key(&CREATE2_DEPLOYER));
    assert!(!interp.world.accounts.contains_key(&HISTORY));
    assert!(!interp.world.accounts.contains_key(&LIBRARY));
    let (world, _) = genesis(&Config::default(), false, StartBlock::FORGE);
    assert!(world.accounts.contains_key(&CREATE2_DEPLOYER));
    assert!(world.accounts.contains_key(&HISTORY));
}

/// Echidna's `deployer`, which runs `deployContracts`.
const DEPLOYER: Address = address!("0x0000000000000000000000000000000000030000");

#[test]
fn chimera_installs_run_their_initcode_in_place_and_keep_what_it_returns() {
    let initcode = initcode(&RUNTIME);
    let library = address!("0x0000000000000000000000000000000000000f01");
    // `RUNTIME` as initcode stores 1 in slot 0 and stops, which leaves no code.
    let installs = [
        (library, initcode.clone()),
        (
            address!("0x0000000000000000000000000000000000000f09"),
            RUNTIME.to_vec(),
        ),
    ];
    let interp = run(&Deployment {
        chimera: true,
        start: StartBlock::FORGE,
        installs: &installs,
        deployer: DEPLOYER,
        ..deployment(&initcode, &[])
    })
    .unwrap();
    let installed = &interp.world.accounts[&library];
    assert_eq!((installed.code.bytes(), installed.nonce), (&RUNTIME[..], 1));
    assert_eq!(slot0(&interp, library), None);
    let stopped = &interp.world.accounts[&installs[1].0];
    assert_eq!((stopped.code.bytes(), stopped.nonce), (&[][..], 1));
    assert_eq!(slot0(&interp, installs[1].0), Some(U256::from(1u8)));
    // A call: the deployer's nonce is put back, and with nothing else it has no account.
    assert!(!interp.world.accounts.contains_key(&DEPLOYER));
    // CALLER PUSH0 SSTORE STOP: the deployer runs it.
    let caller = address!("0x0000000000000000000000000000000000000f0c");
    let installs = [(caller, hex!("335f5500").to_vec())];
    let interp = run(&Deployment {
        chimera: true,
        start: StartBlock::FORGE,
        installs: &installs,
        deployer: DEPLOYER,
        ..deployment(&initcode, &[])
    })
    .unwrap();
    assert_eq!(
        slot0(&interp, caller),
        Some(U256::from_be_slice(DEPLOYER.as_slice()))
    );
    // Outside Chimera mode installs are forge's libraries' business, so none run.
    let interp = run(&Deployment {
        installs: &installs,
        deployer: DEPLOYER,
        ..deployment(&initcode, &[])
    })
    .unwrap();
    assert!(!interp.world.accounts.contains_key(&library));
}

#[test]
fn a_failing_step_says_which() {
    // PUSH0 PUSH0 REVERT
    let reverts = hex!("5f5ffd").to_vec();
    assert_eq!(
        run(&deployment(&reverts, &[])).err(),
        Some(SetUpError::Deployment(Outcome::Halted(Halt::Revert(
            Vec::new()
        ))))
    );
    let initcode = initcode(&RUNTIME);
    let libraries = [initcode.clone(), reverts];
    assert!(matches!(
        run(&deployment(&initcode, &libraries)),
        Err(SetUpError::Library(1, Outcome::Halted(Halt::Revert(_))))
    ));
    // The second library at the same address as the first collides, and the CREATE2
    // deployer reverts.
    let twice = [initcode.clone(), initcode.clone()];
    assert!(matches!(
        run(&deployment(&initcode, &twice)),
        Err(SetUpError::Library(1, Outcome::Halted(Halt::Revert(_))))
    ));
    let at = address!("0x0000000000000000000000000000000000000f01");
    let installs = [
        (at, initcode.clone()),
        (
            address!("0x0000000000000000000000000000000000000f02"),
            hex!("5f5ffd").to_vec(),
        ),
    ];
    assert_eq!(
        run(&Deployment {
            chimera: true,
            start: StartBlock::FORGE,
            installs: &installs,
            deployer: DEPLOYER,
            ..deployment(&initcode, &[])
        })
        .err(),
        Some(SetUpError::Install(
            1,
            Outcome::Halted(Halt::Revert(Vec::new()))
        ))
    );
}

#[test]
fn a_set_up_calling_a_cheat_not_answered_names_its_selector() {
    // PUSH4 ffi(string[]) PUSH1 0xe0 SHL PUSH0 MSTORE, then CALL(GAS, cheats, 0, 0, 4, 0, 0)
    let mut runtime = hex!("638916046760e01b5f525f5f60045f5f73").to_vec();
    runtime.extend_from_slice(CHEATCODES.as_slice());
    runtime.extend(hex!("5af100"));
    let initcode = initcode(&runtime);
    let Err(SetUpError::SetUp(Outcome::Unsupported { what, address, .. })) =
        run(&deployment(&initcode, &[]))
    else {
        panic!("setUp() ran");
    };
    assert_eq!(
        (what, address),
        (Unsupported::Cheatcode(hex!("89160467")), TEST_CONTRACT)
    );
}

/// `vm.fee(7)`, then STOP.
fn sets_the_fee() -> Vec<u8> {
    // PUSH4 fee(uint256) PUSH1 0xe0 SHL PUSH0 MSTORE PUSH1 7 PUSH1 4 MSTORE, then
    // CALL(GAS, cheats, 0, 0, 36, 0, 0)
    let mut code = hex!("6339b37ab060e01b5f5260076004525f5f60245f5f73").to_vec();
    code.extend_from_slice(CHEATCODES.as_slice());
    code.extend(hex!("5af100"));
    code
}

/// No transaction pays a base fee that a contract installed before the test contract set.
#[test]
fn a_test_contract_deploys_after_an_install_that_set_the_fee() {
    let installs = [(LIBRARY, sets_the_fee())];
    let initcode = initcode(&RUNTIME);
    let interp = run(&Deployment {
        chimera: true,
        installs: &installs,
        deployer: DEPLOYER,
        ..deployment(&initcode, &[])
    })
    .unwrap();
    assert_eq!(interp.block.basefee, U256::from(7u8));
}

/// The block keeps `setUp`'s base fee between transactions, where the fuzzer hands it to the
/// engine, so its workers see the fee too.
#[test]
fn the_block_keeps_the_fee_between_transactions() {
    // With calldata of over 4 bytes it stops at once.
    let mut runtime = hex!("60043611600057").to_vec();
    runtime.extend(sets_the_fee());
    runtime[5] = u8::try_from(runtime.len()).unwrap();
    runtime.extend(hex!("5b00"));
    let initcode = initcode(&runtime);
    let config = Config {
        cheatcodes: true,
        semantics: Semantics::Engine,
        ..Config::default()
    };
    let mut interp = set_up(&deployment(&initcode, &[]), config, ()).unwrap();
    let outcome = interp.transact_free(&Tx {
        to: To::Call(TEST_CONTRACT),
        input: vec![0; 5],
        caller: SENDER,
        origin: SENDER,
        value: U256::ZERO,
        gas_price: U256::ZERO,
        gas_limit: 1_000_000,
        lists: TxLists::default(),
    });
    assert_eq!(outcome, Outcome::Halted(Halt::Stop));
    assert_eq!(interp.block.basefee, U256::from(7u8));
}
