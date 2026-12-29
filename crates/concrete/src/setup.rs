//! A test contract's deployment and `setUp()`, in the steps the symbolic runner's `set_up`
//! (`ouroboros-forge`, `runner.rs`) takes, from the same [`forge_env`] constants, so a
//! fuzzer starts from the world the engine starts its tests from.

use std::rc::Rc;

use alloy_primitives::{Address, U256};
use ouroboros_evm::forge_env::{
    self, CHEATCODES, CREATE2_DEPLOYER, GAS_LIMIT, INITIAL_BALANCE, LIBRARY_DEPLOYER, SENDER, SVM,
    StartBlock, TEST_CONTRACT,
};

use crate::{
    Account, ArtifactCode, Block, Code, Config, Halt, HostCheat, Interp, Outcome, Recorder,
    Storage, To, Tx, TxLists, World,
};

/// `setUp()`'s selector.
const SET_UP: [u8; 4] = [0x0a, 0x92, 0x54, 0xe4];

/// What a test contract's setup needs from its artifact and the run's options.
pub struct Deployment<'a, 'h> {
    /// The test contract's creation code, its libraries linked.
    pub initcode: &'a [u8],
    /// The creation code of each library, in the order forge deploys them, outside Chimera
    /// mode.
    pub libraries: &'a [Vec<u8>],
    /// Echidna's and Medusa's environment instead of forge's: only the history contract
    /// among the system accounts, no forge libraries, and [`Deployment::installs`].
    pub chimera: bool,
    /// The block the deployment starts in.
    pub start: StartBlock,
    /// In Chimera mode, what Echidna's `deployContracts` runs before the test contract, in
    /// order: each address with its initcode (the runner's `chimera_installs`), which a
    /// call from [`Deployment::deployer`] runs there.
    pub installs: &'a [(Address, Vec<u8>)],
    /// Who makes [`Deployment::installs`]' calls: Echidna's `deployer`.
    pub deployer: Address,
    /// The balances accounts get once the test contract is deployed, after `SENDER`'s:
    /// the runner's `balances`.
    pub balances: &'a [(Address, U256)],
    /// Whether the contract has `setUp()`.
    pub set_up: bool,
    /// The cheats the cheat table doesn't hold: [`Interp::host`].
    pub host: Option<Rc<HostCheat<'h>>>,
    /// What `getCode` and `deployCode` deploy: [`Interp::artifacts`].
    pub artifacts: Option<Rc<ArtifactCode<'h>>>,
}

/// The step of the setup that didn't succeed, and how it ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SetUpError {
    /// The library at this index of [`Deployment::libraries`].
    Library(usize, Outcome),
    /// The install at this index of [`Deployment::installs`], which returned no code.
    Install(usize, Outcome),
    Deployment(Outcome),
    SetUp(Outcome),
}

/// The world and block forge starts a test in, as the runner's `genesis` builds them:
/// `SENDER` with nonce 1 and all the wei there is, the test contract's address funded with
/// no code, the cheat and svm addresses with the one-byte code `0x00`, so Solidity's check
/// that a callee has code passes, and the system accounts. The block starts at `start`.
pub fn genesis(config: &Config, chimera: bool, start: StartBlock) -> (World, Block) {
    let code = |bytes: &[u8]| Rc::new(Code::new(bytes, config.hardfork));
    let mut world = World::default();
    let mut add = |address, code, balance, nonce, storage| {
        let account = Account {
            code,
            storage,
            balance,
            nonce,
        };
        world.accounts.insert(address, account);
    };
    add(SENDER, code(&[]), U256::MAX, 1, Storage::default());
    add(CHEATCODES, code(&[0x00]), U256::ZERO, 0, Storage::default());
    add(SVM, code(&[0x00]), U256::ZERO, 0, Storage::default());
    add(
        TEST_CONTRACT,
        code(&[]),
        INITIAL_BALANCE,
        0,
        Storage::default(),
    );
    for system in forge_env::system_accounts(chimera) {
        let mut storage = Storage::default();
        for (key, value) in system.storage {
            storage.insert(key, value);
        }
        add(
            system.address,
            code(system.code),
            U256::ZERO,
            system.nonce,
            storage,
        );
    }
    let block = Block {
        coinbase: Address::ZERO,
        timestamp: start.timestamp,
        number: start.number,
        prevrandao: U256::ZERO,
        gas_limit: U256::from(GAS_LIMIT),
        chain_id: U256::from(31337u16),
        basefee: U256::ZERO,
        blob_basefee: U256::from(1u8),
    };
    (world, block)
}

/// Deploys the test contract and runs its `setUp()`, as the runner's `set_up` does: from
/// [`genesis`], each library through the CREATE2 deployer outside Chimera mode, the test
/// contract by a create transaction from `SENDER`, which lands at `TEST_CONTRACT`, then the
/// balances, then `setUp()` from `SENDER`. Every transaction has forge's gas limit and a
/// gas price of zero, so Osaka's gas cap is off in the interpreter returned, as in forge.
/// A call leaves its sender's nonce as it was, as the engine's calls and the replay's
/// `run_call` do; the create bumps `SENDER`'s.
pub fn set_up<'h, R: Recorder>(
    deployment: &Deployment<'_, 'h>,
    config: Config,
    rec: R,
) -> Result<Interp<'h, R>, SetUpError> {
    let mut interp = start(deployment, config, rec);
    deploy(&mut interp, deployment)?;
    Ok(interp)
}

/// The interpreter [`set_up`] deploys in: at [`genesis`], with the deployment's cheats and
/// Osaka's gas cap off.
pub fn start<'h, R: Recorder>(
    deployment: &Deployment<'_, 'h>,
    config: Config,
    rec: R,
) -> Interp<'h, R> {
    let config = Config {
        tx_gas_cap: false,
        ..config
    };
    let (world, block) = genesis(&config, deployment.chimera, deployment.start);
    let mut interp = Interp::new(world, block, config, rec);
    interp.host.clone_from(&deployment.host);
    interp.artifacts.clone_from(&deployment.artifacts);
    interp
}

/// [`set_up`]'s deployment and `setUp()` in `interp`, from [`start`], which the caller can
/// prepare first, as a replay gives it the path's values.
pub fn deploy<R: Recorder>(
    interp: &mut Interp<'_, R>,
    deployment: &Deployment<'_, '_>,
) -> Result<(), SetUpError> {
    if deployment.chimera {
        for (index, (address, initcode)) in deployment.installs.iter().enumerate() {
            install(interp, deployment.deployer, *address, initcode)
                .map_err(|outcome| SetUpError::Install(index, outcome))?;
        }
    } else {
        for (index, library) in deployment.libraries.iter().enumerate() {
            let input = forge_env::library_deployment(library);
            let outcome = call(interp, LIBRARY_DEPLOYER, CREATE2_DEPLOYER, input);
            if !succeeded(&outcome) {
                return Err(SetUpError::Library(index, outcome));
            }
        }
    }
    let outcome = interp.transact_free(&tx(SENDER, To::Create, deployment.initcode.to_vec()));
    if !succeeded(&outcome) {
        return Err(SetUpError::Deployment(outcome));
    }
    interp.set_balance(SENDER, INITIAL_BALANCE);
    for &(address, balance) in deployment.balances {
        interp.set_balance(address, balance);
    }
    if deployment.set_up {
        let outcome = call(interp, SENDER, TEST_CONTRACT, SET_UP.to_vec());
        if !succeeded(&outcome) {
            return Err(SetUpError::SetUp(outcome));
        }
    }
    Ok(())
}

/// Runs `initcode` at the fresh account `address` as hevm runs a create transaction
/// Echidna makes there, and as the runner's `install` does: the account gets it as its code,
/// with nonce 1, a call from `deployer` with no calldata runs it, and what it returned is
/// then the account's code. `Err` with the outcome if it neither returned nor stopped.
fn install<R: Recorder>(
    interp: &mut Interp<'_, R>,
    deployer: Address,
    address: Address,
    initcode: &[u8],
) -> Result<(), Outcome> {
    let hardfork = interp.config.hardfork;
    let mut account = Account::with_code(Rc::new(Code::initcode(initcode, hardfork)));
    account.nonce = 1;
    interp.world.accounts.insert(address, account);
    let code = match call(interp, deployer, address, Vec::new()) {
        Outcome::Halted(Halt::Return(code)) => code,
        Outcome::Halted(Halt::Stop) => Vec::new(),
        outcome @ (Outcome::Halted(_)
        | Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::Rejected(_)
        | Outcome::AssertionFailed
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_)) => {
            return Err(outcome);
        }
    };
    if let Some(account) = interp.world.accounts.get_mut(&address) {
        account.code = Rc::new(Code::new(&code, hardfork));
    }
    Ok(())
}

fn tx(caller: Address, to: To, input: Vec<u8>) -> Tx {
    Tx {
        caller,
        origin: caller,
        to,
        value: U256::ZERO,
        input,
        gas_price: U256::ZERO,
        gas_limit: GAS_LIMIT,
        lists: TxLists::default(),
    }
}

/// A call transaction from `caller` to `to`, with `caller`'s nonce put back after it.
fn call<R: Recorder>(
    interp: &mut Interp<'_, R>,
    caller: Address,
    to: Address,
    input: Vec<u8>,
) -> Outcome {
    let nonce = interp
        .world
        .accounts
        .get(&caller)
        .map(|account| account.nonce);
    let outcome = interp.transact_free(&tx(caller, To::Call(to), input));
    match nonce {
        Some(nonce) => {
            if let Some(account) = interp.world.accounts.get_mut(&caller) {
                account.nonce = nonce;
            }
        }
        // The transaction made the account, with nothing in it but the nonce bump.
        None => {
            interp.world.accounts.shift_remove(&caller);
        }
    }
    outcome
}

fn succeeded(outcome: &Outcome) -> bool {
    matches!(outcome, Outcome::Halted(Halt::Stop | Halt::Return(_)))
}
