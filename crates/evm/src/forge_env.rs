//! The environment forge's test executor starts a test in: its sender, the test contract's
//! address and balance, the gas limit, and the accounts it deploys besides the test
//! contract. The symbolic runner (`ouroboros-forge`) and the concrete fuzzer both start
//! from it, so a state one reaches is a state the other can reach.

use std::collections::BTreeMap;

use alloy_primitives::{Address, B256, U256, address, b256};

use crate::{HISTORY, HISTORY_CODE};

pub use ouroboros_expr::precompile::GAS_LIMIT;

/// Foundry's default sender, which deploys the test contract.
pub const SENDER: Address = address!("0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38");

/// Foundry's cheatcode address, `address(uint160(uint256(keccak256("hevm cheat code"))))`, whose
/// storage slot `"failed"` DSTest sets on a failure. Echidna and Medusa answer cheats there too.
pub const CHEATCODES: Address = address!("0x7109709ECfa91a80626fF3989D68f67F5b1DD12D");

/// What `EXTCODEHASH` gives for the cheatcode account, which forge (1.8.5, and 1.9.0) gives code
/// `0x00` but this hash, not the hash of that code; halmos gives the same. svm's account, which
/// forge doesn't have, hashes to 0.
pub const CHEATCODES_CODE_HASH: B256 =
    b256!("0xb0450508e5a2349057c3b4c9c84524d62be4bb17e565dbe2df34725a26872291");

/// Where the sender's first create, at nonce 1, deploys the test contract.
pub const TEST_CONTRACT: Address = address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496");

/// What forge credits the test contract with before its constructor runs
/// (`initial_balance` in foundry.toml).
pub const INITIAL_BALANCE: U256 = U256::from_limbs([u64::MAX, u32::MAX as u64, 0, 0]);

/// The memory a frame may grow to: the most words `w` whose expansion cost, `3w + w²/512`
/// gas, is within `GAS_LIMIT`. A frame never has more gas than its transaction, so
/// growing past this runs out of gas in forge and in the replay: a path the engine halts
/// with `Halt::MemoryLimit` is one that halts exceptionally there too, and the cap leaves
/// no behaviour out.
#[expect(
    clippy::cast_possible_truncation,
    reason = "about 23.7 million, which fits a usize of 32 bits"
)]
pub const MEMORY_LIMIT: usize = {
    // The cost at `high` is always over the limit.
    let (mut low, mut high) = (0u64, 1u64 << 32);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if 3 * mid + mid * mid / 512 <= GAS_LIMIT {
            low = mid;
        } else {
            high = mid;
        }
    }
    32 * low as usize
};

/// The CREATE2 deployer forge's test executor starts with, through which it deploys the
/// libraries contracts are linked against.
pub const CREATE2_DEPLOYER: Address = address!("0x4e59b44847b379578588920cA78FbF26c0B4956C");

/// The account forge deploys libraries from, which it gives the test contract's initial
/// balance once the test contract is deployed, whether there are libraries or not.
pub const LIBRARY_DEPLOYER: Address = address!("0x1F95D37F27EA0dEA9C252FC09D5A6eaA97647353");

/// forge's `console.log` address, whose calls forge's cheats treat as cheat calls.
pub const CONSOLE: Address = address!("0x000000000000000000636F6e736F6c652e6c6f67");

/// halmos's symbolic test cheatcodes, `address(uint160(uint256(keccak256("svm cheat code"))))`.
pub const SVM: Address = address!("0xF3993A62377BCD56AE39D773740A5390411E8BC9");

/// An account forge's test executor starts with, which the replay starts with too.
pub struct SystemAccount {
    pub address: Address,
    pub code: &'static [u8],
    pub nonce: u64,
    pub storage: BTreeMap<U256, U256>,
}

/// The accounts forge 1.8.5's test executor adds besides the cheatcode account, with
/// their code, nonce and storage: the CREATE2 deployer, the account that deployed it, and
/// the EIP-2935 history contract holding block 0's hash, which forge's in-memory database
/// gives as `keccak256("0")`. Probed under `forge test` at `evm_version = "osaka"`.
/// Unlike forge, the engine also gives halmos's svm address one byte of code (0x00), so
/// Solidity's code-size check passes on high-level svm calls: `EXTCODESIZE` of svm is 1 here
/// and 0 under forge, which can give a replay mismatch but never a wrong PASS.
///
/// In Chimera mode none: Echidna empties hevm's accounts before it deploys, and Medusa's
/// genesis holds only its senders, deployer and cheat code stubs, so a symbolic address
/// can't call a CREATE2 deployer or the history contract there.
pub fn system_accounts(chimera: bool) -> Vec<SystemAccount> {
    if chimera {
        return Vec::new();
    }
    let all = [
        SystemAccount {
            address: CREATE2_DEPLOYER,
            code: &alloy_primitives::hex!(
                "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3"
            ),
            nonce: 1,
            storage: BTreeMap::new(),
        },
        SystemAccount {
            address: address!("0x3fAB184622Dc19b6109349B94811493BF2a45362"),
            code: &[],
            nonce: 1,
            storage: BTreeMap::new(),
        },
        SystemAccount {
            address: HISTORY,
            code: HISTORY_CODE,
            nonce: 0,
            storage: BTreeMap::from([(
                U256::ZERO,
                U256::from_be_bytes(alloy_primitives::keccak256("0").0),
            )]),
        },
    ];
    all.into()
}

/// The call forge's library deployer makes to the CREATE2 deployer to deploy a library
/// whose creation code is `code`: salt 0, then the code.
pub fn library_deployment(code: &[u8]) -> Vec<u8> {
    let mut calldata = vec![0; 32];
    calldata.extend_from_slice(code);
    calldata
}

/// The block a test starts in, before the test contract is deployed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StartBlock {
    pub timestamp: U256,
    pub number: U256,
}

impl StartBlock {
    /// forge's default block, which Medusa's first block after its genesis matches.
    pub const FORGE: Self = Self {
        timestamp: U256::from_limbs([1, 0, 0, 0]),
        number: U256::from_limbs([1, 0, 0, 0]),
    };
    /// Echidna's `initialTimestamp` and `initialBlockNumber`, Byzantium's first block.
    pub const ECHIDNA: Self = Self {
        timestamp: U256::from_limbs([1_524_785_992, 0, 0, 0]),
        number: U256::from_limbs([4_370_000, 0, 0, 0]),
    };
}
