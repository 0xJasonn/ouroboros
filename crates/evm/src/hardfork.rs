//! The forks the engine runs, evm2's `SpecId`s from Frontier to Osaka: what each changed that
//! the engine models, the instructions, the precompiles and the init code and `modexp` limits.
//! Gas isn't modelled, so forks that changed only gas are the same here; the concrete
//! interpreter prices each.

use alloy_primitives::{Address, U256};
use ouroboros_expr::precompile::Set;

/// A fork, in order: a later one has everything an earlier one has.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Hardfork {
    Frontier,
    /// `DELEGATECALL` (EIP-7), and a create whose code deposit runs out of gas fails (EIP-2).
    Homestead,
    /// EIP-150: state access repriced, and a call or create passes on at most all but a 64th
    /// of the gas left.
    TangerineWhistle,
    /// EIP-161: an account with no code, nonce or balance is as one that doesn't exist, a new
    /// contract starts at nonce 1, and the limit on deployed code (EIP-170).
    SpuriousDragon,
    /// `REVERT`, `RETURNDATASIZE`, `RETURNDATACOPY`, `STATICCALL`, and the `modexp` and BN254
    /// precompiles.
    Byzantium,
    /// Constantinople as it shipped (evm2's `PETERSBURG`, which forge's `constantinople` runs
    /// too): the shifts, `EXTCODEHASH` and `CREATE2`.
    Petersburg,
    /// `CHAINID`, `SELFBALANCE` and the `blake2f` precompile.
    Istanbul,
    /// Accounts and slots warm and cold (EIP-2929), and access lists.
    Berlin,
    /// `BASEFEE` (EIP-3198).
    London,
    /// `DIFFICULTY` becomes `PREVRANDAO` (EIP-4399), which the engine treats alike.
    Paris,
    /// `PUSH0` (EIP-3855), and the limit on init code (EIP-3860).
    Shanghai,
    /// Transient storage, `MCOPY`, `BLOBHASH`, `BLOBBASEFEE` and the point evaluation
    /// precompile.
    Cancun,
    /// The BLS12-381 precompiles (EIP-2537).
    Prague,
    /// `CLZ` (EIP-7939), `p256verify` (EIP-7951) and the limit on `modexp`'s lengths
    /// (EIP-7823). forge 1.10.1's default.
    #[default]
    Osaka,
}

impl Hardfork {
    /// Every fork, oldest first.
    pub const ALL: [Self; 14] = [
        Self::Frontier,
        Self::Homestead,
        Self::TangerineWhistle,
        Self::SpuriousDragon,
        Self::Byzantium,
        Self::Petersburg,
        Self::Istanbul,
        Self::Berlin,
        Self::London,
        Self::Paris,
        Self::Shanghai,
        Self::Cancun,
        Self::Prague,
        Self::Osaka,
    ];

    /// The fork forge's `evm_version` names, `None` for one the engine doesn't run.
    pub fn from_evm_version(name: &str) -> Option<Self> {
        Some(match name {
            "homestead" => Self::Homestead,
            "tangerineWhistle" => Self::TangerineWhistle,
            "spuriousDragon" => Self::SpuriousDragon,
            "byzantium" => Self::Byzantium,
            "constantinople" | "petersburg" => Self::Petersburg,
            "istanbul" => Self::Istanbul,
            "berlin" => Self::Berlin,
            "london" => Self::London,
            "paris" => Self::Paris,
            "shanghai" => Self::Shanghai,
            "cancun" => Self::Cancun,
            "prague" => Self::Prague,
            "osaka" => Self::Osaka,
            _ => return None,
        })
    }

    /// A new contract's nonce: 1 from Spurious Dragon (EIP-161), 0 before.
    pub fn created_nonce(self) -> u64 {
        u64::from(self >= Self::SpuriousDragon)
    }

    /// The set of precompiles, with their gas costs, this fork has.
    pub fn precompiles(self) -> Set {
        match self {
            Self::Frontier | Self::Homestead | Self::TangerineWhistle | Self::SpuriousDragon => {
                Set::Frontier
            }
            Self::Byzantium | Self::Petersburg => Set::Byzantium,
            Self::Istanbul => Set::Istanbul,
            Self::Berlin | Self::London | Self::Paris | Self::Shanghai => Set::Berlin,
            Self::Cancun => Set::Cancun,
            Self::Prague => Set::Prague,
            Self::Osaka => Set::Osaka,
        }
    }

    /// Whether this fork has a precompile at `address`.
    pub fn has_precompile(self, address: Address) -> bool {
        let Ok(index) = u16::try_from(U256::from_be_slice(address.as_slice())) else {
            return false;
        };
        match index {
            0x01..=0x04 => true,
            0x05..=0x08 => self >= Self::Byzantium,
            0x09 => self >= Self::Istanbul,
            0x0a => self >= Self::Cancun,
            0x0b..=0x11 => self >= Self::Prague,
            0x100 => self >= Self::Osaka,
            _ => false,
        }
    }
}
