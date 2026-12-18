//! The forks the engine runs: what each changed that the engine models, the instructions,
//! the precompiles and the init code and `modexp` limits. Gas isn't modelled, so forks
//! that changed only gas are the same here, and none before Berlin is supported.

use alloy_primitives::{Address, U256};
use ouroboros_expr::precompile::Set;

/// A fork, in order: a later one has everything an earlier one has.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Hardfork {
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
    /// The fork forge's `evm_version` names, `None` for one the engine doesn't run.
    pub fn from_evm_version(name: &str) -> Option<Self> {
        Some(match name {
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

    /// The set of precompiles, with their gas costs, this fork has.
    pub fn precompiles(self) -> Set {
        match self {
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
            0x01..=0x09 => true,
            0x0a => self >= Self::Cancun,
            0x0b..=0x11 => self >= Self::Prague,
            0x100 => self >= Self::Osaka,
            _ => false,
        }
    }
}
