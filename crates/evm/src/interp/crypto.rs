//! forge's `vm.addr`, `vm.sign` and `vm.signCompact`, its cheats that sign and attach EIP-7702
//! delegations, and the `ecrecover` precompile. A key or signature the path doesn't decide is
//! valid or not splits the call first ([`Machine::validity_split`]), so each runs with its
//! outcome known: a key outside `[1, n)` reverts as forge does, and a signature the precompile
//! rejects returns no data.

use std::rc::Rc;

use alloy_primitives::{Address, B256, U256, address, keccak256};
use ouroboros_expr::crypto::{self, SECP256K1_ORDER};
use ouroboros_expr::{BinOp, ExprId, ExprPool};

use super::account::{Lookup, Resolved};
use super::cheat::table::{self, DelegationArg};
use super::cheat::{Ret, arg, cheatcode_error, concrete_arg};
use super::{Exit, Machine, Next, StuckReason};
use crate::calldata::padded;
use crate::hardfork::Hardfork;
use crate::memory::Byte;
use crate::program::Program;
use crate::word::{self, Word, well_sorted};

/// The `ecrecover` precompile.
pub(super) const ECRECOVER: Address = address!("0x0000000000000000000000000000000000000001");

/// A cheat that takes a private key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Signer {
    Addr,
    Sign,
    SignCompact,
}

impl Signer {
    /// The name forge puts before its errors.
    pub fn name(self) -> &'static str {
        match self {
            Self::Addr => "addr",
            Self::Sign => "sign",
            Self::SignCompact => "signCompact",
        }
    }

    pub(super) fn by_selector(selector: [u8; 4]) -> Option<Self> {
        [
            ("addr(uint256)", Self::Addr),
            ("sign(uint256,bytes32)", Self::Sign),
            ("signCompact(uint256,bytes32)", Self::SignCompact),
        ]
        .into_iter()
        .find(|(signature, _)| keccak256(signature).get(..4) == Some(selector.as_slice()))
        .map(|(_, signer)| signer)
    }
}

/// When `key` isn't a private key, with what forge says then, in the order forge checks.
pub(super) fn invalid_key(pool: &mut ExprPool, key: ExprId) -> [(ExprId, String); 2] {
    let zero = pool.word(U256::ZERO);
    let order = pool.word(SECP256K1_ORDER);
    let below = well_sorted(pool.ult(key, order));
    [
        (well_sorted(pool.eq(key, zero)), String::from(ZERO_KEY)),
        (well_sorted(pool.not(below)), large_key()),
    ]
}

const ZERO_KEY: &str = "private key cannot be 0";

fn large_key() -> String {
    format!("private key must be less than the Secp256k1 curve order ({SECP256K1_ORDER})")
}

/// Why forge refuses `key` as a private key, as `invalid_key` puts it for a symbolic one.
pub fn key_error(key: U256) -> Option<String> {
    if key.is_zero() {
        Some(String::from(ZERO_KEY))
    } else if key >= SECP256K1_ORDER {
        Some(large_key())
    } else {
        None
    }
}

/// `ecrecover`'s arguments, the first 128 bytes of its input with zeros past the end, and
/// what it returns for them, a word.
pub(super) fn recovered(pool: &mut ExprPool, input: &[Byte]) -> ExprId {
    let input = padded(input, U256::ZERO, 128, Byte::Concrete(0));
    let [digest, v, r, s] = [0, 1, 2, 3].map(|index| {
        let bytes = input.get(index * 32..index * 32 + 32).unwrap_or_default();
        word::from_bytes(pool, bytes).expr(pool)
    });
    well_sorted(pool.ecrecover(digest, v, r, s))
}

impl Machine {
    /// `vm.addr`, `vm.sign` or `vm.signCompact` with `args`, once [`Self::validity_split`]
    /// decided whether the key is one.
    pub(super) fn signer_cheat(
        &mut self,
        pool: &mut ExprPool,
        signer: Signer,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let key = arg(pool, args, 0).expr(pool);
        for (cond, message) in invalid_key(pool, key) {
            match self.decided(pool, cond) {
                Some(true) => {
                    let message = format!("vm.{}: {message}", signer.name());
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                Some(false) => {}
                // The call split on it already.
                None => return Err(Exit::Stuck(StuckReason::SymbolicCheatArgument)),
            }
        }
        let words = match signer {
            Signer::Addr => vec![well_sorted(pool.vm_addr(key))],
            Signer::Sign | Signer::SignCompact => {
                let digest = arg(pool, args, 1).expr(pool);
                let [v, r, s] = pool
                    .vm_sign(key, digest)
                    .unwrap_or_else(|error| [well_sorted(Err(error)); 3]);
                if signer == Signer::Sign {
                    vec![v, r, s]
                } else {
                    // EIP-2098: the parity in the top bit of `s`.
                    let base = pool.word(U256::from(27u8));
                    let parity = well_sorted(pool.bin(BinOp::Sub, v, base));
                    let shift = pool.word(U256::from(255u8));
                    let top = well_sorted(pool.bin(BinOp::Shl, shift, parity));
                    vec![r, well_sorted(pool.bin(BinOp::Or, s, top))]
                }
            }
        };
        let mut returned = Vec::new();
        for id in words {
            let word = Word::from_expr(pool, id);
            returned.extend(word::to_bytes(pool, word));
        }
        self.cheat_return(pool, ret, returned, true)
    }

    /// `signDelegation` and `signAndAttachDelegation` (`attach`), as forge 1.9 runs them
    /// outside a broadcast, on concrete arguments. A path whose arguments are symbolic is
    /// stuck; one Solidity can't pass (past a `uint64` or `bool`) is `unsupported`.
    pub(super) fn sign_delegation(
        &mut self,
        pool: &mut ExprPool,
        (attach, third): (bool, DelegationArg),
        args: &[Byte],
        ret: Ret,
        unsupported: impl Fn() -> Exit,
    ) -> Result<Next, Exit> {
        let name = if attach {
            "signAndAttachDelegation"
        } else {
            "signDelegation"
        };
        let implementation =
            narrow_address(concrete_arg(pool, args, 0)?).ok_or_else(&unsupported)?;
        let key = concrete_arg(pool, args, 1)?;
        // alloy's signer refuses a key outside [1, n), with k256's words.
        let Some(signer) = crypto::address(key) else {
            let message = format!("vm.{name}: signature error");
            return self.cheat_return(pool, ret, cheatcode_error(&message), false);
        };
        let signer = Address::from_word(B256::from(signer));
        let (nonce, cross_chain) = match third {
            DelegationArg::Nonce => {
                let nonce = u64::try_from(concrete_arg(pool, args, 2)?);
                (Some(nonce.map_err(|_| unsupported())?), false)
            }
            DelegationArg::CrossChain => {
                let flag =
                    table::bool_arg(concrete_arg(pool, args, 2)?).ok_or_else(&unsupported)?;
                (None, flag)
            }
            DelegationArg::Absent => (None, false),
        };
        let nonce = match nonce {
            Some(nonce) => nonce,
            None => match self.next_delegation_nonce(pool, signer)? {
                Ok(nonce) => nonce,
                Err(cond) => return Ok(Next::Split { cond }),
            },
        };
        let chain_id = self.delegation_chain(cross_chain)?;
        let digest = crypto::delegation_digest(chain_id, implementation, nonce);
        let signed = crypto::sign(key, digest).ok_or_else(&unsupported)?;
        let parity = u8::from(signed.v == U256::from(28u8));
        if attach {
            match self.write_delegation(
                pool,
                name,
                (implementation, nonce, chain_id),
                (parity, signed.r, signed.s),
            )? {
                Written::Done => {}
                Written::Refused(message) => {
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                Written::Split(cond) => return Ok(Next::Split { cond }),
            }
        }
        let words = [
            U256::from(parity),
            signed.r,
            signed.s,
            U256::from(nonce),
            U256::from_be_slice(implementation.as_slice()),
        ];
        let returned = words
            .into_iter()
            .flat_map(|value| word::to_bytes(pool, Word::Concrete(value)))
            .collect();
        self.cheat_return(pool, ret, returned, true)
    }

    /// `attachDelegation`, with a `crossChain` argument (`cross_chain_arg`) or without, as
    /// [`Self::sign_delegation`] takes its arguments.
    pub(super) fn attach_delegation(
        &mut self,
        pool: &mut ExprPool,
        cross_chain_arg: bool,
        args: &[Byte],
        ret: Ret,
        unsupported: impl Fn() -> Exit,
    ) -> Result<Next, Exit> {
        let parity = u8::try_from(concrete_arg(pool, args, 0)?).map_err(|_| unsupported())?;
        let r = concrete_arg(pool, args, 1)?;
        let s = concrete_arg(pool, args, 2)?;
        let nonce = u64::try_from(concrete_arg(pool, args, 3)?).map_err(|_| unsupported())?;
        let implementation =
            narrow_address(concrete_arg(pool, args, 4)?).ok_or_else(&unsupported)?;
        let cross_chain = if cross_chain_arg {
            table::bool_arg(concrete_arg(pool, args, 5)?).ok_or_else(&unsupported)?
        } else {
            false
        };
        let chain_id = self.delegation_chain(cross_chain)?;
        let written = self.write_delegation(
            pool,
            "attachDelegation",
            (implementation, nonce, chain_id),
            (parity, r, s),
        )?;
        match written {
            Written::Done => self.cheat_return(pool, ret, Vec::new(), true),
            Written::Refused(message) => {
                self.cheat_return(pool, ret, cheatcode_error(&message), false)
            }
            Written::Split(cond) => Ok(Next::Split { cond }),
        }
    }

    /// The chain ID a delegation signs: 0 for every chain.
    fn delegation_chain(&self, cross_chain: bool) -> Result<U256, Exit> {
        if cross_chain {
            return Ok(U256::ZERO);
        }
        self.block
            .chainid
            .concrete()
            .ok_or(Exit::Stuck(StuckReason::SymbolicCheatArgument))
    }

    /// The nonce `authority`'s next delegation must have, or the condition to split on to
    /// tell its account.
    fn next_delegation_nonce(
        &mut self,
        pool: &mut ExprPool,
        authority: Address,
    ) -> Result<Result<u64, ExprId>, Exit> {
        let word = Word::Concrete(U256::from_be_slice(authority.as_slice()));
        let account_nonce = match self.resolve(pool, word, Lookup::Code)? {
            Ok(Resolved::Account(account)) => self.world.nonce(account),
            Ok(Resolved::Fresh(_)) => 0,
            Err(cond) => return Ok(Err(cond)),
        };
        let last = self.delegations.get(&authority).copied();
        Ok(Ok(table::next_delegation_nonce(last, account_nonce)))
    }

    /// forge's `write_delegation`: from Prague on, the signature's authority gets the
    /// delegation's code if `nonce` is its next one.
    fn write_delegation(
        &mut self,
        pool: &mut ExprPool,
        name: &str,
        (implementation, nonce, chain_id): (Address, u64, U256),
        (parity, r, s): (u8, U256, U256),
    ) -> Result<Written, Exit> {
        if self.hardfork < Hardfork::Prague {
            let message = format!("vm.{name}: {}", table::DELEGATION_BEFORE_PRAGUE);
            return Ok(Written::Refused(message));
        }
        let digest = crypto::delegation_digest(chain_id, implementation, nonce);
        let authority = match crypto::delegation_authority(digest, parity, r, s) {
            Ok(authority) => Address::from_word(B256::from(authority)),
            Err(message) => return Ok(Written::Refused(format!("vm.{name}: {message}"))),
        };
        let expected = match self.next_delegation_nonce(pool, authority)? {
            Ok(expected) => expected,
            Err(cond) => return Ok(Written::Split(cond)),
        };
        if expected != nonce {
            let message = table::delegation_nonce_refusal(name, authority, expected, nonce);
            return Ok(Written::Refused(message));
        }
        // As `etch`: an address that is no account's becomes one.
        let word = Word::Concrete(U256::from_be_slice(authority.as_slice()));
        let account = match self.resolve(pool, word, Lookup::Code)? {
            Ok(Resolved::Account(account)) => account,
            Ok(Resolved::Fresh(address)) => {
                let id = self.world.next_id();
                self.world.symbolic.insert(id, address);
                id
            }
            Err(cond) => return Ok(Written::Split(cond)),
        };
        let code: Vec<Byte> = table::delegation_code(implementation)
            .into_iter()
            .map(Byte::Concrete)
            .collect();
        self.world.exist(account);
        self.world
            .code
            .insert(account, Rc::new(Program::from_bytes(&code)));
        self.delegations.insert(authority, nonce);
        Ok(Written::Done)
    }

    /// A call to `ecrecover` with `input`, once [`Self::validity_split`] decided whether the
    /// signature is valid: 32 bytes holding the signer, or none for an invalid one, which
    /// leaves `ret`'s memory as it was.
    pub(super) fn ecrecover_call(
        &mut self,
        pool: &mut ExprPool,
        input: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let recovered = recovered(pool, input);
        let zero = pool.word(U256::ZERO);
        let invalid = well_sorted(pool.eq(recovered, zero));
        let data = match self.decided(pool, invalid) {
            Some(true) => Vec::new(),
            Some(false) => {
                let word = Word::from_expr(pool, recovered);
                word::to_bytes(pool, word)
            }
            // The call split on it already.
            None => return Err(Exit::Stuck(StuckReason::UnsupportedCallee(ECRECOVER))),
        };
        self.cheat_return(pool, ret, data, true)
    }
}

/// What writing a delegation came to.
enum Written {
    Done,
    /// forge's error, prefixed with the cheat's name.
    Refused(String),
    /// The authority's account isn't decided: the path splits first.
    Split(ExprId),
}

/// An `address` argument: a word whose top 96 bits are clear.
fn narrow_address(word: U256) -> Option<Address> {
    (word >> 160u32)
        .is_zero()
        .then(|| Address::from_word(B256::from(word)))
}
