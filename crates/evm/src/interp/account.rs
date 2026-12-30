//! Accounts at symbolic addresses. Balances are keyed by the address as a word, so
//! `BALANCE`, value transfers and `vm.deal` take any address. Code is kept by concrete
//! address: a lookup at a symbolic one splits on each account it could be, in address
//! order, and an address that is none of them is a fresh account, with no code, nonce
//! zero and no storage, so it never runs code. `EXTCODESIZE` alone doesn't split: it is a
//! choice between the accounts' sizes ([`Machine::size_choice`]). A call also splits on each
//! precompile, which runs as the precompile, and assumes a symbolic callee is none of the
//! cheat, svm and console addresses: they exist only in tests and run no code. It may be the
//! test contract, which forge's tests can call too. A pranked symbolic sender that creates is
//! resolved the same way, without the precompiles, and a fresh one becomes an account at its
//! symbolic address, so its nonce counts from then on. Its contract's address is the hash of
//! its address and nonce, assumed to differ from its own.

use alloy_primitives::{Address, B256, U256};
use ouroboros_expr::{BinOp, ExprId, ExprPool};

use super::{Byte, CHEATCODES, Exit, Machine, StuckReason, address_word, hash, reserved};
use crate::Hardfork;
use crate::alias;
use crate::forge_env::{CONSOLE, SVM};
use crate::word::{self, Word, well_sorted};

/// The precompiles as of Osaka: forge's list, which it leaves out of invariant senders
/// whatever the fork.
pub fn precompiles() -> impl Iterator<Item = Address> {
    (1u16..=0x11)
        .chain([0x100])
        .map(|index| Address::from_word(B256::from(U256::from(index))))
}

/// Whether a call to `address` doesn't run an account's code: a precompile of
/// `hardfork`, or a cheat or console address.
pub(super) fn special(address: Address, hardfork: Hardfork) -> bool {
    address == CHEATCODES
        || address == SVM
        || address == CONSOLE
        || hardfork.has_precompile(address)
}

/// Whether the address word `key` is the cheat, svm or console address, which only tests
/// have, as one Bool, built the same way each time.
pub(super) fn test_only(pool: &mut ExprPool, key: Word) -> ExprId {
    let key = key.expr(pool);
    let mut any = pool.bool_const(false);
    for address in [CHEATCODES, SVM, CONSOLE] {
        let address = address_word(address).expr(pool);
        let same = well_sorted(pool.eq(key, address));
        any = well_sorted(pool.or(any, same));
    }
    any
}

/// The account an address word names: its low 160 bits, which is all `BALANCE`, the calls
/// and the `EXTCODE*` opcodes read. A balance is kept under this word, and each comparison
/// with an account is built from it, so equal addresses give equal expressions.
pub(super) fn account_key(pool: &mut ExprPool, address: Word) -> Word {
    match address {
        Word::Concrete(value) => Word::Concrete(value & address_mask()),
        Word::Symbolic(id) if pool.known_zero(id, 255, 160) => address,
        Word::Symbolic(_) => {
            let mask = Word::Concrete(address_mask());
            word::bin(pool, BinOp::And, address, mask)
        }
    }
}

fn address_mask() -> U256 {
    (U256::from(1u8) << 160) - U256::from(1u8)
}

/// Where an address leads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Resolved {
    Account(Address),
    /// None of the accounts that exist, nor a special address for a call: the address as a
    /// key.
    Fresh(Word),
}

/// Where a `CREATE` or `CREATE2` deploys.
#[derive(Clone, Copy, Debug)]
pub(super) enum CreateTarget {
    Concrete(Address),
    /// An address hashed from symbolic bytes, and whether it is an account with code or a
    /// nonce already, which fails the create.
    Symbolic {
        address: Word,
        collides: bool,
    },
}

/// What an address is looked up for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Lookup {
    /// `EXTCODESIZE` at a concrete address, `EXTCODECOPY`, a create's target, or the account
    /// most cheats name.
    Code,
    /// As `Code`, for what tells an account without code by its nonce, as a pranked sender's:
    /// `EXTCODEHASH` and the cheats that read or change a nonce.
    Nonce,
    /// A call, which can't reach a special address on a fresh account's side, or `vm.store`
    /// or `vm.etch`, which refuse a precompile.
    Call,
    /// A pranked sender that creates: never a special address, which has no code to run
    /// a create and no key to send one.
    Sender,
}

impl Machine {
    /// The account `address` is, or a condition it depends on that the path doesn't decide,
    /// to split on before the instruction pops it.
    pub(super) fn resolve(
        &mut self,
        pool: &mut ExprPool,
        address: Word,
        lookup: Lookup,
    ) -> Result<Result<Resolved, ExprId>, Exit> {
        let key = account_key(pool, address);
        let Word::Symbolic(sym_key) = key else {
            let account = Address::from_word(B256::from(key.concrete().unwrap_or_default()));
            if reserved(account) {
                return Err(Exit::Stuck(StuckReason::ReservedAddress));
            }
            if let Some(fork) = &self.fork {
                self.world.load_remote(fork, account)?;
            }
            // An address that is no account yet may be one at a symbolic address.
            if !self.world.code.contains_key(&account) {
                for (&id, &address) in &self.world.symbolic {
                    let (wanted, address) = (key.expr(pool), address.expr(pool));
                    let same = well_sorted(pool.eq(wanted, address));
                    match self.decided(pool, same) {
                        Some(true) => return Ok(Ok(Resolved::Account(id))),
                        Some(false) => {}
                        None => return Ok(Err(same)),
                    }
                }
            }
            return Ok(Ok(Resolved::Account(account)));
        };
        // The precompiles before the accounts, since the side of a split that isn't the
        // address tried runs first: the last tried are the first called. A contract is what
        // a call to an unknown address is worth following into, where a precompile takes a
        // path for each size of its input: nine of them took 38 s ahead of the first
        // contract when a payload's length was free.
        if lookup == Lookup::Call {
            let hardfork = self.hardfork;
            for precompile in precompiles().filter(|&address| hardfork.has_precompile(address)) {
                let precompile_word = address_word(precompile).expr(pool);
                let same = well_sorted(pool.eq(sym_key, precompile_word));
                match self.decided(pool, same) {
                    Some(true) => return Ok(Ok(Resolved::Account(precompile))),
                    Some(false) => {}
                    None => return Ok(Err(same)),
                }
            }
        }
        let accounts: Vec<Address> = self
            .world
            .code
            .keys()
            .copied()
            .chain(self.world.nonces.iter().filter_map(|(&account, &nonce)| {
                let read = matches!(lookup, Lookup::Nonce | Lookup::Sender) && nonce != 0;
                (read && !self.world.code.contains_key(&account)).then_some(account)
            }))
            .filter(|&account| {
                matches!(lookup, Lookup::Code | Lookup::Nonce) || !special(account, self.hardfork)
            })
            .collect();
        for account in accounts {
            let account_word = self.world.account_word(account).expr(pool);
            let same = well_sorted(pool.eq(sym_key, account_word));
            match self.decided(pool, same) {
                Some(true) => return Ok(Ok(Resolved::Account(account))),
                Some(false) => {}
                None => return Ok(Err(same)),
            }
        }
        Ok(Ok(Resolved::Fresh(key)))
    }

    /// `EXTCODESIZE` at a symbolic address, `None` at a concrete one: a choice between the sizes
    /// of the accounts it could be, 0 for any other, rather than a path for each. Solidity
    /// checks `target.code.length` before a call it may make much later or never, and the
    /// address stays free until then.
    pub(super) fn size_choice(&self, pool: &mut ExprPool, address: Word) -> Option<Word> {
        let Word::Symbolic(key) = account_key(pool, address) else {
            return None;
        };
        let mut size = pool.word(U256::ZERO);
        for (&account, program) in &self.world.code {
            // No two accounts share an address, so one with no code needs no arm of its own.
            if program.code().is_empty() {
                continue;
            }
            let word = self.world.account_word(account).expr(pool);
            let same = well_sorted(pool.eq(key, word));
            let len = pool.word(U256::from(program.code().len()));
            match self.decided(pool, same) {
                Some(true) => return Some(Word::from_expr(pool, len)),
                Some(false) => {}
                None => size = well_sorted(pool.ite(same, len, size)),
            }
        }
        Some(Word::from_expr(pool, size))
    }

    /// Where a `CREATE2` from `deployer`, as a word, with `salt` and `initcode` deploys, or
    /// a condition to split on first: that its address is an account already. A symbolic
    /// address is hashed from the same bytes Solidity hashes to compute it, so a test's
    /// own computation gives the same expression.
    pub(super) fn create2_target(
        &mut self,
        pool: &mut ExprPool,
        deployer: Word,
        salt: Word,
        initcode: &[Byte],
    ) -> Result<Result<CreateTarget, ExprId>, Exit> {
        let code_hash = hash(pool, initcode);
        let preimage = create2_preimage(pool, deployer, salt, code_hash);
        self.hashed_target(pool, &preimage)
    }

    /// Where a `CREATE` from the account `deployer` deploys, or a condition to split on
    /// first, as for [`Machine::create2_target`]. A deployer at a symbolic address gives
    /// the hash of the RLP list of its address and nonce, as on chain.
    pub(super) fn create_target(
        &mut self,
        pool: &mut ExprPool,
        deployer: Address,
    ) -> Result<Result<CreateTarget, ExprId>, Exit> {
        let nonce = self.world.nonce(deployer);
        let deployer_word = self.world.account_word(deployer);
        if deployer_word.concrete().is_some() {
            return Ok(Ok(CreateTarget::Concrete(deployer.create(nonce))));
        }
        let preimage = create_preimage(pool, deployer_word, nonce);
        self.hashed_target(pool, &preimage)
    }

    /// Where a create whose address is the hash of `preimage` deploys, or a condition to
    /// split on first: that its address is an account already.
    fn hashed_target(
        &mut self,
        pool: &mut ExprPool,
        preimage: &[Byte],
    ) -> Result<Result<CreateTarget, ExprId>, Exit> {
        let address = match hashed_address(pool, preimage) {
            Word::Concrete(value) => {
                let address = Address::from_word(B256::from(value));
                return Ok(Ok(CreateTarget::Concrete(address)));
            }
            address @ Word::Symbolic(_) => address,
        };
        let collides = match self.resolve(pool, address, Lookup::Code)? {
            Ok(Resolved::Account(account)) => {
                self.world.nonce(account) != 0
                    || self
                        .world
                        .code
                        .get(&account)
                        .is_some_and(|program| !program.code().is_empty())
            }
            Ok(Resolved::Fresh(_)) => false,
            Err(cond) => return Ok(Err(cond)),
        };
        Ok(Ok(CreateTarget::Symbolic { address, collides }))
    }

    /// The balance of the account `key` names, an [`account_key`]. A concrete key's account
    /// is copied in from the fork first, since a balance is read before anything resolves it.
    pub(super) fn balance(&mut self, pool: &mut ExprPool, key: Word) -> Result<Word, Exit> {
        if let (Some(fork), Word::Concrete(key)) = (&self.fork, key) {
            self.world
                .load_remote(fork, Address::from_word(B256::from(key)))?;
        }
        self.world
            .balances
            .load(
                pool,
                key,
                &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
            )
            .map_err(Exit::from)
    }

    /// Moves `value` from `from`, which must hold it, to `to`, both [`account_key`]s, as
    /// evm2's `State::transfer` does: `to`'s balance stops at `2^256 - 1`, and what is past
    /// it is burned. A concrete `to` then exists.
    pub(super) fn transfer(
        &mut self,
        pool: &mut ExprPool,
        from: Word,
        to: Word,
        value: Word,
    ) -> Result<(), Exit> {
        self.move_value(pool, (from, to), value, word::saturating_add)
    }

    /// Moves a create's endowment `value` from `from`, which must hold it, to the new
    /// account `to`, as evm2's `create_account` does: what `to` held already wraps modulo
    /// `2^256` with it. A Solidity test reaches the wrap only through a `deal`.
    pub(super) fn endow(
        &mut self,
        pool: &mut ExprPool,
        from: Word,
        to: Word,
        value: Word,
    ) -> Result<(), Exit> {
        self.move_value(pool, (from, to), value, |pool, held, value| {
            word::bin(pool, BinOp::Add, held, value)
        })
    }

    /// Moves `value` from `from` to `to`, which receives `add` of its balance and `value`.
    fn move_value(
        &mut self,
        pool: &mut ExprPool,
        (from, to): (Word, Word),
        value: Word,
        add: fn(&mut ExprPool, Word, Word) -> Word,
    ) -> Result<(), Exit> {
        if value == Word::Concrete(U256::ZERO) {
            return Ok(());
        }
        let balance = self.balance(pool, from)?;
        let paid = word::bin(pool, BinOp::Sub, balance, value);
        self.world.balances.store(from, paid);
        let balance = self.balance(pool, to)?;
        let received = add(pool, balance, value);
        self.world.balances.store(to, received);
        if let Word::Concrete(to) = to {
            self.world.exist(Address::from_word(B256::from(to)));
        }
        Ok(())
    }

    /// The stack item `depth` items below the top, if there is one.
    pub(super) fn peek(&self, depth: usize) -> Option<Word> {
        let stack = &self.frame.stack;
        stack
            .len()
            .checked_sub(depth + 1)
            .and_then(|index| stack.get(index))
            .copied()
    }
}

/// The address, as a word, of a create whose address is the hash of `preimage`.
pub(super) fn hashed_address(pool: &mut ExprPool, preimage: &[Byte]) -> Word {
    match hash(pool, preimage) {
        Word::Concrete(value) => Word::Concrete(value & address_mask()),
        Word::Symbolic(sym_hash) => {
            let sym_address = well_sorted(pool.created_address(sym_hash));
            Word::from_expr(pool, sym_address)
        }
    }
}

/// The bytes a `CREATE2` from `deployer`, as a word, with `salt` and the init code's hash
/// `code_hash` hashes.
pub(super) fn create2_preimage(
    pool: &mut ExprPool,
    deployer: Word,
    salt: Word,
    code_hash: Word,
) -> Vec<Byte> {
    let mut preimage = vec![Byte::Concrete(0xff)];
    preimage.extend(word::to_bytes(pool, deployer).into_iter().skip(12));
    preimage.extend(word::to_bytes(pool, salt));
    preimage.extend(word::to_bytes(pool, code_hash));
    preimage
}

/// The bytes a `CREATE` from `deployer`, as a word, at `nonce` hashes: the RLP list of
/// the address and the nonce.
pub(super) fn create_preimage(pool: &mut ExprPool, deployer: Word, nonce: u64) -> Vec<Byte> {
    let nonce = rlp_nonce(nonce).into_iter().map(Byte::Concrete).collect();
    list_preimage(pool, deployer, nonce)
}

/// The RLP list of `deployer`'s address and the RLP string `nonce`.
fn list_preimage(pool: &mut ExprPool, deployer: Word, nonce: Vec<Byte>) -> Vec<Byte> {
    let len = u8::try_from(21 + nonce.len()).unwrap_or(u8::MAX);
    let mut preimage = vec![Byte::Concrete(0xc0 + len), Byte::Concrete(0x94)];
    preimage.extend(word::to_bytes(pool, deployer).into_iter().skip(12));
    preimage.extend(nonce);
    preimage
}

/// The address, as a word, of a `CREATE` from `deployer` at the symbolic `nonce`, which is
/// below `2^64`: for each length RLP may give the nonce, the hash of the list it makes,
/// picked by the nonce's range.
pub(super) fn create_address_at(pool: &mut ExprPool, deployer: Word, nonce: ExprId) -> Word {
    let bytes = word::to_bytes(pool, Word::Symbolic(nonce));
    let tail = |len: usize| bytes.iter().skip(32 - len).copied();
    // The longest first, so each shorter case wraps the ones past it.
    let mut cases: Vec<(U256, Vec<Byte>)> = (2..=8u8)
        .rev()
        .map(|len| {
            let mut string = vec![Byte::Concrete(0x80 + len)];
            string.extend(tail(usize::from(len)));
            (U256::from(1u8) << (8 * usize::from(len)), string)
        })
        .collect();
    cases.push((
        U256::from(0x100),
        std::iter::once(Byte::Concrete(0x81))
            .chain(tail(1))
            .collect(),
    ));
    cases.push((U256::from(0x80), tail(1).collect()));
    cases.push((U256::from(1), vec![Byte::Concrete(0x80)]));
    let mut address = None;
    for (bound, string) in cases {
        let preimage = list_preimage(pool, deployer, string);
        let case = hashed_address(pool, &preimage).expr(pool);
        address = Some(match address {
            None => case,
            Some(wider) => {
                let bound = pool.word(bound);
                let within = well_sorted(pool.ult(nonce, bound));
                well_sorted(pool.ite(within, case, wider))
            }
        });
    }
    let address = address.unwrap_or_else(|| pool.word(U256::ZERO));
    Word::from_expr(pool, address)
}

/// `nonce` as RLP encodes it: one byte below `0x80`, else its big-endian bytes after a
/// length byte, with zero as the empty string.
fn rlp_nonce(nonce: u64) -> Vec<u8> {
    match u8::try_from(nonce) {
        Ok(0) => vec![0x80],
        Ok(byte) if byte < 0x80 => vec![byte],
        Ok(_) | Err(_) => {
            let bytes = nonce.to_be_bytes();
            let skip = bytes.iter().take_while(|&&byte| byte == 0).count();
            let mut encoded = vec![0x80 + u8::try_from(bytes.len() - skip).unwrap_or(8)];
            encoded.extend(bytes.iter().skip(skip));
            encoded
        }
    }
}

#[cfg(test)]
mod tests {
    use alloy_primitives::{address, keccak256};
    use ouroboros_expr::{Evaluator, Model, Value};

    use super::*;

    #[test]
    fn the_create_preimage_hashes_to_the_create_address() {
        let deployer = address!("0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38");
        let mut pool = ExprPool::new();
        for nonce in [0, 1, 0x7f, 0x80, 0xff, 0x100, 0xffff_ffff, u64::MAX] {
            let preimage: Vec<u8> = create_preimage(&mut pool, address_word(deployer), nonce)
                .iter()
                .map(|byte| byte.concrete().unwrap())
                .collect();
            let hash = keccak256(&preimage);
            assert_eq!(
                Address::from_slice(&hash[12..]),
                deployer.create(nonce),
                "{nonce}"
            );
        }
    }

    /// At each end of each length RLP gives a nonce, the symbolic address is the one the
    /// nonce gives.
    #[test]
    fn a_symbolic_nonce_gives_the_create_address_of_its_value() {
        let deployer = address!("0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38");
        let mut pool = ExprPool::new();
        let Word::Symbolic(nonce) = word::fresh(&mut pool, "nonce") else {
            panic!("a fresh word is symbolic");
        };
        let Word::Symbolic(address) = create_address_at(&mut pool, address_word(deployer), nonce)
        else {
            panic!("the address of a symbolic nonce is symbolic");
        };
        let var = pool.free_vars(nonce).into_iter().next().unwrap();
        let mut ends = vec![0, 1, 0x7f, 0x80, 0xff, 0x100, u64::MAX];
        for len in 2..8 {
            let below = (1u64 << (8 * len)) - 1;
            ends.extend([below, below + 1]);
        }
        for at in ends {
            let mut model = Model::new();
            model
                .assign(&pool, var, Value::word(U256::from(at)))
                .unwrap();
            let Value::Bv { value, width: _ } = Evaluator::new(&pool, &model).eval(address) else {
                panic!("an address is a bitvector");
            };
            let expected = deployer.create(at).into_word();
            assert_eq!(B256::from(value), expected, "{at}");
        }
    }
}
