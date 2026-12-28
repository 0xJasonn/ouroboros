//! forge's storage hooks, as forge 1.8.6 runs them: after an `SLOAD` or `SSTORE` of an
//! account `vm.registerSloadHook` or `vm.registerSstoreHook` named, a call from the cheat
//! address to the contract that registered the hook, one frame deeper and never static.
//! The callback sees no pending expectation, mock or record, and no hook runs inside it; if it
//! fails, the frame that accessed storage reverts with its data.
//!
//! Registrations live outside the world, as forge's do, so a frame that fails doesn't undo
//! them.
//!
//! `vm.registerMappingSstoreHook(target, root, callback)` calls back
//! `(account, slot, root, keys, old, new)` after an `SSTORE` of the target at a slot it
//! computed in this transaction as a mapping's: a 64-byte `KECCAK256` of a key and a parent
//! slot, the parent itself such a slot or the root. Only the target's own hashes count,
//! those it computed while no callback ran and since its last mapping hook was
//! registered. Unlike forge, which looks a slot up by value, the engine has to decide
//! whether a slot equals a hash. It compares them as storage keys, under the assumptions
//! about Keccak-256 that final queries make, and a path that doesn't decide it splits.

use std::rc::Rc;

use alloy_primitives::{Address, U256};
use imbl::{OrdMap, Vector};
use ouroboros_expr::{ExprId, ExprPool};

use super::cheat::{address_arg, concrete_arg};
use super::{
    CALL_DEPTH_LIMIT, CHEATCODES, Call, CallInput, Exit, Frame, Halt, Machine, Next, Resume,
    StuckReason, expect, mock, record,
};
use crate::alias::{self, Bounds as _};
use crate::memory::{Byte, ReturnData};
use crate::word::{self, Word, well_sorted};

/// The function a hook calls back: `selector` of `account`, the one that registered it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Callback {
    account: Address,
    selector: [u8; 4],
}

/// The hooks registered, by the account whose storage accesses run them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Hooks {
    load: OrdMap<Address, Callback>,
    store: OrdMap<Address, Callback>,
    /// `registerMappingSstoreHook`'s, by account and then root slot.
    mapping: OrdMap<Address, OrdMap<U256, Callback>>,
}

/// The 64-byte hashes each account with mapping hooks computed in the transaction, oldest
/// first. Outside the world, as forge's are, so a frame that fails doesn't undo them.
pub(super) type Hashes = OrdMap<Address, Vector<Hashed>>;

/// A 64-byte `KECCAK256`: its result and the two words it hashed, a mapping's key and the
/// slot of the mapping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Hashed {
    result: Word,
    key: Word,
    parent: Word,
}

/// The mapping hook an `SSTORE` calls back, with the root of the slot's chain of hashes
/// and their keys, the root's first.
pub(super) struct Mapping {
    callback: Callback,
    root: Word,
    keys: Vec<Word>,
}

/// The cheat state a callback runs without, as forge sets it aside, to put back after.
#[derive(Clone)]
pub(super) struct Suspended {
    expected_revert: Option<expect::ExpectedRevert>,
    expected_emits: Vec<expect::ExpectedEmit>,
    expected_calls: Vec<expect::ExpectedCall>,
    expected_creates: Vec<expect::ExpectedCreate>,
    assumed_no_revert: Option<expect::AssumedNoRevert>,
    mocks: mock::Mocks,
    records: record::Records,
}

impl Machine {
    /// `registerSloadHook(address,bytes4)` or, with `store`, `registerSstoreHook`: replaces
    /// the target's hook with one calling back the frame running. forge's message if it
    /// refuses, as it does a store hook for a target with mapping hooks.
    pub(super) fn register_hook(
        &mut self,
        pool: &mut ExprPool,
        args: &[Byte],
        store: bool,
    ) -> Result<Option<&'static str>, Exit> {
        let target = address_arg(pool, args, 0)?;
        let callback = self.callback(pool, args, 1)?;
        let hooks = if store {
            if self
                .hooks
                .mapping
                .get(&target)
                .is_some_and(|roots| !roots.is_empty())
            {
                return Ok(Some(
                    "cannot register raw SSTORE hook: mapping SSTORE hooks already exist for target",
                ));
            }
            &mut self.hooks.store
        } else {
            &mut self.hooks.load
        };
        hooks.insert(target, callback);
        Ok(None)
    }

    /// `registerMappingSstoreHook(address,bytes32,bytes4)`: replaces the target's hook for
    /// the root with one calling back the frame running, and forgets the hashes the target
    /// computed so far. forge's message if it refuses, as it does for a target with a store
    /// hook.
    pub(super) fn register_mapping_hook(
        &mut self,
        pool: &mut ExprPool,
        args: &[Byte],
    ) -> Result<Option<&'static str>, Exit> {
        let target = address_arg(pool, args, 0)?;
        let root = concrete_arg(pool, args, 1)?;
        let callback = self.callback(pool, args, 2)?;
        if self.hooks.store.contains_key(&target) {
            return Ok(Some(
                "cannot register mapping SSTORE hook: raw SSTORE hook already exists for target",
            ));
        }
        self.hashed.remove(&target);
        self.hooks
            .mapping
            .entry(target)
            .or_default()
            .insert(root, callback);
        Ok(None)
    }

    /// The callback to the frame running whose selector is the argument at `index`.
    fn callback(&self, pool: &mut ExprPool, args: &[Byte], index: usize) -> Result<Callback, Exit> {
        let word = concrete_arg(pool, args, index)?.to_be_bytes::<32>();
        Ok(Callback {
            account: self.frame.call.account,
            selector: [word[0], word[1], word[2], word[3]],
        })
    }

    /// After a `KECCAK256` of `data` gave `result`: notes it if it hashed 64 bytes in a frame
    /// whose account has mapping hooks, while no callback runs.
    pub(super) fn record_hash(&mut self, pool: &mut ExprPool, result: Word, data: &[Byte]) {
        let account = self.frame.call.account;
        if self.suspended.is_some()
            || data.len() != 64
            || self
                .hooks
                .mapping
                .get(&account)
                .is_none_or(OrdMap::is_empty)
        {
            return;
        }
        let (key, parent) = data.split_at(32);
        let hashed = Hashed {
            result,
            key: word::from_bytes(pool, key),
            parent: word::from_bytes(pool, parent),
        };
        self.hashed.entry(account).or_default().push_back(hashed);
    }

    /// Before an `SSTORE`: the mapping hook it calls back, if the slot on top of the stack
    /// is a chain of hashes the frame's account computed from a root it has a hook for, or
    /// a condition that decides it which the path doesn't.
    pub(super) fn mapping_hook(&self, pool: &mut ExprPool) -> Result<Option<Mapping>, ExprId> {
        let account = self.frame.call.account;
        let (None, Some(roots), Some(hashed), Some(&slot)) = (
            &self.suspended,
            self.hooks.mapping.get(&account),
            self.hashed.get(&account),
            self.frame.stack.last(),
        ) else {
            return Ok(None);
        };
        let mut keys = Vec::new();
        let mut current = slot;
        while let Some(hash) = self.preimage(pool, hashed, current)? {
            keys.push(hash.key);
            current = hash.parent;
            if keys.len() > hashed.len() {
                // A cycle, which forge also leaves alone.
                return Ok(None);
            }
        }
        if keys.is_empty() {
            return Ok(None);
        }
        keys.reverse();
        for (&root, &callback) in roots {
            if self.equal(pool, current, Word::Concrete(root))? {
                return Ok(Some(Mapping {
                    callback,
                    root: current,
                    keys,
                }));
            }
        }
        Ok(None)
    }

    /// The latest of `hashed` whose result is `slot`, or a condition that decides one which
    /// the path doesn't.
    fn preimage(
        &self,
        pool: &mut ExprPool,
        hashed: &Vector<Hashed>,
        slot: Word,
    ) -> Result<Option<Hashed>, ExprId> {
        if let Some(&hash) = hashed.iter().rev().find(|hash| hash.result == slot) {
            return Ok(Some(hash));
        }
        for &hash in hashed.iter().rev() {
            if self.equal(pool, hash.result, slot)? {
                return Ok(Some(hash));
            }
        }
        Ok(None)
    }

    /// Whether the slots `a` and `b` are equal on the path, under the assumptions about
    /// Keccak-256 that storage makes ([`alias`]), or the condition that decides it if the
    /// path doesn't.
    fn equal(&self, pool: &mut ExprPool, a: Word, b: Word) -> Result<bool, ExprId> {
        if a == b {
            return Ok(true);
        }
        let (a, b) = (a.expr(pool), b.expr(pool));
        let mut facts = alias::PathFacts::shared(&self.constraints, &self.bounds);
        let cond = well_sorted(alias::slot_eq(pool, a, b, &mut facts));
        self.decided(pool, cond)
            .or_else(|| facts.truth(pool, cond))
            .ok_or(cond)
    }

    /// Calls back the hook on the frame's account, if one runs, after the `SLOAD` (with
    /// the value it read) or `SSTORE` (with the old value and the new) at the frame's index
    /// at `key`. `mapping` is the mapping hook an `SSTORE` calls back instead.
    pub(super) fn storage_hook(
        &mut self,
        pool: &mut ExprPool,
        store: bool,
        key: Word,
        values: &[Word],
        mapping: Option<Mapping>,
    ) -> Result<Next, Exit> {
        let hooks = if store {
            &self.hooks.store
        } else {
            &self.hooks.load
        };
        let watched = !hooks.is_empty() || (store && !self.hooks.mapping.is_empty());
        if self.suspended.is_some() || !watched {
            return Ok(Next::Continue);
        }
        let account = self.frame.call.account;
        if self.world.symbolic.contains_key(&account) {
            // Its address may be a hooked one.
            return Err(Exit::Stuck(StuckReason::SymbolicAddress));
        }
        let address = self.world.account_word(account);
        let (callback, words) = if let Some(mapping) = mapping {
            let concrete = |value: usize| Word::Concrete(U256::from(value));
            // The keys' offset, past the six head words.
            let mut words = vec![address, key, mapping.root, concrete(6 * 32)];
            words.extend(values);
            words.push(concrete(mapping.keys.len()));
            words.extend(mapping.keys);
            (mapping.callback, words)
        } else {
            let Some(&callback) = hooks.get(&account) else {
                return Ok(Next::Continue);
            };
            let mut words = vec![address, key];
            words.extend(values);
            (callback, words)
        };
        if self.callers.len() >= CALL_DEPTH_LIMIT {
            // A callback too deep to start fails, with no data.
            return Err(Exit::Halt(Halt::Revert(ReturnData::empty())));
        }
        // A callback to an account with no code returns at once.
        let Some(program) = self.world.code.get(&callback.account).map(Rc::clone) else {
            return Ok(Next::Continue);
        };
        let mut calldata: Vec<Byte> = callback.selector.map(Byte::Concrete).to_vec();
        for word in words {
            calldata.extend(word::to_bytes(pool, word));
        }
        let callee = Call {
            account: callback.account,
            code: callback.account,
            address: self.world.account_word(callback.account),
            caller: Word::Concrete(U256::from_be_slice(CHEATCODES.as_slice())),
            origin: self.frame.call.origin,
            callvalue: Word::Concrete(U256::ZERO),
            calldata: CallInput::from_bytes(calldata),
            is_static: false,
            most_gas: None,
        };
        self.suspended = Some(Rc::new(Suspended {
            expected_revert: self.expected_revert.take(),
            expected_emits: std::mem::take(&mut self.expected_emits),
            expected_calls: std::mem::take(&mut self.expected_calls),
            expected_creates: std::mem::take(&mut self.expected_creates),
            assumed_no_revert: self.assumed_no_revert.take(),
            mocks: std::mem::take(&mut self.mocks),
            records: std::mem::take(&mut self.records),
        }));
        // The callback returns to the instruction after the access.
        self.frame.index += 1;
        let world = self.world.clone();
        self.enter(
            Frame::new(program, callee),
            Resume::StorageHook,
            world,
            false,
        );
        Ok(Next::Called)
    }

    /// Puts back the cheat state a callback that just ended ran without.
    pub(super) fn resume_from_hook(&mut self) {
        let Some(suspended) = self.suspended.take() else {
            return;
        };
        let suspended = Rc::unwrap_or_clone(suspended);
        self.expected_revert = suspended.expected_revert;
        self.expected_emits = suspended.expected_emits;
        self.expected_calls = suspended.expected_calls;
        self.expected_creates = suspended.expected_creates;
        self.assumed_no_revert = suspended.assumed_no_revert;
        self.mocks = suspended.mocks;
        self.records = suspended.records;
    }
}
