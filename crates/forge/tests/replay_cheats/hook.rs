//! forge's storage hooks, as forge 1.8.6's cheatcode inspector runs them: after a hooked
//! `SLOAD` or `SSTORE` that doesn't halt, a call from the cheat address to the contract that
//! registered the hook runs. When it ends, the frame that accessed storage goes on with its
//! stack, gas and return data as they were, and reverts with the callback's output if the
//! callback failed. Expectations, mocks and records are set aside while the callback runs,
//! and no hook runs inside it. Each replay runs the callback its own way.
//!
//! A mapping hook runs for an `SSTORE` at a slot the account computed in the transaction as
//! a chain of 64-byte hashes from the hook's root, as forge's `MappingSlots::resolve` finds.

use std::collections::BTreeMap;

use alloy_primitives::{Address, Bytes, U256};

use super::{
    Backend, Cheats, KECCAK256, SLOAD, SSTORE, World, address_of, expect, mock, record, word,
};

/// The function a hook calls back: `selector` of `account`, the one that registered it.
#[derive(Clone, Copy)]
pub(crate) struct Callback {
    pub(crate) account: Address,
    selector: [u8; 4],
}

#[derive(Default)]
pub(crate) struct Hooks {
    load: BTreeMap<Address, Callback>,
    store: BTreeMap<Address, Callback>,
    /// `registerMappingSstoreHook`'s, by account and then root slot.
    mapping: BTreeMap<Address, BTreeMap<U256, Callback>>,
    /// The 64-byte hashes each account with mapping hooks computed in the transaction:
    /// the key and the parent slot each result hashed.
    hashed: BTreeMap<Address, BTreeMap<U256, (U256, U256)>>,
    /// A 64-byte `KECCAK256` running for an account with mapping hooks, and its offset.
    hashing: Option<(Address, usize)>,
    pending: Option<Pending>,
    active: Option<Active>,
}

/// A hooked access running.
struct Pending {
    callback: Callback,
    /// The calldata up to the value the access reads or writes.
    input: Vec<u8>,
    /// The calldata after it: a mapping hook's keys.
    tail: Vec<u8>,
    slot: U256,
    load: bool,
}

/// A callback running, and what its caller gets back when it ends.
struct Active {
    depth: usize,
    account: Address,
    input: Bytes,
    expectations: expect::Expectations,
    mocks: mock::Mocks,
    records: record::Records,
    /// Whether the callback succeeded, and its output, once it ends.
    outcome: Option<(bool, Bytes)>,
}

/// How a callback ended, for the frame that accessed storage.
pub(crate) struct Finished {
    pub(crate) succeeded: bool,
    pub(crate) output: Bytes,
}

impl Hooks {
    /// `registerSloadHook(address,bytes4)` or, with `store`, `registerSstoreHook`, from
    /// `caller`. forge's message if it refuses, as it does a store hook for a target with
    /// mapping hooks.
    pub(crate) fn register(
        &mut self,
        args: &[u8],
        caller: Address,
        store: bool,
    ) -> Option<&'static str> {
        let target = address_of(word(args, 0));
        let callback = callback(args, 1, caller);
        let hooks = if store {
            if self
                .mapping
                .get(&target)
                .is_some_and(|roots| !roots.is_empty())
            {
                return Some(
                    "cannot register raw SSTORE hook: mapping SSTORE hooks already exist for target",
                );
            }
            &mut self.store
        } else {
            &mut self.load
        };
        hooks.insert(target, callback);
        None
    }

    /// `registerMappingSstoreHook(address,bytes32,bytes4)` from `caller`, which forgets the
    /// hashes the target computed so far. forge's message if it refuses, as it does for a
    /// target with a store hook.
    pub(crate) fn register_mapping(
        &mut self,
        args: &[u8],
        caller: Address,
    ) -> Option<&'static str> {
        let target = address_of(word(args, 0));
        if self.store.contains_key(&target) {
            return Some(
                "cannot register mapping SSTORE hook: raw SSTORE hook already exists for target",
            );
        }
        self.hashed.remove(&target);
        self.mapping
            .entry(target)
            .or_default()
            .insert(word(args, 1), callback(args, 2, caller));
        None
    }

    /// At the start of a transaction: forgets the hashes of the last.
    pub(crate) fn forget_hashes(&mut self) {
        self.hashed.clear();
    }

    /// The mapping hook an `SSTORE` of `account` at `slot` calls back, with its root and the
    /// calldata after the new value: the keys, the root's first.
    fn mapping_hook(&self, account: Address, slot: U256) -> Option<(Callback, U256, Vec<u8>)> {
        let roots = self.mapping.get(&account)?;
        let hashed = self.hashed.get(&account)?;
        let mut keys = Vec::new();
        let mut current = slot;
        while let Some(&(key, parent)) = hashed.get(&current) {
            keys.push(key);
            current = parent;
            if keys.len() > hashed.len() {
                return None;
            }
        }
        if keys.is_empty() {
            return None;
        }
        let callback = *roots.get(&current)?;
        let mut tail = U256::from(keys.len()).to_be_bytes::<32>().to_vec();
        for key in keys.iter().rev() {
            tail.extend_from_slice(&key.to_be_bytes::<32>());
        }
        Some((callback, current, tail))
    }

    /// After an instruction: the 64-byte hash it computed for an account with mapping
    /// hooks, unless it halted, is `result` of the 64 bytes `memory` reads at the offset.
    pub(crate) fn hashed(
        &mut self,
        halted: bool,
        result: Option<U256>,
        memory: impl FnOnce(usize) -> Vec<u8>,
    ) {
        let Some((account, offset)) = self.hashing.take() else {
            return;
        };
        let Some(result) = result.filter(|_| !halted) else {
            return;
        };
        let data = memory(offset);
        let (key, parent) = data.split_at(32.min(data.len()));
        let (key, parent) = (U256::from_be_slice(key), U256::from_be_slice(parent));
        self.hashed
            .entry(account)
            .or_default()
            .insert(result, (key, parent));
    }

    /// Whether a call from `caller` to `target` with `input` at `depth` is the callback
    /// running.
    pub(crate) fn is_callback(
        &self,
        depth: usize,
        caller: Address,
        target: Address,
        input: &[u8],
    ) -> bool {
        self.active.as_ref().is_some_and(|active| {
            active.outcome.is_none()
                && active.depth == depth
                && caller == super::CHEATCODES
                && target == active.account
                && input == active.input.as_ref()
        })
    }

    /// Records how the callback ended, if the call that ended is it.
    pub(crate) fn callback_ended(
        &mut self,
        depth: usize,
        (caller, target, input): (Address, Address, &[u8]),
        succeeded: bool,
        output: &[u8],
    ) -> bool {
        if !self.is_callback(depth, caller, target, input) {
            return false;
        }
        if let Some(active) = &mut self.active {
            active.outcome = Some((succeeded, Bytes::copy_from_slice(output)));
        }
        true
    }
}

impl<B: Backend> Cheats<'_, B> {
    /// Before an instruction `opcode` of the frame running for `account`, whose stack's top
    /// items are `stack`: notes a hooked storage access, with an `SSTORE`'s old value.
    pub(crate) fn capture_hook(
        &mut self,
        world: &mut impl World<Backend = B>,
        opcode: u8,
        account: Address,
        stack: [Option<U256>; 2],
    ) {
        self.hooks.pending = None;
        self.hooks.hashing = None;
        if self.hooks.active.is_some() {
            return;
        }
        if opcode == KECCAK256 {
            if self
                .hooks
                .mapping
                .get(&account)
                .is_some_and(|roots| !roots.is_empty())
                && stack[1] == Some(U256::from(64))
                && let Some(offset) = stack[0]
                && let Ok(offset) = usize::try_from(offset)
            {
                self.hooks.hashing = Some((account, offset));
            }
            return;
        }
        let hooks = match opcode {
            SLOAD => &self.hooks.load,
            SSTORE => &self.hooks.store,
            _ => return,
        };
        let Some(slot) = stack[0] else {
            return;
        };
        let (callback, root, tail) = match hooks.get(&account) {
            Some(&callback) => (callback, None, Vec::new()),
            None if opcode == SSTORE => match self.hooks.mapping_hook(account, slot) {
                Some((callback, root, tail)) => (callback, Some(root), tail),
                None => return,
            },
            None => return,
        };
        let mut input = callback.selector.to_vec();
        input.extend_from_slice(account.into_word().as_slice());
        input.extend_from_slice(&slot.to_be_bytes::<32>());
        if let Some(root) = root {
            input.extend_from_slice(&root.to_be_bytes::<32>());
            // The keys' offset, past the six head words.
            input.extend_from_slice(&U256::from(6 * 32).to_be_bytes::<32>());
        }
        if opcode == SSTORE {
            // Read as forge does, so the read doesn't warm the slot.
            input.extend_from_slice(&world.peek(account, slot).to_be_bytes::<32>());
        }
        self.hooks.pending = Some(Pending {
            callback,
            input,
            tail,
            slot,
            load: opcode == SLOAD,
        });
    }

    /// After the instruction [`Self::capture_hook`] saw, unless it `halted`, in the frame
    /// running for `account` at `depth`: the callback to run, its account and calldata, and
    /// whether the access was an `SLOAD`, if it was hooked. `loaded` is what an `SLOAD`
    /// read. Until it ends, the callback runs without the expectations, mocks and records.
    pub(crate) fn start_hook(
        &mut self,
        world: &mut impl World<Backend = B>,
        halted: bool,
        account: Address,
        loaded: Option<U256>,
        depth: usize,
    ) -> Option<(Callback, Bytes, bool)> {
        let Pending {
            callback,
            mut input,
            tail,
            slot,
            load,
        } = self.hooks.pending.take()?;
        if halted {
            return None;
        }
        let value = if load {
            loaded?
        } else {
            world.sload(account, slot).0
        };
        input.extend_from_slice(&value.to_be_bytes::<32>());
        input.extend(tail);
        let input = Bytes::from(input);
        self.hooks.active = Some(Active {
            depth,
            account: callback.account,
            input: input.clone(),
            expectations: std::mem::take(&mut self.expectations),
            mocks: std::mem::take(&mut self.mocks),
            records: std::mem::take(&mut self.records),
            outcome: None,
        });
        Some((callback, input, load))
    }

    /// Back in the frame that accessed storage after its callback ended: puts back what
    /// the callback ran without, and says how it ended.
    pub(crate) fn finish_hook(&mut self) -> Option<Finished> {
        let active = self
            .hooks
            .active
            .take_if(|active| active.outcome.is_some())?;
        let (succeeded, output) = active.outcome?;
        self.expectations = active.expectations;
        self.mocks = active.mocks;
        self.records = active.records;
        Some(Finished { succeeded, output })
    }
}

/// The callback to `caller` whose selector is the argument at `index`.
fn callback(args: &[u8], index: usize, caller: Address) -> Callback {
    let selector = word(args, index).to_be_bytes::<32>();
    Callback {
        account: caller,
        selector: [selector[0], selector[1], selector[2], selector[3]],
    }
}
