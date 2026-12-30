//! forge's storage hooks, as forge 1.8.6 and the engine run them: after an `SLOAD` or
//! `SSTORE` of an account `vm.registerSloadHook` or `vm.registerSstoreHook` named, a call
//! from the cheat address to the contract that registered the hook, which runs with as much
//! gas as the frame has left, costs the frame none of it, and never runs inside another. A
//! mapping hook runs for an `SSTORE` at a slot the account computed in the transaction as a
//! chain of 64-byte hashes from the hook's root.

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256};

/// The function a hook calls back: `selector` of `account`, the one that registered it.
#[derive(Clone, Copy, PartialEq)]
struct Callback {
    account: Address,
    selector: [u8; 4],
}

/// The call a hooked access makes: to `account`, with `input`.
pub(crate) struct Hook {
    pub(crate) account: Address,
    pub(crate) input: Vec<u8>,
}

/// The hooks registered, by the account whose storage accesses run them, which forge keeps
/// from one transaction to the next and no revert undoes.
#[derive(Clone, Default, PartialEq)]
pub(crate) struct Hooks {
    load: BTreeMap<Address, Callback>,
    store: BTreeMap<Address, Callback>,
    /// `registerMappingSstoreHook`'s, by account and then root slot.
    mapping: BTreeMap<Address, BTreeMap<U256, Callback>>,
    /// The 64-byte hashes each account with mapping hooks computed in the transaction, by
    /// result: the key and the parent slot it hashed.
    hashed: BTreeMap<Address, BTreeMap<U256, (U256, U256)>>,
}

impl Hooks {
    /// Whether any hook is registered.
    pub(crate) fn any(&self) -> bool {
        !self.load.is_empty() || !self.store.is_empty() || !self.mapping.is_empty()
    }

    /// `registerSloadHook(target, selector)` or, with `store`, `registerSstoreHook`, from
    /// `caller`: replaces the target's hook. forge's message if it refuses, as it does a
    /// store hook for a target with mapping hooks.
    pub(crate) fn register(
        &mut self,
        (target, selector): (Address, U256),
        caller: Address,
        store: bool,
    ) -> Option<&'static str> {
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
        hooks.insert(target, callback(selector, caller));
        None
    }

    /// `registerMappingSstoreHook(target, root, selector)` from `caller`: replaces the
    /// target's hook for the root, and forgets the hashes it computed so far. forge's
    /// message if it refuses, as it does for a target with a store hook.
    pub(crate) fn register_mapping(
        &mut self,
        (target, root, selector): (Address, U256, U256),
        caller: Address,
    ) -> Option<&'static str> {
        if self.store.contains_key(&target) {
            return Some(
                "cannot register mapping SSTORE hook: raw SSTORE hook already exists for target",
            );
        }
        self.hashed.remove(&target);
        self.mapping
            .entry(target)
            .or_default()
            .insert(root, callback(selector, caller));
        None
    }

    /// At the start of a transaction: forgets the hashes of the last.
    pub(crate) fn forget_hashes(&mut self) {
        self.hashed.clear();
    }

    /// After `account` hashed `data` to `result`: notes it if it is a 64-byte hash and the
    /// account has mapping hooks.
    pub(crate) fn hashed(&mut self, account: Address, data: &[u8], result: U256) {
        if data.len() != 64 || self.mapping.get(&account).is_none_or(BTreeMap::is_empty) {
            return;
        }
        let (key, parent) = data.split_at(32);
        self.hashed.entry(account).or_default().insert(
            result,
            (U256::from_be_slice(key), U256::from_be_slice(parent)),
        );
    }

    /// The call an `SLOAD` of `account`'s `slot` that read `value` makes, if hooked.
    pub(crate) fn after_load(&self, account: Address, slot: U256, value: U256) -> Option<Hook> {
        let callback = *self.load.get(&account)?;
        Some(call(callback, &[word_of(account), slot, value]))
    }

    /// The call an `SSTORE` of `account`'s `slot` from `old` to `new` makes, if hooked.
    pub(crate) fn after_store(
        &self,
        account: Address,
        slot: U256,
        (old, new): (U256, U256),
    ) -> Option<Hook> {
        if let Some(&callback) = self.store.get(&account) {
            return Some(call(callback, &[word_of(account), slot, old, new]));
        }
        let (callback, root, keys) = self.mapping_hook(account, slot)?;
        // The keys' offset, past the six head words.
        let mut words = vec![word_of(account), slot, root, U256::from(6 * 32), old, new];
        words.push(U256::from(keys.len()));
        words.extend(keys.iter().rev());
        Some(call(callback, &words))
    }

    /// The mapping hook an `SSTORE` of `account` at `slot` calls back, with its root and the
    /// keys of the chain of hashes from it, the slot's first.
    fn mapping_hook(&self, account: Address, slot: U256) -> Option<(Callback, U256, Vec<U256>)> {
        let roots = self.mapping.get(&account)?;
        let hashed = self.hashed.get(&account)?;
        let mut keys = Vec::new();
        let mut current = slot;
        while let Some(&(key, parent)) = hashed.get(&current) {
            keys.push(key);
            current = parent;
            if keys.len() > hashed.len() {
                // A cycle, which forge also leaves alone.
                return None;
            }
        }
        if keys.is_empty() {
            return None;
        }
        Some((*roots.get(&current)?, current, keys))
    }
}

fn callback(selector: U256, caller: Address) -> Callback {
    let word = selector.to_be_bytes::<32>();
    Callback {
        account: caller,
        selector: [word[0], word[1], word[2], word[3]],
    }
}

fn call(callback: Callback, words: &[U256]) -> Hook {
    let mut input = callback.selector.to_vec();
    for word in words {
        input.extend_from_slice(&word.to_be_bytes::<32>());
    }
    Hook {
        account: callback.account,
        input,
    }
}

fn word_of(address: Address) -> U256 {
    U256::from_be_slice(address.into_word().as_slice())
}
