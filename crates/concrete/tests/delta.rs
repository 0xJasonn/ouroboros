//! Per-transaction deltas (`World::delta`, `apply`, `unapply`): applied to the state before
//! a call they give the state after it, unapplied there they give the state before, and a
//! world rebuilt from deltas alone runs the next call exactly as the real one does (outcome,
//! gas, state), so the warm and original values they leave are right.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;
use std::rc::Rc;

use alloy_primitives::{Address, U256, address, hex};
use ouroboros_concrete::{
    Account, Block, Carried, Code, Config, Halt, Interp, Outcome, Shape, State, To, Tree, Tx,
    TxLists, World,
};
use ouroboros_evm::{HISTORY, HISTORY_CODE};
use proptest::prelude::*;

const SENDER: Address = address!("0x00000000000000000000000000000000000000aa");
const STORE: Address = address!("0x00000000000000000000000000000000000000bb");
/// Where `Store`'s first `new Child` lands (`cast compute-address` of `STORE`, nonce 1); the
/// root funds it, so that create deploys code to an account that existed.
const FIRST_CHILD: Address = address!("0x36Cf660559Fa2aeD1bFB8b44604b98b416F82EF4");

/// `Store`'s runtime code, solc 0.8.30 `--optimize --bin-runtime`, from:
///
/// ```solidity
/// contract Child {
///     uint256 a;
///     uint256 b;
///     constructor(uint256 value) payable { a = value; b = 7; }
/// }
///
/// contract Store {
///     address constant FIRST_CHILD = 0x36Cf660559Fa2aeD1bFB8b44604b98b416F82EF4;
///     mapping(uint256 => uint256) s;
///
///     fallback() external payable {
///         (uint256 op, uint256 key, uint256 value) = abi.decode(msg.data, (uint256, uint256, uint256));
///         op %= 6;
///         if (op == 0) {
///             s[key % 8] = value % 3;
///             if (value % 2 == 0) s[key % 8] += 1;
///         } else if (op == 1) {
///             s[key % 8] = value;
///             revert();
///         } else if (op == 2) {
///             new Child{value: value % 2}(value);
///         } else if (op == 3) {
///             (bool ok,) = payable(address(uint160(1000 + key % 4))).call{value: value % 1000}("");
///             require(ok);
///         } else if (op == 4) {
///             try this.inner(key, value) {} catch {}
///             s[(key + 1) % 8] = 1;
///         } else {
///             (bool ok,) = address(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D).call(
///                 abi.encodeWithSignature(
///                     "store(address,bytes32,bytes32)", address(this), bytes32(key % 8), bytes32(value % 3)
///                 )
///             );
///             require(ok);
///             (ok,) = address(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D).call(
///                 abi.encodeWithSignature("copyStorage(address,address)", address(this), FIRST_CHILD)
///             );
///             require(ok);
///         }
///     }
///
///     function inner(uint256 key, uint256 value) external {
///         s[key % 8] = value;
///         revert();
///     }
/// }
/// ```
///
/// So calls set and zero slots (some twice in one call), revert whole, create accounts with
/// storage and wei, send wei to accounts that may not exist, revert an inner frame and go on,
/// and set a slot through `vm.store`, then copy the loaded slots to `FIRST_CHILD` with
/// `copyStorage`, which replaces whole slots.
const STORE_CODE: &[u8] = &hex!(
    "60806040526004361061001d575f3560e01c806348cab63a146103ac575b5f808061002a36826103e0565b9194509250905061003c600684610409565b9250825f036100b057610050600382610409565b5f8061005d600886610409565b815260208101919091526040015f2055610078600282610409565b5f036100ae5760015f8061008d600886610409565b81526020019081526020015f205f8282546100a89190610428565b90915550505b005b826001036100da57805f806100c6600886610409565b81526020019081526020015f208190555f5ffd5b8260020361011b576100ed600282610409565b816040516100fa906103d4565b9081526020016040518091039082f09050801580156100ae573d5f5f3e3d5ffd5b8260030361019b575f61012f600484610409565b61013b906103e8610428565b6001600160a01b03166101506103e884610409565b6040515f81818185875af1925050503d805f8114610189576040519150601f19603f3d011682016040523d82523d5f602084013e61018e565b606091505b50509050806100ae575f5ffd5b8260040361021e576040516324655b1d60e11b8152600481018390526024810182905230906348cab63a906044015f604051808303815f87803b1580156101e0575f5ffd5b505af19250505080156101f1575060015b5060015f8060086102028685610428565b61020c9190610409565b815260208101919091526040015f2055005b5f737109709ecfa91a80626ff3989d68f67f5b1dd12d30610240600886610409565b61024b600386610409565b6040516001600160a01b0390931660248401526044830191909152606482015260840160408051601f198184030181529181526020820180516001600160e01b03166370ca10bb60e01b179052516102a3919061044d565b5f604051808303815f865af19150503d805f81146102dc576040519150601f19603f3d011682016040523d82523d5f602084013e6102e1565b606091505b50509050806102ee575f5ffd5b6040513060248201527336cf660559fa2aed1bfb8b44604b98b416f82ef46044820152737109709ecfa91a80626ff3989d68f67f5b1dd12d9060640160408051601f198184030181529181526020820180516001600160e01b031663203dac0d60e01b1790525161035f919061044d565b5f604051808303815f865af19150503d805f8114610398576040519150601f19603f3d011682016040523d82523d5f602084013e61039d565b606091505b505080915050806100ae575f5ffd5b3480156103b7575f5ffd5b506100ae6103c6366004610463565b805f806100c6600886610409565b60888061048483390190565b5f5f5f606084860312156103f2575f5ffd5b505081359360208301359350604090920135919050565b5f8261042357634e487b7160e01b5f52601260045260245ffd5b500690565b8082018082111561044757634e487b7160e01b5f52601160045260245ffd5b92915050565b5f82518060208501845e5f920191825250919050565b5f5f60408385031215610474575f5ffd5b5050803592602090910135915056fe608060405260405160883803806088833981016040819052601e916029565b5f556007600155603f565b5f602082840312156038575f5ffd5b5051919050565b603e80604a5f395ff3fe60806040525f5ffdfea2646970667358221220013504975f52b3de6c426b6e5eb5b246d46b2d375f3f6889fae717bc096abade64736f6c634300081e0033a2646970667358221220b2772c9622773ddc6dd97518e051d2811460aae15bc29342ba9d1053df014a1e64736f6c634300081e0033"
);

/// The world after deployment: a funded sender, `Store` with some wei, and wei at the
/// first child's address.
fn root() -> World {
    let config = Config::default();
    let mut world = World::default();
    let mut sender = Account::with_code(Rc::new(Code::new(&[], config.hardfork)));
    sender.balance = U256::from(10u8).pow(U256::from(18u8));
    world.accounts.insert(SENDER, sender);
    let mut store = Account::with_code(Rc::new(Code::new(STORE_CODE, config.hardfork)));
    store.balance = U256::from(1_000_000u32);
    store.nonce = 1;
    world.accounts.insert(STORE, store);
    let mut funded = Account::with_code(Rc::new(Code::new(&[], config.hardfork)));
    funded.balance = U256::from(3u8);
    world.accounts.insert(FIRST_CHILD, funded);
    world
}

fn interp(world: World) -> Interp<'static, ()> {
    let block = Block {
        gas_limit: U256::from(30_000_000u32),
        ..Block::default()
    };
    let config = Config {
        cheatcodes: true,
        ..Config::default()
    };
    Interp::new(world, block, config, ())
}

/// A call to `Store`: (op, key, value) as its fallback decodes them, a gas price and wei.
fn call(op: u8, key: u8, value: u64, gas_price: u8, wei: u8) -> Tx {
    let mut input = Vec::new();
    for word in [U256::from(op), U256::from(key), U256::from(value)] {
        input.extend(word.to_be_bytes::<32>());
    }
    Tx {
        caller: SENDER,
        origin: SENDER,
        to: To::Call(STORE),
        value: U256::from(wei),
        input,
        gas_price: U256::from(gas_price),
        gas_limit: 1_000_000,
        lists: TxLists::default(),
    }
}

/// Everything a state holds, accounts in order: address, code, balance, nonce, storage.
type Facts = Vec<(Address, Vec<u8>, U256, u64, BTreeMap<U256, U256>)>;

fn facts(world: &World) -> Facts {
    world
        .accounts
        .iter()
        .map(|(address, account)| {
            (
                *address,
                account.code.bytes().to_vec(),
                account.balance,
                account.nonce,
                account.storage.iter().map(|(k, v)| (*k, *v)).collect(),
            )
        })
        .collect()
}

/// One step: from the state at `parent` (taken modulo the states so far), this call.
#[derive(Clone, Debug)]
struct Step {
    parent: usize,
    tx: Tx,
}

fn step() -> impl Strategy<Value = Step> {
    (
        any::<usize>(),
        0u8..6,
        0u8..16,
        any::<u64>(),
        0u8..3,
        0u8..3,
    )
        .prop_map(|(parent, op, key, value, gas_price, wei)| Step {
            parent,
            tx: call(op, key, value, gas_price, wei),
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn deltas_rebuild_every_state_and_undo_it(steps in prop::collection::vec(step(), 1..24)) {
        // The real states, each run from a clone of its parent, and the same states rebuilt
        // by applying deltas only, from the root.
        let mut real = vec![root()];
        let mut rebuilt = vec![root()];
        for Step { parent, tx } in steps {
            let parent = parent % real.len();
            let mut run = interp(real[parent].clone());
            let outcome = run.transact(&tx);
            let delta = run.world.delta();
            let after = run.world.clone();

            let mut applied = real[parent].clone();
            applied.apply(&delta);
            prop_assert_eq!(facts(&applied), facts(&after));
            let mut undone = after.clone();
            undone.unapply(&delta);
            prop_assert_eq!(facts(&undone), facts(&real[parent]));

            // The rebuilt parent runs the same call to the same end.
            let mut again = interp(rebuilt[parent].clone());
            let outcome_again = again.transact(&tx);
            prop_assert_eq!(&outcome_again, &outcome);
            prop_assert_eq!(again.gas_used, run.gas_used);
            prop_assert_eq!(facts(&again.world), facts(&after));

            let mut next = rebuilt[parent].clone();
            next.apply(&delta);
            real.push(after);
            rebuilt.push(next);
        }
    }

    /// One interpreter moved around a [`Tree`] reaches each state with the world and block
    /// that replaying its lineage from the root gives, after keeps, discards, forgotten
    /// states and loads in any order, siblings that created different accounts among them.
    #[test]
    fn a_tree_loads_every_state_as_its_lineage_gives_it(
        steps in prop::collection::vec((step(), 0u8..3, 0u8..3), 1..32),
        order in prop::collection::vec(any::<usize>(), 1..16),
    ) {
        let mut moving = interp(root());
        let mut tree = Tree::new(&moving);
        // Each kept state's calls from the root, each with the seconds it warped first.
        let mut lineages: Vec<Vec<(Tx, u8)>> = vec![Vec::new()];
        for (Step { parent, tx }, warp, keep) in steps {
            let parent = tree.state(parent % tree.len()).unwrap();
            tree.load(&mut moving, parent);
            let before = (facts(&moving.world), moving.block.timestamp);
            moving.block.timestamp += U256::from(warp);
            moving.transact(&tx);
            if keep == 2 {
                // Kept for a check on its state, then forgotten.
                let state = tree.keep(&moving);
                prop_assert_eq!(state.index(), lineages.len());
                tree.forget(&mut moving);
                prop_assert_eq!(tree.loaded(), parent);
                prop_assert_eq!(tree.len(), lineages.len());
                prop_assert_eq!((facts(&moving.world), moving.block.timestamp), before);
            } else if keep == 1 {
                let state = tree.keep(&moving);
                prop_assert_eq!(state.index(), lineages.len());
                let mut lineage = lineages[parent.index()].clone();
                lineage.push((tx, warp));
                lineages.push(lineage);
            } else {
                tree.discard(&mut moving);
                prop_assert_eq!((facts(&moving.world), moving.block.timestamp), before);
            }
        }
        for pick in order {
            let state = tree.state(pick % tree.len()).unwrap();
            tree.load(&mut moving, state);
            let mut replay = interp(root());
            for (tx, warp) in &lineages[state.index()] {
                replay.block.timestamp += U256::from(*warp);
                replay.transact(tx);
            }
            prop_assert_eq!(facts(&moving.world), facts(&replay.world), "state {}", state.index());
            prop_assert_eq!(moving.block.timestamp, replay.block.timestamp);
        }
    }

    /// The same once leaves are evicted along the way and their indices go to later states:
    /// each state the tree still holds loads as its lineage gives it, and an evicted one is
    /// gone, its bytes with it.
    #[test]
    fn a_tree_loads_every_state_as_its_lineage_gives_it_after_evictions(
        steps in prop::collection::vec((step(), 0u8..3, any::<bool>()), 1..48),
        order in prop::collection::vec(any::<usize>(), 1..16),
    ) {
        let mut moving = interp(root());
        let mut tree = Tree::new(&moving);
        // By index, each held state's calls from the root, each with the seconds it warped first.
        let mut lineages: Vec<Option<Vec<(Tx, u8)>>> = vec![Some(Vec::new())];
        let held = |tree: &Tree, lineages: &[Option<Vec<(Tx, u8)>>]| -> Vec<State> {
            (0..lineages.len())
                .filter(|&index| lineages[index].is_some())
                .map(|index| tree.state(index).unwrap())
                .collect()
        };
        for (Step { parent, tx }, warp, evict) in steps {
            let states = held(&tree, &lineages);
            if evict {
                let leaves: Vec<State> = states
                    .into_iter()
                    .filter(|&state| state != State::ROOT && state != tree.loaded() && tree.is_leaf(state))
                    .collect();
                if let Some(&leaf) = leaves.get(parent % leaves.len().max(1)) {
                    let bytes = tree.bytes();
                    tree.evict(leaf);
                    lineages[leaf.index()] = None;
                    prop_assert!(tree.bytes() < bytes);
                    prop_assert_eq!(tree.state(leaf.index()), None);
                }
                continue;
            }
            let from = states[parent % states.len()];
            tree.load(&mut moving, from);
            moving.block.timestamp += U256::from(warp);
            moving.transact(&tx);
            let state = tree.keep(&moving);
            let mut lineage = lineages[from.index()].clone().unwrap();
            lineage.push((tx, warp));
            if state.index() == lineages.len() {
                lineages.push(Some(lineage));
            } else {
                prop_assert!(lineages[state.index()].is_none(), "state {} taken", state.index());
                lineages[state.index()] = Some(lineage);
            }
            prop_assert_eq!(tree.len(), lineages.iter().flatten().count());
        }
        let states = held(&tree, &lineages);
        for pick in order {
            let state = states[pick % states.len()];
            tree.load(&mut moving, state);
            let mut replay = interp(root());
            for (tx, warp) in lineages[state.index()].as_ref().unwrap() {
                replay.block.timestamp += U256::from(*warp);
                replay.transact(tx);
            }
            prop_assert_eq!(facts(&moving.world), facts(&replay.world), "state {}", state.index());
            prop_assert_eq!(moving.block.timestamp, replay.block.timestamp);
        }
    }
}

#[test]
fn every_op_does_what_the_property_test_relies_on() {
    let stops =
        |outcome: &Outcome| matches!(outcome, Outcome::Halted(Halt::Stop | Halt::Return(_)));
    // From the root: set, revert, create, send, inner revert and go on, vm.store.
    for (op, succeeds) in [true, false, true, true, true, true]
        .into_iter()
        .enumerate()
    {
        let mut run = interp(root());
        let outcome = run.transact(&call(u8::try_from(op).unwrap(), 3, 5, 1, 1));
        assert_eq!(stops(&outcome), succeeds, "op {op}: {outcome:?}");
    }
    // A create makes the child with its two slots; a send makes the receiver.
    let mut run = interp(root());
    run.transact(&call(2, 0, 9, 0, 0));
    assert!(
        run.world
            .accounts
            .values()
            .any(|account| account.storage.len() == 2)
    );
    let mut run = interp(root());
    run.transact(&call(3, 1, 5, 0, 0));
    let receiver = Address::from_word(U256::from(1001u16).into());
    assert_eq!(run.world.accounts[&receiver].balance, U256::from(5u8));
}

#[test]
fn a_create_over_wei_changes_that_accounts_code() {
    let mut run = interp(root());
    run.transact(&call(2, 0, 8, 0, 0));
    // No new account: the child's code, nonce, two slots, and Store's nonce and the sender's.
    let delta = run.world.delta();
    assert_eq!(delta.entries(), 6, "{delta:?}");
    assert_ne!(run.world.accounts[&FIRST_CHILD].code.bytes().len(), 0);
}

#[test]
fn a_slot_written_twice_is_one_entry_and_a_write_back_is_none() {
    let mut run = interp(root());
    // s[3] = 0, then += 1: one entry, 0 to 1.
    run.transact(&call(0, 3, 0, 0, 0));
    assert_eq!(run.world.delta().entries(), 2);
    // s[3] = 0 % 3 = 0, then += 1 = 1: back to what it was, so only the nonce.
    run.transact(&call(0, 3, 0, 0, 0));
    assert_eq!(run.world.delta().entries(), 1);
}

#[test]
fn a_create_at_a_fresh_address_is_one_entry_for_the_account() {
    let mut run = interp(root());
    run.transact(&call(2, 0, 8, 0, 0));
    run.transact(&call(2, 0, 8, 0, 0));
    // The second child is new: the account (its code, nonce and slots with it), and Store's
    // nonce and the sender's.
    let delta = run.world.delta();
    assert_eq!(delta.entries(), 3, "{delta:?}");
}

#[test]
fn cheat_writes_are_slot_entries_and_undo() {
    let mut run = interp(root());
    let before = facts(&run.world);
    // Slot 2 of Store, raw, set to 2 % 3 = 2, then copied to FIRST_CHILD.
    run.transact(&call(5, 2, 2, 0, 0));
    for at in [STORE, FIRST_CHILD] {
        let slot = run.world.accounts[&at]
            .storage
            .get(&U256::from(2u8))
            .copied();
        assert_eq!(slot, Some(U256::from(2u8)), "{at}");
    }
    // Both slots and the sender's nonce.
    let delta = run.world.delta();
    assert_eq!(delta.entries(), 3, "{delta:?}");
    run.world.unapply(&delta);
    assert_eq!(facts(&run.world), before);
}

#[test]
fn wei_in_and_out_again_is_no_entry() {
    let mut run = interp(root());
    // One wei to Store, which sends one on: Store ends where it began.
    run.transact(&call(3, 1, 1, 0, 1));
    // The sender's nonce and balance, and the receiver, which the send made.
    let delta = run.world.delta();
    assert_eq!(delta.entries(), 3, "{delta:?}");
}

#[test]
fn a_delta_is_gone_once_one_is_applied() {
    let mut first = interp(root());
    first.transact(&call(0, 1, 2, 0, 0));
    let delta = first.world.delta();
    let mut second = interp(root());
    second.transact(&call(0, 5, 2, 0, 0));
    second.world.apply(&delta);
    assert!(second.world.delta().is_empty());
}

#[test]
fn a_rejected_call_changes_nothing() {
    let mut run = interp(root());
    let mut tx = call(0, 1, 2, 0, 0);
    tx.gas_limit = u64::MAX;
    assert!(matches!(run.transact(&tx), Outcome::Rejected(_)));
    assert!(run.world.delta().is_empty());
}

#[test]
fn a_store_is_one_slot_and_the_senders_nonce() {
    let mut run = interp(root());
    run.transact(&call(0, 1, 2, 0, 0));
    // s[1] = 2: one slot; the sender's nonce; no gas price, so no balance moves.
    assert_eq!(run.world.delta().entries(), 2);
}

#[test]
fn a_whole_revert_leaves_only_the_senders_changes() {
    let mut run = interp(root());
    run.transact(&call(1, 1, 5, 1, 0));
    // The nonce and the gas the sender paid, and the gas the coinbase got, which made it.
    let delta = run.world.delta();
    assert_eq!(delta.entries(), 3, "{delta:?}");
}

#[test]
fn a_delta_is_gone_once_one_is_unapplied() {
    let mut run = interp(root());
    run.transact(&call(0, 1, 2, 0, 0));
    let delta = run.world.delta();
    run.world.unapply(&delta);
    assert!(run.world.delta().is_empty());
}

/// A wait is a state of its own that moves only the block: unlike `vm.roll` it writes no
/// hashes into the history contract, its delta holds nothing of the call before it, loading
/// its parent puts the block back, and a call run after it and discarded leaves it.
#[test]
fn a_wait_is_kept_with_its_block_and_writes_no_history() {
    let mut world = root();
    let hardfork = Config::default().hardfork;
    world.accounts.insert(
        HISTORY,
        Account::with_code(Rc::new(Code::new(HISTORY_CODE, hardfork))),
    );
    let mut moving = interp(world);
    moving.block.number = U256::from(100u8);
    let mut tree = Tree::new(&moving);
    // A call first, whose journal the wait must not take for its own.
    moving.transact(&call(0, 2, 9, 0, 0));
    let called = tree.keep(&moving);
    let at = |interp: &Interp<'_, ()>| {
        (
            facts(&interp.world),
            interp.block.timestamp,
            interp.block.number,
        )
    };
    let before = at(&moving);
    let waited = tree.wait(&mut moving, U256::from(12u8), U256::from(3u8));
    assert_eq!(
        (moving.block.timestamp, moving.block.number),
        (U256::from(12u8), U256::from(103u8))
    );
    assert_eq!(moving.world.accounts[&HISTORY].storage.len(), 0);
    assert_eq!(tree.shape(waited), Shape::default());
    assert!(tree.changed(waited));
    let after = at(&moving);
    moving.transact(&call(0, 1, 7, 0, 0));
    tree.discard(&mut moving);
    assert_eq!(at(&moving), after);
    tree.load(&mut moving, called);
    assert_eq!(at(&moving), before);
    tree.load(&mut moving, waited);
    assert_eq!(at(&moving), after);
}

/// A delta's shape counts its entries by kind, as `--diagnose` records kept states: the
/// counts `a_store_is_one_slot_and_the_senders_nonce`,
/// `a_create_over_wei_changes_that_accounts_code` and
/// `a_create_at_a_fresh_address_is_one_entry_for_the_account` total.
#[test]
fn a_kept_states_shape_counts_its_entries_by_kind() {
    let mut run = interp(root());
    let mut tree = Tree::new(&run);
    run.transact(&call(0, 1, 2, 0, 0));
    let stored = tree.keep(&run);
    run.transact(&call(2, 0, 8, 0, 0));
    let over_wei = tree.keep(&run);
    run.transact(&call(2, 0, 8, 0, 0));
    let fresh = tree.keep(&run);
    let shape = |slots, slot_accounts, nonces, codes, created, created_slots| Shape {
        created,
        created_slots,
        slots,
        slot_accounts,
        balances: 0,
        nonces,
        codes,
    };
    assert_eq!(tree.shape(stored), shape(1, 1, 1, 0, 0, 0));
    // The child's two slots and code at the address that had wei; its nonce, Store's and the
    // sender's.
    assert_eq!(tree.shape(over_wei), shape(2, 1, 3, 1, 0, 0));
    // A new account holding the child's two slots; Store's nonce and the sender's.
    assert_eq!(tree.shape(fresh), shape(0, 0, 2, 0, 1, 2));
}

/// The path a load walks: up from the loaded state to the lowest common ancestor, then down.
#[test]
fn a_loads_path_counts_the_deltas_it_undoes_and_applies() {
    let mut run = interp(root());
    let mut tree = Tree::new(&run);
    run.transact(&call(0, 1, 2, 0, 0));
    let a = tree.keep(&run);
    run.transact(&call(0, 2, 2, 0, 0));
    let b = tree.keep(&run);
    tree.load(&mut run, State::ROOT);
    run.transact(&call(0, 3, 2, 0, 0));
    let c = tree.keep(&run);
    assert_eq!(tree.path(b, c), (2, 1));
    assert_eq!(tree.path(c, b), (1, 2));
    assert_eq!(tree.path(a, b), (0, 1));
    assert_eq!(tree.path(b, a), (1, 0));
    assert_eq!(tree.path(b, b), (0, 0));
}

/// A wait runs no code, so its state shares its parent's cheats' state: it costs a call's state
/// that changed nothing less that copy, and a call that stored a slot costs more by the entry.
/// Evicting them gives the root's bytes back, leaves the root a leaf, and a later state takes
/// a freed index.
#[test]
fn a_states_bytes_count_its_delta_and_a_wait_shares_its_parents_cheat_state() {
    let mut run = interp(root());
    let mut tree = Tree::new(&run);
    let root_bytes = tree.bytes();
    let waited = tree.wait(&mut run, U256::from(1u8), U256::from(1u8));
    let wait_bytes = tree.bytes() - root_bytes;
    tree.load(&mut run, State::ROOT);
    let called = tree.keep(&run);
    let call_bytes = tree.bytes() - root_bytes - wait_bytes;
    assert_eq!(
        call_bytes - wait_bytes,
        2 * size_of::<usize>() + size_of::<Carried>()
    );
    tree.load(&mut run, State::ROOT);
    run.transact(&call(0, 1, 2, 0, 0));
    let before = tree.bytes();
    let stored = tree.keep(&run);
    assert!(tree.bytes() - before >= call_bytes + size_of::<(usize, U256, U256, U256)>());
    tree.load(&mut run, State::ROOT);
    for state in [waited, called, stored] {
        assert_eq!(tree.evict(state), Some(State::ROOT));
    }
    assert_eq!((tree.bytes(), tree.len()), (root_bytes, 1));
    assert!(tree.is_leaf(State::ROOT));
    assert!(tree.keep(&run).index() <= 3);
}

/// Code is analysed the first time it runs, not when a create deploys it: until then it costs
/// its bytes alone, and the call that runs it analyses the one copy every holder shares.
#[test]
fn deployed_code_is_analysed_when_it_first_runs() {
    let mut run = interp(root());
    run.transact(&call(2, 0, 9, 0, 0));
    let (child, code) = run
        .world
        .accounts
        .iter()
        .find(|(_, account)| account.storage.len() == 2)
        .map(|(address, account)| (*address, Rc::clone(&account.code)))
        .unwrap();
    assert_ne!(code.bytes(), &[] as &[u8]);
    assert_eq!(code.heap_bytes(), code.bytes().len());
    run.transact(&Tx {
        to: To::Call(child),
        input: Vec::new(),
        ..call(0, 0, 0, 0, 0)
    });
    assert!(code.heap_bytes() > code.bytes().len());
}

/// A state keeps the code its call deployed and ran without the analysis the run made, and
/// counts the one a later call makes of it once the chain that made that call is left.
#[test]
fn a_kept_state_counts_its_codes_analysis_only_once_a_later_call_runs_it() {
    // Creates a contract from its calldata as initcode, then calls it: `CREATE(0, 0, size)`,
    // `CALL(gas, child, 0, 0, 0, 0, 0)`.
    let mut world = root();
    let factory = Code::new(
        &hex!("365f5f37365f5ff05f5f5f5f5f855af100"),
        Config::default().hardfork,
    );
    world.accounts.get_mut(&STORE).unwrap().code = Rc::new(factory);
    let mut run = interp(world);
    let mut tree = Tree::new(&run);
    let root_bytes = tree.bytes();
    run.transact(&Tx {
        // Deploys one byte, `STOP`.
        input: hex!("60015ff3").to_vec(),
        ..call(0, 0, 0, 0, 0)
    });
    let last = |run: &Interp<'_, ()>| {
        let (address, account) = run.world.accounts.last().unwrap();
        (*address, Rc::clone(&account.code))
    };
    let (child, ran) = last(&run);
    assert_eq!(ran.bytes(), &[0]);
    assert!(ran.heap_bytes() > 1, "the call that deployed it ran it");
    let deployed = tree.keep(&run);
    let kept = tree.bytes();
    tree.load(&mut run, State::ROOT);
    assert_eq!(tree.bytes(), kept);
    tree.load(&mut run, deployed);
    let (_, code) = last(&run);
    assert_eq!(code.heap_bytes(), 1);
    run.transact(&Tx {
        to: To::Call(child),
        ..call(0, 0, 0, 0, 0)
    });
    tree.discard(&mut run);
    tree.load(&mut run, State::ROOT);
    assert!(code.heap_bytes() > 1);
    assert_eq!(tree.bytes(), kept + code.heap_bytes() - 1);
    assert_eq!(tree.evict(deployed), Some(State::ROOT));
    assert_eq!(tree.bytes(), root_bytes);
}

/// Each kept state has its own serial, the root 0: one that takes an evicted state's index
/// gets a new serial, so a caller holding the old state can tell it's gone.
#[test]
fn a_state_on_a_reused_index_has_a_new_serial() {
    let mut run = interp(root());
    let mut tree = Tree::new(&run);
    assert_eq!(tree.serial(State::ROOT), Some(0));
    run.transact(&call(0, 1, 2, 0, 0));
    let first = tree.keep(&run);
    let serial = tree.serial(first);
    assert_eq!(serial, Some(1));
    tree.load(&mut run, State::ROOT);
    assert_eq!(tree.evict(first), Some(State::ROOT));
    assert_eq!(tree.serial(first), None);
    run.transact(&call(0, 2, 2, 0, 0));
    let second = tree.keep(&run);
    assert_eq!(second, first);
    assert_eq!(tree.serial(second), Some(2));
}
