//! The states a fuzzer keeps, as a tree of deltas over the one world the interpreter runs
//! on. Each kept state is the
//! transaction that made it from its parent: its [`Delta`], the block after it and the
//! cheats' state it left ([`Carried`]). Loading another state undoes the deltas from the
//! loaded one up to their lowest common ancestor and applies those down to the target, so
//! the interpreter never runs on anything but a flat [`World`].
//!
//! The transaction the interpreter last ran, from the loaded state, is then either kept as a
//! child or discarded; until one of them, nothing else may run.
//!
//! A leaf can be evicted to bound the tree's [`Tree::bytes`]; its index is then given to a
//! later state, so indices stay small and data kept beside the tree is overwritten in place.

use std::rc::Rc;

use alloy_primitives::U256;

use crate::interp::{Carried, Interp};
use crate::{Block, Delta, Recorder, Shape};

/// A state in a [`Tree`], by its index there: only the tree that gave it out makes one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct State(usize);

impl State {
    /// The state the tree began from.
    pub const ROOT: Self = Self(0);

    /// Its index among the tree's states, for data a fuzzer keeps beside the tree. A state
    /// kept later may take the index of one the tree dropped.
    pub fn index(self) -> usize {
        self.0
    }
}

struct Node {
    /// `None` only at the root.
    parent: Option<State>,
    /// How many transactions from the root.
    depth: u32,
    /// How many kept states have this one as their parent: none at a leaf.
    children: u32,
    /// What [`Tree::bytes`] counts for it, and whether it owns its cheats' state.
    bytes: usize,
    owns: bool,
    /// From the parent to this state; empty at the root.
    delta: Delta,
    block: Block,
    carried: Rc<Carried>,
    /// How many states the tree had made before it: an index can name another state later.
    serial: u64,
}

/// The kept states, and the one the interpreter's world is in.
pub struct Tree {
    /// By index; `None` where a state was forgotten or evicted, until a new one takes it.
    nodes: Vec<Option<Node>>,
    /// The indices with no state, the last freed first.
    free: Vec<State>,
    /// How many states it holds.
    live: usize,
    /// The sum of its nodes' [`Node::bytes`].
    bytes: usize,
    loaded: State,
    /// How many states it has made, the root among them.
    made: u64,
}

impl Tree {
    /// A tree whose root is the state `interp` is in between transactions, such as after
    /// `setUp`.
    pub fn new<R: Recorder>(interp: &Interp<'_, R>) -> Self {
        let delta = Delta::default();
        let bytes = cost(&delta, true);
        Self {
            nodes: vec![Some(Node {
                parent: None,
                depth: 0,
                children: 0,
                bytes,
                owns: true,
                delta,
                block: interp.block.clone(),
                carried: Rc::new(interp.carried()),
                serial: 0,
            })],
            free: Vec::new(),
            live: 1,
            bytes,
            loaded: State::ROOT,
            made: 1,
        }
    }

    /// The state the interpreter's world is in, before the transaction it last ran.
    pub fn loaded(&self) -> State {
        self.loaded
    }

    /// How many states the tree holds, the root among them.
    pub fn len(&self) -> usize {
        self.live
    }

    /// Whether it holds only the root.
    pub fn is_empty(&self) -> bool {
        self.live == 1
    }

    /// The state at `index`, if the tree holds one there.
    pub fn state(&self, index: usize) -> Option<State> {
        self.nodes
            .get(index)
            .and_then(Option::as_ref)
            .map(|_| State(index))
    }

    /// Which state `state` is, apart from any other its index named before or names later:
    /// how many states the tree made before it. `None` if it holds no state there.
    pub fn serial(&self, state: State) -> Option<u64> {
        self.nodes
            .get(state.index())
            .and_then(Option::as_ref)
            .map(|node| node.serial)
    }

    pub fn parent(&self, state: State) -> Option<State> {
        self.node(state).parent
    }

    /// Whether the transaction that made `state` left anything for the next to find: a change
    /// to the world, the block (`vm.warp`) or the cheats' state (`vm.mockCall`).
    pub fn changed(&self, state: State) -> bool {
        let node = self.node(state);
        node.delta.entries() > 0
            || node.parent.is_none_or(|parent| {
                let parent = self.node(parent);
                node.block != parent.block || node.carried != parent.carried
            })
    }

    /// How many transactions `state` is from the root.
    pub fn depth(&self, state: State) -> u32 {
        self.node(state).depth
    }

    /// Keeps the transaction `interp` last ran, from the loaded state, as a new state, which
    /// is then the loaded one.
    pub fn keep<R: Recorder>(&mut self, interp: &Interp<'_, R>) -> State {
        self.add(interp, Rc::new(interp.carried()), true)
    }

    /// Moves the chain on from the loaded state by `time` seconds and `blocks` blocks, as a
    /// fuzzer waits before a call, and keeps that as a new state, which is then the loaded
    /// one. Only the block moves, as Echidna's, Medusa's and forge's fuzzers move it: unlike
    /// `vm.roll`, a wait writes no hashes into the EIP-2935 history contract.
    pub fn wait<R: Recorder>(
        &mut self,
        interp: &mut Interp<'_, R>,
        time: U256,
        blocks: U256,
    ) -> State {
        interp.world.begin();
        interp.block.timestamp = interp.block.timestamp.wrapping_add(time);
        interp.block.number = interp.block.number.wrapping_add(blocks);
        // A wait runs no code, so the cheats' state is its parent's.
        let carried = Rc::clone(&self.node(self.loaded).carried);
        self.add(interp, carried, false)
    }

    /// Undoes the transaction `interp` last ran, from the loaded state, which it is then in
    /// again: its world, block and cheats' state.
    pub fn discard<R: Recorder>(&self, interp: &mut Interp<'_, R>) {
        let delta = interp.world.delta();
        interp.world.unapply(&delta);
        self.enter(interp, self.loaded);
    }

    /// Undoes and removes the loaded state, a leaf, with no transaction run since: a call
    /// kept only for as long as checks on its state took. Its parent is then the loaded
    /// state. The root stays.
    pub fn forget<R: Recorder>(&mut self, interp: &mut Interp<'_, R>) {
        debug_assert!(self.is_leaf(self.loaded), "only a leaf");
        let Some(parent) = self.parent(self.loaded) else {
            return;
        };
        if let Some(node) = self.remove(self.loaded) {
            interp.world.unapply(&node.delta);
        }
        self.loaded = parent;
        self.enter(interp, parent);
    }

    /// Puts `interp` in `state`, from the loaded state with no transaction run since.
    pub fn load<R: Recorder>(&mut self, interp: &mut Interp<'_, R>, state: State) {
        if state == self.loaded {
            return;
        }
        let (mut up, mut down) = (self.loaded, state);
        let mut path = Vec::new();
        while self.node(up).depth > self.node(down).depth {
            interp.world.unapply(&self.node(up).delta);
            self.recount(up);
            up = self.parent(up).unwrap_or(State::ROOT);
        }
        while self.node(down).depth > self.node(up).depth {
            path.push(down);
            down = self.parent(down).unwrap_or(State::ROOT);
        }
        while up != down {
            interp.world.unapply(&self.node(up).delta);
            self.recount(up);
            up = self.parent(up).unwrap_or(State::ROOT);
            path.push(down);
            down = self.parent(down).unwrap_or(State::ROOT);
        }
        for &state in path.iter().rev() {
            interp.world.apply(&self.node(state).delta);
        }
        self.enter(interp, state);
        self.loaded = state;
    }

    /// Gives `interp` the block and cheats' state of `state`.
    fn enter<R: Recorder>(&self, interp: &mut Interp<'_, R>, state: State) {
        let node = self.node(state);
        interp.block.clone_from(&node.block);
        interp.resume(Carried::clone(&node.carried));
    }

    fn node(&self, state: State) -> &Node {
        self.nodes
            .get(state.index())
            .and_then(Option::as_ref)
            .unwrap_or_else(|| unreachable!("a State the tree holds"))
    }

    /// What the transaction that made `state` changed, by kind.
    pub fn shape(&self, state: State) -> Shape {
        self.node(state).delta.shape()
    }

    /// How many deltas loading `to` from `from` undoes and applies: the states from `from` up
    /// to their lowest common ancestor, and from there down to `to`.
    pub fn path(&self, from: State, to: State) -> (usize, usize) {
        let (mut up, mut down) = (from, to);
        let (mut undone, mut applied) = (0, 0);
        while self.depth(up) > self.depth(down) {
            up = self.parent(up).unwrap_or(State::ROOT);
            undone += 1;
        }
        while self.depth(down) > self.depth(up) {
            down = self.parent(down).unwrap_or(State::ROOT);
            applied += 1;
        }
        while up != down {
            up = self.parent(up).unwrap_or(State::ROOT);
            down = self.parent(down).unwrap_or(State::ROOT);
            undone += 1;
            applied += 1;
        }
        (undone, applied)
    }

    /// What it costs in memory, near enough to budget by: each node's own size, its delta's
    /// buffers and what they keep alive ([`Delta::bytes`]), and the cheats' state of each
    /// call that kept one. Allocator rounding and the cheats' state's own buffers aren't
    /// counted.
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// Whether no kept state has `state` as its parent.
    pub fn is_leaf(&self, state: State) -> bool {
        self.node(state).children == 0
    }

    /// Removes `state`, a leaf that isn't loaded and isn't the root: the world never holds
    /// its delta then, so nothing is undone. Gives its parent, which may be a leaf now.
    pub fn evict(&mut self, state: State) -> Option<State> {
        debug_assert!(self.is_leaf(state), "only a leaf");
        debug_assert_ne!(state, self.loaded, "not the loaded state");
        let parent = self.parent(state)?;
        self.remove(state);
        Some(parent)
    }

    /// Keeps the transaction `interp` last ran as a child of the loaded state, with the cheats'
    /// state `carried`, which it `owns` unless a parent's is shared; it is then the loaded
    /// state.
    fn add<R: Recorder>(
        &mut self,
        interp: &Interp<'_, R>,
        carried: Rc<Carried>,
        owns: bool,
    ) -> State {
        let parent = self.loaded;
        let mut delta = interp.world.delta();
        delta.drop_analyses();
        let bytes = cost(&delta, owns);
        let depth = self.node(parent).depth + 1;
        let node = Node {
            parent: Some(parent),
            depth,
            children: 0,
            bytes,
            owns,
            delta,
            block: interp.block.clone(),
            carried,
            serial: self.made,
        };
        self.made += 1;
        let state = if let Some(state) = self.free.pop() {
            if let Some(slot) = self.nodes.get_mut(state.index()) {
                *slot = Some(node);
            }
            state
        } else {
            self.nodes.push(Some(node));
            State(self.nodes.len() - 1)
        };
        if let Some(Some(parent)) = self.nodes.get_mut(parent.index()) {
            parent.children += 1;
        }
        self.live += 1;
        self.bytes += bytes;
        self.loaded = state;
        state
    }

    /// Counts `state`'s bytes again as its chain is left: calls after it may have run, and so
    /// analysed, code it holds.
    fn recount(&mut self, state: State) {
        if let Some(Some(node)) = self.nodes.get_mut(state.index())
            && node.delta.holds_code()
        {
            let bytes = cost(&node.delta, node.owns);
            self.bytes = self.bytes - node.bytes + bytes;
            node.bytes = bytes;
        }
    }

    /// Takes `state`'s node out, its index then free for a later state.
    fn remove(&mut self, state: State) -> Option<Node> {
        let node = self.nodes.get_mut(state.index())?.take()?;
        if let Some(parent) = node.parent
            && let Some(Some(parent)) = self.nodes.get_mut(parent.index())
        {
            parent.children -= 1;
        }
        self.free.push(state);
        self.live -= 1;
        self.bytes -= node.bytes;
        Some(node)
    }
}

/// What [`Tree::bytes`] counts for a node holding `delta`, and a cheats' state of its own if it
/// `owns` one.
fn cost(delta: &Delta, owns: bool) -> usize {
    let carried = if owns {
        // The `Rc`'s allocation: its two counts and the value.
        2 * size_of::<usize>() + size_of::<Carried>()
    } else {
        0
    };
    size_of::<Option<Node>>() + delta.bytes() + carried
}
