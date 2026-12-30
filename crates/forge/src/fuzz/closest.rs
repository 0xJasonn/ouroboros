//! The closest calls: for each path no call ran, the call that came nearest it, kept with the
//! state it ran from so it can run again. The path report lists them (`paths`), `--diagnose`
//! says what the branch where they part was decided by, and `--symbolic-worker` asks the engine
//! for inputs that take that branch the other way.

use fixedbitset::FixedBitSet;
use ouroboros_concrete::track::Flip;
use ouroboros_concrete::{Coverage, Interp, Origins, Run, State, Tag, Tree};
use std::collections::{BTreeMap, BTreeSet};

use super::Step;
use crate::replay;

/// The most open branches one refresh lines up for the engine.
pub(super) const MAX_OPEN: usize = 64;

/// A branch no call took one side of, for the engine (`--symbolic-worker`): the call closest to
/// that side, the state it ran from, and the branch it took the other way, at `pc` of code
/// `code`, whose side `jumped` is the open one.
pub(super) struct Open {
    pub(super) step: Step,
    pub(super) state: State,
    pub(super) serial: u64,
    pub(super) code: u32,
    pub(super) pc: u32,
    pub(super) jumped: bool,
}

/// The calls the frontier names, what their reruns found, and the open branches lined up for
/// the engine.
#[derive(Default)]
pub(super) struct Closest {
    /// By the name [`Coverage::reached_from`] was given, the call, the state it ran from and
    /// that state's serial; `None` once the tree let the state go, its name then in `free`
    /// for the next call to take.
    reruns: Vec<Option<(Step, State, u64)>>,
    free: Vec<u32>,
    /// By call name, code and pc, the condition the call's rerun had there, if the rerun took
    /// that branch the way the call had.
    conds: BTreeMap<(u32, u32, u32), Option<(Origins, Tag)>>,
    /// The branches lined up, and by code, pc and side, those asked about.
    open: Vec<Open>,
    asked: BTreeSet<(u32, u32, u32)>,
}

impl Closest {
    /// Puts the paths of `step`, just run from `state`, under it in `coverage`'s frontier,
    /// keeping the call to rerun if it is the first from there to run one of them. `state` is
    /// the one before the call's wait, if it waited: a chain from a wait's own state would
    /// leave that delay out of its counterexample, whose replay then runs the calls after it
    /// that much earlier. The name the call is kept under, if it is.
    pub(super) fn reached(
        &mut self,
        coverage: &mut Coverage,
        tree: &Tree,
        state: State,
        step: &Step,
    ) -> Option<u32> {
        let name = self
            .free
            .last()
            .copied()
            .unwrap_or_else(|| u32::try_from(self.reruns.len()).unwrap_or(u32::MAX));
        let number = u32::try_from(state.index()).unwrap_or(u32::MAX);
        if coverage.reached_from(number, name)
            && let Some(serial) = tree.serial(state)
        {
            let rerun = Some((step.clone(), state, serial));
            match self.free.pop() {
                Some(_) => {
                    if let Some(slot) = self.reruns.get_mut(name as usize) {
                        *slot = rerun;
                    }
                }
                None => self.reruns.push(rerun),
            }
            return Some(name);
        }
        None
    }

    /// Drops the calls from states the tree no longer holds, and from `coverage`'s frontier
    /// their paths: their calls can't be made again, and their indices may hold other states
    /// now. Then drops the calls the frontier no longer names for any path, as a call that
    /// made way for a lower state's: each freed name goes to the next call kept.
    pub(super) fn forget_gone(&mut self, tree: &Tree, coverage: &mut Coverage) {
        let mut gone = |reruns: &mut Vec<Option<(Step, State, u64)>>, name: usize| {
            if let Some(rerun) = reruns.get_mut(name)
                && rerun.take().is_some()
            {
                self.free.push(u32::try_from(name).unwrap_or(u32::MAX));
            }
        };
        for name in 0..self.reruns.len() {
            if let Some(Some((_, state, serial))) = self.reruns.get(name)
                && tree.serial(*state) != Some(*serial)
            {
                gone(&mut self.reruns, name);
            }
        }
        let held = |call: u32| self.reruns.get(call as usize).is_some_and(Option::is_some);
        coverage.retain_reach(|_, call| held(call));
        let mut named = FixedBitSet::with_capacity(self.reruns.len());
        for call in coverage.reaching_calls() {
            named.insert(call as usize);
        }
        for name in 0..self.reruns.len() {
            if !named.contains(name) {
                gone(&mut self.reruns, name);
            }
        }
        let held = |call: u32| self.reruns.get(call as usize).is_some_and(Option::is_some);
        self.conds.retain(|&(call, _, _), _| held(call));
    }

    /// The condition `run`'s call had at the branch `flip` of code `code`, rerun under `probe`
    /// from its state if not yet; `None` if the rerun went another way. The state must be one
    /// the tree still holds, as [`Closest::forget_gone`] leaves. A rerun records every
    /// branch of its call, so `last` holds the latest one, by call name, for the next
    /// branch asked about in the same call.
    pub(super) fn condition(
        &mut self,
        probe: &mut Interp<'_, Origins>,
        tree: &mut Tree,
        coverage: &Coverage,
        last: &mut Option<(u32, Origins)>,
        (run, code, flip): (Run, u32, Flip),
    ) -> Option<&(Origins, Tag)> {
        let (step, state, _) = rerun(&self.reruns, run.call)?;
        self.conds
            .entry((run.call, code, flip.pc))
            .or_insert_with(|| {
                let origins = match last {
                    Some((call, origins)) if *call == run.call => origins,
                    _ => {
                        tree.load(probe, *state);
                        probe.rec = Origins::new();
                        // A rerun that can't run is told by its missing condition.
                        let _ = replay::run_call(probe, &step.call);
                        tree.discard(probe);
                        &last.insert((run.call, std::mem::take(&mut probe.rec))).1
                    }
                };
                // The call went the other way from the gap's side.
                let cond = origins
                    .cond(|hash| coverage.code_index(hash) == Some(code), flip.pc)
                    .filter(|cond| cond.taken == (flip.side == 1))?;
                Some(origins.subtree(cond.cond))
            })
            .as_ref()
    }

    /// Lines up the frontier's open branches for the engine, replacing the last refresh's: each
    /// branch once a campaign.
    pub(super) fn line_up(&mut self, coverage: &Coverage) {
        self.open.clear();
        for function in coverage.frontier(None) {
            for (run, flip) in function.gaps.iter().filter_map(|gap| gap.closest) {
                if self.open.len() == MAX_OPEN {
                    return;
                }
                self.keep_open(function.code, run, flip);
            }
        }
    }

    /// Lines up the branch `flip` of code `code`, which `run`'s call took the other way, unless
    /// it was asked about or is lined up already.
    fn keep_open(&mut self, code: u32, run: Run, flip: Flip) {
        let branch = (code, flip.pc, flip.side);
        if !self.asked.contains(&branch)
            && !self
                .open
                .iter()
                .any(|open| (open.code, open.pc, u32::from(!open.jumped)) == branch)
            && let Some((step, state, serial)) = self.rerun(run.call)
        {
            let open = Open {
                step: step.clone(),
                state: *state,
                serial: *serial,
                code,
                pc: flip.pc,
                jumped: flip.side == 0,
            };
            self.open.push(open);
        }
    }

    /// An open branch whose closest call's state the tree still holds, then counted as asked
    /// about: the first the frontier listed.
    pub(super) fn take_open(&mut self, tree: &Tree) -> Option<Open> {
        while !self.open.is_empty() {
            let open = self.open.remove(0);
            if tree.serial(open.state) == Some(open.serial) {
                self.asked
                    .insert((open.code, open.pc, u32::from(!open.jumped)));
                return Some(open);
            }
        }
        None
    }

    /// How many branches are lined up.
    pub(super) fn lined(&self) -> usize {
        self.open.len()
    }

    /// The call kept under `name`, the state it ran from and that state's serial, which tell
    /// whether the tree still holds that state; `None` once [`Closest::forget_gone`] let the
    /// call go.
    pub(super) fn rerun(&self, name: u32) -> Option<&(Step, State, u64)> {
        rerun(&self.reruns, name)
    }
}

/// The call named `call` in `reruns`, the state it ran from and that state's serial, if the
/// tree held the state when [`Closest::forget_gone`] last ran.
fn rerun(reruns: &[Option<(Step, State, u64)>], call: u32) -> Option<&(Step, State, u64)> {
    reruns.get(call as usize)?.as_ref()
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;

    use alloy_primitives::{Address, U256};
    use ouroboros_concrete::{Account, Block, Code, Config, Trace, World, input};
    use ouroboros_evm::Hardfork;
    use ouroboros_evm::abi::{ArgValue, Scalar};
    use ouroboros_expr::Width;

    use crate::replay::Call;

    const SELECTOR: [u8; 4] = [1, 2, 3, 4];

    fn at(n: u8) -> Address {
        Address::with_last_byte(n)
    }

    /// A call from address 1 with these words as its arguments.
    fn step(words: &[u64]) -> Step {
        let args: Vec<ArgValue<U256>> = words
            .iter()
            .map(|&n| ArgValue::Scalar(Scalar::Uint(Width::WORD), U256::from(n)))
            .collect();
        Step {
            call: Call {
                sender: at(1),
                value: U256::ZERO,
                delay: (U256::ZERO, U256::ZERO),
                to: Some(at(9)),
                calldata: input::calldata(SELECTOR, &args),
                reverts: false,
            },
            callee: 0,
            args,
        }
    }

    /// A call kept for rerunning is let go with its state, its condition with it, and its
    /// name goes to the next call kept, so the closest holds no more calls than the tree
    /// holds states for. A call whose paths a lower state's call took over is let go too.
    #[test]
    fn a_rerun_from_a_state_the_tree_let_go_frees_its_name() {
        /// Runs the call from `state` and tells `closest` it reached its paths.
        fn run_from(
            interp: &mut Interp<'_, Trace>,
            (closest, tree, coverage): (&mut Closest, &mut Tree, &mut Coverage),
            state: State,
        ) {
            tree.load(interp, state);
            interp.rec = Trace::default();
            let mut call = step(&[1]);
            call.call.to = Some(at(0x42));
            assert!(replay::run_call(interp, &call.call).is_ok());
            coverage.ran(&interp.world, &interp.rec);
            closest.reached(coverage, tree, state, &call);
            tree.discard(interp);
            // The tree evicts only a state it hasn't loaded.
            tree.load(interp, State::ROOT);
        }
        // A dispatcher to `SELECTOR`'s function, whose argument picks a side of one branch.
        let code = [
            0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63, 1, 2, 3, 4, 0x14, 0x60, 0x11, 0x57, 0x5f, 0x80,
            0xfd, 0x5b, 0x60, 0x04, 0x35, 0x60, 0x19, 0x57, 0x00, 0x5b, 0x00,
        ];
        let mut world = World::default();
        // Address 9 is a precompile's.
        world.accounts.insert(
            at(0x42),
            Account::with_code(Rc::new(Code::new(&code, Hardfork::Osaka))),
        );
        let config = Config {
            tx_gas_cap: false,
            ..Config::default()
        };
        let mut interp = Interp::new(world, Block::default(), config, Trace::default());
        let mut tree = Tree::new(&interp);
        let mut coverage = Coverage::default();
        coverage.record_reach();
        let mut closest = Closest::default();
        let first = tree.keep(&interp);
        run_from(&mut interp, (&mut closest, &mut tree, &mut coverage), first);
        assert_eq!(closest.reruns.len(), 1);
        closest.conds.insert((0, 0, 5), None);
        tree.evict(first);
        closest.forget_gone(&tree, &mut coverage);
        assert!(closest.reruns[0].is_none() && closest.conds.is_empty());
        assert_eq!(closest.free, [0]);
        let second = tree.keep(&interp);
        run_from(
            &mut interp,
            (&mut closest, &mut tree, &mut coverage),
            second,
        );
        assert_eq!(closest.reruns.len(), 1);
        assert_eq!(
            rerun(&closest.reruns, 0).map(|&(_, state, _)| state),
            Some(second)
        );
        assert_eq!(closest.free, Vec::<u32>::new());
        // 64 more states, run from highest to lowest: the path holds the second's call and the
        // 63 highest, its most, and the lowest's call takes the highest's place.
        let mut states: Vec<State> = (0..64).map(|_| tree.keep(&interp)).collect();
        states.sort_by_key(|state| state.index());
        for &state in states.iter().rev() {
            run_from(&mut interp, (&mut closest, &mut tree, &mut coverage), state);
        }
        assert_eq!(closest.reruns.len(), 65);
        closest.forget_gone(&tree, &mut coverage);
        assert_eq!(closest.free, [1]);
        assert_eq!(
            rerun(&closest.reruns, 1).map(|&(_, state, _)| state),
            None,
            "the highest state's call, {:?}",
            states[63]
        );
    }
}
