//! Looks for a block of calls that gains more each time it repeats, for an objective
//! ([`super::objective`]).
//!
//! A pool that rounds in its caller's favour by a part of its price, rather than by a wei, lets a
//! block of calls move the price, and the next round takes the same part of the new one. Such an
//! attack starts with a loss and first gains single wei, so a search by value sees nothing to
//! follow, and its amounts change every round, so no block repeated as it is does it.
//!
//! What such calls pass isn't arbitrary: it is on the edge of a rounding. A call that computes
//! `amount * m / d` is run once with an amount that shows in the dividend ([`PROBE`]), which gives
//! `m` and `d`, and so the least and most amounts with a given quotient ([`Edge`]). A block is
//! one or two calls, each with an edge, not a number: every round works its amounts out again from
//! the state it starts in. A round's gain is compared with those of the rounds before, not with
//! what reaching the state cost.
//!
//! Prices move fastest in a pool that holds next to nothing, so a search also starts after each
//! call that takes a divisor, the pool's total, down to a few wei.
//!
//! How far a price can be moved depends on what the attacker holds and has posted, which costs
//! nothing in itself: a flash loan or a deposit is worth what it was before. So the calls that
//! lead to the state are made again first, a few drawn ones after them, each with the largest
//! amount that loses nothing, or a half or a quarter of it ([`Compound::prepare`]). Once a block has
//! compounded, half the searches make the best sequence again after other such amounts, and fewer
//! once that stops helping ([`Compound::again`]).

use alloy_primitives::{Address, I256, U256};
use ouroboros_concrete::input::{self, Rng};
use ouroboros_concrete::{Interp, State, Trace, Tree};
use ouroboros_evm::abi::Scalar;
use ouroboros_evm::forge_env::SENDER;

use super::climb::measure;
use super::objective::rose;
use super::{Context, Step, calldata};
use crate::replay::{self, Call};

/// The most calls a sequence that compounds has. A price that grows by half a round takes 120
/// rounds from a wei to a thousand ether, at two calls a round more than
/// [`super::climb::LONGEST`] allows; no other search makes a sequence this long.
pub(super) const LONGEST_COMPOUND: usize = 512;

/// An amount to find in a call's dividends: a prime no pool's numbers are likely a multiple of.
const PROBE: u64 = 1_000_003;

/// How many rounds a block gets before its gains are compared, and again after each as many.
const ROUNDS: usize = 8;

/// The most calls with an edge one search pairs up: the pairs take its calls.
const MAX_MOVES: usize = 24;

/// The most a call leaves of a divisor, in units, when it takes one down.
const MOST_LEFT: u8 = 4;

/// The most calls that are made again before a search; it goes on from a longer sequence as it
/// is, or starts without one.
const MOST_PREPARED: usize = 8;

/// The most calls drawn after them.
const MOST_DRAWN: usize = 6;

/// How many searches that make the lead again may gain nothing before most start afresh.
const PATIENCE: usize = 32;

/// An amount at the edge of a rounding of `amount * m / d`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edge {
    /// The least with this quotient.
    Least(u8),
    /// The most with this quotient.
    Most(u8),
    /// The divisor less this many units.
    Leaves(u8),
}

impl Edge {
    fn amount(self, m: U256, d: U256) -> Option<U256> {
        let one = U256::from(1u8);
        let least = |quotient: U256| {
            let all = quotient.checked_mul(d)?;
            let whole = all.checked_div(m)?;
            Some(whole + U256::from(u8::from(whole * m < all)))
        };
        let amount = match self {
            Self::Least(quotient) => least(U256::from(quotient)),
            Self::Most(quotient) => least(U256::from(quotient) + one)?.checked_sub(one),
            Self::Leaves(units) => d.checked_sub(U256::from(units)),
        }?;
        (!amount.is_zero()).then_some(amount)
    }
}

impl Lead {
    /// Takes `found` if its block gained more.
    fn offer(&mut self, found: &Found) {
        let before = self.best.as_ref().map(|&(gain, _)| gain);
        if before.is_none_or(|before| found.gain > before) {
            if before.is_none_or(|before| rose(before, found.gain)) {
                self.idle = 0;
            }
            self.best = Some((found.gain, found.recipe.clone()));
        }
    }
}

/// A call with one amount to work out in the state it is made in: the edge of its `place`th
/// division of that amount.
#[derive(Clone)]
struct Move {
    step: Step,
    leaf: usize,
    place: usize,
    edge: Edge,
}

/// How a sequence that compounds is made, to make a better one the same way.
#[derive(Clone)]
struct Recipe {
    /// The calls made first ([`Compound::prepare`]).
    before: Vec<Step>,
    /// The call that then takes a divisor down, if one does.
    lower: Option<Move>,
    block: Vec<Move>,
}

/// What repeating a block did: its calls, the value after them, and what of it they gained.
struct Rounds {
    steps: Vec<Step>,
    value: I256,
    gain: I256,
}

/// A sequence that compounds, from the state `setUp()` left.
pub(super) struct Found {
    pub(super) steps: Vec<Step>,
    pub(super) value: I256,
    /// What the block gained, whatever the calls before it cost.
    gain: I256,
    recipe: Recipe,
}

/// The block of a campaign's searches that gained the most, which half of those after it start
/// from, or one in eight once that has stopped gaining. The most gained, not the largest value: a
/// block that has yet to make up for the calls before it can still grow with what they leave it,
/// and one that gains a few wei after calls that cost nothing can't.
#[derive(Default)]
pub(super) struct Lead {
    best: Option<(I256, Recipe)>,
    /// How many searches in a row made it again and no better.
    idle: usize,
}

/// The factor and the divisor of each division `amount * m / d` among `quotients`. Those by a
/// factor are a checked multiplication's.
fn roundings(quotients: &[(U256, U256)], amount: U256) -> Vec<(U256, U256)> {
    quotients
        .iter()
        .filter_map(|&(dividend, d)| {
            let m = dividend.checked_div(amount)?;
            let rounds = !m.is_zero() && !d.is_zero() && d != amount && d != m;
            (rounds && m * amount == dividend).then_some((m, d))
        })
        .collect()
}

/// Whether the last [`ROUNDS`] rounds gain over a quarter more than as many before them did,
/// `values` being the value after each, or there are too few to tell: a gain of the same each
/// round, or one that grows by the same, falls behind that, and a price that grows in proportion
/// doesn't.
fn compounds(values: &[I256]) -> bool {
    let at = |back: usize| Some(*values.get(values.len().checked_sub(1 + back)?)?);
    let (Some(now), Some(before), Some(first)) = (at(0), at(ROUNDS), at(2 * ROUNDS)) else {
        return true;
    };
    let gain = |to: I256, from: I256| to.saturating_sub(from);
    let (last, prior) = (gain(now, before), gain(before, first));
    last > I256::ZERO && last > prior.saturating_add(prior / I256::unchecked_from(4))
}

/// One search, from one state of the campaign's tree.
pub(super) struct Compound<'s, 'c, 'i, 'a> {
    interp: &'s mut Interp<'i, Trace>,
    tree: &'s mut Tree,
    context: &'c Context<'c, 'a>,
    senders: &'c [Address],
    objective: &'s Call,
    rng: &'s mut Rng,
    /// Takes one of the campaign's calls: whether it has one left and time to make it.
    take: &'s mut dyn FnMut() -> bool,
    taken: u64,
    ended: bool,
}

impl<'s, 'c, 'i, 'a> Compound<'s, 'c, 'i, 'a> {
    /// Searches after `steps`, which lead to `from`, and leaves the state `setUp()` left loaded:
    /// how many calls that took, and the best sequence that compounds, with its value.
    pub(super) fn run(
        (interp, tree): (&'s mut Interp<'i, Trace>, &'s mut Tree),
        (context, senders): (&'c Context<'c, 'a>, &'c [Address]),
        (from, steps): (State, Vec<Step>),
        (objective, lead): (&'s Call, &mut Lead),
        (rng, take): (&'s mut Rng, &'s mut dyn FnMut() -> bool),
    ) -> (u64, Option<Found>) {
        let mut search = Self {
            interp,
            tree,
            context,
            senders,
            objective,
            rng,
            take,
            taken: 0,
            ended: false,
        };
        if let Some((_, recipe)) = &lead.best
            && search.rng.one_in(if lead.idle < PATIENCE { 2 } else { 8 })
        {
            search.tree.load(search.interp, State::ROOT);
            let found = search.again(recipe);
            search.back_to(State::ROOT);
            lead.idle += 1;
            if let Some(found) = &found {
                lead.offer(found);
            }
            return (search.taken, found);
        }
        let long = steps.len() > MOST_PREPARED;
        let (base, before) = if long && search.rng.one_in(4) {
            search.tree.load(search.interp, from);
            (from, steps)
        } else {
            // A long sequence is mostly one call many times, and what that left, such as a debt of
            // the attacker's own, can be in the way of every block: most searches start without.
            search.tree.load(search.interp, State::ROOT);
            let steps = if long { Vec::new() } else { steps };
            (State::ROOT, search.prepare(steps))
        };
        let found = search.search(&before, lead);
        search.back_to(base);
        search.tree.load(search.interp, State::ROOT);
        (search.taken, found)
    }

    /// Makes the sequence of `recipe` with other amounts in the calls it makes first, or more or
    /// fewer of them: how far the block goes is up to what they left it to work with.
    fn again(&mut self, recipe: &Recipe) -> Option<Found> {
        let mut before = Vec::new();
        for step in &recipe.before {
            // One may only be in the way.
            if self.rng.one_in(8) {
                continue;
            }
            before.extend(if self.rng.one_in(2) {
                self.raised(step)
            } else {
                self.kept(step.clone())
            });
        }
        if self.rng.one_in(4) {
            let sender = recipe.before.first().map(|step| step.call.sender);
            for _ in 0..=self.rng.below(MOST_DRAWN) {
                let callee = self.rng.below(self.context.callees.len());
                before.extend(self.extra(callee, sender));
            }
        }
        let mut steps = before.clone();
        if let Some(lower) = &recipe.lower {
            steps.push(self.make(lower)?);
        }
        let block: Vec<&Move> = recipe.block.iter().collect();
        let most = LONGEST_COMPOUND.saturating_sub(steps.len());
        let rounds = self.repeated(&block, most)?;
        steps.extend(rounds.steps);
        Some(Found {
            steps,
            value: rounds.value,
            gain: rounds.gain,
            recipe: Recipe {
                before,
                ..recipe.clone()
            },
        })
    }

    /// Makes `steps` again from the state `setUp()` left, then up to [`MOST_DRAWN`] more, each
    /// [`Self::raised`], and gives those that succeeded. Only calls to some of the functions,
    /// each as likely in as out, so that one that spoils the start, such as a borrow that takes
    /// all the collateral allows, is missing from half of them (swarm testing).
    fn prepare(&mut self, steps: Vec<Step>) -> Vec<Step> {
        let sender = steps.first().map(|step| step.call.sender);
        let within: Vec<usize> = (0..self.context.callees.len())
            .filter(|_| self.rng.one_in(2))
            .collect();
        let mut made = Vec::new();
        for step in steps {
            if within.contains(&step.callee) {
                made.extend(self.raised(&step));
            }
        }
        for _ in 0..self.rng.below(MOST_DRAWN + 1) {
            if let Some(&callee) = within.get(self.rng.below(within.len())) {
                made.extend(self.extra(callee, sender));
            }
        }
        made
    }

    /// Makes one more drawn call, to `callee`, [`Self::raised`], from `sender` if given, unless it loses
    /// value. Where the drawn amounts are too much, as most are, they start from one.
    fn extra(&mut self, callee: usize, sender: Option<Address>) -> Option<Step> {
        let sender = sender.unwrap_or_else(|| self.sender());
        let step = self.drawn(callee, sender)?;
        let before = measure(self.interp, self.tree, self.objective)?;
        if self.keeps(&step, before) {
            return self.raised(&step);
        }
        let mut least = step;
        for (leaf, (scalar, _)) in input::leaves(&least.args).into_iter().enumerate() {
            if matches!(scalar, Some(Scalar::Uint(_))) {
                least = self.with(&least, leaf, U256::from(1u8))?;
            }
        }
        if !self.keeps(&least, before) {
            return None;
        }
        self.raised(&least)
    }

    /// Makes `step` as it is, its wait first, and keeps the state after.
    fn kept(&mut self, step: Step) -> Option<Step> {
        let still = self.waited(&step);
        if !self.runs(&still) {
            return None;
        }
        self.tree.keep(self.interp);
        Some(step)
    }

    /// Makes the wait of `step`, and gives the rest of it.
    fn waited(&mut self, step: &Step) -> Step {
        let (seconds, blocks) = step.call.delay;
        if step.call.delay != (U256::ZERO, U256::ZERO) {
            self.tree.wait(self.interp, seconds, blocks);
        }
        Step {
            call: Call {
                delay: (U256::ZERO, U256::ZERO),
                ..step.call.clone()
            },
            ..step.clone()
        }
    }

    /// Makes `step` with one amount as large as it goes without reverting or losing value, found
    /// to within a quarter, or with a half or a quarter of that: what a call leaves in the pool
    /// may be needed too. One that loses value as it is, is made as it is.
    fn raised(&mut self, step: &Step) -> Option<Step> {
        let still = self.waited(step);
        let before = measure(self.interp, self.tree, self.objective)?;
        let amounts: Vec<(usize, U256)> = input::leaves(&step.args)
            .into_iter()
            .enumerate()
            .filter(|(_, (scalar, word))| {
                matches!(scalar, Some(Scalar::Uint(_))) && !word.is_zero()
            })
            .map(|(leaf, (_, word))| (leaf, word))
            .collect();
        let mut chosen = if let Some(&(leaf, word)) = amounts.get(self.rng.below(amounts.len()))
            && self.keeps(&still, before)
        {
            let (mut most, mut factor) = (word, 16u8);
            while factor > 1 {
                let more = most
                    .checked_mul(U256::from(factor))
                    .and_then(|more| self.with(&still, leaf, more));
                match more {
                    Some(more) if self.keeps(&more, before) => {
                        most = most.saturating_mul(U256::from(factor));
                    }
                    Some(_) | None => factor /= 2,
                }
            }
            let quarter = most >> 2usize;
            for _ in 0..3 {
                let more = most.saturating_add(quarter);
                if !self
                    .with(&still, leaf, more)
                    .is_some_and(|step| self.keeps(&step, before))
                {
                    break;
                }
                most = more;
            }
            let part = self.rng.below(3);
            self.with(&still, leaf, most >> part)?
        } else {
            still
        };
        if !self.runs(&chosen) {
            return None;
        }
        self.tree.keep(self.interp);
        chosen.call.delay = step.call.delay;
        Some(chosen)
    }

    /// Whether `step` succeeds in the loaded state and leaves the value no lower than `before`.
    fn keeps(&mut self, step: &Step, before: I256) -> bool {
        if !self.runs(step) {
            return false;
        }
        self.tree.keep(self.interp);
        let value = measure(self.interp, self.tree, self.objective);
        self.tree.forget(self.interp);
        value.is_some_and(|value| value >= before)
    }

    /// The best sequence that starts with `before`, the calls that led to the loaded state: from
    /// after each call that takes a divisor down and, one time in four, from there. `lead` is
    /// offered them all.
    fn search(&mut self, before: &[Step], lead: &mut Lead) -> Option<Found> {
        let from = self.tree.loaded();
        // How many units round well differs by pool: a price of three halves is stuck at two, one
        // or four and moves from three.
        let lowers = self.moves(&(1..=MOST_LEFT).map(Edge::Leaves).collect::<Vec<_>>());
        let mut best: Option<Found> = None;
        // The pool as it is moves by next to nothing, so it is mostly left out.
        let as_is = self.rng.one_in(4).then_some(None);
        for lower in as_is.into_iter().chain(lowers.iter().map(Some)) {
            let mut start = before.to_vec();
            if let Some(lower) = lower {
                let Some(step) = self.make(lower) else {
                    continue;
                };
                start.push(step);
            }
            let found = self.blocks(&start);
            self.back_to(from);
            let Some((block, rounds)) = found else {
                continue;
            };
            start.extend(rounds.steps);
            let found = Found {
                steps: start,
                value: rounds.value,
                gain: rounds.gain,
                recipe: Recipe {
                    before: before.to_vec(),
                    lower: lower.cloned(),
                    block,
                },
            };
            lead.offer(&found);
            if best.as_ref().is_none_or(|best| found.value > best.value) {
                best = Some(found);
            }
        }
        best
    }

    /// The block that compounds to the largest value after `before`, the calls that led to the
    /// loaded state, with the calls it makes, that value and its gain.
    fn blocks(&mut self, before: &[Step]) -> Option<(Vec<Move>, Rounds)> {
        let from = self.tree.loaded();
        let mut moves = self.moves(&[Edge::Least(1), Edge::Most(1), Edge::Most(0)]);
        while moves.len() > MAX_MOVES {
            moves.swap_remove(self.rng.below(moves.len()));
        }
        // A block starts with a call that can be made here.
        let firsts: Vec<usize> = (0..moves.len())
            .filter(|&at| {
                let made = moves.get(at).and_then(|first| self.make(first)).is_some();
                self.back_to(from);
                made
            })
            .collect();
        let most = LONGEST_COMPOUND.saturating_sub(before.len());
        let mut best: Option<(Vec<Move>, Rounds)> = None;
        for first in firsts {
            for second in 0..moves.len() {
                let (Some(one), Some(other)) = (moves.get(first), moves.get(second)) else {
                    continue;
                };
                let block: &[&Move] = if first == second {
                    &[one]
                } else {
                    &[one, other]
                };
                let found = self.repeated(block, most);
                self.back_to(from);
                if let Some(rounds) = found
                    && best
                        .as_ref()
                        .is_none_or(|(_, best)| rounds.value > best.value)
                {
                    let block = block.iter().map(|&each| each.clone()).collect();
                    best = Some((block, rounds));
                }
                if self.ended {
                    return best;
                }
            }
        }
        best
    }

    /// Repeats `block` from the loaded state, for at most `most` calls, while its gains grow: the
    /// calls to where the value was largest, if they compounded, with that value and what of it
    /// they gained. A round that gains nothing is followed by one that makes each call twice: a
    /// price of two or three wei can round back to itself.
    fn repeated(&mut self, block: &[&Move], most: usize) -> Option<Rounds> {
        let mut values = vec![measure(self.interp, self.tree, self.objective)?];
        let mut steps = Vec::new();
        let mut best = (0, *values.first()?);
        let mut times = 1;
        let mut compounded = false;
        'rounds: loop {
            for each in block {
                for _ in 0..times {
                    if steps.len() >= most {
                        break 'rounds;
                    }
                    let Some(step) = self.make(each) else {
                        break 'rounds;
                    };
                    steps.push(step);
                }
            }
            let value = measure(self.interp, self.tree, self.objective)?;
            let last = *values.last()?;
            if value > best.1 {
                best = (steps.len(), value);
            }
            if value > last {
                times = 1;
            } else if times == 1 {
                times = 2;
            } else {
                break;
            }
            values.push(value);
            if values.len() % ROUNDS == 1 {
                if !compounds(&values) {
                    break;
                }
                // Fewer rounds than it takes to compare gains show nothing.
                compounded = values.len() > 2 * ROUNDS;
            }
        }
        // A wei gained every round, as most pools give, isn't a block to work on.
        if !compounded {
            return None;
        }
        steps.truncate(best.0);
        let gain = best.1.saturating_sub(*values.first()?);
        Some(Rounds {
            steps,
            value: best.1,
            gain,
        })
    }

    /// Makes `wanted` in the loaded state and keeps the state after, or leaves the state as it is
    /// if there is no such call there or it reverts.
    fn make(&mut self, wanted: &Move) -> Option<Step> {
        let (m, d) = *self
            .divisions(&wanted.step, wanted.leaf)?
            .get(wanted.place)?;
        let step = self.with(&wanted.step, wanted.leaf, wanted.edge.amount(m, d)?)?;
        if !self.runs(&step) {
            return None;
        }
        self.tree.keep(self.interp);
        Some(step)
    }

    /// Every call whose integer arguments a division rounds in the loaded state, with each of the
    /// `edges`. Its other arguments are drawn, and each of its booleans both ways.
    fn moves(&mut self, edges: &[Edge]) -> Vec<Move> {
        let sender = self.sender();
        let mut out = Vec::new();
        for callee in 0..self.context.callees.len() {
            let Some(drawn) = self.drawn(callee, sender) else {
                continue;
            };
            let leaves = input::leaves(&drawn.args);
            let mut steps = vec![drawn];
            for (leaf, (scalar, word)) in leaves.iter().enumerate() {
                if *scalar == Some(Scalar::Bool) {
                    let flipped = U256::from(u8::from(word.is_zero()));
                    let other: Vec<Step> = steps
                        .iter()
                        .filter_map(|step| self.with(step, leaf, flipped))
                        .collect();
                    steps.extend(other);
                    steps.truncate(MAX_MOVES);
                }
            }
            for step in steps {
                for (leaf, (scalar, _)) in leaves.iter().enumerate() {
                    if !matches!(scalar, Some(Scalar::Uint(_))) {
                        continue;
                    }
                    let places = self.divisions(&step, leaf).unwrap_or_default().len();
                    for place in 0..places {
                        out.extend(edges.iter().map(|&edge| Move {
                            step: step.clone(),
                            leaf,
                            place,
                            edge,
                        }));
                    }
                }
            }
        }
        out
    }

    fn sender(&mut self) -> Address {
        self.senders
            .get(self.rng.below(self.senders.len()))
            .copied()
            .unwrap_or(SENDER)
    }

    /// A call to `callee` with drawn arguments, sent nothing.
    fn drawn(&mut self, callee: usize, sender: Address) -> Option<Step> {
        let to = self.context.callees.get(callee)?;
        let args = input::draw_call(&to.types, &to.names, &self.context.domain, self.rng);
        Some(Step {
            call: Call {
                sender,
                value: U256::ZERO,
                delay: (U256::ZERO, U256::ZERO),
                to: Some(to.target.address),
                calldata: calldata(&to.target, &args),
                reverts: false,
            },
            callee,
            args,
        })
    }

    /// What `step` divides the amount at `leaf` by in the loaded state, and multiplies it by
    /// first, whether or not it goes on to revert. `None` once the calls run out.
    fn divisions(&mut self, step: &Step, leaf: usize) -> Option<Vec<(U256, U256)>> {
        let amount = U256::from(PROBE);
        let probe = self.with(step, leaf, amount)?;
        if self.runs(&probe) {
            self.tree.discard(self.interp);
        }
        (!self.ended).then(|| roundings(&self.interp.rec.quotients, amount))
    }

    /// Runs `step` in the loaded state, one of the campaign's calls: whether it succeeded. One
    /// that didn't, or that no call was left for, leaves the state as it was.
    fn runs(&mut self, step: &Step) -> bool {
        self.interp.rec.clear();
        if self.ended || !(self.take)() {
            self.ended = true;
            return false;
        }
        self.taken += 1;
        let succeeded = replay::run_call(self.interp, &step.call)
            .as_ref()
            .is_ok_and(replay::succeeded);
        if !succeeded {
            self.tree.discard(self.interp);
        }
        succeeded
    }

    fn with(&self, step: &Step, leaf: usize, word: U256) -> Option<Step> {
        let callee = self.context.callees.get(step.callee)?;
        let args = input::set_leaf(&step.args, leaf, word);
        Some(Step {
            call: Call {
                calldata: calldata(&callee.target, &args),
                ..step.call.clone()
            },
            callee: step.callee,
            args,
        })
    }

    /// Takes the states kept since `from` out of the tree, which has it loaded after.
    fn back_to(&mut self, from: State) {
        while self.tree.loaded() != from {
            self.tree.forget(self.interp);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(value: u64) -> U256 {
        U256::from(value)
    }

    /// An edge's amount has the quotient it names, and the next one over doesn't.
    #[test]
    fn an_edge_is_where_the_quotient_changes() {
        for (m, d) in [(1, 1), (2, 5), (3, 7), (7, 3), (10, 207)] {
            let quotient = |amount: U256| amount * word(m) / word(d);
            for wanted in 1..=3 {
                // A factor past the divisor skips quotients.
                if let Some(least) = Edge::Least(wanted).amount(word(m), word(d)) {
                    assert!(quotient(least) >= U256::from(wanted));
                    assert!(quotient(least - word(1)) < U256::from(wanted));
                }
                if let Some(most) = Edge::Most(wanted).amount(word(m), word(d)) {
                    assert!(quotient(most) <= U256::from(wanted));
                    assert!(quotient(most + word(1)) > U256::from(wanted));
                }
            }
        }
        assert_eq!(Edge::Leaves(2).amount(word(1), word(9)), Some(word(7)));
        // No amount at all is no edge, and neither is one past the word.
        assert_eq!(Edge::Most(0).amount(word(1), word(1)), None);
        assert_eq!(Edge::Leaves(3).amount(word(1), word(3)), None);
        assert_eq!(Edge::Leaves(3).amount(word(1), word(2)), None);
        assert_eq!(Edge::Least(2).amount(word(1), U256::MAX), None);
    }

    /// The divisions of the amount are found among a call's others: by nothing, of nothing, of
    /// what isn't its multiple, and the checks of a multiplication.
    #[test]
    fn only_divisions_that_round_the_amount_are_found() {
        let amount = word(PROBE);
        let quotients = [
            (amount * word(10), word(21)),
            (amount * word(10), amount),
            (amount * word(10), word(10)),
            (amount * word(10) + word(1), word(21)),
            (amount, U256::ZERO),
            (U256::ZERO, word(21)),
        ];
        assert_eq!(roundings(&quotients, amount), [(word(10), word(21))]);
    }

    /// Gains in proportion compound; the same each round don't, nor, after a while, those that
    /// grow by the same.
    #[test]
    fn only_gains_that_grow_in_proportion_compound() {
        let sums = |gain: &dyn Fn(u32) -> u64, rounds: u32| -> Vec<I256> {
            let mut value = I256::ZERO;
            (0..=rounds)
                .map(|round| {
                    let at = value;
                    value += I256::from_raw(word(gain(round)));
                    at
                })
                .collect()
        };
        for rounds in [16, 32, 64] {
            assert!(compounds(&sums(
                &|round| (0..round).fold(100, |gain, _| gain + gain / 10),
                rounds
            )));
            assert!(!compounds(&sums(&|_| 5, rounds)));
        }
        assert!(!compounds(&sums(&u64::from, 64)));
        assert!(!compounds(&vec![I256::ZERO; 17]));
        // Too few rounds to tell.
        assert!(compounds(&sums(&|_| 5, 8)));
    }
}
