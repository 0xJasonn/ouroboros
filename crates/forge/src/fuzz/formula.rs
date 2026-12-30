//! The sides of a comparison as formulas over a call's arguments, sender and storage, built
//! from a rerun's record ([`Origins::with_formulas`]), and the argument words where the
//! comparison turns. `amount * price <= balances[sender]` is such a comparison: with the
//! price and the balance read from the state the call runs in, its argument is worked back to
//! the last amount that passes and the first that doesn't.

use alloy_primitives::{Address, U256, keccak256};
use ouroboros_concrete::{Block, Node, Origins, Seen, Tag, World, input};
use ouroboros_evm::abi::Scalar;

use super::Step;

/// The most nodes of a formula: past it, a word is what the rerun saw.
const MAX_NODES: usize = 96;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expr {
    /// A word of the code, or another that is the same in every call.
    Const(U256),
    /// A word whose source is lost: what the rerun saw.
    Saw(U256),
    /// The call's argument leaf, by its number; the value it sends is the one past the last.
    Arg(usize),
    Sender,
    Time,
    Number,
    Load(Address, Box<Expr>),
    Balance(Box<Expr>),
    /// A mapping's slot, for a key and the mapping's own slot.
    Hash(Box<Expr>, Box<Expr>),
    /// An opcode of [`compute`], with its operands in stack order.
    Op(u8, Box<Expr>, Box<Expr>),
}

/// What a formula is computed in.
struct At<'a> {
    world: &'a World,
    block: &'a Block,
    sender: Address,
    /// The argument leaves, then the value sent.
    args: Vec<U256>,
}

impl Expr {
    /// Adds the argument leaves it uses to `out`, one for each use.
    fn leaves(&self, out: &mut Vec<usize>) {
        match self {
            Self::Arg(leaf) => out.push(*leaf),
            Self::Load(_, of) | Self::Balance(of) => of.leaves(out),
            Self::Hash(a, b) | Self::Op(_, a, b) => {
                a.leaves(out);
                b.leaves(out);
            }
            Self::Const(_) | Self::Saw(_) | Self::Sender | Self::Time | Self::Number => {}
        }
    }

    fn uses(&self, leaf: usize) -> usize {
        let mut leaves = Vec::new();
        self.leaves(&mut leaves);
        leaves.into_iter().filter(|&used| used == leaf).count()
    }

    /// Whether `leaf` is in a mapping's key.
    fn keyed(&self, leaf: usize) -> bool {
        match self {
            Self::Hash(..) => self.uses(leaf) > 0,
            Self::Load(_, of) | Self::Balance(of) => of.keyed(leaf),
            Self::Op(_, a, b) => a.keyed(leaf) || b.keyed(leaf),
            Self::Const(_)
            | Self::Saw(_)
            | Self::Arg(_)
            | Self::Sender
            | Self::Time
            | Self::Number => false,
        }
    }

    fn eval(&self, at: &At<'_>) -> Option<U256> {
        Some(match self {
            Self::Const(word) | Self::Saw(word) => *word,
            Self::Arg(leaf) => *at.args.get(*leaf)?,
            Self::Sender => word_of(at.sender),
            Self::Time => at.block.timestamp,
            Self::Number => at.block.number,
            Self::Load(address, slot) => stored(at.world, *address, slot.eval(at)?)?,
            Self::Balance(of) => {
                let of = Address::from_word(of.eval(at)?.into());
                at.world
                    .accounts
                    .get(&of)
                    .map_or(U256::ZERO, |account| account.balance)
            }
            Self::Hash(key, base) => {
                let words = [key.eval(at)?, base.eval(at)?].map(|word| word.to_be_bytes::<32>());
                keccak256(words.concat()).into()
            }
            Self::Op(op, a, b) => compute(*op, a.eval(at)?, b.eval(at)?)?,
        })
    }

    /// The word of `leaf`, which the formula uses once, at the edge of where the formula is at
    /// most `goal` (`below`) or at least it. Formulas are read as growing or falling with the
    /// leaf and never wrapping: a wrong word costs a call.
    fn solve(&self, leaf: usize, below: bool, goal: U256, at: &At<'_>) -> Option<U256> {
        let (op, a, b) = match self {
            Self::Arg(own) if *own == leaf => return Some(goal),
            Self::Op(op, a, b) => (*op, a, b),
            Self::Const(_)
            | Self::Saw(_)
            | Self::Arg(_)
            | Self::Sender
            | Self::Time
            | Self::Number
            | Self::Load(..)
            | Self::Balance(_)
            | Self::Hash(..) => return None,
        };
        let first = a.uses(leaf) > 0;
        let (inner, by) = if first {
            (a, b.eval(at)?)
        } else {
            (b, a.eval(at)?)
        };
        let one = U256::ONE;
        let (below, goal) = match (op, first) {
            (0x01, _) if goal < by && !below => (below, U256::ZERO),
            (0x01, _) => (below, goal.checked_sub(by)?),
            (0x03, true) => (below, goal.saturating_add(by)),
            (0x03, false) => (!below, by.checked_sub(goal)?),
            (0x02, _) => (below, divided(goal, by, below)?),
            (0x04 | 0x05, true) => (below, multiplied(goal, by, below)?),
            // by / x: at most `goal` once x passes by / (goal + 1).
            (0x04 | 0x05, false) if below => (
                !below,
                by.checked_div(goal.checked_add(one)?)?.checked_add(one)?,
            ),
            (0x04 | 0x05, false) => (!below, by.checked_div(goal)?),
            // The remainder alone changes.
            (0x06, true) if goal < by => {
                let now = inner.eval(at)?;
                (below, (now - now.checked_rem(by)?).checked_add(goal)?)
            }
            (0x0b, false) | (0x17, _) => (below, goal),
            // A mask of low bits.
            (0x16, _) if goal & by == goal => (below, goal),
            (0x18, _) => (below, goal ^ by),
            (0x19, true) => (!below, !goal),
            // The shift is the first operand.
            (0x1b, false) => (below, divided(goal, power(by)?, below)?),
            (0x1c, false) => (below, multiplied(goal, power(by)?, below)?),
            _ => return None,
        };
        inner.solve(leaf, below, goal, at)
    }
}

/// What `world` holds in `address`'s slot `key`, fetched if it is a fork's; `None` for an
/// account it doesn't hold or a fetch that failed.
pub(super) fn stored(world: &World, address: Address, key: U256) -> Option<U256> {
    let storage = &world.accounts.get(&address)?.storage;
    match storage.get(&key) {
        Some(&word) => Some(word),
        None if storage.is_remote() => world.fork()?.slot(address, key).ok(),
        None => Some(U256::ZERO),
    }
}

/// The last `x` with `x * by <= goal`, or the first with `x * by >= goal`.
fn divided(goal: U256, by: U256, below: bool) -> Option<U256> {
    let (quotient, rest) = (goal.checked_div(by)?, goal.checked_rem(by)?);
    if below || rest.is_zero() {
        Some(quotient)
    } else {
        quotient.checked_add(U256::ONE)
    }
}

/// The last `x` with `x / by <= goal`, or the first with `x / by >= goal`.
fn multiplied(goal: U256, by: U256, below: bool) -> Option<U256> {
    let first = goal.saturating_mul(by);
    if below {
        Some(first.saturating_add(by.checked_sub(U256::ONE)?))
    } else {
        Some(first)
    }
}

/// Two to the power of `shift`, if a word holds it.
fn power(shift: U256) -> Option<U256> {
    U256::from(2).checked_pow(shift)
}

fn word_of(address: Address) -> U256 {
    U256::from_be_slice(address.as_slice())
}

/// What opcode `op` makes of its operands; `None` for one a formula doesn't hold.
fn compute(op: u8, a: U256, b: U256) -> Option<U256> {
    let shift = |by: U256| usize::try_from(by).unwrap_or(256).min(256);
    Some(match op {
        0x01 => a.wrapping_add(b),
        0x02 => a.wrapping_mul(b),
        0x03 => a.wrapping_sub(b),
        0x04 => a.checked_div(b).unwrap_or_default(),
        // Of two words that aren't negative.
        0x05 if !a.bit(255) && !b.bit(255) => a.checked_div(b).unwrap_or_default(),
        0x06 => a.checked_rem(b).unwrap_or_default(),
        0x0a => a.wrapping_pow(b),
        0x16 => a & b,
        0x17 => a | b,
        0x18 => a ^ b,
        0x19 => !a,
        0x1b => b.wrapping_shl(shift(a)),
        0x1c => b.wrapping_shr(shift(a)),
        _ => return None,
    })
}

/// Builds formulas from a rerun's record.
struct Builder<'a> {
    origins: &'a Origins,
    step: &'a Step,
    leaves: &'a [U256],
    nodes: usize,
}

impl Builder<'_> {
    /// The formula of the word `value`, tagged `tag`.
    fn build(&mut self, tag: Tag, value: U256) -> Expr {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Expr::Saw(value);
        }
        if tag == Tag::CONST {
            return Expr::Const(value);
        }
        if let Some(&made) = self.origins.operation(tag) {
            let (x, y) = made.values;
            // `BALANCE` and `SELFBALANCE`, whose operand is the account.
            if made.op == 0x31 {
                return Expr::Balance(Box::new(self.build(made.operands.0, x)));
            }
            if compute(made.op, x, y) != Some(value) {
                return Expr::Saw(value);
            }
            let (a, b) = (
                self.build(made.operands.0, x),
                self.build(made.operands.1, y),
            );
            if let (Expr::Const(_), Expr::Const(_)) = (&a, &b) {
                return Expr::Const(value);
            }
            return Expr::Op(made.op, Box::new(a), Box::new(b));
        }
        match self.origins.node(tag) {
            Node::Calldata(offset) => match self.step.leaf_at(offset) {
                Some(leaf) if self.leaves.get(leaf) == Some(&value) => Expr::Arg(leaf),
                Some(_) | None => Expr::Saw(value),
            },
            Node::Caller | Node::Origin if value == word_of(self.step.call.sender) => Expr::Sender,
            // Another contract's address, there whoever calls.
            Node::Caller | Node::Origin | Node::This | Node::Const => Expr::Const(value),
            Node::Timestamp => Expr::Time,
            Node::Number => Expr::Number,
            Node::Load { address, slot, key } => {
                Expr::Load(address, Box::new(self.build(slot, key)))
            }
            Node::Hash { key, base, values } => Expr::Hash(
                Box::new(self.build(key, values.0)),
                Box::new(self.build(base, values.1)),
            ),
            Node::Returned { inner, .. } => self.build(inner, value),
            Node::CallValue => Expr::Arg(self.leaves.len()),
            Node::Unknown
            | Node::SelfBalance
            | Node::Balance(_)
            | Node::Derived(_)
            | Node::Not(_)
            | Node::Compare { .. } => Expr::Saw(value),
        }
    }
}

/// `step`, whose rerun under `origins` made the comparison `seen`, with an argument, or the
/// value it sends, changed to each word where the comparison turns, in the state `world` and
/// `block` it runs from. It may send `most`.
pub(super) fn aimed(
    origins: &Origins,
    seen: &Seen,
    step: &Step,
    (world, block): (&World, &Block),
    most: U256,
) -> Vec<Step> {
    let (types, leaves): (Vec<_>, Vec<_>) = input::leaves(&step.args).into_iter().unzip();
    let at = At {
        world,
        block,
        sender: step.call.sender,
        args: leaves.iter().copied().chain([step.call.value]).collect(),
    };
    let side = |tag, value| {
        let mut builder = Builder {
            origins,
            step,
            leaves: &leaves,
            nodes: 0,
        };
        builder.build(tag, value)
    };
    let a = side(seen.operands.0, seen.values.0);
    let b = side(seen.operands.1, seen.values.1);
    let equality = matches!(seen.op, 0x03 | 0x14 | 0x15);
    let mut out = Vec::new();
    for (own, other) in [(&a, &b), (&b, &a)] {
        let mut used = Vec::new();
        own.leaves(&mut used);
        used.sort_unstable();
        used.dedup();
        for leaf in used {
            let address = matches!(types.get(leaf), Some(Some(Scalar::Address)));
            let mut words = if own.uses(leaf) + other.uses(leaf) == 1 {
                edges(own, other, leaf, &at, !address && !equality)
            } else {
                Vec::new()
            };
            if words.is_empty() && !address && !own.keyed(leaf) && !other.keyed(leaf) {
                words = search(own, other, leaf, &at);
            }
            // Away from zero, for a check that it isn't.
            if other.eval(&at) == Some(U256::ZERO) {
                words.push(U256::from(1_000_000));
            }
            let old = at.args.get(leaf).copied().unwrap_or_default();
            let words = words.into_iter().filter(|&word| word != old);
            if leaf == leaves.len() {
                out.extend(words.filter(|&word| word <= most).map(|word| {
                    let mut changed = step.clone();
                    changed.call.value = word;
                    changed
                }));
            } else {
                out.extend(words.map(|word| step.with_amount(leaf, word, most)));
            }
        }
    }
    out
}

/// The words of `leaf` where `own` reaches `other`, and with `past` those just beyond.
fn edges(own: &Expr, other: &Expr, leaf: usize, at: &At<'_>, past: bool) -> Vec<U256> {
    let Some(goal) = other.eval(at) else {
        return Vec::new();
    };
    let most = own.solve(leaf, true, goal, at);
    let least = own.solve(leaf, false, goal, at);
    let beyond = [
        most.and_then(|word| word.checked_add(U256::ONE)),
        least.and_then(|word| word.checked_sub(U256::ONE)),
    ];
    let mut words = Vec::new();
    for word in [least, most]
        .into_iter()
        .chain(beyond.into_iter().filter(|_| past))
        .flatten()
    {
        if !words.contains(&word) {
            words.push(word);
        }
    }
    words
}

/// The words of `leaf` where `own` and `other` change order, looked for by computing both: for
/// formulas [`Expr::solve`] can't turn around, as `debt + fee(debt)`. The words either side and
/// a few past it, since a formula may hold words that change with the argument.
fn search(own: &Expr, other: &Expr, leaf: usize, at: &At<'_>) -> Vec<U256> {
    let mut trial = At {
        args: at.args.clone(),
        ..*at
    };
    let mut order = |word: U256| {
        *trial.args.get_mut(leaf)? = word;
        Some(own.eval(&trial)?.cmp(&other.eval(&trial)?))
    };
    let Some(&start) = at.args.get(leaf) else {
        return Vec::new();
    };
    let Some(first) = order(start) else {
        return Vec::new();
    };
    let mut words = Vec::new();
    for up in [true, false] {
        let past = |from: U256, by: U256| {
            if up {
                from.checked_add(by)
            } else {
                from.checked_sub(by)
            }
        };
        // The last word tried in the first order, and the first in another.
        let mut near = start;
        let mut far = None;
        for bits in (0..256).step_by(3) {
            // The last step down stops at zero.
            let Some(word) = past(start, U256::ONE << bits).or_else(|| (!up).then_some(U256::ZERO))
            else {
                break;
            };
            match order(word) {
                None => break,
                Some(there) if there == first && word.is_zero() => break,
                Some(there) if there == first => near = word,
                Some(_) => {
                    far = Some(word);
                    break;
                }
            }
        }
        let Some(mut far) = far else {
            continue;
        };
        while near.abs_diff(far) > U256::ONE {
            let mid = near.min(far) + (near.abs_diff(far) >> 1);
            if order(mid) == Some(first) {
                near = mid;
            } else {
                far = mid;
            }
        }
        let gap = start.abs_diff(far);
        words.push(far);
        words.extend(
            [U256::ONE, gap >> 7, gap >> 3, gap]
                .into_iter()
                .filter_map(|by| past(far, by)),
        );
        words.push(near);
    }
    words
}

#[cfg(test)]
mod tests {
    use super::*;

    fn op(op: u8, a: Expr, b: Expr) -> Expr {
        Expr::Op(op, Box::new(a), Box::new(b))
    }

    fn word(n: u64) -> Expr {
        Expr::Const(U256::from(n))
    }

    fn at<'a>(world: &'a World, block: &'a Block, arg: u64) -> At<'a> {
        At {
            world,
            block,
            sender: Address::ZERO,
            args: vec![U256::from(arg)],
        }
    }

    /// For each formula of an argument, every goal near its values: the solved word is the last
    /// that is at most the goal, or the first that is at least it, as trying every word finds.
    #[test]
    fn solving_finds_the_edge_trying_every_word_does() {
        let x = || Expr::Arg(0);
        let formulas = [
            x(),
            op(0x04, op(0x02, x(), word(7)), word(3)),
            op(0x04, op(0x02, word(3), x()), word(10)),
            op(0x01, word(5), op(0x02, x(), word(4))),
            op(0x03, op(0x02, x(), word(4)), word(0)),
            op(0x03, word(9000), op(0x02, x(), word(4))),
            op(0x1c, word(2), op(0x02, x(), word(3))),
            op(0x1b, word(2), x()),
            op(0x04, word(9000), op(0x01, x(), word(1))),
        ];
        let (world, block) = (World::default(), Block::default());
        for formula in formulas {
            for goal in (5..200_u64).map(U256::from) {
                let holds = |arg: u64, below: bool| {
                    let value = formula.eval(&at(&world, &block, arg)).unwrap();
                    if below { value <= goal } else { value >= goal }
                };
                for below in [true, false] {
                    // Where it turns within the words tried, if it does.
                    let Some(turn) =
                        (0..2000).find(|&arg| holds(arg, below) != holds(arg + 1, below))
                    else {
                        continue;
                    };
                    let edge = if holds(turn, below) { turn } else { turn + 1 };
                    assert_eq!(
                        formula.solve(0, below, goal, &at(&world, &block, 1)),
                        Some(U256::from(edge)),
                        "{formula:?} {goal} {below}"
                    );
                }
            }
        }
    }

    /// `x + x / 10 <= 1100`, where the argument is used twice: the words either side of the
    /// turn, from either side of it.
    #[test]
    fn a_formula_using_an_argument_twice_is_searched_for_its_turn() {
        let x = || Expr::Arg(0);
        let formula = op(0x01, x(), op(0x04, x(), word(10)));
        let (world, block) = (World::default(), Block::default());
        for start in [1, 50_000] {
            let words = search(&formula, &word(1100), 0, &at(&world, &block, start));
            assert!(words.contains(&U256::from(1000)), "{start}: {words:?}");
            let beyond = U256::from(if start == 1 { 1001 } else { 999 });
            assert!(words.contains(&beyond), "{start}: {words:?}");
        }
        // One that never turns has none.
        let flat = op(0x16, x(), word(0));
        assert_eq!(
            search(&flat, &word(5), 0, &at(&world, &block, 1)),
            Vec::<U256>::new()
        );
    }

    /// No word divides by zero, shifts past the word or goes below zero.
    #[test]
    fn a_goal_no_word_reaches_has_no_edge() {
        let x = || Expr::Arg(0);
        let (world, block) = (World::default(), Block::default());
        for (formula, goal) in [
            (op(0x02, x(), word(0)), 5),
            (op(0x04, word(7), x()), 0),
            (op(0x1b, word(300), x()), 5),
            (op(0x03, word(3), x()), 5),
            (Expr::Load(Address::ZERO, Box::new(x())), 5),
        ] {
            assert_eq!(
                formula.solve(0, false, U256::from(goal), &at(&world, &block, 1)),
                None,
                "{formula:?}"
            );
        }
    }
}
