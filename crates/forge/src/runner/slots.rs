//! Storage keys by the variable they belong to in solc's layout, so the write in one call
//! and the read in another meet whatever key each used: `balances[a]` and `balances[b]`
//! are both entries of the mapping at `balances`'s slot. The search orders calls by which
//! variables they write and read, as ConFuzzius does by walking keccak preimages.

use std::fmt;

use alloy_primitives::{Address, U256};
use ouroboros_evm::{Slot, Word};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Interpretation, Node};

/// A storage key, placed in the layout.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum SlotClass {
    /// A slot at a fixed number: a value type, or a field of a struct at one.
    Fixed(U256),
    /// An entry of the mapping at `base`, `offset` slots into it: a field of a struct it
    /// holds. Every key meets here, so a write to one entry and a read of another link.
    Mapping { base: Box<SlotClass>, offset: U256 },
    /// An element of the dynamic array, or a part of the long `bytes` or `string`, at
    /// `base`. The element's index is left out, as a mapping's key is.
    Array { base: Box<SlotClass> },
    /// A symbolic key that isn't a hash of anything this places.
    Unknown,
}

/// One layer of a key, outermost first, as [`classify`] peels it.
enum Layer {
    Mapping(U256),
    Array,
}

/// `slot`'s key as a class, with the account whose storage it is.
pub(crate) fn class(pool: &ExprPool, slot: Slot) -> (Address, SlotClass) {
    (slot.account, classify(pool, slot.key))
}

/// The class of a storage key. Mappings nest, so the layers are peeled in a loop and the
/// class built inside out, rather than by recursion over the hashes.
pub(crate) fn classify(pool: &ExprPool, key: Word) -> SlotClass {
    let mut layers = Vec::new();
    let mut key = key;
    let innermost = loop {
        let peeled = match key {
            Word::Concrete(value) => peel_concrete(pool, value),
            Word::Symbolic(id) => peel_symbolic(pool, id),
        };
        match peeled {
            Peeled::Layer(layer, inner) => {
                layers.push(layer);
                key = inner;
            }
            Peeled::Fixed(value) => break SlotClass::Fixed(value),
            Peeled::Unknown => break SlotClass::Unknown,
        }
    };
    layers
        .into_iter()
        .rev()
        .fold(innermost, |base, layer| match layer {
            Layer::Mapping(offset) => SlotClass::Mapping {
                base: Box::new(base),
                offset,
            },
            Layer::Array => SlotClass::Array {
                base: Box::new(base),
            },
        })
}

enum Peeled {
    /// A layer around the key `Word` it hashed.
    Layer(Layer, Word),
    Fixed(U256),
    Unknown,
}

/// A concrete key: a known hash, or an offset just past one, is a layer around what it
/// hashed. solc folds a mapping entry's field, `keccak256(key . slot) + 1`, into one
/// constant, which [`ExprPool::keccak_base`] finds.
fn peel_concrete(pool: &ExprPool, value: U256) -> Peeled {
    let Some((hash, input)) = pool.keccak_base(value) else {
        return Peeled::Fixed(value);
    };
    match (input.len(), input.get(32..)) {
        (64, Some(base)) => Peeled::Layer(
            Layer::Mapping(value - hash),
            Word::Concrete(U256::from_be_slice(base)),
        ),
        (32, _) => Peeled::Layer(Layer::Array, Word::Concrete(U256::from_be_slice(input))),
        _ => Peeled::Fixed(value),
    }
}

/// A symbolic key: an application of Keccak-256 to 64 bytes is a mapping entry, to 32 an
/// array's data, either one possibly offset by a constant.
fn peel_symbolic(pool: &ExprPool, id: ExprId) -> Peeled {
    let (hashed, offset) = match pool.node(id) {
        Node::Bin(BinOp::Add, left, right) => {
            match (pool.const_value(*left), pool.const_value(*right)) {
                (Some(offset), None) => (*right, offset),
                (None, Some(offset)) => (*left, offset),
                (Some(_), Some(_)) | (None, None) => return Peeled::Unknown,
            }
        }
        Node::Bool(_)
        | Node::Const { .. }
        | Node::Var(_)
        | Node::Not(_)
        | Node::And(..)
        | Node::Or(..)
        | Node::Ite(..)
        | Node::Eq(..)
        | Node::Ult(..)
        | Node::Slt(..)
        | Node::BvNot(_)
        | Node::Clz(_)
        | Node::Bin(..)
        | Node::AddMod(..)
        | Node::MulMod(..)
        | Node::MulHigh(..)
        | Node::MulDiv(..)
        | Node::Concat(..)
        | Node::Extract { .. }
        | Node::ZeroExtend { .. }
        | Node::ConstArray { .. }
        | Node::Select { .. }
        | Node::Store { .. }
        | Node::Apply { .. } => (id, U256::ZERO),
    };
    let Node::Apply { fun, args } = pool.node(hashed) else {
        return Peeled::Unknown;
    };
    if pool.fun(*fun).interpretation != Some(Interpretation::Keccak) {
        return Peeled::Unknown;
    }
    let word = |arg: ExprId| match pool.const_value(arg) {
        Some(value) => Word::Concrete(value),
        None => Word::Symbolic(arg),
    };
    match *pool.args(*args) {
        [_key, base] => Peeled::Layer(Layer::Mapping(offset), word(base)),
        [base] => Peeled::Layer(Layer::Array, word(base)),
        _ => Peeled::Unknown,
    }
}

impl fmt::Display for SlotClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixed(value) => write!(f, "{value:#x}"),
            Self::Mapping { base, offset } if offset.is_zero() => write!(f, "{base}[]"),
            Self::Mapping { base, offset } => write!(f, "{base}[]+{offset:#x}"),
            Self::Array { base } => write!(f, "{base}[#]"),
            Self::Unknown => write!(f, "?"),
        }
    }
}

#[cfg(test)]
mod tests {
    use ouroboros_expr::{Sort, Width};

    use super::*;

    fn fixed(slot: u64) -> SlotClass {
        SlotClass::Fixed(U256::from(slot))
    }

    fn mapping(base: SlotClass, offset: u64) -> SlotClass {
        SlotClass::Mapping {
            base: Box::new(base),
            offset: U256::from(offset),
        }
    }

    /// `keccak256(key . slot)`, as solc places a mapping entry.
    fn entry(pool: &mut ExprPool, key: U256, slot: U256) -> U256 {
        let mut input = key.to_be_bytes::<32>().to_vec();
        input.extend(slot.to_be_bytes::<32>());
        pool.keccak_bytes(&input)
    }

    #[test]
    fn concrete_keys_are_placed_by_their_variable() {
        let mut pool = ExprPool::new();
        assert_eq!(classify(&pool, Word::Concrete(U256::from(7))), fixed(7));
        let a = entry(&mut pool, U256::from(0xa), U256::from(3));
        let b = entry(&mut pool, U256::from(0xb), U256::from(3));
        assert_eq!(classify(&pool, Word::Concrete(a)), mapping(fixed(3), 0));
        assert_eq!(classify(&pool, Word::Concrete(b)), mapping(fixed(3), 0));
        // A field of a struct the mapping holds.
        assert_eq!(
            classify(&pool, Word::Concrete(a + U256::from(2))),
            mapping(fixed(3), 2)
        );
        // A mapping of mappings, as `allowance[owner][spender]`.
        let nested = entry(&mut pool, U256::from(0xc), a);
        assert_eq!(
            classify(&pool, Word::Concrete(nested)),
            mapping(mapping(fixed(3), 0), 0)
        );
        // An element of a dynamic array a mapping entry holds, as `lists[k][i]`: the
        // layers nest outermost first.
        let list = pool.keccak_bytes(&a.to_be_bytes::<32>());
        assert_eq!(
            classify(&pool, Word::Concrete(list + U256::from(1))),
            SlotClass::Array {
                base: Box::new(mapping(fixed(3), 0))
            }
        );
        // An element of the dynamic array at slot 5.
        let data = pool.keccak_bytes(&U256::from(5).to_be_bytes::<32>());
        assert_eq!(
            classify(&pool, Word::Concrete(data + U256::from(4))),
            SlotClass::Array {
                base: Box::new(fixed(5))
            }
        );
    }

    #[test]
    fn erc7201_namespaced_fields_are_placed_by_their_slot_in_the_namespace() {
        // OpenZeppelin v5's `ERC20Upgradeable` keeps its state in a struct at a constant
        // root (`cast index-erc7201 openzeppelin.storage.ERC20`). solc writes the root as a
        // literal, never hashed during the run, so it is a fixed slot and each field one
        // past it, like any struct at a fixed slot: `_balances`, `_allowances`,
        // `_totalSupply`, `_name`.
        let mut pool = ExprPool::new();
        let root = U256::from_be_bytes(
            alloy_primitives::b256!(
                "52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00"
            )
            .0,
        );
        let field = |i: u64| SlotClass::Fixed(root + U256::from(i));
        assert_eq!(
            classify(&pool, Word::Concrete(root + U256::from(2))),
            field(2)
        );
        let balance = entry(&mut pool, U256::from(0xa), root);
        assert_eq!(
            classify(&pool, Word::Concrete(balance)),
            SlotClass::Mapping {
                base: Box::new(field(0)),
                offset: U256::ZERO
            }
        );
        let owner = entry(&mut pool, U256::from(0xa), root + U256::from(1));
        let allowance = entry(&mut pool, U256::from(0xb), owner);
        assert_eq!(
            classify(&pool, Word::Concrete(allowance)),
            SlotClass::Mapping {
                base: Box::new(SlotClass::Mapping {
                    base: Box::new(field(1)),
                    offset: U256::ZERO
                }),
                offset: U256::ZERO
            }
        );
        // A long `_name`'s data.
        let name = pool.keccak_bytes(&(root + U256::from(3)).to_be_bytes::<32>());
        assert_eq!(
            classify(&pool, Word::Concrete(name + U256::from(1))),
            SlotClass::Array {
                base: Box::new(field(3))
            }
        );
    }

    #[test]
    fn symbolic_keys_are_placed_by_their_variable() {
        let mut pool = ExprPool::new();
        // Made before the hash, so a sum orders it first: the pool orders a commutative
        // operation's operands by ID, not constants last.
        let two = pool.word(U256::from(2));
        let key = pool.fresh_var("key", Sort::BitVec(Width::WORD));
        let key_bytes: Vec<ExprId> = (0..32u16)
            .rev()
            .map(|byte| pool.extract(byte * 8 + 7, byte * 8, key).unwrap())
            .collect();
        let mut bytes = key_bytes.clone();
        for byte in U256::from(3).to_be_bytes::<32>() {
            bytes.push(pool.bv_const(U256::from(byte), Width::BYTE).unwrap());
        }
        let hashed = pool.keccak(&bytes).unwrap();
        assert_eq!(
            classify(&pool, Word::Symbolic(hashed)),
            mapping(fixed(3), 0)
        );
        let one = pool.word(U256::from(1));
        for (offset, field) in [
            (1, pool.bin(BinOp::Add, hashed, one).unwrap()),
            (2, pool.bin(BinOp::Add, two, hashed).unwrap()),
        ] {
            assert_eq!(
                classify(&pool, Word::Symbolic(field)),
                mapping(fixed(3), offset)
            );
        }
        assert_eq!(classify(&pool, Word::Symbolic(key)), SlotClass::Unknown);
        // The data of an array at a slot the run can't place.
        let data = pool.keccak(&key_bytes).unwrap();
        assert_eq!(
            classify(&pool, Word::Symbolic(data)),
            SlotClass::Array {
                base: Box::new(SlotClass::Unknown)
            }
        );
        // Another function's value isn't a hash of a slot.
        let word = Sort::BitVec(Width::WORD);
        let other = pool.declare_fun("other", vec![word, word], word).unwrap();
        let applied = pool.apply(other, &[key, two]).unwrap();
        assert_eq!(classify(&pool, Word::Symbolic(applied)), SlotClass::Unknown);
    }
}
