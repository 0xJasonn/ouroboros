//! ABI argument types, values and their canonical encoding, shared by the symbolic engine
//! and the concrete fuzzer: a value is generic over its leaves, an expression for the engine
//! and a number for the fuzzer, and both lay out the same words.
//!
//! Only canonical encodings are made: every leaf is exactly its type's width (zero-extended,
//! sign-extended for `intN`, left-aligned for `bytesN`), heads come before tails, and
//! nothing follows the last tail. So every encoding decodes, and none has dirty bits.

use alloy_primitives::{Address, B256, U256};
use ouroboros_expr::Width;

/// A type that fills one 32-byte word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    Uint(Width),
    Int(Width),
    Address,
    Bool,
    /// `bytes1` to `bytes32`, left-aligned.
    FixedBytes(u8),
}

impl Scalar {
    /// The type `ty` names, if it is one.
    pub fn parse(ty: &str) -> Option<Self> {
        let bits = |digits: &str| -> Option<Width> {
            let bits = if digits.is_empty() {
                256
            } else {
                digits.parse().ok()?
            };
            (bits % 8 == 0).then_some(())?;
            Width::new(bits)
        };
        match ty {
            "address" => Some(Self::Address),
            "bool" => Some(Self::Bool),
            _ => {
                if let Some(digits) = ty.strip_prefix("uint") {
                    bits(digits).map(Self::Uint)
                } else if let Some(digits) = ty.strip_prefix("int") {
                    bits(digits).map(Self::Int)
                } else if let Some(digits) = ty.strip_prefix("bytes") {
                    let size: u8 = digits.parse().ok()?;
                    (1..=32).contains(&size).then_some(Self::FixedBytes(size))
                } else {
                    None
                }
            }
        }
    }

    /// The bits a value of this type carries.
    pub fn width(self) -> Width {
        match self {
            Self::Uint(width) | Self::Int(width) => width,
            Self::Address => Width::ADDRESS,
            Self::Bool => Width::BYTE,
            Self::FixedBytes(size) => byte_width(usize::from(size)),
        }
    }
}

/// The width of `size` bytes, 1 to 32 of them.
#[expect(clippy::expect_used, reason = "called with sizes within 1..=32")]
pub fn byte_width(size: usize) -> Width {
    u16::try_from(size * 8)
        .ok()
        .and_then(Width::new)
        .expect("a width")
}

/// An ABI type an argument can have.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Scalar(Scalar),
    /// `bytes`, or `string` when `text`.
    Bytes {
        text: bool,
    },
    /// `T[length]`, or `T[]` without a length.
    Array {
        element: Box<Type>,
        length: Option<usize>,
    },
    /// Members by name.
    Tuple(Vec<(String, Type)>),
}

/// How deeply types may nest: the encoder recurses over them.
pub const MAX_DEPTH: usize = 16;

/// Why a parameter's type isn't supported.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    Unsupported,
    TooDeep,
}

impl Type {
    /// The type of `param`, if it is supported.
    pub fn of(param: &alloy_json_abi::Param) -> Result<Self, Problem> {
        Self::parse(&param.ty, &param.components, 0)
    }

    fn parse(
        ty: &str,
        components: &[alloy_json_abi::Param],
        depth: usize,
    ) -> Result<Self, Problem> {
        if depth > MAX_DEPTH {
            return Err(Problem::TooDeep);
        }
        if let Some(open) = ty.strip_suffix(']').and_then(|inner| inner.rfind('[')) {
            let size = ty.get(open + 1..ty.len() - 1).unwrap_or_default();
            let length = if size.is_empty() {
                None
            } else {
                Some(size.parse().map_err(|_| Problem::Unsupported)?)
            };
            let element = Self::parse(ty.get(..open).unwrap_or_default(), components, depth + 1)?;
            return Ok(Self::Array {
                element: Box::new(element),
                length,
            });
        }
        match ty {
            "bytes" => Ok(Self::Bytes { text: false }),
            "string" => Ok(Self::Bytes { text: true }),
            "tuple" => components
                .iter()
                .map(|member| {
                    Self::parse(&member.ty, &member.components, depth + 1)
                        .map(|ty| (member.name.clone(), ty))
                })
                .collect::<Result<_, _>>()
                .map(Self::Tuple),
            _ => Scalar::parse(ty)
                .map(Self::Scalar)
                .ok_or(Problem::Unsupported),
        }
    }
}

/// An argument's value, its leaves of type `L`: for a scalar, its value within its type's
/// width (a `bool` is one bit); for `bytes`, the data in 32-byte chunks, the last maybe
/// shorter, each with its size.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArgValue<L> {
    Scalar(Scalar, L),
    Bytes {
        text: bool,
        chunks: Vec<(L, usize)>,
    },
    Array {
        dynamic: bool,
        items: Vec<ArgValue<L>>,
    },
    Tuple(Vec<ArgValue<L>>),
}

impl<L: Copy> ArgValue<L> {
    /// Whether its encoding goes in the tail, with an offset in the head.
    pub fn is_dynamic(&self) -> bool {
        match self {
            Self::Scalar(..) => false,
            Self::Bytes { .. } | Self::Array { dynamic: true, .. } => true,
            Self::Array {
                dynamic: false,
                items,
            }
            | Self::Tuple(items) => items.iter().any(Self::is_dynamic),
        }
    }

    /// The length of `bytes` data, 0 for anything else.
    fn data_len(&self) -> usize {
        match self {
            Self::Bytes { chunks, .. } => chunks.iter().map(|&(_, size)| size).sum(),
            Self::Scalar(..) | Self::Array { .. } | Self::Tuple(_) => 0,
        }
    }

    /// The leaves of every `address` in it, nested ones too, in order.
    pub fn addresses(&self, found: &mut Vec<L>) {
        match self {
            Self::Scalar(Scalar::Address, leaf) => found.push(*leaf),
            Self::Scalar(
                Scalar::Uint(_) | Scalar::Int(_) | Scalar::Bool | Scalar::FixedBytes(_),
                _,
            )
            | Self::Bytes { .. } => {}
            Self::Array { items, .. } | Self::Tuple(items) => {
                for item in items {
                    item.addresses(found);
                }
            }
        }
    }

    /// The same value with each leaf replaced by `f` of it.
    pub fn map<M>(&self, f: &mut impl FnMut(L) -> M) -> ArgValue<M> {
        match self {
            Self::Scalar(scalar, leaf) => ArgValue::Scalar(*scalar, f(*leaf)),
            Self::Bytes { text, chunks } => ArgValue::Bytes {
                text: *text,
                chunks: chunks.iter().map(|&(leaf, size)| (f(leaf), size)).collect(),
            },
            Self::Array { dynamic, items } => ArgValue::Array {
                dynamic: *dynamic,
                items: items.iter().map(|item| item.map(f)).collect(),
            },
            Self::Tuple(items) => ArgValue::Tuple(items.iter().map(|item| item.map(f)).collect()),
        }
    }
}

/// One 32-byte word of an encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word<L> {
    /// A length or an offset.
    Concrete(usize),
    Scalar(Scalar, L),
    /// A chunk of `bytes` data of this size, then zeros.
    Chunk(L, usize),
}

/// The words of `value`'s encoding.
pub fn words<L: Copy>(value: &ArgValue<L>) -> Vec<Word<L>> {
    match value {
        ArgValue::Scalar(scalar, leaf) => vec![Word::Scalar(*scalar, *leaf)],
        ArgValue::Bytes { chunks, .. } => std::iter::once(Word::Concrete(value.data_len()))
            .chain(chunks.iter().map(|&(leaf, size)| Word::Chunk(leaf, size)))
            .collect(),
        ArgValue::Array {
            dynamic: true,
            items,
        } => {
            let mut out = vec![Word::Concrete(items.len())];
            out.extend(sequence(items));
            out
        }
        ArgValue::Array {
            dynamic: false,
            items,
        }
        | ArgValue::Tuple(items) => sequence(items),
    }
}

/// The heads, then the tails, of `items`.
pub fn sequence<L: Copy>(items: &[ArgValue<L>]) -> Vec<Word<L>> {
    let encoded: Vec<Vec<Word<L>>> = items.iter().map(words).collect();
    let head_words: usize = items
        .iter()
        .zip(&encoded)
        .map(|(item, words)| if item.is_dynamic() { 1 } else { words.len() })
        .sum();
    let mut heads = Vec::new();
    let mut tails = Vec::new();
    for (item, words) in items.iter().zip(encoded) {
        if item.is_dynamic() {
            heads.push(Word::Concrete(32 * (head_words + tails.len())));
            tails.extend(words);
        } else {
            heads.extend(words);
        }
    }
    heads.extend(tails);
    heads
}

/// The word `word` encodes to, its leaf within its type's width.
pub fn encode_word(word: &Word<U256>) -> [u8; 32] {
    match *word {
        Word::Concrete(value) => U256::from(value).to_be_bytes(),
        Word::Scalar(scalar, value) => {
            let width = scalar.width();
            let word = match scalar {
                Scalar::Uint(_) | Scalar::Address | Scalar::Bool => value,
                Scalar::Int(_) => sign_extend(value, width),
                Scalar::FixedBytes(_) => value << (256 - usize::from(width.bits())),
            };
            word.to_be_bytes()
        }
        Word::Chunk(value, size) => (value << (256 - size * 8)).to_be_bytes(),
    }
}

/// `value`, `width` bits wide, sign-extended to a word.
fn sign_extend(value: U256, width: Width) -> U256 {
    if value.bit(usize::from(width.bits()) - 1) {
        value | !width.mask()
    } else {
        value
    }
}

/// The canonical encoding of `values`, the arguments of a call, without the selector.
pub fn encode(values: &[ArgValue<U256>]) -> Vec<u8> {
    sequence(values).iter().flat_map(encode_word).collect()
}

/// `address` checksummed, without its leading zeros, as Medusa shows addresses: the default
/// senders read `0x10000`, and an address with no leading zeros is shown in full.
pub fn show_address(address: Address) -> String {
    let checksummed = address.to_checksum(None);
    let digits = checksummed
        .get(2..)
        .unwrap_or_default()
        .trim_start_matches('0');
    if digits.is_empty() {
        String::from("0x0")
    } else {
        format!("0x{digits}")
    }
}

/// `value` as Solidity would write it, but an address as [`show_address`] shows it.
pub fn show(value: &ArgValue<U256>) -> String {
    match value {
        ArgValue::Scalar(scalar, value) => {
            let width = scalar.width();
            match scalar {
                Scalar::Uint(_) => value.to_string(),
                Scalar::Int(_) => {
                    if value.bit(usize::from(width.bits()) - 1) {
                        format!("-{}", (width.mask() - value) + U256::from(1u8))
                    } else {
                        value.to_string()
                    }
                }
                Scalar::Address => show_address(Address::from_word(B256::from(*value))),
                Scalar::Bool => (!value.is_zero()).to_string(),
                Scalar::FixedBytes(size) => {
                    format!("{:#0width$x}", value, width = 2 + 2 * usize::from(*size))
                }
            }
        }
        ArgValue::Bytes { text, chunks } => {
            let data: Vec<u8> = chunks
                .iter()
                .flat_map(|&(value, size)| {
                    value
                        .to_be_bytes::<32>()
                        .get(32 - size..)
                        .unwrap_or_default()
                        .to_vec()
                })
                .collect();
            match (text, std::str::from_utf8(&data)) {
                (true, Ok(text)) => format!("{text:?}"),
                (true, Err(_)) | (false, _) => {
                    format!("0x{}", alloy_primitives::hex::encode(&data))
                }
            }
        }
        ArgValue::Array { items, .. } => {
            format!(
                "[{}]",
                items.iter().map(show).collect::<Vec<_>>().join(", ")
            )
        }
        ArgValue::Tuple(items) => {
            format!(
                "({})",
                items.iter().map(show).collect::<Vec<_>>().join(", ")
            )
        }
    }
}
