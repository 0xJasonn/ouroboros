//! Whether a cheat's arguments decode as forge 1.8.6 decodes them, with alloy-sol-types
//! 1.7.3's non-strict decoder: it reads only the words the parameter types lead it to, and
//! fails with [`OVERRUN`] when one of them, or the bytes of a `bytes` or `string`, lies past
//! the end. Dirty high bits and trailing bytes decode.

use alloy_primitives::U256;

/// What forge reverts with, as a `CheatcodeError`, when a cheat's arguments overrun.
pub const OVERRUN: &str = "ABI decoding failed: buffer overrun while deserializing";

/// A parameter type, as far as its layout goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Param {
    /// A type one word wide: `uintN`, `intN`, `address`, `bool`, `bytesN`.
    Word,
    /// `bytes` or `string`.
    Bytes,
    /// `T[]`.
    Array(Box<Param>),
    /// `T[k]`.
    Fixed(Box<Param>, usize),
    /// `(T, ...)`.
    Tuple(Vec<Param>),
}

impl Param {
    fn dynamic(&self) -> bool {
        match self {
            Self::Word => false,
            Self::Bytes | Self::Array(_) => true,
            Self::Fixed(element, _) => element.dynamic(),
            Self::Tuple(fields) => fields.iter().any(Self::dynamic),
        }
    }

    /// The words a static type takes in place.
    fn static_words(&self) -> Option<usize> {
        match self {
            Self::Word | Self::Bytes | Self::Array(_) => Some(1),
            Self::Fixed(element, count) => element.static_words()?.checked_mul(*count),
            Self::Tuple(fields) => fields
                .iter()
                .try_fold(0usize, |sum, field| sum.checked_add(field.static_words()?)),
        }
    }

    /// The words an element takes at least, as alloy's `MINIMUM_WORDS`: an offset for a
    /// dynamic type.
    fn minimum_words(&self) -> Option<usize> {
        if self.dynamic() {
            Some(1)
        } else {
            self.static_words()
        }
    }
}

/// The parameter types of `signature`, `name(T1,T2,...)`; `None` if it doesn't parse.
pub(crate) fn params(signature: &str) -> Option<Vec<Param>> {
    let open = signature.find('(')?;
    list(signature.get(open..)?)
}

/// `(T1,T2,...)` as its types.
fn list(text: &str) -> Option<Vec<Param>> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    if inner.is_empty() {
        return Some(Vec::new());
    }
    let mut fields = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (at, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1)?,
            ',' if depth == 0 => {
                fields.push(param(inner.get(start..at)?)?);
                start = at + 1;
            }
            _ => {}
        }
    }
    fields.push(param(inner.get(start..)?)?);
    Some(fields)
}

fn param(text: &str) -> Option<Param> {
    if let Some(rest) = text.strip_suffix(']') {
        let open = rest.rfind('[')?;
        let element = Box::new(param(rest.get(..open)?)?);
        let count = rest.get(open + 1..)?;
        return Some(if count.is_empty() {
            Param::Array(element)
        } else {
            Param::Fixed(element, count.parse().ok()?)
        });
    }
    if text.starts_with('(') {
        return list(text).map(Param::Tuple);
    }
    Some(match text {
        "bytes" | "string" => Param::Bytes,
        _ => Param::Word,
    })
}

/// Why decoding stopped short of an answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    /// It overruns: forge reverts with [`OVERRUN`].
    Overrun,
    /// An offset or length it reads is symbolic, or too large for an offset, which forge
    /// rejects with another message.
    Unknown,
}

/// Whether arguments `len` bytes long, whose concrete words `word` gives by byte offset
/// (`None` if symbolic), decode as `params`.
pub(crate) fn decode(
    params: &[Param],
    len: usize,
    word: &dyn Fn(usize) -> Option<U256>,
) -> Result<(), Stop> {
    let args = Args { len, word };
    args.sequence(params.iter(), 0)
}

struct Args<'a> {
    len: usize,
    word: &'a dyn Fn(usize) -> Option<U256>,
}

impl Args<'_> {
    /// The offset or length in the word at `at`.
    fn offset(&self, at: usize) -> Result<usize, Stop> {
        if at.checked_add(32).is_none_or(|end| end > self.len) {
            return Err(Stop::Overrun);
        }
        let word = (self.word)(at).ok_or(Stop::Unknown)?;
        usize::try_from(word).map_err(|_| Stop::Unknown)
    }

    /// The values of `params` one after another from `base`, which their offsets count from.
    fn sequence<'p>(
        &self,
        params: impl Iterator<Item = &'p Param>,
        base: usize,
    ) -> Result<(), Stop> {
        let mut at = base;
        for param in params {
            if param.dynamic() {
                let offset = self.offset(at)?;
                let start = base.checked_add(offset).ok_or(Stop::Overrun)?;
                if start > self.len {
                    return Err(Stop::Overrun);
                }
                self.tail(param, start)?;
                at = at.checked_add(32).ok_or(Stop::Overrun)?;
            } else {
                let size = param
                    .static_words()
                    .and_then(|words| words.checked_mul(32))
                    .ok_or(Stop::Overrun)?;
                at = at.checked_add(size).ok_or(Stop::Overrun)?;
                if at > self.len {
                    return Err(Stop::Overrun);
                }
            }
        }
        Ok(())
    }

    /// A dynamic `param` whose encoding starts at `start`.
    fn tail(&self, param: &Param, start: usize) -> Result<(), Stop> {
        match param {
            Param::Word => Ok(()),
            Param::Bytes => {
                let len = self.offset(start)?;
                let end = start
                    .checked_add(32)
                    .and_then(|data| data.checked_add(len))
                    .ok_or(Stop::Overrun)?;
                if end > self.len {
                    return Err(Stop::Overrun);
                }
                Ok(())
            }
            Param::Array(element) => {
                let count = self.offset(start)?;
                let required = element
                    .minimum_words()
                    .and_then(|words| words.checked_mul(count))
                    .ok_or(Stop::Overrun)?;
                // `offset` read the length word, so this is within the arguments.
                let items = start + 32;
                if required > (self.len - items) / 32 {
                    return Err(Stop::Overrun);
                }
                self.sequence(std::iter::repeat_n(&**element, count), items)
            }
            Param::Fixed(element, count) => {
                self.sequence(std::iter::repeat_n(&**element, *count), start)
            }
            Param::Tuple(fields) => self.sequence(fields.iter(), start),
        }
    }
}
