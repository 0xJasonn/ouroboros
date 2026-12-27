//! Symbolic calldata for a test function, built from its ABI, and the values a model gives
//! each argument.
//!
//! A dynamic argument (`bytes`, `string`, `T[]`) gets a few candidate lengths, and each
//! combination of lengths gets its own exact, canonical encoding: CALLDATASIZE is exact
//! and nothing reads padding. Only canonical encodings are made, so dirty high bits,
//! other offsets and trailing bytes aren't explored, and only the candidate lengths are.

use std::collections::{BTreeMap, BTreeSet};

use alloy_json_abi::Function;
use alloy_primitives::U256;
use ouroboros_evm::abi::{Word, sequence};
use ouroboros_evm::{Byte, abi};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Model, Sort, Value, Width, eval};

pub use ouroboros_evm::abi::{MAX_DEPTH, Problem, Scalar, Type};

/// A symbolic argument value: its leaves are variables.
pub type ArgValue = ouroboros_evm::abi::ArgValue<ExprId>;

/// The lengths to try for dynamic arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lengths {
    /// By the argument's path: `p`, `p[0]`, `s.items`.
    pub named: BTreeMap<String, Vec<usize>>,
    /// As forge's `symbolic.array_lengths`: one length each for the dynamic arguments
    /// not in `named`, in the order the ABI reaches them.
    pub positional: Vec<usize>,
    /// For `T[]` not in `named`.
    pub arrays: Vec<usize>,
    /// For `bytes` and `string` not in `named`.
    pub bytes: Vec<usize>,
    /// The most combinations of lengths a test may have.
    pub max_combinations: usize,
    /// Names in `named` that must be a dynamic argument's path: those the test's own tag
    /// gives, where a typo would otherwise fall back to the defaults unnoticed.
    pub required: BTreeSet<String>,
}

impl Default for Lengths {
    /// halmos's defaults; 65 bytes is an ECDSA signature.
    fn default() -> Self {
        Self {
            named: BTreeMap::new(),
            positional: Vec::new(),
            arrays: vec![0, 1, 2],
            bytes: vec![0, 65, 1024],
            max_combinations: 256,
            required: BTreeSet::new(),
        }
    }
}

/// Why a function can't be called with symbolic arguments.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    #[error("parameter `{name}` has type `{ty}`, which the runner doesn't make symbolic yet")]
    Unsupported { name: String, ty: String },
    #[error("parameter `{name}`'s type nests more than {MAX_DEPTH} levels deep")]
    TooDeep { name: String },
    #[error(
        "the arguments' candidate lengths give more than {max} combinations; set fewer with \
         `--array-lengths` or raise `--max-length-combinations`"
    )]
    TooManyCombinations { max: usize },
    #[error("`--array-lengths` names `{name}`, which isn't a dynamic argument of this test")]
    UnknownName { name: String },
    #[error(
        "`--array-lengths` gives {given} lengths in order, but the test has {used} dynamic \
         arguments it doesn't name"
    )]
    TooManyLengths { given: usize, used: usize },
}

/// One argument: its name and its symbolic value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub name: String,
    pub value: ArgValue,
}

/// The 160-bit variables of every `address` in `args`, nested ones too, in order.
pub fn addresses(args: &[Arg]) -> Vec<ExprId> {
    let mut found = Vec::new();
    for arg in args {
        arg.value.addresses(&mut found);
    }
    found
}

/// Marks each `uint` in `args`, at the top level, as a number the engine reads a clamp of as
/// an assumption ([`ExprPool::mark_argument`]).
pub fn mark_numbers(pool: &mut ExprPool, args: &[Arg]) {
    for arg in args {
        if let ArgValue::Scalar(Scalar::Uint(_), var) = arg.value {
            pool.mark_argument(var);
        }
    }
}

/// One way to call a test: the calldata and the arguments in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub calldata: Vec<Byte>,
    pub args: Vec<Arg>,
}

/// Every call a test is run with, one per combination of lengths, and the dynamic
/// arguments' paths with the lengths they were tried at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Calls {
    pub calls: Vec<Call>,
    pub lengths: Vec<(String, Vec<usize>)>,
}

/// The lengths one dynamic argument takes in a combination.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    Scalar,
    Bytes(usize),
    List(Vec<Shape>),
}

struct Shapes<'a> {
    lengths: &'a Lengths,
    seen: Vec<(String, Vec<usize>)>,
    /// How many of [`Lengths::positional`] paths seen so far took.
    positional: usize,
}

impl<'a> Shapes<'a> {
    fn new(lengths: &'a Lengths) -> Self {
        Self {
            lengths,
            seen: Vec::new(),
            positional: 0,
        }
    }

    fn candidates(&mut self, name: &str, default: &[usize]) -> Vec<usize> {
        if let Some((_, seen)) = self.seen.iter().find(|(seen, _)| seen == name) {
            return seen.clone();
        }
        let candidates = match self.lengths.named.get(name) {
            Some(named) => named.clone(),
            None => match self.lengths.positional.get(self.positional) {
                Some(&length) => {
                    self.positional += 1;
                    vec![length]
                }
                None => default.to_vec(),
            },
        };
        self.seen.push((name.to_owned(), candidates.clone()));
        candidates
    }

    /// Every shape a value of `ty` at `name` takes.
    fn of(&mut self, name: &str, ty: &Type) -> Result<Vec<Shape>, Error> {
        match ty {
            Type::Scalar(_) => Ok(vec![Shape::Scalar]),
            Type::Bytes { .. } => {
                let default = self.lengths.bytes.clone();
                Ok(self
                    .candidates(name, &default)
                    .into_iter()
                    .map(Shape::Bytes)
                    .collect())
            }
            Type::Array {
                element,
                length: Some(length),
            } => self.list((0..*length).map(|index| (format!("{name}[{index}]"), &**element))),
            Type::Array {
                element,
                length: None,
            } => {
                let default = self.lengths.arrays.clone();
                let mut shapes = Vec::new();
                for length in self.candidates(name, &default) {
                    shapes.extend(
                        self.list(
                            (0..length).map(|index| (format!("{name}[{index}]"), &**element)),
                        )?,
                    );
                    self.check(shapes.len())?;
                }
                Ok(shapes)
            }
            Type::Tuple(members) => self.list(
                members
                    .iter()
                    .map(|(member, ty)| (member_path(name, member), ty)),
            ),
        }
    }

    /// Every combination of the shapes of `items`.
    fn list<'t>(
        &mut self,
        items: impl Iterator<Item = (String, &'t Type)>,
    ) -> Result<Vec<Shape>, Error> {
        let mut combinations = vec![Vec::new()];
        for (name, ty) in items {
            let shapes = self.of(&name, ty)?;
            self.check(combinations.len().saturating_mul(shapes.len()))?;
            combinations = combinations
                .iter()
                .flat_map(|prefix| {
                    shapes.iter().map(move |shape| {
                        let mut combination: Vec<Shape> = prefix.clone();
                        combination.push(shape.clone());
                        combination
                    })
                })
                .collect();
        }
        Ok(combinations.into_iter().map(Shape::List).collect())
    }

    fn check(&self, combinations: usize) -> Result<(), Error> {
        if combinations > self.lengths.max_combinations {
            return Err(Error::TooManyCombinations {
                max: self.lengths.max_combinations,
            });
        }
        Ok(())
    }
}

fn member_path(prefix: &str, member: &str) -> String {
    if prefix.is_empty() {
        member.to_owned()
    } else {
        format!("{prefix}.{member}")
    }
}

#[expect(
    clippy::expect_used,
    reason = "the runner builds expressions only from bytes and words it declared"
)]
fn sorted(result: Result<ExprId, ouroboros_expr::SortError>) -> ExprId {
    result.expect("well-sorted operands")
}

#[expect(clippy::expect_used, reason = "called with widths within 1..=256")]
fn sorted_width(bits: u16) -> Width {
    Width::new(bits).expect("a width")
}

/// A fresh value of `ty` in `shape`, with variables named after `name`.
fn value(pool: &mut ExprPool, name: &str, ty: &Type, shape: &Shape) -> ArgValue {
    match (ty, shape) {
        (Type::Scalar(scalar), _) => {
            let width = match scalar {
                Scalar::Bool => sorted_width(1),
                Scalar::Uint(_) | Scalar::Int(_) | Scalar::Address | Scalar::FixedBytes(_) => {
                    scalar.width()
                }
            };
            ArgValue::Scalar(*scalar, pool.fresh_var(name, Sort::BitVec(width)))
        }
        (Type::Bytes { text }, Shape::Bytes(length)) => ArgValue::Bytes {
            text: *text,
            chunks: (0..length.div_ceil(32))
                .map(|chunk| {
                    let size = (length - chunk * 32).min(32);
                    let width = sorted_width(u16::try_from(size * 8).unwrap_or(256));
                    let var = pool.fresh_var(&format!("{name}_{chunk}"), Sort::BitVec(width));
                    (var, size)
                })
                .collect(),
        },
        (Type::Array { element, length }, Shape::List(shapes)) => ArgValue::Array {
            dynamic: length.is_none(),
            items: shapes
                .iter()
                .enumerate()
                .map(|(index, shape)| value(pool, &format!("{name}[{index}]"), element, shape))
                .collect(),
        },
        (Type::Tuple(members), Shape::List(shapes)) => ArgValue::Tuple(
            members
                .iter()
                .zip(shapes)
                .map(|((member, ty), shape)| value(pool, &member_path(name, member), ty, shape))
                .collect(),
        ),
        (Type::Bytes { .. } | Type::Array { .. } | Type::Tuple(_), _) => {
            unreachable!("shapes are made from the same type")
        }
    }
}

/// The bytes of an expression `width` bits wide, most significant first.
fn bytes_of(pool: &mut ExprPool, id: ExprId, width: Width) -> Vec<Byte> {
    (0..width.bits() / 8)
        .rev()
        .map(|byte| {
            let lo = byte * 8;
            let extracted = sorted(pool.extract(lo + 7, lo, id));
            match pool.const_value(extracted).map(u8::try_from) {
                Some(Ok(value)) => Byte::Concrete(value),
                Some(Err(_)) | None => Byte::Symbolic(extracted),
            }
        })
        .collect()
}

fn symbolic_word(pool: &mut ExprPool, word: &Word<ExprId>) -> Vec<Byte> {
    match *word {
        Word::Concrete(value) => U256::from(value)
            .to_be_bytes::<32>()
            .into_iter()
            .map(Byte::Concrete)
            .collect(),
        Word::Scalar(scalar, var) => {
            let width = scalar.width();
            let word = match scalar {
                Scalar::Uint(_) | Scalar::Address => {
                    sorted(pool.zero_extend(256 - width.bits(), var))
                }
                Scalar::Bool => sorted(pool.zero_extend(255, var)),
                Scalar::Int(_) | Scalar::FixedBytes(_) if width == Width::WORD => var,
                Scalar::Int(_) => {
                    let wide = sorted(pool.zero_extend(256 - width.bits(), var));
                    let index = pool.word(U256::from(width.bits() / 8 - 1));
                    sorted(pool.bin(BinOp::SignExtend, index, wide))
                }
                Scalar::FixedBytes(_) => {
                    let zeros = sorted(pool.bv_const(U256::ZERO, sorted_width(256 - width.bits())));
                    sorted(pool.concat(var, zeros))
                }
            };
            bytes_of(pool, word, Width::WORD)
        }
        Word::Chunk(var, size) => {
            let mut bytes = bytes_of(
                pool,
                var,
                sorted_width(u16::try_from(size * 8).unwrap_or(256)),
            );
            bytes.resize(32, Byte::Concrete(0));
            bytes
        }
    }
}

/// `function`'s parameters by name, `argN` for an unnamed one, with their types.
fn params(function: &Function) -> Result<Vec<(String, Type)>, Error> {
    let mut params = Vec::with_capacity(function.inputs.len());
    for (index, input) in function.inputs.iter().enumerate() {
        let name = if input.name.is_empty() {
            format!("arg{index}")
        } else {
            input.name.clone()
        };
        let ty = Type::of(input).map_err(|problem| match problem {
            Problem::Unsupported => Error::Unsupported {
                name: name.clone(),
                ty: input.ty.clone(),
            },
            Problem::TooDeep => Error::TooDeep { name: name.clone() },
        })?;
        params.push((name, ty));
    }
    Ok(params)
}

/// The paths of `function`'s dynamic arguments at `lengths`, as `--array-lengths` names
/// them; those found before an error if the function can't be called.
pub fn paths(function: &Function, lengths: &Lengths) -> Vec<String> {
    let Ok(params) = params(function) else {
        return Vec::new();
    };
    let mut shapes = Shapes::new(lengths);
    // On too many combinations, the paths seen so far are still paths.
    let _combinations = shapes.list(params.iter().map(|(name, ty)| (name.clone(), ty)));
    shapes.seen.into_iter().map(|(name, _)| name).collect()
}

/// The calls to run `function` with: for each combination of `lengths`, the selector,
/// then fresh variables in the canonical encoding.
pub fn calldata(
    pool: &mut ExprPool,
    function: &Function,
    lengths: &Lengths,
) -> Result<Calls, Error> {
    calldata_named(pool, function, lengths, "p_")
}

/// [`calldata`] with variables named after the parameters, each starting with `prefix`.
pub fn calldata_named(
    pool: &mut ExprPool,
    function: &Function,
    lengths: &Lengths,
    prefix: &str,
) -> Result<Calls, Error> {
    let params = params(function)?;
    let mut shapes = Shapes::new(lengths);
    let combinations = shapes.list(params.iter().map(|(name, ty)| (name.clone(), ty)))?;
    if shapes.positional < lengths.positional.len() {
        return Err(Error::TooManyLengths {
            given: lengths.positional.len(),
            used: shapes.positional,
        });
    }
    if let Some(name) = lengths
        .required
        .iter()
        .find(|name| !shapes.seen.iter().any(|(seen, _)| seen == *name))
    {
        return Err(Error::UnknownName { name: name.clone() });
    }
    let calls = combinations
        .iter()
        .map(|combination| {
            let Shape::List(shapes) = combination else {
                unreachable!("a list of the parameters' shapes")
            };
            let args: Vec<Arg> = params
                .iter()
                .zip(shapes)
                .map(|((name, ty), shape)| Arg {
                    name: name.clone(),
                    value: value(pool, &format!("{prefix}{name}"), ty, shape),
                })
                .collect();
            let values: Vec<ArgValue> = args.iter().map(|arg| arg.value.clone()).collect();
            let calldata = symbolic_calldata(pool, function, &values);
            Call { calldata, args }
        })
        .collect();
    Ok(Calls {
        calls,
        lengths: shapes.seen,
    })
}

/// More calls of `function` for a hunt: one of its `bytes` arguments is itself a call of one of
/// `inner`, as a wallet's setup or a batch takes one, the rest free. Free bytes hold these
/// calls too, but the offsets of the inner one's own arguments are then the decoder's to find.
/// Each goes with the signature of the call inside. Every list has its longest length, one item
/// in the inner call, and no call goes inside that: the calls would multiply.
pub fn nested(
    pool: &mut ExprPool,
    function: &Function,
    inner: &[Function],
    lengths: &Lengths,
    prefix: &str,
) -> Result<Vec<(String, Vec<Byte>)>, Error> {
    let longest = |lengths: &[usize]| lengths.iter().copied().max().into_iter().collect();
    let outer = Lengths {
        arrays: longest(&lengths.arrays),
        bytes: longest(&lengths.bytes),
        ..lengths.clone()
    };
    let single = Lengths {
        arrays: vec![1],
        bytes: longest(&lengths.bytes),
        max_combinations: lengths.max_combinations,
        ..Lengths::default()
    };
    let mut nested = Vec::new();
    for (shape, call) in calldata_named(pool, function, &outer, prefix)?
        .calls
        .iter()
        .enumerate()
    {
        let values: Vec<ArgValue> = call.args.iter().map(|arg| arg.value.clone()).collect();
        let places = with_bytes(&values, usize::MAX, &[]).1;
        for place in 0..places {
            for function_inside in inner {
                let prefix = format!("{prefix}{shape}_{place}_{}_", function_inside.name);
                for within in calldata_named(pool, function_inside, &single, &prefix)?.calls {
                    if nested.len() >= lengths.max_combinations {
                        return Ok(nested);
                    }
                    let chunks = chunked(pool, &within.calldata);
                    let (values, _) = with_bytes(&values, place, &chunks);
                    nested.push((
                        function_inside.signature(),
                        symbolic_calldata(pool, function, &values),
                    ));
                }
            }
        }
    }
    Ok(nested)
}

/// Whether `function` takes a list or bytes, so a call of it holds offsets.
pub fn is_dynamic(function: &Function) -> bool {
    !paths(function, &Lengths::default()).is_empty()
}

/// `values` with the `bytes` argument that is the `place`th in order replaced by `chunks`, and
/// how many there are.
fn with_bytes(
    values: &[ArgValue],
    place: usize,
    chunks: &[(ExprId, usize)],
) -> (Vec<ArgValue>, usize) {
    fn replace(
        value: &ArgValue,
        place: usize,
        chunks: &[(ExprId, usize)],
        seen: &mut usize,
    ) -> ArgValue {
        let mut all = |items: &[ArgValue]| -> Vec<ArgValue> {
            (items.iter())
                .map(|item| replace(item, place, chunks, seen))
                .collect()
        };
        match value {
            ArgValue::Bytes { text: false, .. } => {
                *seen += 1;
                if *seen == place.saturating_add(1) {
                    ArgValue::Bytes {
                        text: false,
                        chunks: chunks.to_vec(),
                    }
                } else {
                    value.clone()
                }
            }
            ArgValue::Array { dynamic, items } => ArgValue::Array {
                dynamic: *dynamic,
                items: all(items),
            },
            ArgValue::Tuple(items) => ArgValue::Tuple(all(items)),
            ArgValue::Scalar(..) | ArgValue::Bytes { text: true, .. } => value.clone(),
        }
    }
    let mut seen = 0;
    let values = values
        .iter()
        .map(|value| replace(value, place, chunks, &mut seen))
        .collect();
    (values, seen)
}

/// `bytes` as words, the last one shorter if they don't fill it.
fn chunked(pool: &mut ExprPool, bytes: &[Byte]) -> Vec<(ExprId, usize)> {
    bytes
        .chunks(32)
        .map(|chunk| {
            let mut word = None;
            for byte in chunk {
                let byte = match *byte {
                    Byte::Concrete(value) => sorted(pool.bv_const(U256::from(value), Width::BYTE)),
                    Byte::Symbolic(id) => id,
                };
                word = Some(match word {
                    Some(word) => sorted(pool.concat(word, byte)),
                    None => byte,
                });
            }
            let Some(word) = word else {
                unreachable!("a chunk has a byte")
            };
            (word, chunk.len())
        })
        .collect()
}

/// The real 4-byte selector of `function`: the one the bytecode's dispatcher checks. For a
/// function whose ABI was recovered from bytecode (`--target` against an unverified contract,
/// see [`crate::bytecode`]) the name is `fn@<selector>` and its canonical signature does not
/// hash to that selector, so the selector is read back from the name. For every other
/// function this is just [`Function::selector`].
pub fn real_selector(function: &Function) -> [u8; 4] {
    if let Some(hex) = function.name.strip_prefix(crate::bytecode::RECOVERED)
        && let Ok(bytes) = <[u8; 4] as alloy_primitives::hex::FromHex>::from_hex(hex)
    {
        bytes
    } else {
        function.selector().0
    }
}

/// The selector of `function`, then the encoding of `values`.
fn symbolic_calldata(pool: &mut ExprPool, function: &Function, values: &[ArgValue]) -> Vec<Byte> {
    let mut calldata: Vec<Byte> = real_selector(function)
        .iter()
        .copied()
        .map(Byte::Concrete)
        .collect();
    for word in sequence(values) {
        calldata.extend(symbolic_word(pool, &word));
    }
    calldata
}

/// What `model` gives `var`, its value within its width.
fn evaluated(pool: &ExprPool, model: &Model, var: ExprId) -> U256 {
    match eval(pool, model, var) {
        Value::Bv { value, .. } => value,
        Value::Bool(_) | Value::Array(_) => U256::ZERO,
    }
}

/// `value` with each variable replaced by what `model` gives it.
pub fn concrete(pool: &ExprPool, model: &Model, value: &ArgValue) -> abi::ArgValue<U256> {
    value.map(&mut |var| evaluated(pool, model, var))
}

/// The ABI encoding of `function`'s arguments under `model`, after the selector.
pub fn concrete_calldata(
    pool: &ExprPool,
    model: &Model,
    function: &Function,
    args: &[Arg],
) -> Vec<u8> {
    let values: Vec<abi::ArgValue<U256>> = args
        .iter()
        .map(|arg| concrete(pool, model, &arg.value))
        .collect();
    let mut out = real_selector(function).to_vec();
    out.extend(abi::encode(&values));
    out
}

/// How the model sets `arg`, as Solidity would write it.
pub fn show(pool: &ExprPool, model: &Model, arg: &Arg) -> String {
    abi::show(&concrete(pool, model, &arg.value))
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy_dyn_abi::{DynSolValue, JsonAbiExt as _};

    #[test]
    fn a_verified_functions_real_selector_is_its_abi_selector() {
        let function = Function::parse("transfer(address,uint256)").unwrap();
        assert_eq!(real_selector(&function), function.selector().0);
        assert_eq!(real_selector(&function), [0xa9, 0x05, 0x9c, 0xbb]);
    }

    #[test]
    fn a_recovered_functions_real_selector_comes_from_its_name() {
        // A `fn@<selector>` name (see `crate::bytecode`) decodes to the real selector, not the
        // keccak of its synthetic signature.
        let mut function = Function::parse("f(address,uint256)").unwrap();
        function.name = String::from("fn@a9059cbb");
        assert_eq!(real_selector(&function), [0xa9, 0x05, 0x9c, 0xbb]);
        assert_ne!(real_selector(&function), function.selector().0);
    }

    #[test]
    fn a_normal_name_that_is_not_recovered_falls_back_to_the_abi_selector() {
        // `@` can't open a real identifier, so a verified name is never read as a selector.
        let function = Function::parse("balanceOf(address)").unwrap();
        assert_eq!(real_selector(&function), function.selector().0);
    }

    #[test]
    fn a_nested_call_is_the_bytes_argument() {
        let function = Function::parse("run(address,bytes[],string)").unwrap();
        let inner = [
            Function::parse("setup(address[],uint256,bytes)").unwrap(),
            Function::parse("batch(bytes[])").unwrap(),
        ];
        let mut pool = ExprPool::new();
        let calls = nested(&mut pool, &function, &inner, &Lengths::default(), "c_").unwrap();
        // Either item of the list takes either call.
        assert_eq!(calls.len(), 4);
        for (inside, calldata) in calls {
            let model = Model::new();
            let bytes: Vec<u8> = calldata
                .iter()
                .map(|byte| match *byte {
                    Byte::Concrete(value) => value,
                    Byte::Symbolic(id) => evaluated(&pool, &model, id).to::<u8>(),
                })
                .collect();
            let (selector, arguments) = bytes.split_at(4);
            assert_eq!(selector, function.selector().as_slice());
            let values = function.abi_decode_input(arguments).unwrap();
            let [_, DynSolValue::Array(items), _] = values.as_slice() else {
                panic!("{values:?}");
            };
            let within = inner
                .iter()
                .find(|inner| inner.signature() == inside)
                .unwrap();
            let decoded: Vec<Vec<DynSolValue>> = items
                .iter()
                .filter_map(DynSolValue::as_bytes)
                .filter_map(|bytes| bytes.strip_prefix(within.selector().as_slice()))
                .map(|arguments| within.abi_decode_input(arguments).unwrap())
                .collect();
            let [arguments] = decoded.as_slice() else {
                panic!("{inside}: {decoded:?}");
            };
            assert_eq!(arguments.len(), within.inputs.len());
        }
    }

    #[test]
    fn a_function_without_bytes_has_no_call_inside() {
        let inner = [Function::parse("batch(bytes[])").unwrap()];
        let mut pool = ExprPool::new();
        for signature in ["pay(address,uint256)", "name(string)", "list(uint256[])"] {
            let function = Function::parse(signature).unwrap();
            let calls = nested(&mut pool, &function, &inner, &Lengths::default(), "c_").unwrap();
            assert_eq!(calls, [], "{signature}");
        }
    }

    #[test]
    fn nested_calls_stop_at_the_most_combinations() {
        let function = Function::parse("run(bytes[])").unwrap();
        let inner = [Function::parse("batch(bytes[])").unwrap()];
        let lengths = Lengths {
            max_combinations: 2,
            bytes: vec![32],
            arrays: vec![2],
            ..Lengths::default()
        };
        let mut pool = ExprPool::new();
        let calls = nested(&mut pool, &function, &inner, &lengths, "c_").unwrap();
        assert_eq!(calls.len(), 2);
        let one = Lengths {
            max_combinations: 1,
            ..lengths
        };
        let calls = nested(&mut pool, &function, &inner, &one, "d_").unwrap();
        assert_eq!(calls.len(), 1);
    }
}
