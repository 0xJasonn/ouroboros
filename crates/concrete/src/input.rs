//! Typed call arguments for the fuzzer: draw, mutate and shrink values on the ABI type tree
//! shared with the symbolic engine (`ouroboros_evm::abi`), so every call it makes decodes.
//! A raw word in an argument that doesn't fit its type only makes solc's decoder revert.

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256};
use ouroboros_evm::abi::{self, ArgValue, Scalar, Type, Word};

/// xorshift64*: the fuzzer's randomness, seeded, so a run repeats.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    /// The generator seeded with `seed` (a zero seed, which xorshift can't leave, is
    /// replaced).
    pub fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A number below `n`, or 0 when `n` is 0.
    pub fn below(&mut self, n: usize) -> usize {
        let Ok(n64) = u64::try_from(n) else {
            return 0;
        };
        if n64 == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % n64).unwrap_or_default()
    }

    /// True once in `n` times.
    pub fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn word(&mut self) -> U256 {
        U256::from_limbs([
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
        ])
    }
}

/// Where values come from.
#[derive(Clone, Debug)]
pub struct Domain {
    /// What an `address` may be: the accounts a run knows and one fresh address, as the
    /// engine's `AddressPool` allows, then those its calls showed
    /// ([`Domain::learn_address`]). Never empty.
    pub addresses: Vec<Address>,
    /// How many of `addresses` the run started with: the rest it learned.
    pub starting_addresses: usize,
    /// Array lengths to favour, as halmos's `--array-lengths` (0, 1, 2 by default).
    pub array_lengths: Vec<usize>,
    /// `bytes` and `string` lengths to favour (0, 65, 1024 by default).
    pub bytes_lengths: Vec<usize>,
    /// Lengths to favour by an argument's path, as `--array-lengths` names it (`p`, `p[0]`,
    /// `s.items`), in place of the two lists above.
    pub named: BTreeMap<String, Vec<usize>>,
    /// One length each, in the order a call reaches its dynamic arguments not in `named`,
    /// as forge's `symbolic.array_lengths`.
    pub positional: Vec<usize>,
    /// Words to favour, sorted and each once: constants and values from the world a run
    /// starts in, and what its calls return and emit. A number argument takes one that fits
    /// its type a third of the time.
    pub words: Vec<U256>,
    /// `bytes` and `string` values to favour: the literals of the code a run deploys, and
    /// calldata for the functions of code no artifact describes. A `bytes` or `string`
    /// argument takes one a third of the time, whatever its length, or a sixth where
    /// `learned_bytes` has some of its kind.
    pub strings: Vec<Vec<u8>>,
    /// Structs to favour, by type: for each static tuple type an argument has, the values
    /// calls succeeded with and events and returns showed, each once and at most
    /// [`MAX_TUPLES`]. A tuple argument of one of these types takes a whole one a third of
    /// the time, as Echidna takes a whole dictionary value of a type (`genWithDict`): drawn
    /// member by member, a struct rarely matches one a contract stored, as the hash of a
    /// Morpho market's parameters must.
    pub tuples: Vec<(Type, Vec<ArgValue<U256>>)>,
    /// `bytesN` values calls returned and emitted, by N (at N - 1), as leaves: each once, at
    /// most [`MAX_LEARNED`] of each N. A `bytesN` argument takes one half the time it takes
    /// a dictionary value: a sixth of its draws where `words` has some, a third where not.
    pub fixed: [Vec<U256>; 32],
    /// `bytes` and `string` values calls returned and emitted, by whether they are text:
    /// each once, at most [`MAX_LEARNED`] of each and none longer than [`MAX_BYTES`]. A
    /// `bytes` or `string` argument takes one of its own kind half the time it takes a
    /// dictionary value.
    pub learned_bytes: [Vec<Vec<u8>>; 2],
    /// What the sender of the call being drawn holds, as [`holdings`] cuts it: a `uintN`
    /// argument's amounts draw from these half the time, as an amount is most often bounded
    /// by what its caller holds.
    pub holdings: Vec<U256>,
    /// With `Some(top)`, half the number draws that take no dictionary value are a digit
    /// times a power of ten up to `10^top` ([`magnitude`]): amounts of every size, where
    /// the other draws give edges, small numbers, powers of two and whole words. A check
    /// test's `--sample` picks `top` afresh for each call, so its arguments share a scale,
    /// as a pool's deposits do; the fuzzer leaves it `None`.
    pub magnitudes: Option<usize>,
}

/// The longest dynamic array drawn.
pub const MAX_ARRAY: usize = 32;
/// The longest `bytes` or `string` drawn.
pub const MAX_BYTES: usize = 1024;
/// The most values [`Domain::tuples`] keeps of one type.
pub const MAX_TUPLES: usize = 16;
/// The most values a run learns of each kind from what its calls show, its own budget beside
/// the integers' (`forge`'s `MAX_SEEN`): addresses beyond those it starts with, `bytesN` of
/// each N, `bytes`, and `string`.
pub const MAX_LEARNED: usize = 32;

impl Domain {
    /// The default lengths, with `addresses` to draw from.
    pub fn new(addresses: Vec<Address>) -> Self {
        Self {
            starting_addresses: addresses.len(),
            addresses,
            array_lengths: vec![0, 1, 2],
            bytes_lengths: vec![0, 65, 1024],
            named: BTreeMap::new(),
            positional: Vec::new(),
            words: Vec::new(),
            strings: Vec::new(),
            tuples: Vec::new(),
            fixed: std::array::from_fn(|_| Vec::new()),
            learned_bytes: [Vec::new(), Vec::new()],
            holdings: Vec::new(),
            magnitudes: None,
        }
    }

    /// Favours structs of each static tuple type within `types`, nested ones too: an entry
    /// in [`Domain::tuples`] for each, once.
    pub fn favour_tuples(&mut self, types: &[Type]) {
        for ty in types {
            match ty {
                Type::Scalar(_) | Type::Bytes { .. } => {}
                Type::Array { element, .. } => self.favour_tuples(std::slice::from_ref(element)),
                Type::Tuple(members) => {
                    if is_static(ty) && !self.tuples.iter().any(|(known, _)| known == ty) {
                        self.tuples.push((ty.clone(), Vec::new()));
                    }
                    for (_, member) in members {
                        self.favour_tuples(std::slice::from_ref(member));
                    }
                }
            }
        }
    }

    /// Adds `value` to the structs of type `ty` favoured, if `ty` is one, `value` is new and
    /// fewer than [`MAX_TUPLES`] are.
    pub fn add_tuple(&mut self, ty: &Type, value: ArgValue<U256>) {
        if let Some((_, values)) = self.tuples.iter_mut().find(|(known, _)| known == ty)
            && values.len() < MAX_TUPLES
            && !values.contains(&value)
        {
            values.push(value);
        }
    }

    /// Adds each struct in `args`, of `types`, nested ones too, as [`Domain::add_tuple`].
    pub fn add_tuples(&mut self, types: &[Type], args: &[ArgValue<U256>]) {
        for (ty, arg) in types.iter().zip(args) {
            match (ty, arg) {
                (Type::Array { element, .. }, ArgValue::Array { items, .. }) => {
                    for item in items {
                        self.add_tuples(std::slice::from_ref(element), std::slice::from_ref(item));
                    }
                }
                (Type::Tuple(members), ArgValue::Tuple(items)) => {
                    self.add_tuple(ty, arg.clone());
                    let members: Vec<Type> = members.iter().map(|(_, ty)| ty.clone()).collect();
                    self.add_tuples(&members, items);
                }
                (Type::Scalar(_) | Type::Bytes { .. } | Type::Array { .. } | Type::Tuple(_), _) => {
                }
            }
        }
    }

    /// Adds `address` to those an `address` argument draws from, if it isn't one: past
    /// those the run started with, while it has learned fewer than [`MAX_LEARNED`], else in
    /// place of a learned one `rng` picks, so the newest always enters and the pool keeps a
    /// mix of older ones. The order is the calls' and `rng`'s, so a seed repeats it.
    pub fn learn_address(&mut self, address: Address, rng: &mut Rng) {
        learn(&mut self.addresses, self.starting_addresses, address, rng);
    }

    /// Adds `leaf`, a `bytes{size}` value as its leaf, to [`Domain::fixed`], as
    /// [`Domain::learn_address`] adds an address. A size outside 1 to 32 adds nothing.
    pub fn learn_fixed(&mut self, size: usize, leaf: U256, rng: &mut Rng) {
        if let Some(pool) = size.checked_sub(1).and_then(|at| self.fixed.get_mut(at)) {
            learn(pool, 0, leaf, rng);
        }
    }

    /// Adds `data`, a `string` if `text` else `bytes`, to [`Domain::learned_bytes`], as
    /// [`Domain::learn_address`] adds an address; nothing longer than [`MAX_BYTES`].
    pub fn learn_bytes(&mut self, text: bool, data: Vec<u8>, rng: &mut Rng) {
        if data.len() <= MAX_BYTES
            && let Some(pool) = self.learned_bytes.get_mut(usize::from(text))
        {
            learn(pool, 0, data, rng);
        }
    }

    fn address(&self, rng: &mut Rng) -> U256 {
        let address = self
            .addresses
            .get(rng.below(self.addresses.len()))
            .copied()
            .unwrap_or_default();
        U256::from_be_slice(address.as_slice())
    }

    /// A length up to `max`: a favoured one or an end of the range half the time, else any.
    fn length(rng: &mut Rng, favoured: &[usize], max: usize) -> usize {
        if rng.one_in(2) {
            let ends = [0, max];
            let choices = favoured.len() + ends.len();
            let pick = rng.below(choices);
            favoured
                .get(pick)
                .or_else(|| ends.get(pick - favoured.len()))
                .copied()
                .unwrap_or_default()
                .min(max)
        } else {
            rng.below(max + 1)
        }
    }
}

/// Adds `value` to `pool` if it isn't there: at the end while fewer than [`MAX_LEARNED`]
/// follow `from`, else in place of one of those `rng` picks.
fn learn<T: PartialEq>(pool: &mut Vec<T>, from: usize, value: T, rng: &mut Rng) {
    if pool.contains(&value) {
        return;
    }
    if pool.len().saturating_sub(from) < MAX_LEARNED {
        pool.push(value);
    } else if let Some(slot) = pool.get_mut(from + rng.below(MAX_LEARNED)) {
        *slot = value;
    }
}

/// Where a draw is within a call: the path of the value being drawn and how many lengths in
/// order were taken, so a path's lengths are found as the symbolic engine finds them
/// (`forge::abi`'s `Shapes`). A call reaches each path once.
struct Place<'a> {
    domain: &'a Domain,
    /// `None` for a lone value, which takes the domain's two lists.
    path: Option<String>,
    positional: usize,
}

impl Place<'_> {
    /// The lengths to favour at the current path, `default` if nothing names it.
    fn favoured(&mut self, default: &[usize]) -> Vec<usize> {
        let Some(path) = &self.path else {
            return default.to_vec();
        };
        match self.domain.named.get(path) {
            Some(named) => named.clone(),
            None => match self.domain.positional.get(self.positional) {
                Some(&length) => {
                    self.positional += 1;
                    vec![length]
                }
                None => default.to_vec(),
            },
        }
    }

    /// Steps into the part `step` of the current value (`[3]`, or a member's name); returns
    /// the path's length before, for [`Place::leave`].
    fn enter(&mut self, step: &str) -> usize {
        let Some(path) = &mut self.path else {
            return 0;
        };
        let before = path.len();
        if !path.is_empty() && !step.starts_with('[') {
            path.push('.');
        }
        path.push_str(step);
        before
    }

    fn leave(&mut self, before: usize) {
        if let Some(path) = &mut self.path {
            path.truncate(before);
        }
    }
}

/// A value of `ty`, with the domain's lengths.
pub fn draw(ty: &Type, domain: &Domain, rng: &mut Rng) -> ArgValue<U256> {
    let mut place = Place {
        domain,
        path: None,
        positional: 0,
    };
    draw_at(ty, &mut place, rng)
}

fn draw_at(ty: &Type, place: &mut Place<'_>, rng: &mut Rng) -> ArgValue<U256> {
    let domain = place.domain;
    match ty {
        Type::Scalar(scalar) => ArgValue::Scalar(*scalar, draw_scalar(*scalar, domain, rng)),
        Type::Bytes { text } => {
            let learned = domain
                .learned_bytes
                .get(usize::from(*text))
                .map_or(&[][..], Vec::as_slice);
            if (!domain.strings.is_empty() || !learned.is_empty()) && rng.one_in(3) {
                let pool = if !learned.is_empty() && (domain.strings.is_empty() || rng.one_in(2)) {
                    learned
                } else {
                    &domain.strings
                };
                let data = pool.get(rng.below(pool.len())).cloned().unwrap_or_default();
                return ArgValue::Bytes {
                    text: *text,
                    chunks: chunks(&data),
                };
            }
            let len = Domain::length(rng, &place.favoured(&domain.bytes_lengths), MAX_BYTES);
            let data: Vec<u8> = (0..len)
                .map(|_| {
                    let byte = rng.next_u64().to_le_bytes()[0];
                    if *text { b' ' + byte % 95 } else { byte }
                })
                .collect();
            ArgValue::Bytes {
                text: *text,
                chunks: chunks(&data),
            }
        }
        Type::Array { element, length } => {
            let len = length.unwrap_or_else(|| {
                Domain::length(rng, &place.favoured(&domain.array_lengths), MAX_ARRAY)
            });
            let items = (0..len)
                .map(|index| {
                    let before = place.enter(&format!("[{index}]"));
                    let item = draw_at(element, place, rng);
                    place.leave(before);
                    item
                })
                .collect();
            ArgValue::Array {
                dynamic: length.is_none(),
                items,
            }
        }
        Type::Tuple(_)
            if let Some((_, values)) = domain.tuples.iter().find(|(known, _)| known == ty)
                && !values.is_empty()
                && rng.one_in(3)
                && let Some(value) = values.get(rng.below(values.len())) =>
        {
            value.clone()
        }
        Type::Tuple(members) => ArgValue::Tuple(
            members
                .iter()
                .map(|(name, ty)| {
                    let before = place.enter(name);
                    let item = draw_at(ty, place, rng);
                    place.leave(before);
                    item
                })
                .collect(),
        ),
    }
}

/// Whether a value of `ty` encodes in place, with no offset: no `bytes`, `string` or
/// dynamic array in it.
fn is_static(ty: &Type) -> bool {
    match ty {
        Type::Scalar(_) => true,
        Type::Bytes { .. } | Type::Array { length: None, .. } => false,
        Type::Array {
            element,
            length: Some(_),
        } => is_static(element),
        Type::Tuple(members) => members.iter().all(|(_, member)| is_static(member)),
    }
}

/// A `msg.value` from 0 to `max`, what the sender may send: 0, `max`, a cut of it
/// ([`holdings`]), a round amount ([`round`]), any 64-bit amount or any word, a sixth of
/// the time each, the last two reduced into the range.
pub fn value(rng: &mut Rng, max: U256) -> U256 {
    let within = |word: U256| max.checked_add(U256::from(1)).map_or(word, |n| word % n);
    match rng.below(6) {
        0 => U256::ZERO,
        1 => max,
        2 => pick(rng, &holdings(max)),
        3 => round(rng, max, max),
        4 => within(U256::from(rng.next_u64())),
        _ => within(rng.word()),
    }
}

/// The cuts of `balance` an amount is most often drawn as: all of it, a half, a tenth, a
/// hundredth, and all but one, each once and none zero.
pub fn holdings(balance: U256) -> Vec<U256> {
    let mut cuts: Vec<U256> = [
        balance,
        balance / U256::from(2u8),
        balance / U256::from(10u8),
        balance / U256::from(100u8),
        balance.saturating_sub(U256::from(1u8)),
    ]
    .into_iter()
    .filter(|cut| !cut.is_zero())
    .collect();
    cuts.sort_unstable();
    cuts.dedup();
    cuts
}

/// A round amount no more than `max`: `m * 10^k` for a digit `m` from 1 to 9, `k` as likely
/// as any other that fits, or half the time, when `near` isn't 0, one of `near`'s power of
/// ten and the three below it. Token amounts and the bounds checked on them are decimal (a
/// token of 18 decimals, of 6, a cap of a million), which neither a power of two nor a random
/// word lands on, and an amount a caller can move is near what it holds: of the 78 powers a
/// word holds, three are an ether's scale. 0 when `max` is.
pub fn round(rng: &mut Rng, max: U256, near: U256) -> U256 {
    let ten = U256::from(10u8);
    let mut powers = 0;
    let mut power = U256::from(1u8);
    while power <= max {
        powers += 1;
        let Some(next) = power.checked_mul(ten) else {
            break;
        };
        power = next;
    }
    if powers == 0 {
        return U256::ZERO;
    }
    let scale = near.min(max).checked_log10().unwrap_or(0);
    let k = if !near.is_zero() && rng.one_in(2) {
        scale.saturating_sub(rng.below(4))
    } else {
        rng.below(powers)
    };
    let power = ten.pow(U256::from(k));
    let digit = U256::from(1 + rng.below(9));
    power
        .checked_mul(digit)
        .filter(|amount| *amount <= max)
        .unwrap_or(power)
}

/// One of `words` (sorted) from `least` to `most`, each as likely, if any is: the dictionary
/// arm of a `msg.value` or a wait, as Echidna draws both from its dictionary
/// (`Transaction.hs:228-250`).
pub fn word_within(words: &[U256], least: U256, most: U256, rng: &mut Rng) -> Option<U256> {
    let from = words.partition_point(|&word| word < least);
    let to = words.partition_point(|&word| word <= most);
    let span = to.checked_sub(from).filter(|&span| span > 0)?;
    words.get(from + rng.below(span)).copied()
}

/// The `uintN` leaves of `args`, in order, structs and arrays included.
pub fn uint_leaves(args: &[ArgValue<U256>]) -> Vec<U256> {
    fn collect(value: &ArgValue<U256>, out: &mut Vec<U256>) {
        match value {
            ArgValue::Scalar(Scalar::Uint(_), word) => out.push(*word),
            ArgValue::Scalar(
                Scalar::Int(_) | Scalar::Address | Scalar::Bool | Scalar::FixedBytes(_),
                _,
            )
            | ArgValue::Bytes { .. } => {}
            ArgValue::Array { items, .. } | ArgValue::Tuple(items) => {
                for item in items {
                    collect(item, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    for arg in args {
        collect(arg, &mut out);
    }
    out
}

/// The arguments of a call taking `inputs`, named `names` (`arg0`, `arg1` and so on where a
/// name is missing or empty, as the symbolic engine names them) for the domain's lengths by
/// path.
pub fn draw_call(
    inputs: &[Type],
    names: &[String],
    domain: &Domain,
    rng: &mut Rng,
) -> Vec<ArgValue<U256>> {
    let mut place = Place {
        domain,
        path: Some(String::new()),
        positional: 0,
    };
    inputs
        .iter()
        .enumerate()
        .map(|(index, ty)| {
            let name = match names.get(index) {
                Some(name) if !name.is_empty() => name.clone(),
                Some(_) | None => format!("arg{index}"),
            };
            let before = place.enter(&name);
            let arg = draw_at(ty, &mut place, rng);
            place.leave(before);
            arg
        })
        .collect()
}

/// The calldata of a call to `selector` with `args`.
pub fn calldata(selector: [u8; 4], args: &[ArgValue<U256>]) -> Vec<u8> {
    let mut data = selector.to_vec();
    data.extend(abi::encode(args));
    data
}

/// `data` as `bytes` chunks: 32 bytes each, the last maybe shorter.
/// `data` as the chunks of a `bytes` value: 32 bytes each, the last what is left.
pub fn chunks(data: &[u8]) -> Vec<(U256, usize)> {
    data.chunks(32)
        .map(|chunk| (U256::from_be_slice(chunk), chunk.len()))
        .collect()
}

/// The bytes of `bytes` chunks.
fn data(chunks: &[(U256, usize)]) -> Vec<u8> {
    chunks
        .iter()
        .flat_map(|&(value, size)| {
            value
                .to_be_bytes::<32>()
                .get(32 - size..)
                .unwrap_or_default()
                .to_vec()
        })
        .collect()
}

/// The largest value of `scalar`, as a leaf: all its bits set.
pub fn mask(scalar: Scalar) -> U256 {
    scalar.width().mask()
}

/// A leaf of `scalar`: an edge of its range, a small number, a power of two, for a `uintN`
/// an amount ([`amount`]), or any value, always within its width. For `intN` the powers of
/// two include the minimum, so the edges leave it out.
fn draw_scalar(scalar: Scalar, domain: &Domain, rng: &mut Rng) -> U256 {
    let mask = mask(scalar);
    let bits = usize::from(scalar.width().bits());
    let learned = match scalar {
        Scalar::FixedBytes(size) => usize::from(size)
            .checked_sub(1)
            .and_then(|at| domain.fixed.get(at))
            .map_or(&[][..], Vec::as_slice),
        Scalar::Uint(_) | Scalar::Int(_) | Scalar::Address | Scalar::Bool => &[],
    };
    if (!domain.words.is_empty() || !learned.is_empty()) && rng.one_in(3) {
        if !learned.is_empty() && (domain.words.is_empty() || rng.one_in(2)) {
            return pick(rng, learned);
        }
        if let Some(word) = fitting_word(scalar, &domain.words, rng) {
            return word;
        }
    }
    if let Some(top) = domain.magnitudes
        && let Scalar::Uint(_) | Scalar::Int(_) = scalar
        && rng.one_in(2)
    {
        return magnitude(scalar, top, rng);
    }
    match scalar {
        Scalar::Bool => U256::from(rng.next_u64() & 1),
        Scalar::Address => domain.address(rng),
        // An amount at a scale of its own would only thin out magnitudes, which share one.
        Scalar::Uint(_) => match rng.below(if domain.magnitudes.is_none() { 6 } else { 5 }) {
            0 => pick(
                rng,
                &[U256::ZERO, U256::from(1u8), mask, mask - U256::from(1u8)],
            ),
            1 => U256::from(rng.next_u64() % 1000) & mask,
            2 => U256::from(1u8) << rng.below(bits),
            3 if domain.magnitudes.is_none() => amount(mask, domain, rng),
            _ => rng.word() & mask,
        },
        Scalar::FixedBytes(_) => match rng.below(5) {
            0 => pick(
                rng,
                &[U256::ZERO, U256::from(1u8), mask, mask - U256::from(1u8)],
            ),
            1 => U256::from(rng.next_u64() % 1000) & mask,
            2 => U256::from(1u8) << rng.below(bits),
            _ => rng.word() & mask,
        },
        Scalar::Int(_) => {
            let max = mask >> 1;
            match rng.below(5) {
                0 => pick(rng, &[U256::ZERO, U256::from(1u8), mask, max]),
                1 => {
                    let small = U256::from(rng.next_u64() % 1000);
                    if rng.one_in(2) {
                        small & mask
                    } else {
                        U256::ZERO.wrapping_sub(small) & mask
                    }
                }
                2 => U256::from(1u8) << rng.below(bits),
                _ => rng.word() & mask,
            }
        }
    }
}

/// An amount no more than `mask`: half the time a cut of what the sender holds
/// ([`Domain::holdings`]) if one fits, else a round amount ([`round`]) near the most it
/// holds.
fn amount(mask: U256, domain: &Domain, rng: &mut Rng) -> U256 {
    let fits = domain.holdings.partition_point(|&cut| cut <= mask);
    if fits > 0 && rng.one_in(2) {
        return pick(rng, domain.holdings.get(..fits).unwrap_or_default());
    }
    let most = domain.holdings.last().copied().unwrap_or_default();
    round(rng, mask, most)
}

/// A digit from 1 to 9 times a power of ten up to `10^top`, each such power that fits
/// `scalar` as likely, at most its largest value; for `intN` either sign. Any other scalar
/// draws 0.
pub fn magnitude(scalar: Scalar, top: usize, rng: &mut Rng) -> U256 {
    let ten = U256::from(10u8);
    let (most, signed) = match scalar {
        Scalar::Uint(_) => (mask(scalar), false),
        Scalar::Int(_) => (mask(scalar) >> 1usize, true),
        Scalar::Bool | Scalar::Address | Scalar::FixedBytes(_) => return U256::ZERO,
    };
    let digit = U256::from(1 + rng.below(9));
    let mut powers = 0;
    let mut power = U256::from(1u8);
    while powers < top && power <= most / ten {
        power *= ten;
        powers += 1;
    }
    let value = digit
        .saturating_mul(ten.pow(U256::from(rng.below(powers + 1))))
        .min(most);
    if signed && rng.one_in(2) {
        U256::ZERO.wrapping_sub(value) & mask(scalar)
    } else {
        value
    }
}

/// One of `words` (sorted) that fits `scalar`, as its leaf, if any does: those up to its
/// mask for `uintN` and `bytesN` (a `bytesN` constant is pushed as its low bytes), and for
/// `intN` also the negative ones its width holds.
fn fitting_word(scalar: Scalar, words: &[U256], rng: &mut Rng) -> Option<U256> {
    let mask = mask(scalar);
    match scalar {
        Scalar::Bool | Scalar::Address => None,
        Scalar::Uint(_) | Scalar::FixedBytes(_) => {
            let fits = words.partition_point(|&word| word <= mask);
            words.get(rng.below(fits)).copied().filter(|_| fits > 0)
        }
        Scalar::Int(_) => {
            let max: U256 = mask >> 1usize;
            let positive = words.partition_point(|&word| word <= max);
            let negative = words.len() - words.partition_point(|&word| word < !max);
            let at = rng.below(positive + negative);
            let word = if at < positive {
                words.get(at)
            } else {
                words.get(words.len() - negative + (at - positive))
            };
            word.copied()
                .filter(|_| positive + negative > 0)
                .map(|word| word & mask)
        }
    }
}

/// One of `choices`, each as likely.
fn pick(rng: &mut Rng, choices: &[U256]) -> U256 {
    choices
        .get(rng.below(choices.len()))
        .copied()
        .unwrap_or_default()
}

/// A small change to the leaf `value` of `scalar`, within its width.
fn tweak_scalar(scalar: Scalar, value: U256, domain: &Domain, rng: &mut Rng) -> U256 {
    let mask = mask(scalar);
    match scalar {
        Scalar::Bool => value ^ U256::from(1u8),
        Scalar::Address => domain.address(rng),
        Scalar::Uint(_) | Scalar::Int(_) | Scalar::FixedBytes(_) => match rng.below(4) {
            0 => value.wrapping_add(U256::from(1 + rng.next_u64() % 16)) & mask,
            1 => value.wrapping_sub(U256::from(1 + rng.next_u64() % 16)) & mask,
            // A power of two added or taken away, not a bit flipped: a flip moves a value only
            // one way at each bit, so a climb by branch distance stalls below a target when
            // the value's low bits are all set and its first clear bit overshoots. Unsigned, it
            // stops at 0 and the type's largest value: wrapping turned small amounts into ones
            // near the largest, new magnitudes the campaign kept, whose calls ran long paths
            // (a seed-1 superform round lost 11% of its calls to them).
            2 => {
                let step = U256::from(1u8) << rng.below(usize::from(scalar.width().bits()));
                match (scalar, rng.one_in(2)) {
                    (Scalar::Int(_), true) => value.wrapping_add(step) & mask,
                    (Scalar::Int(_), false) => value.wrapping_sub(step) & mask,
                    (Scalar::Uint(_) | Scalar::FixedBytes(_), true) => {
                        value.saturating_add(step).min(mask)
                    }
                    (Scalar::Uint(_) | Scalar::FixedBytes(_), false) => value.saturating_sub(step),
                    (Scalar::Bool | Scalar::Address, _) => value,
                }
            }
            _ => draw_scalar(scalar, domain, rng),
        },
    }
}

/// The element type of an array type, and the member types of a tuple type.
fn children(ty: &Type) -> (Option<&Type>, Vec<&Type>) {
    match ty {
        Type::Array { element, .. } => (Some(element), Vec::new()),
        Type::Tuple(members) => (None, members.iter().map(|(_, ty)| ty).collect()),
        Type::Scalar(_) | Type::Bytes { .. } => (None, Vec::new()),
    }
}

/// `value`, of type `ty`, with one small change somewhere in it: a leaf tweaked or redrawn,
/// a dynamic array grown or shrunk by one item, or `bytes` resized, redrawn or one of
/// its bytes changed. It stays a value of `ty`.
pub fn mutate(value: &mut ArgValue<U256>, ty: &Type, domain: &Domain, rng: &mut Rng) {
    let (element, members) = children(ty);
    match value {
        ArgValue::Scalar(scalar, leaf) => *leaf = tweak_scalar(*scalar, *leaf, domain, rng),
        ArgValue::Bytes {
            text,
            chunks: parts,
        } => {
            let mut bytes = data(parts);
            match rng.below(3) {
                0 if !bytes.is_empty() => {
                    let at = rng.below(bytes.len());
                    let byte = rng.next_u64().to_le_bytes()[0];
                    if let Some(old) = bytes.get_mut(at) {
                        *old = if *text { b' ' + byte % 95 } else { byte };
                    }
                }
                1 => {
                    let len = Domain::length(rng, &domain.bytes_lengths, MAX_BYTES);
                    let fill = if *text { b'a' } else { 0 };
                    bytes.resize(len, fill);
                }
                _ => {
                    if let ArgValue::Bytes { chunks: fresh, .. } = draw(ty, domain, rng) {
                        bytes = data(&fresh);
                    }
                }
            }
            *parts = chunks(&bytes);
        }
        ArgValue::Array { dynamic, items } => {
            let Some(element) = element else { return };
            if *dynamic && (items.is_empty() || rng.one_in(4)) {
                if !items.is_empty() && (items.len() >= MAX_ARRAY || rng.one_in(2)) {
                    items.remove(rng.below(items.len()));
                } else {
                    let at = rng.below(items.len() + 1);
                    items.insert(at, draw(element, domain, rng));
                }
            } else {
                let at = rng.below(items.len());
                if let Some(item) = items.get_mut(at) {
                    mutate(item, element, domain, rng);
                }
            }
        }
        ArgValue::Tuple(items) => {
            let at = rng.below(items.len());
            if let (Some(item), Some(ty)) = (items.get_mut(at), members.get(at)) {
                mutate(item, ty, domain, rng);
            }
        }
    }
}

/// One change to one argument of a call, as `mutate` makes it.
pub fn mutate_call(args: &mut [ArgValue<U256>], inputs: &[Type], domain: &Domain, rng: &mut Rng) {
    let at = rng.below(args.len());
    if let (Some(arg), Some(ty)) = (args.get_mut(at), inputs.get(at)) {
        mutate(arg, ty, domain, rng);
    }
}

/// Values one step simpler than `value`, simplest first: a dynamic array emptied or one
/// item shorter, `bytes` emptied or halved, a leaf zeroed, made 1 unless it is 0 (the least
/// odd value, which halving can step over) or halved toward zero (an address becomes the
/// domain's first), or one part simplified. Each is still of `value`'s type, and none
/// equals `value`.
pub fn shrinks(value: &ArgValue<U256>, domain: &Domain) -> Vec<ArgValue<U256>> {
    let mut out = Vec::new();
    match value {
        ArgValue::Scalar(scalar, leaf) => {
            let first = domain.addresses.first().copied().unwrap_or_default();
            // 0 stays simplest: offering it 1 would cycle.
            let one = if leaf.is_zero() {
                U256::ZERO
            } else {
                U256::ONE
            };
            let candidates = match scalar {
                Scalar::Address => vec![U256::from_be_slice(first.as_slice())],
                Scalar::Bool | Scalar::Uint(_) | Scalar::FixedBytes(_) => {
                    vec![U256::ZERO, one, *leaf >> 1]
                }
                Scalar::Int(_) => {
                    let mask = mask(*scalar);
                    let negative = leaf.bit(usize::from(scalar.width().bits()) - 1);
                    let half = if negative {
                        // Toward zero: -(|v| / 2).
                        let magnitude = (mask - *leaf) + U256::from(1u8);
                        U256::ZERO.wrapping_sub(magnitude >> 1) & mask
                    } else {
                        *leaf >> 1
                    };
                    vec![U256::ZERO, one, half]
                }
            };
            let mut seen = vec![*leaf];
            for candidate in candidates {
                if !seen.contains(&candidate) {
                    seen.push(candidate);
                    out.push(ArgValue::Scalar(*scalar, candidate));
                }
            }
        }
        ArgValue::Bytes {
            text,
            chunks: parts,
        } => {
            let bytes = data(parts);
            if !bytes.is_empty() {
                out.push(ArgValue::Bytes {
                    text: *text,
                    chunks: Vec::new(),
                });
            }
            if bytes.len() > 1 {
                out.push(ArgValue::Bytes {
                    text: *text,
                    chunks: chunks(bytes.get(..bytes.len() / 2).unwrap_or_default()),
                });
            }
        }
        ArgValue::Array { dynamic, items } => {
            if *dynamic {
                if items.len() > 1 {
                    out.push(ArgValue::Array {
                        dynamic: true,
                        items: Vec::new(),
                    });
                }
                for at in 0..items.len() {
                    let mut fewer = items.clone();
                    fewer.remove(at);
                    out.push(ArgValue::Array {
                        dynamic: true,
                        items: fewer,
                    });
                }
            }
            for simpler in shrink_parts(items, domain) {
                out.push(ArgValue::Array {
                    dynamic: *dynamic,
                    items: simpler,
                });
            }
        }
        ArgValue::Tuple(items) => out.extend(shrink_parts(items, domain).map(ArgValue::Tuple)),
    }
    out
}

/// `items` with one of them one step simpler, for each item and each of its shrinks.
fn shrink_parts(
    items: &[ArgValue<U256>],
    domain: &Domain,
) -> impl Iterator<Item = Vec<ArgValue<U256>>> {
    let mut out = Vec::new();
    for (at, item) in items.iter().enumerate() {
        for simpler in shrinks(item, domain) {
            let mut changed = items.to_vec();
            if let Some(slot) = changed.get_mut(at) {
                *slot = simpler;
            }
            out.push(changed);
        }
    }
    out.into_iter()
}

/// Calls one step simpler than `args`: one argument replaced by one of its `shrinks`.
pub fn shrink_call(args: &[ArgValue<U256>], domain: &Domain) -> Vec<Vec<ArgValue<U256>>> {
    shrink_parts(args, domain).collect()
}

/// For each leaf of `args`, in the order `ArgValue::map` visits them, the index of its
/// word in the encoding (the selector not counted): the word a hint for that leaf
/// replaces.
pub fn leaf_words(args: &[ArgValue<U256>]) -> Vec<usize> {
    let mut count = 0;
    let numbered: Vec<ArgValue<usize>> = args
        .iter()
        .map(|arg| {
            arg.map(&mut |_| {
                count += 1;
                count - 1
            })
        })
        .collect();
    let mut out = vec![0; count];
    for (at, word) in abi::sequence(&numbered).iter().enumerate() {
        match *word {
            Word::Scalar(_, leaf) | Word::Chunk(leaf, _) => {
                if let Some(slot) = out.get_mut(leaf) {
                    *slot = at;
                }
            }
            Word::Concrete(_) => {}
        }
    }
    out
}

/// `args` with leaf number `leaf` (as `leaf_words` numbers them) set to `value`, cut to
/// the leaf's width, so a hint keeps the call canonical.
pub fn set_leaf(args: &[ArgValue<U256>], leaf: usize, value: U256) -> Vec<ArgValue<U256>> {
    let mut count = 0;
    args.iter()
        .map(|arg| {
            let mut at = 0;
            let mut cut = Vec::new();
            collect_masks(arg, &mut cut);
            arg.map(&mut |old| {
                let this = count;
                let mask = cut.get(at).copied().unwrap_or(U256::MAX);
                count += 1;
                at += 1;
                if this == leaf { value & mask } else { old }
            })
        })
        .collect()
}

/// Each leaf of `args`, numbered as [`leaf_words`] numbers them, with its scalar type: `None` for
/// a chunk of `bytes`.
pub fn leaves(args: &[ArgValue<U256>]) -> Vec<(Option<Scalar>, U256)> {
    fn collect(value: &ArgValue<U256>, out: &mut Vec<(Option<Scalar>, U256)>) {
        match value {
            ArgValue::Scalar(scalar, leaf) => out.push((Some(*scalar), *leaf)),
            ArgValue::Bytes { chunks: parts, .. } => {
                out.extend(parts.iter().map(|&(leaf, _)| (None, leaf)));
            }
            ArgValue::Array { items, .. } | ArgValue::Tuple(items) => {
                for item in items {
                    collect(item, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    for arg in args {
        collect(arg, &mut out);
    }
    out
}

/// The mask of each leaf of `value`, in `map` order: its type's for a scalar, a chunk's
/// size for `bytes`.
fn collect_masks(value: &ArgValue<U256>, out: &mut Vec<U256>) {
    match value {
        ArgValue::Scalar(scalar, _) => out.push(mask(*scalar)),
        ArgValue::Bytes { chunks: parts, .. } => {
            out.extend(parts.iter().map(|&(_, size)| abi::byte_width(size).mask()));
        }
        ArgValue::Array { items, .. } | ArgValue::Tuple(items) => {
            for item in items {
                collect_masks(item, out);
            }
        }
    }
}
