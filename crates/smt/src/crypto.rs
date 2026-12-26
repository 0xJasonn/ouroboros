//! What final queries assume about `vm.addr`, `vm.sign` and `ecrecover`, which they leave
//! uninterpreted. A counterexample is still replayed with real secp256k1, so a wrong
//! assumption shows up as a mismatch, never as a false FAIL. A PASS relies on these with
//! nothing to check it:
//!
//! - Distinct private keys have distinct addresses, and a signature's `r` determines its
//!   key and digest: equal ones need a collision in Keccak-256's low 160 bits, or in
//!   RFC 6979's nonces.
//! - No signature recovers to the zero address, which `ecrecover` returns for an invalid
//!   one.
//! - No signature recovers to a constant address of the query unless the run has one of
//!   that signer's, whatever it signed, or a symbolic key signed: any other is a forgery. A
//!   symbolic address stays free, since its owner may have signed. A signature published
//!   outside the run, such as a permit on a forked chain, is taken as none, so a verdict
//!   that rests on this says so ([`ouroboros_expr::Signers::assume`]).
//!
//! The rest is exact: the ranges of `vm.sign`'s values, which signatures the precompile
//! rejects, and that a signature and its high-`s` twin recover to the signer.
//!
//! The other precompiles' assumptions are in `crate::precompile`, and come with these.

use alloy_primitives::U256;
use ouroboros_expr::crypto::{SECP256K1_ORDER, address};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Interpretation, Node, Sort, SortError, Width};

/// The bits a word has above an address.
const EXTENSION: u16 = Width::WORD.bits() - Width::ADDRESS.bits();

/// A signature in the query: `vm.sign(key, digest)`'s `v`, `r` and `s`.
struct Signature {
    key: ExprId,
    digest: ExprId,
    v: ExprId,
    r: ExprId,
    s: ExprId,
}

/// The assumptions about every `vm.addr`, `vm.sign`, `ecrecover` and other precompile in
/// `query`, as one Bool:
///
/// - `vm.addr` is injective, through an inverse function: `vm_addr_inv(vm.addr(k)) = k`
///   for each address in the query and each signer's, including those of concrete keys, so
///   a symbolic key with a concrete key's address is that key. No address is zero.
/// - `vm.sign`'s `v` is 27 or 28, `r` is in `[1, n)` and `s` in `[1, n/2]`, the low form
///   k256 returns (forge signs with it).
/// - A signature's `r` determines its key and digest, through two inverse functions.
/// - `ecrecover` is zero for what the precompile rejects: `v` not 27 or 28, `r` or `s`
///   zero or not below `n`.
/// - `ecrecover` of a signature in the query, or of its twin `(55 - v, r, n - s)`, with
///   the digest it signed, is the address of its key.
/// - `ecrecover` is no nonzero constant address in the query but one the run has a
///   signature of ([`ouroboros_expr::Signers::may_be`]).
pub fn crypto_axioms(pool: &mut ExprPool, query: ExprId) -> Result<ExprId, SortError> {
    let mut addresses = Vec::new();
    let mut signed = Vec::new();
    let mut recovered = Vec::new();
    for term in pool.reachable(query) {
        if let Node::Apply { fun, args } = pool.node(term) {
            let args = pool.args(*args).to_vec();
            match pool.fun(*fun).interpretation {
                Some(Interpretation::VmAddr) => {
                    if let Some(&key) = args.first() {
                        let address = pool.zero_extend(EXTENSION, term)?;
                        addresses.push((address, key));
                    }
                }
                Some(Interpretation::SignV | Interpretation::SignR | Interpretation::SignS) => {
                    signed.push(args);
                }
                Some(Interpretation::EcRecover) => recovered.push((term, args)),
                Some(Interpretation::Keccak | Interpretation::Precompile { .. }) | None => {}
            }
        } else if let Some((value, width)) = pool.literal(term)
            && width == Width::WORD
        {
            if let Some(key) = pool.vm_addr_key(value) {
                addresses.push((term, pool.word(key)));
            }
            if let Some(signing) = pool.signing(value) {
                signed.push(vec![pool.word(signing.key), pool.word(signing.digest)]);
            }
        }
    }
    signed.sort_unstable();
    signed.dedup();
    let word = Sort::BitVec(Width::WORD);
    let n = pool.word(SECP256K1_ORDER);
    let mut axioms = crate::precompile::precompile_axioms(pool, query)?;
    let mut assume = |pool: &mut ExprPool, axiom: ExprId| -> Result<(), SortError> {
        axioms = pool.and(axioms, axiom)?;
        Ok(())
    };
    let key_inv = pool.declare_fun("vm_sign_inv_key", vec![word], word)?;
    let digest_inv = pool.declare_fun("vm_sign_inv_digest", vec![word], word)?;
    let mut signatures = Vec::new();
    for args in signed {
        let [Some(&key), Some(&digest)] = [args.first(), args.get(1)] else {
            continue;
        };
        let [v, r, s] = pool.vm_sign(key, digest)?;
        // A concrete signature's values are constants already, and in range.
        if pool.const_value(r).is_none() {
            let parity = parity(pool, v)?;
            let r_valid = scalar(pool, r, n)?;
            let half = pool.word(SECP256K1_ORDER >> 1usize);
            let above = pool.ult(half, s)?;
            let low = pool.not(above)?;
            let zero = pool.word(U256::ZERO);
            let s_zero = pool.eq(s, zero)?;
            let s_nonzero = pool.not(s_zero)?;
            for axiom in [parity, r_valid, low, s_nonzero] {
                assume(pool, axiom)?;
            }
        }
        for (inv, expected) in [(key_inv, key), (digest_inv, digest)] {
            let found = pool.apply(inv, &[r])?;
            let axiom = pool.eq(found, expected)?;
            assume(pool, axiom)?;
        }
        // The signer, whose address `ecrecover` gives, may appear nowhere else.
        addresses.push((pool.vm_addr(key)?, key));
        signatures.push(Signature {
            key,
            digest,
            v,
            r,
            s,
        });
    }
    let addr_inv = pool.declare_fun("vm_addr_inv", vec![word], word)?;
    let zero_word = pool.word(U256::ZERO);
    for (address, key) in addresses {
        let found = pool.apply(addr_inv, &[address])?;
        let axiom = pool.eq(found, key)?;
        assume(pool, axiom)?;
        let is_zero = pool.eq(address, zero_word)?;
        let nonzero = pool.not(is_zero)?;
        assume(pool, nonzero)?;
    }
    let zero = pool.bv_const(U256::ZERO, Width::ADDRESS)?;
    let fifty_five = pool.word(U256::from(55u8));
    // The addresses no signature of the run is known to give.
    let unsigned: Vec<U256> = if recovered.is_empty() {
        Vec::new()
    } else {
        crate::keccak::address_constants(pool, query)
            .into_iter()
            .filter(|&constant| !constant.is_zero() && !pool.signers().may_be(constant))
            .collect()
    };
    if !unsigned.is_empty() {
        pool.signers_mut().assume();
    }
    for (term, args) in recovered {
        let [Some(&digest), Some(&v), Some(&r), Some(&s)] =
            [args.first(), args.get(1), args.get(2), args.get(3)]
        else {
            continue;
        };
        let valid = [parity(pool, v)?, scalar(pool, r, n)?, scalar(pool, s, n)?];
        let mut all = pool.bool_const(true);
        for part in valid {
            all = pool.and(all, part)?;
        }
        let is_zero = pool.eq(term, zero)?;
        let axiom = pool.or(all, is_zero)?;
        assume(pool, axiom)?;
        let recovered_word = pool.zero_extend(EXTENSION, term)?;
        for signature in &signatures {
            let signer = match pool.const_value(signature.key) {
                Some(key) => pool.word(address(key).unwrap_or_default()),
                None => pool.vm_addr(signature.key)?,
            };
            let gives = pool.eq(recovered_word, signer)?;
            let twin_v = pool.bin(BinOp::Sub, fifty_five, signature.v)?;
            let twin_s = pool.bin(BinOp::Sub, n, signature.s)?;
            for (expected_v, expected_s) in [(signature.v, signature.s), (twin_v, twin_s)] {
                let mut same = pool.eq(digest, signature.digest)?;
                for (a, b) in [(v, expected_v), (r, signature.r), (s, expected_s)] {
                    let equal = pool.eq(a, b)?;
                    same = pool.and(same, equal)?;
                }
                let differs = pool.not(same)?;
                let axiom = pool.or(differs, gives)?;
                assume(pool, axiom)?;
            }
        }
        for &constant in &unsigned {
            let constant = pool.word(constant);
            let same = pool.eq(recovered_word, constant)?;
            let axiom = pool.not(same)?;
            assume(pool, axiom)?;
        }
    }
    Ok(axioms)
}

/// `v` is 27 or 28.
fn parity(pool: &mut ExprPool, v: ExprId) -> Result<ExprId, SortError> {
    let [low, high] = [27u8, 28].map(|value| pool.word(U256::from(value)));
    let is_low = pool.eq(v, low)?;
    let is_high = pool.eq(v, high)?;
    pool.or(is_low, is_high)
}

/// `x` is in `[1, n)`.
fn scalar(pool: &mut ExprPool, x: ExprId, n: ExprId) -> Result<ExprId, SortError> {
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(x, zero)?;
    let nonzero = pool.not(is_zero)?;
    let below = pool.ult(x, n)?;
    pool.and(nonzero, below)
}
