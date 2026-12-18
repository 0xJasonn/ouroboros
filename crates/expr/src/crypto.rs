//! secp256k1 as forge 1.8.5 computes `vm.addr` and `vm.sign` (k256 with RFC 6979 nonces,
//! as alloy's signer does), and as the `ecrecover` precompile recovers a signer.

use alloy_primitives::{Address, U256, keccak256, uint};
use k256::ecdsa::{RecoveryId, Signature, SigningKey, VerifyingKey};

/// The order of secp256k1's group: valid private keys and signature scalars are below it.
pub const SECP256K1_ORDER: U256 =
    uint!(0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141_U256);

/// A signature as `vm.sign` returns it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed {
    /// 27 or 28.
    pub v: U256,
    pub r: U256,
    /// At most half the order: k256 normalizes it, as forge's signer returns it.
    pub s: U256,
}

fn signing_key(key: U256) -> Option<SigningKey> {
    if key.is_zero() || key >= SECP256K1_ORDER {
        return None;
    }
    SigningKey::from_bytes(&key.to_be_bytes::<32>().into()).ok()
}

fn address_of(key: &VerifyingKey) -> U256 {
    let point = key.to_encoded_point(false);
    let hash = keccak256(point.as_bytes().get(1..).unwrap_or_default());
    U256::from_be_slice(hash.get(12..).unwrap_or_default())
}

/// The address of private key `key`, or `None` if it isn't one: zero or not below the
/// order.
pub fn address(key: U256) -> Option<U256> {
    signing_key(key).map(|key| address_of(key.verifying_key()))
}

/// `key`'s signature of `digest`, or `None` if `key` isn't a private key.
pub fn sign(key: U256, digest: U256) -> Option<Signed> {
    let (signature, recovery) = signing_key(key)?
        .sign_prehash_recoverable(&digest.to_be_bytes::<32>())
        .ok()?;
    let (r, s) = signature.split_bytes();
    Some(Signed {
        v: U256::from(27 + recovery.to_byte()),
        r: U256::from_be_slice(&r),
        s: U256::from_be_slice(&s),
    })
}

/// What `ecrecover` returns for these words: the signer's address, or zero for an invalid
/// signature, where the precompile returns no data. Like the precompile, it takes a high
/// `s`, recovering as from its low form with the other parity.
pub fn recover(digest: U256, v: U256, r: U256, s: U256) -> U256 {
    let mut parity: u8 = if v == U256::from(27u8) {
        0
    } else if v == U256::from(28u8) {
        1
    } else {
        return U256::ZERO;
    };
    let mut bytes = [0u8; 64];
    let (high, low) = bytes.split_at_mut(32);
    high.copy_from_slice(&r.to_be_bytes::<32>());
    low.copy_from_slice(&s.to_be_bytes::<32>());
    let Ok(mut signature) = Signature::from_slice(&bytes) else {
        return U256::ZERO;
    };
    if let Some(low) = signature.normalize_s() {
        signature = low;
        parity ^= 1;
    }
    let Some(recovery) = RecoveryId::from_byte(parity) else {
        return U256::ZERO;
    };
    VerifyingKey::recover_from_prehash(&digest.to_be_bytes::<32>(), &signature, recovery)
        .map_or(U256::ZERO, |key| address_of(&key))
}

/// The digest an EIP-7702 authorization signs: `keccak256(0x05 || rlp([chain_id, address,
/// nonce]))`, as alloy's `Authorization::signature_hash`.
pub fn delegation_digest(chain_id: U256, implementation: Address, nonce: u64) -> U256 {
    let mut fields = Vec::with_capacity(64);
    rlp_string(&mut fields, minimal(&chain_id.to_be_bytes::<32>()));
    rlp_string(&mut fields, implementation.as_slice());
    rlp_string(&mut fields, minimal(&nonce.to_be_bytes()));
    // At most 33 + 21 + 9 bytes: a list header of one byte or, past 55, two.
    let mut data = vec![0x05];
    let length = u8::try_from(fields.len()).unwrap_or(u8::MAX);
    if length < 56 {
        data.push(0xc0 + length);
    } else {
        data.extend([0xf8, length]);
    }
    data.extend(fields);
    U256::from_be_bytes(keccak256(&data).0)
}

/// A big-endian integer without its leading zeros, as RLP encodes one.
fn minimal(bytes: &[u8]) -> &[u8] {
    let start = bytes
        .iter()
        .position(|&byte| byte != 0)
        .unwrap_or(bytes.len());
    bytes.get(start..).unwrap_or_default()
}

/// Appends `bytes`, at most 55 of them, as an RLP string.
fn rlp_string(out: &mut Vec<u8>, bytes: &[u8]) {
    match bytes {
        [byte] if *byte < 0x80 => out.push(*byte),
        _ => {
            out.push(0x80 + u8::try_from(bytes.len()).unwrap_or(u8::MAX));
            out.extend_from_slice(bytes);
        }
    }
}

/// Who signed an EIP-7702 authorization of `digest`, as alloy's `recover_authority`: a
/// parity past 1 and an `s` past half the order are refused, with alloy's messages.
pub fn delegation_authority(digest: U256, y_parity: u8, r: U256, s: U256) -> Result<U256, String> {
    if y_parity > 1 {
        return Err(format!("invalid parity: {y_parity}"));
    }
    if s > SECP256K1_ORDER >> 1 {
        return Err(format!("invalid signature `s` value: {s}"));
    }
    match recover(digest, U256::from(27 + y_parity), r, s) {
        // k256's error, for scalars out of range or no point.
        authority if authority.is_zero() => Err(String::from("signature error")),
        authority => Ok(authority),
    }
}
