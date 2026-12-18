//! secp256k1 against what forge 1.8.5 returns, and recovery against the precompile's rules.

use alloy_primitives::{Address, U256, address as addr, keccak256, uint};
use ouroboros_expr::crypto::{
    SECP256K1_ORDER, Signed, address, delegation_authority, delegation_digest, recover, sign,
};

/// forge 1.8.5's `vm.addr(0x42)`.
const ADDR_0X42: U256 = uint!(0x6f4c950442e1af093bcff730381e63ae9171b87a_U256);

fn digest() -> U256 {
    U256::from_be_bytes(keccak256("digest").0)
}

/// forge 1.8.5's `vm.sign(0x42, keccak256("digest"))`.
fn forge_signature() -> Signed {
    Signed {
        v: U256::from(27u8),
        r: uint!(0x8648cb3e183f72da94b34d3e4e846374224afe9bb87d4ca71d07d70e34505fb9_U256),
        s: uint!(0x3ee8bc08cb872da62a838fef0911f71009d0f9ee2cc2632f20024472b50222a9_U256),
    }
}

#[test]
fn addresses_and_signatures_match_forges() {
    assert_eq!(
        address(U256::from(1u8)),
        Some(uint!(0x7e5f4552091a69125d5dfcb7b8c2659029395bdf_U256))
    );
    assert_eq!(address(U256::from(0x42u8)), Some(ADDR_0X42));
    assert_eq!(sign(U256::from(0x42u8), digest()), Some(forge_signature()));
}

#[test]
fn keys_outside_one_to_the_order_are_not_keys() {
    for key in [U256::ZERO, SECP256K1_ORDER, U256::MAX] {
        assert_eq!(address(key), None);
        assert_eq!(sign(key, digest()), None);
    }
    assert!(address(SECP256K1_ORDER - U256::from(1u8)).is_some());
}

#[test]
fn recovery_takes_both_forms_of_a_signature() {
    let Signed { v, r, s } = forge_signature();
    assert_eq!(recover(digest(), v, r, s), ADDR_0X42);
    // The high-s twin, with the other parity: the precompile accepts it too.
    let other = U256::from(55u8) - v;
    assert_eq!(recover(digest(), other, r, SECP256K1_ORDER - s), ADDR_0X42);
    assert_ne!(recover(digest(), other, r, s), ADDR_0X42);
}

#[test]
fn invalid_signatures_recover_to_zero() {
    let Signed { v, r, s } = forge_signature();
    let n = SECP256K1_ORDER;
    for (v, r, s) in [
        (U256::from(26u8), r, s),
        (U256::from(29u8), r, s),
        (v + (U256::from(1u8) << 8), r, s),
        (v, U256::ZERO, s),
        (v, n, s),
        (v, r, U256::ZERO),
        (v, r, n),
    ] {
        assert_eq!(recover(digest(), v, r, s), U256::ZERO, "{v} {r} {s}");
    }
}

const IMPLEMENTATION: Address = addr!("0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f");

/// forge's test key for alice, and her address.
const ALICE_KEY: U256 =
    uint!(0x59c6995e998f97a5a0044966f0945389dc9e86dae88c7a8412f4603b6b78690d_U256);
const ALICE: U256 = uint!(0x70997970C51812dc3A010C7d01b50e0d17dc79C8_U256);

#[test]
fn a_delegation_digest_is_the_hash_of_its_rlp_after_0x05() {
    // `cast keccak 0x05$(cast to-rlp '[chain_id, address, nonce]')`: a short list, a list of
    // cross-chain zeros, and the longest one, whose length needs a byte of its own.
    for (chain_id, nonce, digest) in [
        (
            U256::from(31_337u16),
            0,
            uint!(0x632b743ac39b8d98887b5c0a7cc920ba37a9bec4ecda0dbd11c6457e335cfb6e_U256),
        ),
        (
            U256::ZERO,
            11,
            uint!(0x8ea173183554192dfc0f6733f828b2f4767d36536188e12121b645ada8731800_U256),
        ),
        (
            U256::MAX,
            u64::MAX,
            uint!(0x0eec83a50197cb24d3d64d387f6e853c5f3f4529e21f25c31b04f793a1e6f04e_U256),
        ),
    ] {
        assert_eq!(
            delegation_digest(chain_id, IMPLEMENTATION, nonce),
            digest,
            "{chain_id} {nonce}"
        );
    }
}

#[test]
fn a_delegation_recovers_its_signer_and_refuses_as_alloy_does() {
    let digest = delegation_digest(U256::from(31_337u16), IMPLEMENTATION, 0);
    // `cast wallet sign --no-hash` with alice's key.
    let r = uint!(0x0d165ce0a44e7872146f8306d4af5bc7d3ceacaf08760b388fa199544033ae18_U256);
    let s = uint!(0x25f25f810acc74c4246fa665d91368a5291bbbe5658d3784008e30c27def7f9d_U256);
    let signed = sign(ALICE_KEY, digest).unwrap();
    assert_eq!((signed.v, signed.r, signed.s), (U256::from(27u8), r, s));
    assert_eq!(delegation_authority(digest, 0, r, s), Ok(ALICE));
    // The other parity recovers someone else.
    assert!(delegation_authority(digest, 1, r, s).is_ok_and(|other| other != ALICE));
    assert_eq!(
        delegation_authority(digest, 2, r, s),
        Err(String::from("invalid parity: 2"))
    );
    let high = SECP256K1_ORDER - s;
    assert_eq!(
        delegation_authority(digest, 1, r, high),
        Err(format!("invalid signature `s` value: {high}"))
    );
    // Half the order is still low.
    let half = SECP256K1_ORDER >> 1;
    assert_ne!(
        delegation_authority(digest, 0, r, half),
        Err(format!("invalid signature `s` value: {half}"))
    );
    for (r, s) in [(U256::ZERO, s), (r, U256::ZERO), (SECP256K1_ORDER, s)] {
        assert_eq!(
            delegation_authority(digest, 0, r, s),
            Err(String::from("signature error"))
        );
    }
}
