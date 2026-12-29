// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

uint256 constant N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;

contract SignaturesTest is Cheats {
    function check_addr_is_a_function(uint256 key) public pure {
        assertEqAddr(vm.addr(key), vm.addr(key));
    }

    function check_distinct_keys_have_distinct_addresses(uint256 a, uint256 b) public pure {
        vm.assume(a != b);
        assert(vm.addr(a) != vm.addr(b));
    }

    /// Equal keys have equal addresses.
    function check_equal_keys_share_an_address(uint256 a, uint256 b) public pure {
        assert(vm.addr(a) != vm.addr(b));
    }

    /// Only key 7 has key 7's address.
    function check_a_concrete_key_is_found(uint256 key) public pure {
        assert(vm.addr(key) != vm.addr(7));
    }

    /// Reverts as forge does for keys that aren't keys.
    function check_invalid_keys_revert(uint256 key) public view {
        try vm.addr(key) returns (address) {}
        catch (bytes memory error) {
            bytes memory zero =
                abi.encodeWithSignature("CheatcodeError(string)", "vm.addr: private key cannot be 0");
            assert(keccak256(error) != keccak256(zero));
        }
    }

    function check_large_keys_revert(uint256 key) public view {
        vm.assume(key != 0);
        try vm.sign(key, bytes32(0)) returns (uint8, bytes32, bytes32) {}
        catch (bytes memory error) {
            bytes memory order = abi.encodeWithSignature(
                "CheatcodeError(string)",
                "vm.sign: private key must be less than the Secp256k1 curve order (115792089237316195423570985008687907852837564279074904382605163141518161494337)"
            );
            assert(keccak256(error) != keccak256(order));
        }
    }

    function check_signatures_recover_to_the_signer(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        assert(ecrecover(digest, v, r, s) == vm.addr(key));
    }

    /// With no `vm.addr` in the test: the signers' addresses still differ, and neither is
    /// zero, which `ecrecover` returns for an invalid signature.
    function check_distinct_signers_recover_to_distinct_addresses(uint256 a, uint256 b, bytes32 digest)
        public
        pure
    {
        vm.assume(a != b);
        (uint8 v1, bytes32 r1, bytes32 s1) = vm.sign(a, digest);
        (uint8 v2, bytes32 r2, bytes32 s2) = vm.sign(b, digest);
        assert(ecrecover(digest, v1, r1, s1) != ecrecover(digest, v2, r2, s2));
    }

    /// A signature `vm.sign` made never takes the precompile's invalid side.
    function check_a_signature_always_recovers(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        assert(ecrecover(digest, v, r, s) != address(0));
    }

    /// The high-s twin recovers too: the precompile doesn't require a low s.
    function check_the_twin_recovers_to_the_signer(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        assert(ecrecover(digest, 55 - v, r, bytes32(N - uint256(s))) == vm.addr(key));
    }

    /// Holds, assuming what the verdict names: nobody signed for this address, so a signature for it is a forgery.
    function check_no_signature_is_forged(bytes32 digest, uint8 v, bytes32 r, bytes32 s)
        public
        pure
    {
        assert(ecrecover(digest, v, r, s) != address(0xbeefbeef));
    }

    /// REVERT_ALL, only by the assumption the verdict names: a signature the address made elsewhere would pass.
    function check_a_call_that_needs_a_signature_reverts(bytes32 digest, uint8 v, bytes32 r, bytes32 s) public pure {
        require(ecrecover(digest, v, r, s) == address(0xbeefbeef));
    }

    /// VACUOUS, by the same assumption.
    function check_an_assumed_signature_checks_nothing(bytes32 digest, uint8 v, bytes32 r, bytes32 s) public pure {
        vm.assume(ecrecover(digest, v, r, s) == address(0xbeefbeef));
    }

    /// FAIL: key 7 signed, so its own signature recovers to it from free values.
    function check_a_signature_can_be_used_again(
        bytes32 signed,
        bytes32 digest,
        uint8 v,
        bytes32 r,
        bytes32 s
    ) public pure {
        (uint8 v7, bytes32 r7, bytes32 s7) = vm.sign(7, signed);
        vm.assume(digest == signed && v == v7 && r == r7 && s == s7);
        assert(ecrecover(digest, v, r, s) != vm.addr(7));
    }

    /// Never PASS: a signature the run saw recover to an address can be used again.
    function check_a_concrete_signature_can_be_used_again(uint8 v, bytes32 r, bytes32 s)
        public
        pure
    {
        (uint8 v7, bytes32 r7, bytes32 s7) = vm.sign(7, keccak256("digest"));
        address signer = ecrecover(keccak256("digest"), v7, r7, s7);
        assert(ecrecover(keccak256("digest"), v, r, s) != signer);
    }

    /// Never PASS: nothing recovered this signature, but the run has it.
    function check_a_signature_nobody_checked_can_be_used(uint8 v, bytes32 r, bytes32 s)
        public
        pure
    {
        vm.sign(7, keccak256("unchecked"));
        assert(ecrecover(keccak256("unchecked"), v, r, s) != vm.addr(7));
    }

    /// `v ^ 1` is 26 or 29, which the precompile rejects.
    function check_flipping_v_by_xor_recovers_nothing(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        assert(ecrecover(digest, v ^ 1, r, s) == address(0));
    }

    function check_flipping_v_by_xor_fails(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        assert(ecrecover(digest, v ^ 1, r, bytes32(N - uint256(s))) == vm.addr(key));
    }

    function check_signature_ranges(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        assert(v == 27 || v == 28);
        assert(uint256(r) != 0 && uint256(r) < N);
        assert(uint256(s) != 0 && uint256(s) <= N / 2);
    }

    function check_distinct_digests_have_distinct_signatures(uint256 key, bytes32 a, bytes32 b)
        public
        pure
    {
        vm.assume(a != b);
        (, bytes32 r1,) = vm.sign(key, a);
        (, bytes32 r2,) = vm.sign(key, b);
        assert(r1 != r2);
    }

    function check_compact_is_sign_with_the_parity_in_s(uint256 key, bytes32 digest) public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        (bytes32 cr, bytes32 vs) = vm.signCompact(key, digest);
        assert(cr == r);
        assert(uint256(vs) == uint256(s) | (uint256(v - 27) << 255));
    }

    /// forge's values for key 0x42 and `keccak256("digest")`.
    function check_concrete_signature_is_forges() public pure {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(0x42, keccak256("digest"));
        assert(v == 27);
        assert(r == 0x8648cb3e183f72da94b34d3e4e846374224afe9bb87d4ca71d07d70e34505fb9);
        assert(s == 0x3ee8bc08cb872da62a838fef0911f71009d0f9ee2cc2632f20024472b50222a9);
        assert(vm.addr(0x42) == 0x6f4c950442e1Af093BcfF730381E63Ae9171b87a);
    }

    /// As Solady's ECDSA reads it: no return data means an invalid signature, and the
    /// output buffer is left as it was.
    function check_invalid_signatures_return_no_data(bytes32 digest, uint256 v, bytes32 r, bytes32 s)
        public
        view
    {
        (uint256 size, bytes32 out) = rawRecover(digest, v, r, s);
        if (size == 0) {
            assert(out == bytes32(type(uint256).max));
        } else {
            assert(size == 32 && out != 0);
        }
    }

    function check_some_signature_is_invalid(bytes32 digest, uint256 v, bytes32 r, bytes32 s)
        public
        view
    {
        (uint256 size,) = rawRecover(digest, v, r, s);
        assert(size == 32);
    }

    function rawRecover(bytes32 digest, uint256 v, bytes32 r, bytes32 s)
        internal
        view
        returns (uint256 size, bytes32 out)
    {
        assembly {
            let m := mload(0x40)
            mstore(m, digest)
            mstore(add(m, 0x20), v)
            mstore(add(m, 0x40), r)
            mstore(add(m, 0x60), s)
            mstore(add(m, 0x80), not(0))
            pop(staticcall(gas(), 1, m, 0x80, add(m, 0x80), 0x20))
            size := returndatasize()
            out := mload(add(m, 0x80))
        }
    }

    function assertEqAddr(address a, address b) internal pure {
        assert(a == b);
    }
}
