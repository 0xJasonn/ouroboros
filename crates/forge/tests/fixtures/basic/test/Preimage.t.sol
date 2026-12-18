// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Hashes of symbolic inputs compared with constants of the code.
contract PreimageTest {
    bytes32 constant ADMIN = keccak256("admin");
    /// keccak256("ouroboros.unseen"), a string the sources never hold.
    bytes32 constant UNSEEN = 0x952596bdcaf43ab82a054e5466418868d9cc2598f7261be85e3cd2e77014dfdd;

    /// The literal's own bytes hash to it: FAIL with `name` "admin".
    function check_literal_preimage(bytes5 name) public pure {
        assert(keccak256(abi.encodePacked(name)) != ADMIN);
    }

    /// No input the run or the sources know hashes to it: BOUNDED by the assumption.
    function check_unseen_preimage(bytes32 x) public pure {
        assert(keccak256(abi.encodePacked(x)) != UNSEEN);
    }

    /// A SHA-256 hash equal to a Keccak-256 one would need a preimage of it: BOUNDED by
    /// the assumption.
    function check_sha256_of_a_keccak(uint256 x) public view {
        (bool ok, bytes memory out) = address(2).staticcall(abi.encode(x));
        assert(ok);
        assert(abi.decode(out, (bytes32)) != ADMIN);
    }

    /// The run hashed 5 itself, so its hash has a known input: FAIL with `x` 5.
    function check_sha256_of_a_hashed_constant(uint256 x) public pure {
        assert(sha256(abi.encode(x)) != sha256(abi.encode(uint256(5))));
    }

    /// As SHA-256: FAIL with `x` 5.
    function check_ripemd160_of_a_hashed_constant(uint256 x) public pure {
        assert(ripemd160(abi.encode(x)) != ripemd160(abi.encode(uint256(5))));
    }

    /// A jump on the hash itself takes it as nonzero: BOUNDED by the assumption.
    function check_jump_on_a_hash(bytes32 x) public pure {
        bool nonzero;
        assembly {
            mstore(0, x)
            if keccak256(0, 32) { nonzero := 1 }
        }
        assert(nonzero);
    }

    /// A selector is 32 bits, which an attacker can search: never PASS.
    function check_truncated_hash(uint256 x) public pure {
        assert(bytes4(keccak256(abi.encode(x))) != bytes4(UNSEEN));
    }
}
