// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The point evaluation precompile with a symbolic `z` or `y` fails whatever they are when
/// the versioned hash isn't 0x01 then the commitment's SHA-256, or a field element is at or
/// past BLS12-381's scalar field modulus. Each test passes in concrete forge 1.8.6.
contract PointEvaluationTest {
    bytes32 internal constant HASH = 0x01e798154708fe7789429634053cbf9f99b619f9f084048927333fce637f549b;
    bytes32 internal constant Y = 0x1522a4a7f34e1ea350ae07c29c96c7e79655aa926122e95fe69fcbd932ca49e9;
    uint256 internal constant R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;
    bytes internal constant COMMITMENT =
        hex"8f59a8d2a1a625a17f3fea0fe5eb8c896db3764f3185481bc22f91b4aaffcca25f26936857bc3a7c2539ea8ec3a952b7";
    bytes internal constant PROOF =
        hex"a62ad71d14c5719385c0686f1871430475bf3a00f0aa3f7b8dd99a9abc2160744faf0070725e00b60ad9a026a15b1a8c";

    function evaluate(bytes32 hash, bytes32 z, bytes32 y) internal view returns (bool ok) {
        (ok,) = address(0x0a).staticcall(abi.encodePacked(hash, z, y, COMMITMENT, PROOF));
    }

    function check_a_wrong_version_fails(bytes32 z) public view {
        assert(!evaluate(HASH ^ bytes32(uint256(3) << 248), z, Y));
    }

    function check_a_hash_not_of_the_commitment_fails(bytes32 z) public view {
        assert(!evaluate(HASH ^ bytes32(uint256(1)), z, Y));
    }

    function check_a_field_element_past_the_modulus_fails(uint256 z, uint256 y) public view {
        if (z < R && y < R) return;
        assert(!evaluate(HASH, bytes32(z), bytes32(y)));
    }
}
