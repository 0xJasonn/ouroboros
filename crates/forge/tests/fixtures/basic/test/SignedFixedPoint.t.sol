// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Signed 64.64 fixed-point products, which `SAR` rounds towards minus infinity.
contract SignedFixedPointTest {
    function mul(int128 x, int128 y) private pure returns (int128) {
        int256 product = (int256(x) * y) >> 64;
        require(product >= type(int128).min && product <= type(int128).max);
        return int128(product);
    }

    function magnitude(int128 x) private pure returns (int128) {
        return x < 0 ? -x : x;
    }

    function check_magnitudes_multiply_within_a_unit(int128 x, int128 y) public pure {
        int128 difference = magnitude(mul(x, y)) - mul(magnitude(x), magnitude(y));
        assert(difference == 0 || difference == 1);
    }

    /// A negative product with a remainder is rounded away from zero.
    function check_magnitudes_multiply_exactly_fails(int128 x, int128 y) public pure {
        assert(magnitude(mul(x, y)) == mul(magnitude(x), magnitude(y)));
    }
}
