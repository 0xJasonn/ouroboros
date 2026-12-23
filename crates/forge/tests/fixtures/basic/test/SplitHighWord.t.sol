// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// A 512-bit product's high word computed from 128-bit halves, against the one computed with
/// `mulmod`: OpenZeppelin's own test of `Math.mul512`, and Hacker's Delight's `mulhu`.
contract SplitHighWordTest {
    uint256 private constant LOW = type(uint128).max;

    function high(uint256 a, uint256 b) private pure returns (uint256 hi) {
        assembly {
            let mm := mulmod(a, b, not(0))
            let lo := mul(a, b)
            hi := sub(sub(mm, lo), lt(mm, lo))
        }
    }

    function karatsuba(uint256 x, uint256 y) private pure returns (uint256) {
        (uint256 x0, uint256 x1) = (x & LOW, x >> 128);
        (uint256 y0, uint256 y1) = (y & LOW, y >> 128);
        uint256 z1a = x1 * y0;
        uint256 z1b = x0 * y1;
        uint256 carry = ((z1a & LOW) + (z1b & LOW) + ((x0 * y0) >> 128)) >> 128;
        return x1 * y1 + (z1a >> 128) + (z1b >> 128) + carry;
    }

    function check_karatsuba(uint256 a, uint256 b) public pure {
        assert(high(a, b) == karatsuba(a, b));
    }

    function check_mulhu(uint256 a, uint256 b) public pure {
        unchecked {
            (uint256 a0, uint256 a1, uint256 b0, uint256 b1) = (a & LOW, a >> 128, b & LOW, b >> 128);
            uint256 t = a1 * b0 + ((a0 * b0) >> 128);
            uint256 w = a0 * b1 + (t & LOW);
            assert(high(a, b) == a1 * b1 + (t >> 128) + (w >> 128));
        }
    }

    /// Without the low product's carry the word is one short on some inputs.
    function check_a_lost_carry_fails(uint256 a, uint256 b) public pure {
        unchecked {
            (uint256 a0, uint256 a1, uint256 b0, uint256 b1) = (a & LOW, a >> 128, b & LOW, b >> 128);
            uint256 t = a1 * b0;
            uint256 w = a0 * b1 + (t & LOW);
            assert(high(a, b) == a1 * b1 + (t >> 128) + (w >> 128));
        }
    }
}
