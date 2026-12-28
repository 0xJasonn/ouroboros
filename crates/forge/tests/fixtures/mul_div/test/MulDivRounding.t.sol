// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {FullMath} from "../src/FullMath.sol";

/// Tests on `mulmod(x, y, d)` after a `mulDiv` that already subtracted it: on the side where
/// it is 0, the quotient must still be read as `x * y / d`.
contract MulDivRoundingTest {
    function check_rounding_up_adds_one_unless_exact(uint256 x, uint256 y, uint256 d) public pure {
        require(d > 0);
        uint256 up = FullMath.mulDivRoundingUp(x, y, d);
        uint256 down = FullMath.mulDiv(x, y, d);
        unchecked {
            assert(up - down == (mulmod(x, y, d) > 0 ? 1 : 0));
        }
    }

    /// Fails wherever `d` divides `x * y`.
    function check_rounding_up_always_adds_one_fails(uint256 x, uint256 y, uint256 d) public pure {
        require(d > 0);
        uint256 up = FullMath.mulDivRoundingUp(x, y, d);
        uint256 down = FullMath.mulDiv(x, y, d);
        unchecked {
            assert(up - down == 1);
        }
    }
}
