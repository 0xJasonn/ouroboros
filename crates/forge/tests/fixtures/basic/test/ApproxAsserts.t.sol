// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// assertApproxEqAbs compares the absolute difference, which never wraps.
contract ApproxAssertsTest is Cheats {
    /// PASS: rounding down to even moves by at most 1.
    function check_rounding_is_close(uint256 a) public pure {
        vm.assertApproxEqAbs(a, a / 2 * 2, 1);
    }

    /// FAIL: `a` may be far from 100.
    function check_far_from_a_constant(uint256 a) public pure {
        vm.assertApproxEqAbs(a, 100, 5);
    }

    /// PASS: -1 and 1 are 2 apart.
    function check_signs_differ(int256 a) public pure {
        if (a == -1) vm.assertApproxEqAbs(a, int256(1), 2, "close");
    }

    /// FAIL: the minimum is 2^256 - 1 from the maximum, which an unsigned difference
    /// would wrap to 1.
    function check_extremes_are_far(int256 a) public pure {
        vm.assertApproxEqAbs(a, type(int256).max, 1, "close");
    }

    /// PASS: the decimals only change how a failure prints.
    function check_decimals(uint256 a) public pure {
        if (a <= 10) vm.assertApproxEqAbsDecimal(a, 10, 10, 18);
    }
}
