// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Recursion through external calls, which the loop bound counts as a loop.
contract Recurser {
    /// One level per `n`, each branching on a bit of `x`.
    function down(uint256 n, uint256 x) external returns (uint256 count) {
        if (n == 0) return 0;
        if (x & (1 << n) != 0) count = 1;
        return count + this.down(n - 1, x);
    }
}

contract RecursionTest {
    Recurser internal recurser;

    function setUp() public {
        recurser = new Recurser();
    }

    /// BOUNDED: every level comes back to the same symbolic branch, so the third is past
    /// the default loop bound of 2.
    function check_symbolic_recursion_is_bounded(uint256 x) public {
        assert(recurser.down(5, x) <= 5);
    }

    /// PASS: concrete branches don't count, so all ten levels run.
    function check_concrete_recursion_runs_in_full() public {
        assert(recurser.down(10, type(uint256).max) == 10);
    }

    /// PASS: calls one after another each start their own counts.
    function check_calls_one_after_another_are_not_bounded(uint256 x, uint256 y, uint256 z) public {
        uint256 total = recurser.down(1, x) + recurser.down(1, y) + recurser.down(1, z);
        assert(total <= 3);
    }
}
