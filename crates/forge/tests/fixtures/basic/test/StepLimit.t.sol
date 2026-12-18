// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A concrete loop, which only the step limit ends, as gas isn't modelled.
contract StepLimitTest {
    function sum(uint256 n) internal pure returns (uint256 total) {
        for (uint256 i = 0; i < n; i++) {
            total += i;
        }
    }

    /// PASS: a million iterations, tens of millions of instructions, fit in the default.
    function check_a_long_loop_within_the_default_limit() public pure {
        assert(sum(1_000_000) == 499_999_500_000);
    }

    /// STUCK: the tag's limit ends the same loop before it exits.
    /// @custom:halmos --step-limit 1000
    function check_a_loop_past_a_tagged_limit() public pure {
        assert(sum(1_000_000) == 499_999_500_000);
    }
}
