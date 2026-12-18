// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Natspec options: the contract's apply to every test, a test's own override
/// them, and setUp's apply to setUp only.
/// @custom:halmos --loop 3
contract NatspecTest {
    uint256 internal setUpLoops;

    /// @custom:halmos --loop 4
    function setUp() public {
        for (uint256 i = 0; i < 4; i++) {
            setUpLoops++;
        }
    }

    function count(uint256 n) internal pure returns (uint256 sum) {
        for (uint256 i = 0; i < n; i++) {
            sum += 1;
        }
    }

    /// BOUNDED under the contract's bound of 3: up to 3 iterations pass.
    function check_contract_bound(uint256 n) public pure {
        assert(count(n) <= 3);
    }

    /// FAIL: 3 iterations are within the contract's bound.
    function check_contract_bound_reaches_three(uint256 n) public pure {
        assert(count(n) <= 2);
    }

    /// FAIL: the test's own bound of 4 reaches 4 iterations.
    /// @custom:halmos --loop 4
    function check_function_bound(uint256 n) public pure {
        assert(count(n) <= 3);
    }

    /// FAIL: Panic(0x11), an arithmetic overflow, fails this test, and the replay sees the
    /// same code.
    /// @custom:halmos --panic-error-codes 0x11
    function check_overflow_fails(uint256 x) public pure {
        x + 1;
    }

    /// PASS by default: an overflow reverts with Panic(0x11), not a failing assert.
    function check_overflow_reverts(uint256 x) public pure returns (uint256) {
        if (x == 0) return x;
        return x + type(uint256).max;
    }

    /// PASS: setUp's own bound of 4 let its concrete loop finish, and concrete loops
    /// aren't bounded anyway.
    function check_set_up_ran() public view {
        assert(setUpLoops == 4);
    }

    /// ERROR: the option's value isn't a count.
    /// @custom:halmos --loop many
    function check_bad_option() public pure {}
}
