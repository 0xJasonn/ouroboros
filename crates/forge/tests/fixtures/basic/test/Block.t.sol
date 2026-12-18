// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// forge's default block, which the runner and its replay must both use.
contract BlockTest {
    /// Passes: forge's default gas limit is 2^30.
    function check_gas_limit() public view {
        assert(block.gaslimit == 2 ** 30);
    }

    function test_gas_limit() public view {
        check_gas_limit();
    }

    /// Fails, which the replay confirms only if evm2's block has the same gas limit.
    function check_gas_limit_differs(uint256 x) public view {
        assert(block.gaslimit != x);
    }
}
