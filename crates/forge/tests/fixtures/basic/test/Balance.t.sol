// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// forge funds the test contract with 2^96 - 1 wei before its constructor runs.
contract BalanceTest {
    address payable internal constant RECIPIENT = payable(address(42));

    constructor() {
        RECIPIENT.transfer(1 ether);
    }

    /// Passes: the constructor spent 1 ether of the starting balance.
    function check_starting_balance() public view {
        assert(address(this).balance == 2 ** 96 - 1 - 1 ether);
        assert(RECIPIENT.balance == 1 ether);
    }

    function test_starting_balance() public view {
        check_starting_balance();
    }

    /// Fails, which the replay confirms only with the same starting balance in evm2.
    function check_balance_differs(uint256 b) public view {
        assert(address(this).balance != b);
    }
}
