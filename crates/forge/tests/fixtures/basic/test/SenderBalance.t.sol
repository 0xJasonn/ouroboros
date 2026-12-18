// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// forge gives the sender all the wei there is for the deployment, then 2^96 - 1 wei.
contract SenderBalanceTest {
    uint256 internal deployerBalance;

    constructor() {
        deployerBalance = msg.sender.balance;
    }

    /// Passes: the sender's balance during the deployment, then after it.
    function check_sender_balance() public view {
        assert(deployerBalance == type(uint256).max);
        assert(msg.sender.balance == 2 ** 96 - 1);
        assert(tx.origin.balance == 2 ** 96 - 1);
    }

    function test_sender_balance() public view {
        check_sender_balance();
    }

    /// Fails, which the replay confirms only with the same sender balance in evm2.
    function check_sender_balance_differs(uint256 b) public view {
        assert(msg.sender.balance != b);
    }
}
