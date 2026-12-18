// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";
import {OUSD} from "../../src/ousd/token/OUSD.sol";

/// Origin Dollar's rebasing balances: an account holds credits, and its balance is its credits
/// divided by a credits-per-token rate, rounded down. The question, from
/// https://github.com/rappie/halmos-ousd-rounding, is whether that rounding lets a transfer
/// credit the receiver with less than the amount sent.
contract OUSDTest is Test {
    OUSD ousd;
    address constant VAULT = address(0x10000);
    address constant ALICE = address(0x20000);
    address constant BOB = address(0x30000);

    function setUp() public {
        ousd = new OUSD();
        ousd.initialize("Origin Dollar", "OUSD", VAULT);
    }

    /// At the starting rate of one credit per token, the receiver gains exactly the amount.
    function check_transfer_credits_amount(uint256 amount) public {
        vm.assume(amount <= type(uint128).max);
        vm.prank(VAULT);
        ousd.mint(ALICE, amount);
        uint256 before = ousd.balanceOf(BOB);

        vm.prank(ALICE);
        ousd.transfer(BOB, amount);

        assertEq(ousd.balanceOf(BOB), before + amount);
    }

    /// After a rebase moves the rate, the receiver's gain can fall short of the amount.
    function check_transfer_after_rebase_credits_amount(uint256 minted, uint256 supply, uint256 amount) public {
        vm.assume(minted <= type(uint128).max);
        vm.startPrank(VAULT);
        ousd.mint(ALICE, minted);
        ousd.changeSupply(supply);
        vm.stopPrank();
        uint256 before = ousd.balanceOf(BOB);

        vm.prank(ALICE);
        ousd.transfer(BOB, amount);

        assertEq(ousd.balanceOf(BOB), before + amount);
    }
}
