// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";
import {Token} from "../../src/token/Token.sol";

contract TokenTest is Test {
    Token token;
    address[] holders;

    function setUp() public {
        holders.push(address(0x10000));
        holders.push(address(0x20000));
        holders.push(address(0x30000));
        token = new Token(holders, 1_000e18);
    }

    function check_transfer(address from, address to, uint256 amount) public {
        uint256 fromBefore = token.balanceOf(from);
        uint256 toBefore = token.balanceOf(to);

        vm.prank(from);
        token.transfer(to, amount);

        if (from == to) {
            assertEq(token.balanceOf(from), fromBefore);
        } else {
            assertEq(token.balanceOf(from), fromBefore - amount);
            assertEq(token.balanceOf(to), toBefore + amount);
        }
    }
}

contract TokenInvariants is Test {
    Token token;
    address[] holders;

    function setUp() public {
        holders.push(address(0x10000));
        holders.push(address(0x20000));
        holders.push(address(0x30000));
        token = new Token(holders, 1_000e18);
        targetContract(address(token));
    }

    function invariant_holders_within_supply() public view {
        uint256 sum;
        for (uint256 i = 0; i < holders.length; i++) {
            sum += token.balanceOf(holders[i]);
        }
        assertLe(sum, token.totalSupply());
    }
}
