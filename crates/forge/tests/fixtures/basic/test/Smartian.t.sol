// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

// Smartian's motivating example (SoftSec-KAIST/Smartian, examples/sol/motiv.sol, MIT),
// moved to Solidity 0.8. The bug needs three calls in order: f from the owner with
// x % 32 == 1, then g(72), whose checked subtraction leaves 62, then h.

contract Motiv {
    address internal owner;
    uint256 internal stateA = 0;
    uint256 internal stateB = 0;
    uint256 internal constant CONST = 32;

    constructor() {
        owner = msg.sender;
    }

    function f(uint256 x) public {
        if (msg.sender == owner) {
            stateA = x;
        }
    }

    function g(uint256 y) public {
        if (stateA % CONST == 1) {
            stateB = y - 10;
        }
    }

    function h() public {
        if (stateB == 62) {
            assert(false);
        }
    }
}

/// FAILs in h after f(x) from the owner with x % 32 == 1, then g(72). The senders are
/// Echidna's configuration for it: a non-owner and the deployer.
/// @custom:halmos --invariant-depth 3
contract SmartianMotivTest is Cheats {
    Motiv internal motiv;

    function setUp() public {
        vm.prank(address(0x20000));
        motiv = new Motiv();
    }

    function targetSenders() public pure returns (address[] memory list) {
        list = new address[](2);
        list[0] = address(0x10000);
        list[1] = address(0x20000);
    }

    function invariant_true() public pure {}
}
