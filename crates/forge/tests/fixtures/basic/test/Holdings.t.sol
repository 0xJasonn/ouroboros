// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Opens for a tenth of what its caller holds, compared through a hash: no comparison has the
/// argument as an operand to hint it, nor a distance to climb, and no constant holds it.
contract Allowance {
    bool public taken;

    function take(uint256 x) external {
        if (keccak256(abi.encode(x)) == keccak256(abi.encode(msg.sender.balance / 10))) taken = true;
    }
}

/// FAILs at depth 1: take(12345678912345678912) from the holder.
/// @custom:halmos --invariant-depth 1
contract InvHoldingsTest is Cheats {
    address internal constant HOLDER = address(0x10000);
    Allowance internal allowance;

    function setUp() public {
        allowance = new Allowance();
        vm.deal(HOLDER, 123456789123456789123);
    }

    function targetSenders() public pure returns (address[] memory senders) {
        senders = new address[](1);
        senders[0] = HOLDER;
    }

    function invariant_untaken() public view {
        assert(!allowance.taken());
    }
}

/// Takes what it is sent, and opens for a tenth of what its caller held at the start (the hash
/// of 12345678912345678912) once the caller holds nothing.
contract Pledge {
    bool public taken;

    function give() external payable {}

    function take(uint256 x) external {
        require(msg.sender.balance == 0);
        if (keccak256(abi.encode(x)) == 0x2db079cd59a001a773e3afae61e737012f15ed74607aa77ca5dfa40731d8385a) {
            taken = true;
        }
    }
}

/// FAILs at depth 2: give() all the holder has, then take(12345678912345678912).
/// @custom:halmos --invariant-depth 2
contract InvCapitalTest is Cheats {
    address internal constant HOLDER = address(0x10000);
    Pledge internal pledge;

    function setUp() public {
        pledge = new Pledge();
        vm.deal(HOLDER, 123456789123456789123);
    }

    function targetSenders() public pure returns (address[] memory senders) {
        senders = new address[](1);
        senders[0] = HOLDER;
    }

    function invariant_untaken() public view {
        assert(!pledge.taken());
    }
}
