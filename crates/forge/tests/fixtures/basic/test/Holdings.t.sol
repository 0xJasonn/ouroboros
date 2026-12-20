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
