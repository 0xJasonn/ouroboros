// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Recorder {
    address public caller;
    address public origin;

    constructor() {
        caller = msg.sender;
        origin = tx.origin;
    }
}

/// A pranked create's constructor sees the prank's sender and origin, as forge 1.8 gives
/// them; the test's own stay. From halmos parity probes.
contract PrankOriginTest is Cheats {
    /// PASS
    function check_a_pranked_create_sees_the_prank_origin(address user, address origin) public {
        vm.assume(user != address(0) && origin != address(0));
        address sender = msg.sender;
        address outer = tx.origin;
        vm.prank(user, origin);
        Recorder r = new Recorder();
        assert(r.caller() == user && r.origin() == origin);
        assert(msg.sender == sender && tx.origin == outer);
    }

    /// FAIL: the constructor sees 0x5678.
    function check_a_pranked_create_keeps_the_test_origin() public {
        vm.prank(address(0x1234), address(0x5678));
        Recorder r = new Recorder();
        assert(r.origin() != address(0x5678));
    }
}
