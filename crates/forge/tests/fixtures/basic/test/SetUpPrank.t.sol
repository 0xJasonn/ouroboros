// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Caller {
    function who() external view returns (address) {
        return msg.sender;
    }
}

/// A `vm.prank` that `setUp` leaves pending reaches the test's first call, as in forge.
/// Checked against forge 1.8 with `test_` copies of these functions.
contract SetUpPrankTest is Cheats {
    Caller internal caller;

    function setUp() public {
        caller = new Caller();
        vm.prank(address(0xA11CE));
    }

    /// PASS
    function check_the_first_call_is_pranked() public view {
        assert(caller.who() == address(0xA11CE));
    }

    /// PASS: a `prank` lasts for one call.
    function check_the_second_call_is_not() public view {
        caller.who();
        assert(caller.who() == address(this));
    }

    /// FAIL, which the replay reproduces only if it keeps the prank too.
    function check_the_first_call_is_not_pranked() public view {
        assert(caller.who() == address(this));
    }
}

/// A `vm.startPrank` from `setUp` lasts through the test.
contract SetUpStartPrankTest is Cheats {
    Caller internal caller;

    function setUp() public {
        caller = new Caller();
        vm.startPrank(address(0xB0B));
    }

    /// PASS
    function check_every_call_is_pranked() public view {
        assert(caller.who() == address(0xB0B));
        assert(caller.who() == address(0xB0B));
    }
}
