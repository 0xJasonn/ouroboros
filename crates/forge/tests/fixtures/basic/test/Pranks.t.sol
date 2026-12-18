// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Who {
    function sender() external view returns (address) {
        return msg.sender;
    }
}

/// Each `test_` runs the `check_` of the same name, so `forge test` pins down forge's own
/// behaviour for what the runner checks.
contract PrankTest is Cheats {
    Who internal who;

    function setUp() public {
        who = new Who();
    }

    /// Passes: deployCode deploys from the pranked sender, at its first create address, and
    /// spends the prank.
    function check_deploy_code_spends_the_prank() public {
        vm.prank(address(0xbeef));
        address made = vm.deployCode("test/Pranks.t.sol:Who");
        assert(made == 0x29ced945BB6A5acc52d2A29C7c7e8E5f84Cf299d);
        assert(who.sender() == address(this));
    }

    function test_deploy_code_spends_the_prank() public {
        check_deploy_code_spends_the_prank();
    }

    /// Fails for one sender, which the replay must prank too.
    function check_pranked_sender(address sender) public {
        vm.prank(sender);
        assert(who.sender() != address(0xdead));
    }

    /// Fails for one value of a 12-bit signed svm variable, which the replay must return.
    function check_svm_value() public view {
        int256 x = svm.createInt(12, "x");
        assert(x != -2048);
    }
}
