// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface IsolateModeVm {
    function isIsolateMode() external view returns (bool);
}

/// `isIsolateMode`, checked against forge 1.8.6: the test's `isolate`, inline config
/// included; `setUp` sees its contract's.
contract IsolateModeTest {
    IsolateModeVm internal constant vm =
        IsolateModeVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    bool internal atSetUp;

    function setUp() public {
        atSetUp = vm.isIsolateMode();
    }

    function check_it_is_on() public view {
        assert(vm.isIsolateMode());
    }

    function check_set_up_sees_it_on() public view {
        assert(atSetUp);
    }

    /// forge-config: default.isolate = false
    function check_a_test_turns_it_off() public view {
        assert(!vm.isIsolateMode());
    }
}

/// forge-config: default.isolate = false
contract IsolateModeOffTest is IsolateModeTest {}
