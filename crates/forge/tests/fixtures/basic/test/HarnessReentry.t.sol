// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// A protocol contract whose function happens to carry a test's name.
contract Tripper {
    bool public tripped;

    function check_trips() external {
        tripped = true;
    }
}

/// Calls to a symbolic address that may be this test contract: a deployed protocol never calls
/// a test's own tests or setup hooks, so those entries are assumed away, while its other
/// functions stay reachable.
contract HarnessReentryTest is Cheats {
    bool internal tripped;
    bool internal poked;

    function setUp() public {
        tripped = false;
    }

    /// Re-entered only through the call below, which the run assumes it isn't.
    function check_trips() public {
        tripped = true;
    }

    /// A callback a protocol may call: not a reserved name.
    function poke() external {
        poked = true;
    }

    /// BOUNDED (HarnessReentry): the only way to trip is to re-enter `check_trips`.
    function check_a_symbolic_call_skips_the_tests(bytes4 selector) public {
        address target = svm.createAddress("target");
        vm.assume(uint160(target) > 0xffff);
        (bool ok,) = target.call(abi.encodePacked(selector));
        ok;
        assert(!tripped);
    }

    /// FAIL: the callback is still reached through the symbolic address.
    function check_a_symbolic_call_reaches_a_callback(bytes4 selector) public {
        address target = svm.createAddress("target");
        vm.assume(uint160(target) > 0xffff);
        (bool ok,) = target.call(abi.encodePacked(selector));
        ok;
        assert(!poked);
    }

    /// FAIL: another contract's function of a test's name is no re-entry of this test, even
    /// where the target may also be this test.
    function check_a_symbolic_call_reaches_another_contracts_test_name(bytes4 selector) public {
        Tripper tripper = new Tripper();
        address target = svm.createAddress("target");
        (bool ok,) = target.call(abi.encodePacked(selector));
        ok;
        assert(!tripper.tripped());
    }

    /// FAIL: the test calling its own test through `this` is the test's choice, not a
    /// protocol's call, and runs.
    function check_a_call_to_this_runs_the_test() public {
        this.check_trips();
        assert(!tripped);
    }

    /// BOUNDED (HarnessReentry), no path passing: the path leaves only the test contract as
    /// the target, which an address pinned by bounds rather than an equality keeps
    /// symbolic, and the calldata enters a test, so the only path is cut.
    function check_a_call_that_must_reenter_is_cut() public {
        address target = svm.createAddress("target");
        vm.assume(uint160(target) >= uint160(address(this)));
        vm.assume(uint160(target) <= uint160(address(this)));
        (bool ok,) = target.call(abi.encodeWithSelector(this.check_trips.selector));
        ok;
        assert(!tripped);
    }
}

/// Calls whatever it is told to, as a Safe or a timelock does. A selector is calldata enough,
/// and too short for these contracts to call each other again.
contract AnyCaller {
    function go(address target, bytes4 selector) external {
        require(target.code.length != 0);
        (bool ok,) = target.call(abi.encodePacked(selector));
        ok;
    }
}

/// Runs another contract's code as its own, from an address it stored.
contract Delegator {
    address internal implementation;

    function run(address target, bytes4 selector) external {
        require(target.code.length != 0);
        implementation = target;
        (bool ok,) = implementation.delegatecall(abi.encodePacked(selector));
        ok;
    }
}

/// BOUNDED (HarnessReentry): targets that call or delegatecall a free address with a
/// free selector can't enter the test's own tests, whose assertion would fail the invariant.
contract HarnessReentryInvariantTest {
    AnyCaller caller = new AnyCaller();
    Delegator delegator = new Delegator();

    function test_fails() public pure {
        assert(false);
    }

    function invariant_holds() public view {
        assert(address(caller).code.length != 0 && address(delegator).code.length != 0);
    }
}
