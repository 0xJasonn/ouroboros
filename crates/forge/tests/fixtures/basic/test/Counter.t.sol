// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";
import {Counter} from "../src/Counter.sol";

contract CounterTest is Cheats {
    Counter internal counter;

    function setUp() public {
        counter = new Counter(10);
    }

    /// Passes: checked addition reverts instead of wrapping.
    function check_add_never_decreases(uint256 n) public {
        uint256 before = counter.count();
        counter.add(n);
        assert(counter.count() >= before);
    }

    /// Fails: unchecked addition wraps when n > type(uint256).max - 10.
    function check_add_unchecked_never_decreases(uint256 n) public {
        uint256 before = counter.count();
        counter.addUnchecked(n);
        assert(counter.count() >= before);
    }

    /// Fails through the cheat: only n == 0 keeps the count at 10.
    function check_count_stays_with_vm_assert(uint256 n) public {
        counter.add(n);
        vm.assertEq(counter.count(), 10);
    }

    /// Passes: the assumption excludes the failing inputs.
    function check_assumed_small(uint256 n) public {
        vm.assume(n < 100);
        counter.add(n);
        assert(counter.count() < 110);
    }

    /// Vacuous: no input satisfies the assumption.
    function check_assume_nothing(uint256 n) public pure {
        vm.assume(n < 5 && n > 5);
        assert(false);
    }

    /// Vacuous: no hash is 0. The branch checker can't rule the passing path out, so only
    /// the final query's axioms find that no input reaches it.
    function check_assume_a_zero_hash(uint256 n) public pure {
        vm.assume(keccak256(abi.encode(n)) == 0);
    }

    /// Passes: adding the largest value to 10 overflows, so the call reverts as expected.
    function check_expect_revert() public {
        vm.expectRevert();
        counter.add(type(uint256).max);
    }

    /// Passes: setUp's state carries into every test.
    function check_set_up_ran() public view {
        assert(counter.count() == 10);
    }

    /// Fails for one address: a symbolic sender reaches the branch.
    function check_symbolic_address(address who) public pure {
        assert(who != address(0xdead));
    }

    /// Not a test: the runner ignores functions without the prefix.
    function helper_not_run() public pure {
        assert(false);
    }
}
