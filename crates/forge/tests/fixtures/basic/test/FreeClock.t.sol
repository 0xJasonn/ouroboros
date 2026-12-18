// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Switch {
    uint256 public on;
    uint256 public last;

    function turnOn() external {
        on = 1;
    }

    function turnOff() external {
        on = 0;
    }

    function idle() external {}

    function stamp() external {
        last = block.timestamp;
    }
}

/// Nothing the targets keep depends on time, so every state after a delay is one of two,
/// however many calls led there: the search closes.
contract FreeClockTest {
    Switch internal sw;

    function setUp() public {
        sw = new Switch();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(sw);
    }

    function targetSelectors() public view returns (FuzzSelector[] memory selectors) {
        bytes4[] memory picked = new bytes4[](3);
        picked[0] = Switch.turnOn.selector;
        picked[1] = Switch.turnOff.selector;
        picked[2] = Switch.idle.selector;
        selectors = new FuzzSelector[](1);
        selectors[0] = FuzzSelector(address(sw), picked);
    }

    function invariant_on_or_off() public view {
        assert(sw.on() < 2);
    }
}

/// `stamp` keeps the time, so a state after a later idle call is no longer the stamped one:
/// only there has a week passed since the stamp.
contract StampedClockTest {
    Switch internal sw;

    function setUp() public {
        sw = new Switch();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(sw);
    }

    function targetSelectors() public view returns (FuzzSelector[] memory selectors) {
        bytes4[] memory picked = new bytes4[](2);
        picked[0] = Switch.stamp.selector;
        picked[1] = Switch.idle.selector;
        selectors = new FuzzSelector[](1);
        selectors[0] = FuzzSelector(address(sw), picked);
    }

    function invariant_stamped_within_a_week() public view {
        assert(sw.last() == 0 || block.timestamp <= sw.last() + 1 weeks);
    }
}

/// `jump` moves time by a call argument as well as the delay, and with wrapping it can go
/// back before the start, which no delay alone reaches.
contract Jumper is Cheats {
    uint256 public early;
    uint256 internal immutable start = block.timestamp;

    function idle() external {}

    function jump(uint256 by) external {
        unchecked {
            vm.warp(block.timestamp + by);
        }
    }

    function check() external {
        if (block.timestamp < start) early = 1;
    }
}

/// The state after `jump` differs from the one after `idle` only in its clock, but that
/// clock is not the delays' alone: merging the two would lose every time before the start.
contract JumpedClockTest {
    Jumper internal jumper;

    function setUp() public {
        jumper = new Jumper();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(jumper);
    }

    function targetSelectors() public view returns (FuzzSelector[] memory selectors) {
        bytes4[] memory picked = new bytes4[](3);
        picked[0] = Jumper.idle.selector;
        picked[1] = Jumper.jump.selector;
        picked[2] = Jumper.check.selector;
        selectors = new FuzzSelector[](1);
        selectors[0] = FuzzSelector(address(jumper), picked);
    }

    function invariant_never_early() public view {
        assert(jumper.early() == 0);
    }
}

struct FuzzSelector {
    address addr;
    bytes4[] selectors;
}
