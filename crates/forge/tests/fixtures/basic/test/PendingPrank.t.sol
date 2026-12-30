// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

address constant KEEPER = address(0xAD);

contract Door {
    bool public open;

    function push() external {
        if (msg.sender == KEEPER) open = true;
    }
}

/// `a` and `b` leave the same storage, but `b` also leaves a prank for the next call.
contract PranksSecond is Cheats {
    Door public immutable door = new Door();
    bool public called;

    function a() external {
        called = true;
    }

    function b() external {
        called = true;
        vm.startPrank(KEEPER);
    }

    function push() external {
        door.push();
    }
}

/// The same with the names swapped, so that whichever the search calls first, one of the two
/// handlers leaves its prank second.
contract PranksFirst is Cheats {
    Door public immutable door = new Door();
    bool public called;

    function a() external {
        called = true;
        vm.startPrank(KEEPER);
    }

    function b() external {
        called = true;
    }

    function push() external {
        door.push();
    }
}

/// FAIL: b() then push().
contract InvPrankLeftSecondTest {
    PranksSecond handler = new PranksSecond();

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_door_stays_shut() public view {
        assert(!handler.door().open());
    }
}

/// FAIL: a() then push().
contract InvPrankLeftFirstTest {
    PranksFirst handler = new PranksFirst();

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_door_stays_shut() public view {
        assert(!handler.door().open());
    }
}
