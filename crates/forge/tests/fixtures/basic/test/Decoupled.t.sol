// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Cheats} from "./Cheats.sol";

// Actions decoupled from the call that checks them, as in Uniswap V4: unlock calls back
// the caller, the actions run in that callback and only change deltas, and unlock checks
// at the end that every delta is settled. Coverage of each action alone says nothing about
// what a sequence inside one unlock can do. Here clear, meant to forgive dust, forgives
// any debt, so take then clear inside one unlock walks off with the tokens.

contract Singleton {
    uint256 public reserves = 1e24;
    uint256 public taken;
    uint256 public settled;
    bool internal unlocked;
    mapping(address => int256) public delta;

    modifier whenUnlocked() {
        require(unlocked);
        _;
    }

    function unlock() external {
        require(!unlocked);
        unlocked = true;
        Locker(msg.sender).unlockCallback();
        require(delta[msg.sender] == 0);
        unlocked = false;
    }

    function take(uint256 amount) external whenUnlocked {
        require(amount <= reserves);
        reserves -= amount;
        taken += amount;
        delta[msg.sender] -= int256(amount);
    }

    function settle(uint256 amount) external whenUnlocked {
        require(amount <= 1e30);
        reserves += amount;
        settled += amount;
        delta[msg.sender] += int256(amount);
    }

    function clear() external whenUnlocked {
        delta[msg.sender] = 0;
    }
}

interface Locker {
    function unlockCallback() external;
}

/// The handler: start unlocks, and the callback runs two of the handler's own functions
/// with symbolic arguments, each chosen by `svm.executeFromHere`.
contract SingletonHandler is Cheats, Locker {
    Singleton internal immutable singleton;

    constructor(Singleton target) {
        singleton = target;
    }

    function start() external {
        singleton.unlock();
    }

    function unlockCallback() external {
        require(msg.sender == address(singleton));
        svm.executeFromHere();
        svm.executeFromHere();
    }

    function take(uint256 amount) external {
        singleton.take(amount);
    }

    function settle(uint256 amount) external {
        singleton.settle(amount);
    }

    function clear() external {
        singleton.clear();
    }
}

/// FAILs in one start: take, then clear, inside the unlock.
/// @custom:halmos --invariant-depth 1
contract DecoupledTest {
    Singleton internal singleton;
    SingletonHandler internal handler;

    function setUp() public {
        singleton = new Singleton();
        handler = new SingletonHandler(singleton);
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_paid_for() public view {
        assert(singleton.taken() <= singleton.settled());
    }
}
