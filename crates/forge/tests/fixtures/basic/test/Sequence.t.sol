// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

// A bug at the end of a 4-call chain: a withdrawal needs a lock a week old, which needs a
// deposit. withdraw pays a 10% bonus nothing funds, so the invariant fails only after
// deposit, lock, a warp of at least a week, and withdraw. The timestamp stays put between
// calls unless a handler warps it, as in forge's invariant runs.

contract Locker {
    uint256 public totalDeposited;
    uint256 public totalPaid;
    mapping(address => uint256) public deposited;
    mapping(address => uint256) public unlockAt;

    function deposit(uint256 amount) external {
        require(amount > 0 && amount < 1e30);
        deposited[msg.sender] += amount;
        totalDeposited += amount;
    }

    function lock() external {
        require(deposited[msg.sender] > 0 && unlockAt[msg.sender] == 0);
        unlockAt[msg.sender] = block.timestamp + 7 days;
    }

    function withdraw() external {
        require(unlockAt[msg.sender] != 0 && block.timestamp >= unlockAt[msg.sender]);
        uint256 amount = deposited[msg.sender];
        deposited[msg.sender] = 0;
        totalPaid += amount + amount / 10;
    }
}

/// The handler that moves time on, by at most a year a call.
contract Clock is Cheats {
    function warp(uint256 by) external {
        require(by <= 365 days);
        vm.warp(block.timestamp + by);
    }
}

/// FAILs after deposit, lock, warp and withdraw.
/// @custom:halmos --invariant-depth 4
contract SequenceTest {
    Locker internal locker;
    Clock internal clock;

    function setUp() public {
        locker = new Locker();
        clock = new Clock();
    }

    function invariant_paid_out() public view {
        assert(locker.totalPaid() <= locker.totalDeposited());
    }
}

/// BOUNDED: three calls can't reach the failure.
/// @custom:halmos --invariant-depth 3
contract SequenceShortTest {
    Locker internal locker;
    Clock internal clock;

    function setUp() public {
        locker = new Locker();
        clock = new Clock();
    }

    function invariant_paid_out() public view {
        assert(locker.totalPaid() <= locker.totalDeposited());
    }
}
