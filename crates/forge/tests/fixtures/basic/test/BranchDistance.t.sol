// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A lock that opens for one `uint64` only, compared after a transform: no constant of the
/// code, nor any word a call compares an argument with, is the guess that opens it. Every
/// guess is stored, so a call that comes closer leaves a state of its own to guess again from.
contract DistanceLock {
    uint256 public last;
    bool public opened;

    function guess(uint64 x) external {
        last = x;
        if (uint256(x) * 7 + 3 == 0x7f6e5d4c3b27) opened = true;
    }
}

/// FAILs at depth 1: guess 0x123456789abc.
/// @custom:halmos --invariant-depth 1
contract InvDistanceLockTest {
    DistanceLock internal lock;

    function setUp() public {
        lock = new DistanceLock();
    }

    function invariant_closed() public view {
        assert(!lock.opened());
    }
}

/// Stores every guess and compares none: the comparison is the invariant's alone.
contract DistanceStore {
    uint256 public last;

    function guess(uint64 x) external {
        last = x;
    }
}

/// `InvDistanceLockTest`'s lock with its equality moved into the invariant, whose comparisons
/// the fuzzer doesn't score: no state is kept for coming closer to it.
/// FAILs at depth 1: guess 0x123456789abc.
/// @custom:halmos --invariant-depth 1
contract InvAssertDistanceTest {
    DistanceStore internal store;

    function setUp() public {
        store = new DistanceStore();
    }

    function invariant_unguessed() public view {
        assert(store.last() * 7 + 3 != 0x7f6e5d4c3b27);
    }
}
