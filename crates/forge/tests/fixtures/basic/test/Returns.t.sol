// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A lock opened by a code worked out at run time, so it is no literal and in no storage
// slot: a fuzzer finds it only by reading what a call returns or emits.

contract ToldLock {
    bool public opened;
    uint256 public told;

    // Not a view: forge targets no view or pure function.
    function tell() external returns (uint256) {
        told += 1;
        return code();
    }

    function code() public view returns (uint256) {
        return uint256(keccak256(abi.encode(address(this))));
    }

    function open(uint256 guess) external {
        if (guess == code()) opened = true;
    }
}

contract EmittingLock {
    event Code(address indexed lock, uint256 code);

    bool public opened;

    function ping() external {
        emit Code(address(this), code());
    }

    function open(uint256 guess) external {
        if (guess == code()) opened = true;
    }

    function code() internal view returns (uint256) {
        return uint256(keccak256(abi.encode(address(this))));
    }
}

/// FAILs at depth 1: open with the code tell() returns.
/// @custom:halmos --invariant-depth 1
contract ReturnedCodeTest {
    ToldLock internal lock;

    function setUp() public {
        lock = new ToldLock();
    }

    function invariant_closed() public view {
        assert(!lock.opened());
    }
}

/// FAILs at depth 1: open with the code ping() emits.
/// @custom:halmos --invariant-depth 1
contract EmittedCodeTest {
    EmittingLock internal lock;

    function setUp() public {
        lock = new EmittingLock();
    }

    function invariant_closed() public view {
        assert(!lock.opened());
    }
}

// A lock whose code is worked out at run time and only stored: no call returns or emits it,
// so a fuzzer finds it only by reading the lock's storage in the state it calls from.
contract StoredLock {
    bool public opened;
    uint256 internal code;

    function set() external {
        code = uint256(keccak256(abi.encode(address(this), msg.sender)));
    }

    function open(uint256 guess) external {
        if (code != 0 && guess == code) opened = true;
    }
}

/// FAILs at depth 2: set, then open with the code set stored.
/// @custom:halmos --invariant-depth 2
contract StoredCodeTest {
    StoredLock internal lock;

    function setUp() public {
        lock = new StoredLock();
    }

    function invariant_closed() public view {
        assert(!lock.opened());
    }
}

// A lock whose code is worked out at run time and only compared: no call returns, emits or
// stores it, so a fuzzer finds it only from the comparison a wrong guess makes.
contract ComparedLock {
    bool public opened;

    function open(uint256 guess) external {
        if (guess == uint256(keccak256(abi.encode(address(this), "compared")))) opened = true;
    }
}

/// FAILs at depth 1: open with the code it compares a guess with.
/// @custom:halmos --invariant-depth 1
contract ComparedCodeTest {
    ComparedLock internal lock;

    function setUp() public {
        lock = new ComparedLock();
    }

    function invariant_closed() public view {
        assert(!lock.opened());
    }
}
