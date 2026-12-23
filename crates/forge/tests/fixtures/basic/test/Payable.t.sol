// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Payable targets are sent value, at most what the sender holds, which it pays: the
// default senders 0x10000, 0x20000 and 0x30000 hold 2^96 - 1 wei each, as the test
// contract does.

contract Jar {
    function fill() external payable {}

    function plain() external {}
}

/// BOUNDED at depth 1, never FAIL: one call brings at most one sender's balance.
/// @custom:halmos --invariant-depth 1
contract PayableCapTest {
    Jar internal jar;

    function setUp() public {
        jar = new Jar();
    }

    function invariant_one_balance_at_most() public view {
        assert(address(jar).balance <= type(uint96).max);
    }
}

/// FAILs at depth 2: two funded senders fill the jar.
/// @custom:halmos --invariant-depth 2
contract PayableTwiceTest {
    Jar internal jar;

    function setUp() public {
        jar = new Jar();
    }

    function invariant_one_balance_at_most() public view {
        assert(address(jar).balance <= type(uint96).max);
    }
}

/// As PayableTwiceTest, but the constructor looks at the default senders first, before
/// they are funded: the replay must still fund them, or its counterexample can't pay.
/// @custom:halmos --invariant-depth 2
contract PayableSeenTest {
    Jar internal jar;
    uint256 internal seen;

    constructor() {
        seen = address(0x10000).balance + address(0x20000).balance + address(0x30000).balance;
    }

    function setUp() public {
        jar = new Jar();
    }

    function invariant_one_balance_at_most() public view {
        assert(address(jar).balance <= type(uint96).max);
    }
}

contract Flag {
    bool public raised;

    function raise(uint256 x) external payable {
        if (x > 1000) raised = true;
    }
}

/// FAILs at depth 1: raise(x) for any x above 1000, with any value. The fuzzer's
/// counterexample, shrunk, is that one call, sending nothing and waiting for nothing.
/// @custom:halmos --invariant-depth 1
contract ShrinkTest {
    Flag internal flag;

    function setUp() public {
        flag = new Flag();
    }

    function invariant_never_raised() public view {
        assert(!flag.raised());
    }
}

contract Till {
    uint256 internal constant PRICE = 31_337_000_123;

    bool public paid;

    function pay() external payable {
        if (msg.value == PRICE) paid = true;
    }
}

/// FAILs at depth 1: pay() sent exactly PRICE, a constant of the code the fuzzer draws a
/// payable call's value from (the dictionary arm of the value draw).
/// @custom:halmos --invariant-depth 1
contract ValueConstantTest {
    Till internal till;

    function setUp() public {
        till = new Till();
    }

    function invariant_never_paid() public view {
        assert(!till.paid());
    }
}

contract Escrow {
    bool public matched;

    // Compared through their hashes, so no comparison holds both words for the fuzzer's
    // input-to-state hints to copy one into the other.
    function deposit(uint64 amount) external payable {
        if (amount >> 10 != 0 && keccak256(abi.encode(msg.value)) == keccak256(abi.encode(amount))) {
            matched = true;
        }
    }
}

/// FAILs at depth 1: deposit(amount) sent exactly amount, at least 1024 so neither a small
/// draw nor a dictionary word matches both: the value coupled to an argument.
/// @custom:halmos --invariant-depth 1
contract ValueArgumentTest {
    Escrow internal escrow;

    function setUp() public {
        escrow = new Escrow();
    }

    function invariant_never_matched() public view {
        assert(!escrow.matched());
    }
}

contract Gate {
    uint256 internal immutable opened = block.timestamp;
    bool public passed;

    function pass(uint256 x, int256 y) external payable {
        if (x > 1000 && y < -1000 && msg.value >= 5000 && block.timestamp >= opened + 3600) {
            passed = true;
        }
    }
}

/// FAILs at depth 1: pass(x, y) with x above 1000 and y below -1000, at least 5000 wei, an
/// hour after setUp. The fuzzer's counterexample, shrunk, is that one call at each
/// threshold: x = 1001, y = -1001, 5000 wei, waiting 3600 seconds and no blocks.
/// @custom:halmos --invariant-depth 1
contract ShrinkThresholdsTest {
    Gate internal gate;

    function setUp() public {
        gate = new Gate();
    }

    function invariant_never_passed() public view {
        assert(!gate.passed());
    }
}

contract Tally {
    uint256 public bumps;

    function bump() external {
        bumps += 1;
    }
}

/// FAILs at depth 2: any two bumps, from any senders. The fuzzer's counterexample, shrunk,
/// sends both from one sender.
/// @custom:halmos --invariant-depth 2
contract ShrinkSendersTest {
    Tally internal tally;

    function setUp() public {
        tally = new Tally();
    }

    function invariant_bumped_once_at_most() public view {
        assert(tally.bumps() < 2);
    }
}
