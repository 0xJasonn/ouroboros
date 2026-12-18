// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Its calls run in name order. `a` breaks the invariant for one input, 7, which only the
/// solver finds: its 2^64 inputs are too many to enumerate, and with stage 2B off
/// (`--no-branch-solver`, in each test below) the branch checker can't solve a square. `b`
/// breaks it for every input, which the witness shows. `c` leaves a state of its own.
contract InvEarly {
    uint256 public stored;
    bool public flagged;
    uint256 public other;

    function a(uint256 x) external {
        require(x < 2 ** 64);
        stored = x;
    }

    function b() external {
        flagged = true;
    }

    function c() external {
        other = 1;
    }
}

/// FAIL at a(7): without early exit, the first failure in search order.
/// @custom:halmos --no-branch-solver
contract InvEarlyTest {
    InvEarly internal target;

    function setUp() public {
        target = new InvEarly();
    }

    function invariant_holds() public view {
        uint256 stored = target.stored();
        unchecked {
            assert(stored * stored != 49 && !target.flagged());
        }
    }
}

/// FAIL at b(): early exit reports the first failure a witness shows, and stops before c.
/// @custom:halmos --early-exit --no-branch-solver
contract InvEarlyExitTest {
    InvEarly internal target;

    function setUp() public {
        target = new InvEarly();
    }

    function invariant_holds() public view {
        uint256 stored = target.stored();
        unchecked {
            assert(stored * stored != 49 && !target.flagged());
        }
    }
}

/// FAIL at a(7): with early exit, a failure only the solver shows is judged once the
/// level is checked whole.
/// @custom:halmos --early-exit --no-branch-solver
contract InvEarlySolverTest {
    InvEarly internal target;

    function setUp() public {
        target = new InvEarly();
    }

    function invariant_not_seven() public view {
        uint256 stored = target.stored();
        unchecked {
            assert(stored * stored != 49);
        }
    }
}

/// Target calls that fail inside: `a` for one input, 7, which only the solver finds (as for
/// `InvEarly`, with `--no-branch-solver` in each test below), `b` always, which the witness
/// shows.
contract InvShared {
    uint256 public calls;

    function a(uint256 x) external {
        require(x < 2 ** 64);
        calls += 1;
        unchecked {
            assert(x * x != 49);
        }
    }

    function b() external {
        calls += 1;
        assert(false);
    }
}

/// Without early exit, a(7) fails every invariant.
/// @custom:halmos --no-branch-solver
contract InvSharedTest {
    InvShared internal target;

    function setUp() public {
        target = new InvShared();
    }

    function invariant_true() public pure {}
}

/// With early exit everywhere, the target calls' failures wait for the solver too, and b()
/// is reported.
/// @custom:halmos --early-exit --no-branch-solver
contract InvSharedEarlyTest {
    InvShared internal target;

    function setUp() public {
        target = new InvShared();
    }

    function invariant_true() public pure {}
}

/// One invariant with early exit and one without: the target calls are judged as in a run
/// without the flag, so both report a(7).
/// @custom:halmos --no-branch-solver
contract InvSharedMixedTest {
    InvShared internal target;

    function setUp() public {
        target = new InvShared();
    }

    /// @custom:halmos --early-exit
    function invariant_early() public pure {}

    function invariant_full() public pure {}
}

/// FAIL at a(7) or b(): with `--early-exit-fastest`, whichever failure is confirmed
/// first. invariant_true holds, so it gets every answer and is judged as without the flag.
/// @custom:halmos --early-exit-fastest --no-branch-solver
contract InvEarlyFastestTest {
    InvEarly internal target;

    function setUp() public {
        target = new InvEarly();
    }

    function invariant_holds() public view {
        uint256 stored = target.stored();
        unchecked {
            assert(stored * stored != 49 && !target.flagged());
        }
    }

    function invariant_true() public pure {}
}

/// Two calls that fail the invariant for one input each, which only the solver finds (as for
/// `InvEarly`, with `--no-branch-solver` in each test below).
contract InvOrder {
    uint256 public first;
    uint256 public second;

    function a(uint256 x) external {
        require(x < 2 ** 64);
        first = x;
    }

    function d(uint256 y) external {
        require(y < 2 ** 64);
        second = y;
    }
}

/// FAIL at a(7), the first failure in search order, even when d(8) is solved first.
/// @custom:halmos --early-exit --no-branch-solver
contract InvOrderTest {
    InvOrder internal target;

    function setUp() public {
        target = new InvOrder();
    }

    function invariant_order() public view {
        uint256 first = target.first();
        uint256 second = target.second();
        unchecked {
            assert(first * first != 49 && second * second != 64);
        }
    }
}

/// FAIL at a(7) or d(8): with `--early-exit-fastest`, whichever is solved first.
/// @custom:halmos --early-exit-fastest --no-branch-solver
contract InvOrderFastestTest {
    InvOrder internal target;

    function setUp() public {
        target = new InvOrder();
    }

    function invariant_order() public view {
        uint256 first = target.first();
        uint256 second = target.second();
        unchecked {
            assert(first * first != 49 && second * second != 64);
        }
    }
}

/// invariant_order FAILs at a(7), in search order, though invariant_fastest, in the same
/// run, takes d(8), solved first.
/// @custom:halmos --no-branch-solver
contract InvOrderMixedTest {
    InvOrder internal target;

    function setUp() public {
        target = new InvOrder();
    }

    /// @custom:halmos --early-exit
    function invariant_order() public view {
        uint256 first = target.first();
        uint256 second = target.second();
        unchecked {
            assert(first * first != 49 && second * second != 64);
        }
    }

    /// @custom:halmos --early-exit-fastest
    function invariant_fastest() public view {
        uint256 first = target.first();
        uint256 second = target.second();
        unchecked {
            assert(first * first != 49 && second * second != 64);
        }
    }
}

/// Target calls that fail inside for one input each, which only the solver finds (as for
/// `InvEarly`, with `--no-branch-solver` in each test below).
contract InvSharedOrder {
    uint256 public calls;

    function a(uint256 x) external {
        require(x < 2 ** 64);
        calls += 1;
        unchecked {
            assert(x * x != 49);
        }
    }

    function d(uint256 y) external {
        require(y < 2 ** 64);
        calls += 1;
        unchecked {
            assert(y * y != 64);
        }
    }
}

/// Both FAIL at a(7): failures inside target calls concern every invariant, so they are
/// judged in search order unless every invariant is under `--early-exit-fastest`.
/// @custom:halmos --no-branch-solver
contract InvSharedOrderMixedTest {
    InvSharedOrder internal target;

    function setUp() public {
        target = new InvSharedOrder();
    }

    /// @custom:halmos --early-exit
    function invariant_early() public pure {}

    /// @custom:halmos --early-exit-fastest
    function invariant_fastest() public pure {}
}
