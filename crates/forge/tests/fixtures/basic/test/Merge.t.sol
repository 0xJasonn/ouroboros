// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `set`'s two paths store the same input and differ only in the event they emit, so merged
/// (the default) they leave one state. `pick`'s paths store different values and stay
/// apart.
contract Merged {
    event Big();
    event Small();

    uint256 public stored;
    uint256 public picked;

    function set(uint256 x) external {
        if (x > 10) {
            emit Big();
        } else {
            emit Small();
        }
        stored = x;
    }

    function pick(uint256 x) external {
        if (x > 10) {
            picked = 1;
        } else {
            picked = 2;
        }
    }
}

/// FAIL for both: setUp's state, then two from `set` and two from `pick`.
/// @custom:halmos --invariant-depth 1 --no-merge-siblings
contract InvUnmergedTest {
    Merged internal target;

    function setUp() public {
        target = new Merged();
    }

    function invariant_small() public view {
        assert(target.stored() != 3);
    }

    function invariant_big() public view {
        assert(target.stored() != 30);
    }
}

/// FAIL for both, from `set`'s one merged state: whichever side its witness took, one
/// invariant fails only through the other side.
/// @custom:halmos --invariant-depth 1
contract InvMergedTest {
    Merged internal target;

    function setUp() public {
        target = new Merged();
    }

    function invariant_small() public view {
        assert(target.stored() != 3);
    }

    function invariant_big() public view {
        assert(target.stored() != 30);
    }
}

/// SmarTrim's subsumption check drops `x`'s link to `y` through `setXY` and prunes the
/// sequence this needs: setXY(k) for k != 0, inc(), check().
contract Correlated {
    uint256 public x;
    uint256 public y;
    uint256 public checks;

    function setXY(uint256 k) external {
        x = k;
        y = k;
    }

    function inc() external {
        require(y < 1000);
        y = y + 1;
    }

    function check() external {
        checks += 1;
        assert(x == 0 || y != x + 1);
    }
}

/// FAIL at depth 3, through the failed assert in `check`.
/// @custom:halmos --invariant-depth 3
contract InvCorrelatedTest {
    Correlated internal target;

    function setUp() public {
        target = new Correlated();
    }

    function invariant_true() public view {}
}
