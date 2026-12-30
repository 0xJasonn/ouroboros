// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `step` counts towards the failure and `poke` sets a flag, both with concrete states.
/// `add` folds a symbolic value into `sum`, so each number of adds since the start is a
/// state of its own.
contract InvConcreteFirst {
    uint256 public sum;
    bool public poked;
    uint256 public count;

    function add(uint256 x) external {
        unchecked {
            sum = sum * 3 + x;
        }
    }

    function poke() external {
        poked = true;
    }

    function step() external {
        count += 1;
    }
}

/// FAIL after four steps: breadth first at depth 4, with every mix of calls built at each
/// shallower depth; with `--concrete-first`, at depth 5, after a poke, having extended one
/// concrete state per depth.
/// @custom:halmos --invariant-depth 5 --early-exit
contract InvConcreteFirstTest {
    InvConcreteFirst internal target;

    function setUp() public {
        target = new InvConcreteFirst();
    }

    function invariant_countBelowFour() public view {
        assert(target.count() < 4);
    }
}

/// [`InvConcreteFirst`] with its functions renamed to sort in another order: every search
/// order must make the same search of it.
contract InvConcreteFirstRenamed {
    uint256 public sum;
    bool public poked;
    uint256 public count;

    function zAdd(uint256 x) external {
        unchecked {
            sum = sum * 3 + x;
        }
    }

    function yPoke() external {
        poked = true;
    }

    function aStep() external {
        count += 1;
    }
}

/// @custom:halmos --invariant-depth 5 --early-exit
contract InvConcreteFirstRenamedTest {
    InvConcreteFirstRenamed internal target;

    function setUp() public {
        target = new InvConcreteFirstRenamed();
    }

    function invariant_countBelowFour() public view {
        assert(target.count() < 4);
    }
}
