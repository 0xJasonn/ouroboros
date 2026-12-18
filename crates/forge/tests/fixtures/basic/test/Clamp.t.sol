// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Keeps whether its argument is its own remainder, as a protocol's `%` would.
contract Remainders {
    uint256 public last;

    function keep(uint256 x) external {
        last = x % 10 == x ? 0 : 1;
    }
}

/// Handlers on the test contract that clamp their arguments with Chimera's `between`, one of
/// them a `uint8`: the symbolic search reads each clamp as `vm.assume`, so neither forks into
/// a wrapping arm.
contract ClampHandlersTest {
    uint256 public total;
    uint256 public picked;

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(this);
    }

    function between(uint256 value, uint256 low, uint256 high) internal pure returns (uint256) {
        if (value < low || value > high) {
            return low + (value % (high - low + 1));
        }
        return value;
    }

    function handler_add(uint256 amount) public {
        total += between(amount, 10, 1000);
    }

    /// A narrow argument reaches the clamp widened to a word.
    function handler_pick(uint8 index) public {
        picked = between(index, 1, 3);
    }

    /// Two in-range amounts reach it, 777 and 1000.
    function invariant_total_is_not_1777() public view {
        assert(total != 1777);
    }

    function invariant_picked_is_at_most_three() public view {
        assert(picked <= 3);
    }
}

/// A target besides the test contract keeps its `%`: `keep(x)` with `x >= 10` breaks it.
contract ClampOtherTargetTest {
    Remainders internal remainders;

    function setUp() public {
        remainders = new Remainders();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(remainders);
    }

    function invariant_remainder_is_the_argument() public view {
        assert(remainders.last() == 0);
    }
}

/// A proof's own `%` keeps its meaning: `a = 10` breaks it.
contract ClampCheckTest {
    function check_remainder_is_the_argument(uint256 a) public pure {
        assert(a % 10 == a);
    }
}
