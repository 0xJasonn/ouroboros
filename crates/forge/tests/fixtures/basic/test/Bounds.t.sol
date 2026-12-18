// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// f's calls revert for every length the run tries (0, 65 and 1024 bytes), and only a call
/// of length 3 sets `hit`.
contract BoundsTarget {
    bool public hit;

    function f(bytes calldata data) external {
        require(data.length == 3);
        hit = true;
    }

    function g(uint256) external {}
}

contract BoundsTest is Cheats {
    BoundsTarget internal target;

    function setUp() public {
        target = new BoundsTarget();
    }

    /// PASS: no limit applies.
    function check_static(uint256 x) public pure {
        assert(x == x);
    }

    /// BOUNDED: only these lengths of `b`.
    function check_dynamic(bytes memory b) public pure {
        assert(b.length == b.length);
    }

    /// BOUNDED: the loop is cut, and `a` takes only these lengths.
    function check_loop_and_lengths(uint256[] memory a, uint256 n) public pure {
        uint256 count;
        for (uint256 i = 0; i < n; i++) {
            count += 1;
        }
        assert(count == n || a.length > 0);
    }

    /// BOUNDED: no passing path calls f, yet f's lengths limit the verdict, since f at
    /// another length breaks the assertion (check_f_at_length_three).
    function check_untaken_choice_bounds() public {
        (bool ok,) = address(target).call(svm.createCalldata("BoundsTarget"));
        require(ok);
        assert(!target.hit());
    }

    /// FAIL: f at length 3.
    function check_f_at_length_three() public {
        target.f(hex"010203");
        assert(!target.hit());
    }
}

/// setUp's createCalldata limits every test: the states it starts from come only from
/// the lengths setUp tried.
contract BoundsSetUpTest is Cheats {
    BoundsTarget internal target;

    function setUp() public {
        target = new BoundsTarget();
        (bool ok,) = address(target).call(svm.createCalldata("BoundsTarget"));
        ok;
    }

    /// BOUNDED: only these lengths of f's data, in setUp.
    function check_not_hit() public view {
        assert(!target.hit());
    }
}

contract BoundsFlag {
    bool public set;

    function raise() external {
        set = true;
    }
}

/// From setUp's state, one call raises the flag, and a second reaches nothing new.
contract InvClosesTest {
    BoundsFlag internal flag;

    function setUp() public {
        flag = new BoundsFlag();
    }

    /// PASS: the search closes at depth 2.
    function invariant_true() public view {
        assert(address(flag) != address(0));
    }

    /// BOUNDED at depth 1: a state is left at depth 1, and its level 2 isn't explored for
    /// this invariant's sake, though it would come back empty.
    /// @custom:halmos --invariant-depth 1
    function invariant_true_at_depth_one() public view {
        assert(address(flag) != address(0));
    }
}

contract BoundsStore {
    uint256 public last;

    function put(bytes calldata data) external {
        last = data.length;
    }
}

contract InvDynamicHandlerTest {
    BoundsStore internal store;

    function setUp() public {
        store = new BoundsStore();
    }

    /// BOUNDED: put's data takes only these lengths. The search itself closes.
    function invariant_true() public view {
        assert(store.last() != 7);
    }
}

/// The invariant's own createCalldata limits it.
contract InvCreateCalldataTest is Cheats {
    BoundsFlag internal flag;

    function setUp() public {
        flag = new BoundsFlag();
    }

    /// BOUNDED: only these lengths of f's data, in the invariant. The search closes.
    function invariant_not_hit() public {
        BoundsTarget target = new BoundsTarget();
        (bool ok,) = address(target).call(svm.createCalldata("BoundsTarget"));
        ok;
        assert(!target.hit());
    }
}

contract BoundsCaller is Cheats {
    BoundsTarget public target = new BoundsTarget();

    function poke() external {
        (bool ok,) = address(target).call(svm.createCalldata("BoundsTarget"));
        ok;
    }
}

/// A handler's createCalldata limits the invariants checked after it.
contract InvCreateCalldataHandlerTest {
    BoundsCaller internal caller;

    function setUp() public {
        caller = new BoundsCaller();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(caller);
    }

    /// BOUNDED: only these lengths of f's data, in poke; the search closes at depth 1.
    function invariant_not_hit() public view {
        assert(!caller.target().hit());
    }
}

/// Memory past the engine's former 16 MiB cap, which forge's 2^30 gas still pays for.
contract MemoryCapTest {
    /// PASS: 20 MB of memory is explored, not halted.
    function check_large_memory() public pure {
        bytes memory b = new bytes(20_000_000);
        b[19_999_999] = 0x01;
        assert(b[19_999_999] == 0x01);
    }

    /// FAIL, replayed on the concrete interpreter with forge's gas.
    function check_large_memory_fails(uint8 x) public pure {
        bytes memory b = new bytes(20_000_000);
        b[19_999_999] = bytes1(x);
        assert(b[19_999_999] != 0x07);
    }

    /// REVERT_ALL: 30 MB costs more gas than a transaction has.
    function check_memory_past_the_gas() public pure {
        bytes memory b = new bytes(30_000_000);
        b[0] = 0x01;
    }
}
