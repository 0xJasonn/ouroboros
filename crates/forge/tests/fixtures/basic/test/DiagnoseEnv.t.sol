// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// No value makes `put` store 1, as no square is 2, but that is a product the branch
/// checker can't decide: each run has a branch query and a reachability query for the
/// solvers, and a state from the other side, which writes storage.
contract Box {
    uint256 public held;

    function put(uint256 value) external {
        unchecked {
            held = value * value == 2 ? 1 : 2;
        }
    }
}

/// Writes the slot whose number is `slot`.
contract Slotted {
    uint256 internal immutable slot;

    constructor(uint256 slot_) {
        slot = slot_;
    }

    function fill() external {
        uint256 at = slot;
        assembly {
            sstore(at, 1)
        }
    }
}

/// setUp keeps an environment variable's value in storage, where a state file under
/// `--diagnose` would print it, and as a slot's number, which an `access` event would name.
/// @custom:halmos --invariant-depth 1
contract DiagnoseEnvTest is Cheats {
    uint256 internal key;
    Box internal box;
    Slotted internal slotted;

    function setUp() public {
        key = vm.envUint("OUROBOROS_TEST_FAKE_KEY");
        box = new Box();
        slotted = new Slotted(key);
    }

    function invariant_key_kept() public view {
        assert(key != 0);
    }
}

/// `stash` creates from initcode at a symbolic offset, and the path is stuck. `check`
/// reverts, fails or leaves the state as it was, and `mark` makes a new state.
contract Digest {
    bytes32 public h;
    bool public marked;

    /// Creates from initcode at a symbolic offset, which the engine can't follow, and too
    /// small for memory to run out.
    function stash(uint256 x) external {
        h = bytes32(x);
        assembly {
            pop(create(0, and(x, 31), 1))
        }
    }

    event Checked(uint256 x);

    function check(uint256 x) external {
        require(x != 7);
        assert(x != 5);
        emit Checked(x);
    }

    function mark() external {
        marked = true;
    }
}

/// The same search with no environment read, so `--diagnose` writes every file. FAIL, from
/// `check(5)`.
/// @custom:halmos --invariant-depth 1
contract DiagnoseQueriesTest {
    Box internal box;
    Digest internal digest;

    function setUp() public {
        box = new Box();
        digest = new Digest();
    }

    function invariant_true() public pure {}
}
