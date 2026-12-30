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

/// `deploy` is stuck on an artifact an environment variable names, and `echo` forks in the code of
/// an account at an address one gives.
contract Named is Cheats {
    address internal immutable at;
    uint256 public last;

    constructor(address at_) {
        at = at_;
    }

    function deploy() external {
        vm.deployCode(vm.envString("OUROBOROS_TEST_FAKE_KEY"));
    }

    function echo(uint256 value) external {
        // PUSH0 CALLDATALOAD PUSH1 5 JUMPI STOP JUMPDEST STOP
        (bool ok,) = at.call(abi.encode(value));
        last = ok ? value : 0;
    }
}

/// STUCK in `deploy`, whose reason, and the place of the fork in `echo`, hold the variable's value.
/// @custom:halmos --invariant-depth 1
contract DiagnoseEnvNamesTest is Cheats {
    Named internal named;

    function setUp() public {
        address at = address(uint160(vm.envUint("OUROBOROS_TEST_FAKE_KEY")));
        vm.etch(at, hex"5f35600557005b00");
        named = new Named(at);
    }

    function invariant_true() public pure {}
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
