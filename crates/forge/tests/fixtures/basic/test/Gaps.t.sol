// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A branch behind the one square root of a constant. The directed calls set an argument to a
// word it is compared with, or move it by what its operand lacks, neither of which solves a
// product: the engine is asked for it (`fuzz --symbolic-worker`), and the fuzzer's guesses
// climb to it by how close their squares come. The branch runs in the forwarder's account, as
// code behind a proxy does. `tests/fuzz.rs` runs it both ways.

contract GapSquare {
    uint256 public hits;

    function guess(uint256 x) external {
        if (x < 1e9 && x * x == 1_234_321) {
            hits += 1;
        }
    }
}

/// Runs `GapSquare`'s code in its own storage.
contract GapForward {
    uint256 public hits;
    address internal immutable square = address(new GapSquare());

    function guess(uint256) external {
        (bool ok,) = square.delegatecall(msg.data);
        require(ok);
    }

    event Tried(uint256 x);

    /// Reverts at the square root alone: a path that reaches the branch there reverts.
    function refuse(uint256 x) external {
        if (x < 1e9 && x * x == 1_234_321) {
            revert();
        }
        emit Tried(x);
    }
}

/// invariant_never_hit FAILs after guess(1111), which the symbolic runner finds, and the
/// fuzzer with `--symbolic-worker` or by branch distance.
contract GapTest {
    GapForward internal forward;

    function setUp() public {
        forward = new GapForward();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(forward);
    }

    function invariant_never_hit() public view {
        assert(forward.hits() == 0);
    }
}
