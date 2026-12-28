// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Thirteen exclusive tests on one argument, each guarding a transient write (a state change,
// so pruning keeps the branch, that leaves no storage behind), give the function 2^13 static
// paths, more than the frontier lists gaps for, though calls reach only fourteen of them.
// Behind them, the product guard of `WorkerProduct.t.sol`. With no gap listed, the engine is
// never asked for that branch alone; the symbolic worker's search from setUp's state solves it.

contract Wide {
    bool public hit;

    function poke(uint8 k, uint64 a, uint64 b) external {
        unchecked {
            if (k == 1) assembly { tstore(1, 1) }
            if (k == 2) assembly { tstore(2, 1) }
            if (k == 3) assembly { tstore(3, 1) }
            if (k == 4) assembly { tstore(4, 1) }
            if (k == 5) assembly { tstore(5, 1) }
            if (k == 6) assembly { tstore(6, 1) }
            if (k == 7) assembly { tstore(7, 1) }
            if (k == 8) assembly { tstore(8, 1) }
            if (k == 9) assembly { tstore(9, 1) }
            if (k == 10) assembly { tstore(10, 1) }
            if (k == 11) assembly { tstore(11, 1) }
            if (k == 12) assembly { tstore(12, 1) }
            if (k == 13) assembly { tstore(13, 1) }
            if (a > 2 && b > 2 && a < 2 ** 63 - 1 && b < 2 ** 63 - 1 && a * b == 0x1234567890abcdef) {
                hit = true;
            }
        }
    }
}

/// FAILs at depth 1 with the worker: poke(k, a, b) with a, b in (2, 2^63 - 1) and a * b =
/// 0x1234567890abcdef mod 2^64. The bound leaves out b = 2^64 - 1, a = -0x1234567890abcdef,
/// which the fuzzer's edge values reach on their own.
/// @custom:halmos --invariant-depth 1
contract WorkerWideTest {
    Wide internal wide;

    function setUp() public {
        wide = new Wide();
    }

    function invariant_never_hit() public view {
        assert(!wide.hit());
    }
}

// One gate for every stage, through a stored secret (Foundry's `symbolic_live_retries_shared_gate`):
// once the first stage is solved, both sides of the gate have run, and the next stage needs the
// gate solved again over the storage the first left.
contract Staged {
    uint256 public stage;
    uint256[3] internal secrets = [
        uint256(0xdeadbeef123456789abcdef01234567890),
        0xabcdef019876543210fedcba9876543210,
        0x1234567890abcdef1234567890abcdef12
    ];

    function step(uint256 x, uint256 y) external {
        unchecked {
            if (stage < 3 && x * 3 + y * 5 == secrets[stage]) stage++;
        }
    }
}

/// FAILs at depth 3 with the worker: three calls to step, each solving the gate for its stage
/// in a job from the storage the stage before left.
/// @custom:halmos --invariant-depth 3
contract WorkerStagedTest {
    Staged internal staged;

    function setUp() public {
        staged = new Staged();
    }

    function invariant_below_three() public view {
        assert(staged.stage() < 3);
    }
}

interface StagedVm {
    function assertLt(uint256 left, uint256 right) external pure;
}

/// `WorkerStagedTest` with the invariant written as forge-std writes `assertLt`: the comparison
/// runs in the cheat, so only its recorded operands show the campaign the second stage comes
/// closer to failing.
/// @custom:halmos --invariant-depth 3
contract WorkerStagedCheatTest {
    StagedVm internal constant vm = StagedVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Staged internal staged;

    function setUp() public {
        staged = new Staged();
    }

    function invariant_below_three() public view {
        vm.assertLt(staged.stage(), 3);
    }
}
