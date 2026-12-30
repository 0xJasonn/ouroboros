// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface Vm {
    function assume(bool condition) external pure;
}

/// argotorg/hevm#1288: a mapping key chosen by a branch. Merged, the key is an `ite` of two
/// addresses, and its slot's hash must not alias slot 257, the one literal slot written.
contract MergedMappingKeyTest {
    mapping(address => mapping(address => uint256)) allowance;
    uint256[257] other;

    function check_merged_key_does_not_alias_a_literal_slot(uint256 k, uint256 amount) public {
        other[256] = 1;
        address owner = k % 2 == 0 ? address(0x1312) : address(0xA11CE);
        if (amount <= allowance[owner][address(0xBEEF)]) assert(amount == 0);
    }
}

contract Target {
    fallback() external {}
}

/// argotorg/hevm#1292 and #1293: calls to a symbolic address after assumptions that
/// contradict each other are unreachable; the controls are a literal target and a reachable
/// call.
contract SymbolicCallTargetTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Target t;

    function setUp() public {
        t = new Target();
    }

    function impossible(uint256 a, uint256 b, uint256 c) internal pure {
        vm.assume(a < b);
        vm.assume(b < c);
        vm.assume(c < a);
    }

    function check_one(bool path, uint256 a, uint256 b, uint256 c, uint160 to) public {
        if (path) return;
        impossible(a, b, c);
        (bool ok,) = address(to).call("");
        ok;
    }

    function check_three(bool path, uint256 a, uint256 b, uint256 c, uint160 x, uint160 y, uint160 z)
        public
    {
        if (path) return;
        impossible(a, b, c);
        (bool ok,) = address(x).call("");
        (ok,) = address(y).call("");
        (ok,) = address(z).call("");
        ok;
    }

    function check_control_literal(bool path, uint256 a, uint256 b, uint256 c) public {
        if (path) return;
        impossible(a, b, c);
        (bool ok,) = address(t).call("");
        ok;
    }

    function check_control_reachable(bool path, uint160 to) public {
        if (path) return;
        vm.assume(to ^ 1 == uint160(address(t)) ^ 1);
        (bool ok,) = address(to).call("");
        assert(!ok);
    }
}

/// argotorg/hevm#1295: ABDK's `pow(0, x)` loop over 64-bit chunks. The `if` in the body is a
/// diamond each trip, which merging joins, so only the loop's condition forks.
contract BitTestsInLoopTest {
    function check_a_nonzero_chunk_clears_the_result(uint256 x) public pure {
        require(x != 0);
        uint256 result = 1;
        while (x != 0) {
            if (uint64(x) != 0) result = 0;
            x >>= 64;
        }
        assert(result == 0);
    }
}
