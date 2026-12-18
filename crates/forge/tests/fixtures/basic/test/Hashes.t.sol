// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Final queries assume what real Keccak-256 hashes do; the replay checks each failure
/// with the real hash.
contract HashesTest {
    mapping(address => uint256) internal balances; // slot 0
    uint256 internal next; // slot 1
    mapping(uint256 => bytes32[]) internal lists; // slot 2

    /// PASS: distinct inputs hash differently.
    function check_distinct_inputs(bytes32 a, bytes32 b) public pure {
        if (a != b) assert(keccak256(abi.encode(a)) != keccak256(abi.encode(b)));
    }

    /// PASS: inputs of different lengths hash differently.
    function check_different_lengths(bytes1 a, bytes2 b) public pure {
        assert(keccak256(abi.encodePacked(a)) != keccak256(abi.encodePacked(b)));
    }

    /// PASS: no input but the empty one hashes to the empty hash.
    function check_not_the_empty_hash(bytes1 a) public pure {
        assert(keccak256(abi.encodePacked(a)) != keccak256(""));
    }

    /// PASS: two accounts' mapping slots differ.
    function check_mapping_slots(address x, address y) public {
        balances[x] = 1;
        balances[y] = 2;
        if (x != y) assert(balances[x] == 1);
    }

    /// PASS: a mapping entry's slot is never a plain variable's.
    function check_mapping_vs_small_slot(address x) public {
        balances[x] = 5;
        assert(next == 0);
    }

    /// PASS: one list's length slot is never another slot's neighbour: the length sits at
    /// a hash, its elements at another hash plus 0 and 1.
    function check_neighbouring_slots(uint256 k, bytes32 a, bytes32 b) public {
        lists[k].push(a);
        lists[k].push(b);
        assert(lists[k].length == 2);
        assert(lists[k][0] == a);
    }

    /// PASS: distinct inputs' hashes differ in some bit. The pool decides `==` between
    /// hashes from their inputs; through an XOR, only the final query's axioms do.
    function check_distinct_inputs_xor(bytes32 a, bytes32 b) public pure {
        if (a != b) assert((keccak256(abi.encode(a)) ^ keccak256(abi.encode(b))) != 0);
    }

    /// FAIL: equal inputs collide, which the real hash confirms.
    function check_equal_inputs(bytes32 a, bytes32 b) public pure {
        assert(keccak256(abi.encode(a)) != keccak256(abi.encode(b)));
    }
}
