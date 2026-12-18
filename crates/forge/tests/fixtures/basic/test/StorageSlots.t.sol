// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Writes to mappings, nested mappings, struct fields and a bounded array, then reads
/// every one back: the slots never alias, which exploration decides without the solver.
contract StorageSlotsTest {
    struct Pair {
        uint256 y;
        uint256 z;
    }

    uint256 internal plain;
    mapping(uint256 => uint256) internal m1;
    mapping(uint256 => Pair) internal pairs;
    mapping(uint256 => mapping(uint256 => uint256)) internal m2;
    uint256[] internal items;

    function setUp() public {
        for (uint256 i = 0; i < 4; i++) {
            items.push(0);
        }
    }

    /// PASS: each value reads back.
    function check_slots_stay_apart(
        uint256 k1,
        uint256 v1,
        uint256 k2,
        uint256 v2,
        uint256 v3,
        uint256 k4,
        uint256 l4,
        uint256 v4,
        uint256 i5,
        uint256 v5,
        uint256 v6
    ) public {
        m1[k1] = v1;
        pairs[k2].y = v2;
        pairs[k2].z = v3;
        m2[k4][l4] = v4;
        items[i5] = v5;
        plain = v6;
        assert(m1[k1] == v1);
        assert(pairs[k2].y == v2);
        assert(pairs[k2].z == v3);
        assert(m2[k4][l4] == v4);
        assert(items[i5] == v5);
        assert(plain == v6);
    }

    /// FAIL: two keys of one mapping may be equal.
    function check_one_mapping_may_alias(uint256 a, uint256 b) public {
        m1[a] = 1;
        m1[b] = 2;
        assert(m1[a] == 1);
    }
}
