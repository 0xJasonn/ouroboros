// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Reads at symbolic keys over slots setUp wrote: each is compared with them by key, as
/// the engine decodes the slots, so the solver needs no hash.
contract StorageKeysTest {
    struct Ilk {
        uint256 art;
        uint256 rate;
    }

    struct Pair {
        uint256 y;
        uint256 z;
    }

    mapping(bytes32 => Ilk) internal ilks;
    mapping(uint256 => mapping(uint256 => uint256)) internal nested;
    Pair[] internal pairs;
    mapping(uint256 => uint256) internal plain;

    function setUp() public {
        // Concrete execution folds this slot to keccak256("gold" . 2) + 1.
        ilks["gold"].rate = 10 ** 27;
        nested[1][2] = 7;
        pairs.push(Pair(0, 0));
        pairs.push(Pair(0, 9));
        plain[3] = 5;
    }

    /// PASS: a struct field of a mapping entry setUp wrote.
    function check_rate(bytes32 ilk) public view {
        if (ilk == "gold") {
            assert(ilks[ilk].rate == 10 ** 27);
        } else {
            assert(ilks[ilk].rate == 0);
        }
    }

    /// FAIL at ilk = "gold": the read finds setUp's write.
    function check_rate_may_be_set(bytes32 ilk) public view {
        assert(ilks[ilk].rate == 0);
    }

    /// PASS: a mapping of mappings.
    function check_nested(uint256 a, uint256 b) public view {
        assert(nested[a][b] == (a == 1 && b == 2 ? 7 : 0));
    }

    /// PASS: a field of an array element.
    function check_array_of_structs(uint256 i) public view {
        require(i < 2);
        assert(pairs[i].z == (i == 1 ? 9 : 0));
    }

    /// PASS: the path's write of zero overrides setUp's 5.
    function check_zero_overrides(uint256 k) public {
        plain[3] = 0;
        assert(plain[k] == 0);
    }
}
