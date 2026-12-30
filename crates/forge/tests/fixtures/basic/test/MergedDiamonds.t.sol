// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Ternaries and short-circuit conditions, whose `JUMPI`s merge unless `--no-merge-diamonds`.
contract MergedDiamondsTest is Cheats {
    mapping(uint256 => uint256) internal balances;

    /// Passes: the larger of two words is at least each.
    function check_max_is_at_least_each(uint256 a, uint256 b) public pure {
        uint256 m = a > b ? a : b;
        assert(m >= a && m >= b);
    }

    /// Passes: a ternary inside a ternary picks one of its words, never one below `a`.
    function check_nested_ternary_picks_an_input(uint256 a, uint256 b, uint256 c) public pure {
        uint256 x = a < b ? (b < c ? c : b) : a;
        assert(x == a || x == b || x == c);
        assert(x >= a);
    }

    /// Passes: merged, the `&&` is a conjunction that bounds the size, so the hash's size
    /// is concrete on every path rather than stuck.
    function check_an_assumed_range_bounds_a_hash_size(uint256 size) public {
        vm.assume(40 <= size && size <= 64);
        bytes memory data = new bytes(size);
        assert(keccak256(data) != bytes32(0));
    }

    /// Passes on one path merged: inside each ternary's side, its own condition decides the
    /// checked subtraction's overflow check, so no side reverts and all three merge.
    function check_checked_ternaries_merge(uint256 a, uint256 b, uint256 c) public pure {
        uint256 x = a > b ? a - b : b - a;
        uint256 y = b > c ? b - c : c - b;
        uint256 z = a > c ? a - c : c - a;
        assert(x != 0 || a == b);
        assert(y != 0 || b == c);
        assert(z != 0 || a == c);
    }

    /// Passes on one path merged: each `if` multiplies `result` by `base`, which the code
    /// computes but which is 0 on every path, so the product stays linear and the sides
    /// merge, where a guard that counted only pushed constants forked at every `if`.
    function check_runtime_constant_factor_merges(uint256 x) public pure {
        uint256 base = 0;
        uint256 result = 0x100000000;
        unchecked {
            if (x & 0x1 != 0) result = result * base;
            base = base * base;
            if (x & 0x2 != 0) result = result * base;
            base = base * base;
            if (x & 0x4 != 0) result = result * base;
            base = base * base;
            if (x & 0x8 != 0) result = result * base;
        }
        assert(result <= 0x100000000);
    }

    /// Passes on one path merged: each `if` leaves two different constants, which reach no
    /// sink, so they merge into an `ite` where forking leaves one path per subset.
    function check_constant_sides_merge(uint256 x) public pure {
        uint256 result = 1;
        unchecked {
            if (x & 0x1 != 0) result = result * 2;
            if (x & 0x2 != 0) result = result * 3;
            if (x & 0x4 != 0) result = result * 5;
            if (x & 0x8 != 0) result = result * 7;
        }
        assert(result > 0);
    }

    /// Passes on three paths merged where forking takes four: the index reaches the store,
    /// which needs it as a value, so the first `if`, which leaves 1 or 2, forks; the second
    /// merges where both its sides leave 2.
    function check_constant_index_merges_only_equal_sides(uint256 x) public pure {
        uint256[4] memory a;
        uint256 i = 1;
        if (x & 1 != 0) i = 2;
        if (x & 2 != 0) i = 2;
        a[i] = 5;
        assert(a[1] + a[2] == 5);
    }

    /// Fails where the ternary picks key 7: the write lands in the slot the assert reads.
    function check_ternary_storage_key(bool pick, uint256 a, uint256 b) public {
        balances[pick ? a : b] = 5;
        assert(balances[7] != 5);
    }
}
