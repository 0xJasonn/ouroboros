// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Forge's names for symbolic tests: any function starting `check` or `prove`. None has the
/// `check_` prefix, so the contract is a test contract only by these names.
contract NamesTest {
    function checkNoUnderscore(uint8 x) public pure {
        assert(x != 7);
    }

    function prove_with_underscore(uint8 x) public pure {
        assert(x != 8);
    }

    function proveNoUnderscore(uint8 x) public pure {
        assert(uint256(x) < 256);
    }

    /// Not a test: it would fail if run.
    function helper(uint8 x) public pure {
        assert(x != 9);
    }
}
