// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// Halmos-style tests in a project with fuzzer settings, without forge's `Test`: run as
/// tests, not as a Chimera tester.
contract SymbolicChecks {
    function check_fails_on_42(uint256 x) public pure {
        assert(x != 42);
    }
}
