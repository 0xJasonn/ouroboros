// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// foundry#10233's example: solc folds `keccak256("hello")` into one PUSH32, so only a
/// dictionary taken from the source holds the preimage.
contract HashTester {
    /// The fuzzers fund the tester as they deploy it (`balanceContract`).
    constructor() payable {}

    uint256 public calls;

    /// A handler, as every Recon tester has: without a function that writes state, forge's
    /// rule leaves a contract out of the targets (`harness`).
    function count() public {
        calls += 1;
    }

    /// FAILS at depth 1, with "hello". Named as Echidna's own testers name targets
    /// (`checkMulDivRoundingUp`): to the fuzzers it is a target, not a halmos test.
    function checkHash(bytes memory v) public pure {
        assert(keccak256(v) != keccak256("hello"));
    }

    /// FAILS at depth 1, with "ouroboros".
    function names_differ(string memory name) public pure {
        assert(keccak256(bytes(name)) != keccak256("ouroboros"));
    }
}
