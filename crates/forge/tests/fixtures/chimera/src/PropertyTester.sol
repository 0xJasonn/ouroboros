// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// A tester as Echidna fuzzes one in property mode: its `echidna_` functions are checked
/// after every call, and a failed `assert` in a target fails nothing.
contract PropertyTester {
    constructor() payable {}

    uint256 public x;

    function set(uint256 v) public {
        x = v;
    }

    /// Fails nothing: property mode doesn't check assertions.
    function asserts(uint256 v) public pure {
        assert(v != 7);
    }

    /// FAILS by returning false, after set(1234).
    function echidna_not_1234() public view returns (bool) {
        return x != 1234;
    }

    /// FAILS by reverting, after set(99).
    function echidna_never_reverts() public view returns (bool) {
        require(x != 99);
        return true;
    }

    /// FAILS by returning, after set(5): a `revert_` property must revert.
    function echidna_revert_unless_5() public view returns (bool) {
        require(x == 5);
        return true;
    }

    /// PASSES.
    function echidna_holds() public pure returns (bool) {
        return true;
    }

    /// PASSES: it always reverts.
    function echidna_revert_always() public pure returns (bool) {
        revert();
    }

    /// A Recon-style name: in assertion mode a target, and a property only under a prefix
    /// that names it.
    function property_not_77() public view returns (bool) {
        return x != 77;
    }

    /// PASSES: Echidna calls a property from `psender`.
    function echidna_called_from_psender() public view returns (bool) {
        return msg.sender == address(0x10000);
    }
}
