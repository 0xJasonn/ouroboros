// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Echidna's optimization mode: `echidna_` functions that return an `int256` are maximized.
contract OptimizeTester {
    int256 internal gain;

    function trade(uint256 amount) external {
        gain = amount > 5000 ? int256(0) : int256(amount);
        assert(amount != 7);
    }

    /// Largest at 5000. Only the settings' prefix makes it an objective.
    function echidna_gain() public view returns (int256) {
        return gain;
    }

    /// No objective: it returns no `int256`.
    function echidna_holds() public pure returns (bool) {
        return true;
    }

    /// Nor this: it takes an argument.
    function echidna_scaled(int256 by) public view returns (int256) {
        return gain * by;
    }
}
