// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A window of four values no constant of the code names, so the fuzzer's calls of `window`
/// keep reverting and the campaign asks for its domains. Past the window `x == low` can't
/// hold: that exit is refuted, and the other is witnessed.
contract StagedWindow {
    uint256 internal low = uint256(keccak256("stages"));
    uint256 public opened;

    function window(uint256 x) external {
        require(x > low && x < low + 5);
        if (x == low) {
            opened = 7;
            return;
        }
        opened += 1;
    }
}

/// The path stages of `StagedWindow.window` (`fuzz.rs`).
contract PathStagesTest {
    StagedWindow internal stages;

    function setUp() public {
        stages = new StagedWindow();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(stages);
    }

    function invariant_true() public pure {}
}
