// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Toggle {
    bool public active;

    function step() external {
        active = !active;
    }
}

contract ToggleOrRevert {
    bool public active;

    function step() external {
        active = !active;
    }

    /// Not view or pure, which forge never calls.
    function refuse() external {
        active = !active;
        revert("refused");
    }
}

/// forge runs afterInvariant once a run has made all its calls. Every call toggles, so at
/// an even depth the target is always inactive: afterInvariant fails at odd depths only.
contract AfterInvariantToggleTest {
    Toggle internal toggle;

    function setUp() public {
        toggle = new Toggle();
    }

    function afterInvariant() public view {
        assert(!toggle.active());
    }

    function invariant_true() public pure {}
}

/// A call that reverts counts towards the depth too, and changes nothing, so at any depth
/// from 1 on some run ends active: afterInvariant fails.
contract AfterInvariantRevertTest {
    ToggleOrRevert internal toggle;

    function setUp() public {
        toggle = new ToggleOrRevert();
    }

    function afterInvariant() public view {
        assert(!toggle.active());
    }

    function invariant_true() public pure {}
}
