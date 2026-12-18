// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface AffirmVm {
    function assertTrue(bool condition) external pure;
}

/// Fails a `vm.assertTrue` at the one square root of a constant, as a Chimera handler's
/// property fails through forge-std: the path that takes the branch ends in the failed
/// assertion, not a return.
contract GapAffirm {
    AffirmVm internal constant vm = AffirmVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    uint256 public tries;

    function affirm(uint256 x) external {
        tries += 1;
        vm.assertTrue(!(x < 1e9 && x * x == 1_234_321));
    }
}

/// A probe's setUp state for `tests/fuzz.rs`; it has no properties.
contract GapAffirmTest {
    GapAffirm internal target;

    function setUp() public {
        target = new GapAffirm();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(target);
    }
}
