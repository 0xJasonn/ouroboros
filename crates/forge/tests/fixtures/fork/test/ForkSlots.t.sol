// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface Vm {
    function assume(bool condition) external pure;
}

/// Run over an offline fork (fixture.rs) holding a vault that returns slot
/// `calldata[0..32]`, with slots 0 to 3 holding 7, 9, 0 and 5. No slot is fetched before the
/// symbolic read, so the solver first sees the unknown function alone, and only refinement
/// against the fork's values decides either test.
contract ForkSlotsTest {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant VAULT = address(uint160(0xF0BB));

    function slot(uint256 key) internal view returns (uint256) {
        (bool ok, bytes memory data) = VAULT.staticcall(abi.encode(key));
        require(ok && data.length == 32);
        return abi.decode(data, (uint256));
    }

    /// FAIL: slot 1 holds 9.
    function check_no_slot_holds_9(uint256 key) public view {
        vm.assume(key < 4);
        assert(slot(key) != 9);
    }

    /// PASS: no slot below 4 holds 8.
    function check_no_slot_holds_8(uint256 key) public view {
        vm.assume(key < 4);
        assert(slot(key) != 8);
    }

    /// FAIL: slots 0, 1 and 3 are set. The path's witness reads one of them, so it fails
    /// once its slots are the fork's, with no solver.
    function check_no_slot_is_set(uint256 key) public view {
        vm.assume(key < 4);
        assert(slot(key) == 0);
    }
}
