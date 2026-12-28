// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface Vm {
    function assume(bool) external pure;
    function assertEq(uint256[] calldata, uint256[] calldata) external pure;
    function setNonce(address, uint64) external;
    function getNonce(address) external view returns (uint64);
}

interface Svm {
    function createBytes(uint256, string calldata) external returns (bytes memory);
}

/// Cheat arguments that the path leaves a few values, each of which the engine runs apart.
contract CheatArgumentValuesTest {
    Vm private constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    Svm private constant svm = Svm(0xF3993A62377BCd56AE39D773740A5390411E8BC9);

    /// The size is one of two constants, by a condition.
    function check_a_size_chosen_by_a_condition(bool long) public {
        uint256 size = long ? 40 : 3;
        assert(svm.createBytes(size, "data").length == size);
    }

    /// The array's length is bounded by the path alone.
    function check_a_bounded_array_length(uint8 n) public pure {
        vm.assume(n < 3);
        vm.assertEq(new uint256[](n), new uint256[](n));
    }

    function check_a_bounded_array_length_fails(uint8 n) public pure {
        vm.assume(n < 3);
        vm.assertEq(new uint256[](n), new uint256[](2));
    }

    /// Two arguments' values open at one call.
    function check_a_nonce_chosen_with_its_account(bool other, bool high) public {
        address account = other ? address(0xA11CE) : address(0xB0B);
        uint64 nonce = high ? 9 : 5;
        vm.setNonce(account, nonce);
        assert(vm.getNonce(account) == nonce);
    }

    /// More values than the engine runs apart: stuck, never a proof.
    function check_an_open_size(uint16 size) public {
        assert(svm.createBytes(size, "data").length == size);
    }
}
