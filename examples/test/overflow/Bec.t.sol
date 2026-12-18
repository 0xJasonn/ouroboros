// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import "forge-std/Test.sol";
import {BecVuln, BecFixed} from "../../src/overflow/Bec.sol";
import {Sum512} from "../../src/overflow/MockERC20.sol";

interface IBec {
    function setBalance(address, uint256) external;
    function balances(address) external view returns (uint256);
    function batchTransfer(address[] memory, uint256) external returns (bool);
}

/// Property: batchTransfer conserves the total of all balances it touches (computed exactly, 512-bit),
/// i.e. the sender is debited exactly what the receivers are credited.
/// Known exploit (tx 0xad89ff16fd1ebe3a0a7cf4ed282302c06626c1af33221ebe0d3a470aba4a660f):
///   batchTransfer([r0, r1], 2**255) with sender balance 0: amount = 2 * 2**255 wraps to 0.
contract BecTest is Test {
    function _sum(IBec t, address s, address r0, address r1, bool two) internal view returns (uint256 hi, uint256 lo) {
        (hi, lo) = Sum512.add(0, 0, t.balances(s));
        if (r0 != s) (hi, lo) = Sum512.add(hi, lo, t.balances(r0));
        if (two && r1 != s && r1 != r0) (hi, lo) = Sum512.add(hi, lo, t.balances(r1));
    }

    function _check(IBec t, address s, address r0, address r1, bool two, uint256 bs, uint256 b0, uint256 b1, uint256 value)
        internal
    {
        t.setBalance(s, bs);
        t.setBalance(r0, b0);
        if (two) t.setBalance(r1, b1);
        address[] memory recv = new address[](two ? 2 : 1);
        recv[0] = r0;
        if (two) recv[1] = r1;

        (uint256 hi0, uint256 lo0) = _sum(t, s, r0, r1, two);
        vm.prank(s);
        t.batchTransfer(recv, value);
        (uint256 hi1, uint256 lo1) = _sum(t, s, r0, r1, two);
        assert(hi0 == hi1 && lo0 == lo1);
    }

    function check_bec_vuln(address s, address r0, address r1, bool two, uint256 bs, uint256 b0, uint256 b1, uint256 value) public {
        _check(IBec(address(new BecVuln())), s, r0, r1, two, bs, b0, b1, value);
    }

    function check_bec_fixed(address s, address r0, address r1, bool two, uint256 bs, uint256 b0, uint256 b1, uint256 value) public {
        _check(IBec(address(new BecFixed())), s, r0, r1, two, bs, b0, b1, value);
    }

    // Concrete replay of the 2018 exploit input against the vulnerable port.
    function test_bec_exploit() public {
        BecVuln t = new BecVuln();
        address attacker = address(0x09a34E01fBaa49F27b0B129D3c5e6e21ED5fe93c);
        address[] memory recv = new address[](2);
        recv[0] = address(0xb4D30Cac5124b46C2Df0CF3e3e1Be05f42119033);
        recv[1] = address(0x0e823fFE018727585EaF5Bc769Fa80472F76C3d7);
        vm.prank(attacker);
        t.batchTransfer(recv, 2 ** 255);
        assertEq(t.balances(attacker), 0); // debited 0
        assertEq(t.balances(recv[0]), 2 ** 255); // but each receiver credited 2**255
        assertEq(t.balances(recv[1]), 2 ** 255);
    }

    function test_bec_fixed_rejects_exploit() public {
        BecFixed t = new BecFixed();
        address[] memory recv = new address[](2);
        recv[0] = address(0xb4D30Cac5124b46C2Df0CF3e3e1Be05f42119033);
        recv[1] = address(0x0e823fFE018727585EaF5Bc769Fa80472F76C3d7);
        vm.expectRevert();
        t.batchTransfer(recv, 2 ** 255);
    }
}
