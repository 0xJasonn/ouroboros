// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import "forge-std/Test.sol";
import {TruebitVuln, TruebitFixed} from "../../src/overflow/Truebit.sol";

/// Property: buying is never cheaper than the reserve already backing those tokens:
///   getPurchasePrice(A) >= R * A / T.
/// The curve price is R*A*(A+2T)*100 / ((100-THETA)*T^2) >= 2*R*A/T for THETA < 100, so this holds
/// (also after flooring) whenever no intermediate wraps; a buyer paying less could sell straight back
/// into the reserve at a profit, which is what drained the pool.
/// Domain: THETA < 100, T > 0, and R, T, A < 2**128 (so R*A is exact; real values are ~2**73..2**88).
/// Known exploit (block 24191018): THETA = 75, R = 8539408935947150350830,
///   T = 161753242367424992669183203, A = 240442509453545333947284131 -> price 0, R*A/T ~ 1.27e22.
contract TruebitTest is Test {
    function _check(TruebitVuln p, uint256 r, uint256 theta, uint256 t, uint256 a) internal {
        vm.assume(theta < 100 && t > 0);
        vm.assume(r < 2 ** 128 && t < 2 ** 128 && a < 2 ** 128);
        p.init(r, theta, t);
        uint256 price = p.getPurchasePrice(a);
        assert(price >= r * a / t);
    }

    function check_truebit_vuln(uint256 r, uint256 theta, uint256 t, uint256 a) public {
        _check(new TruebitVuln(), r, theta, t, a);
    }

    function check_truebit_fixed(uint256 r, uint256 theta, uint256 t, uint256 a) public {
        _check(new TruebitFixed(), r, theta, t, a);
    }

    // Narrower domains, used to investigate the TIMEOUT on the general checks (see REPORT.md):
    // THETA fixed to its deployed value 75.
    function check_truebit_vuln_t75(uint256 r, uint256 t, uint256 a) public {
        _check(new TruebitVuln(), r, 75, t, a);
    }

    function check_truebit_fixed_t75(uint256 r, uint256 t, uint256 a) public {
        _check(new TruebitFixed(), r, 75, t, a);
    }

    // Whole deployed state (THETA, reserve, totalSupply at block 24191018) concrete; only the amount symbolic.
    function check_truebit_vuln_onchain(uint256 a) public {
        _check(new TruebitVuln(), R, 75, T, a);
    }

    function check_truebit_fixed_onchain(uint256 a) public {
        _check(new TruebitFixed(), R, 75, T, a);
    }

    uint256 constant R = 8539408935947150350830;
    uint256 constant T = 161753242367424992669183203;
    uint256 constant A = 240442509453545333947284131;

    function test_truebit_exploit() public {
        TruebitVuln p = new TruebitVuln();
        p.init(R, 75, T);
        assertEq(p.getPurchasePrice(1e21), 422343822349204871); // matches eth_call on mainnet
        assertEq(p.getPurchasePrice(A), 0); // matches eth_call on mainnet
        assertGt(R * A / T, 1e22); // property violated: 0 < ~12694 ETH of backing
    }

    function test_truebit_fixed_rejects_exploit() public {
        TruebitFixed p = new TruebitFixed();
        p.init(R, 75, T);
        vm.expectRevert();
        p.getPurchasePrice(A);
    }
}
