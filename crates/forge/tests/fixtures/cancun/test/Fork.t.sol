// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Runs under the project's `evm_version`, Cancun. Checked against forge 1.8 with `test_`
/// copies of these functions.
contract ForkTest {
    /// PASS: before Prague, 0x0b is an empty account, so a call to it succeeds with no
    /// output. Under Prague and later it is BLS12-381's G1ADD, which fails on empty input.
    function check_0x0b_is_an_empty_account() public view {
        (bool ok, bytes memory out) = address(0x0b).staticcall("");
        assert(ok && out.length == 0);
    }

    /// FAIL: Cancun has no CLZ, so the call to code that runs it fails.
    function check_clz_runs() public {
        // PUSH3 (PUSH0 CLZ STOP) PUSH0 MSTORE PUSH1 3 PUSH1 29 RETURN
        bytes memory initcode = hex"625f1e005f526003601df3";
        address counter;
        assembly {
            counter := create(0, add(initcode, 32), mload(initcode))
        }
        (bool ok,) = counter.call("");
        assert(ok);
    }

    /// FAIL for a = 0x11: before Prague, nothing is there, so the call succeeds, as at any
    /// other empty account.
    function check_no_call_succeeds_at_0x11(address a) public view {
        require(a == address(0x11));
        (bool ok,) = a.staticcall("");
        assert(!ok);
    }
}
