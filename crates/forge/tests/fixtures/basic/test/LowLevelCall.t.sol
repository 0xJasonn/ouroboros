// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Callee {
    function f(uint256 x) external pure returns (uint256) {
        return x / 2;
    }

    function g(uint256 x) external pure returns (uint256) {
        return x / 3;
    }

    function h(uint256 x, address y) external pure returns (uint256) {
        return x ^ uint160(y);
    }
}

/// Low-level calls whose calldata solc builds with `abi.encodeWithSelector` or
/// `abi.encodeWithSignature` over symbolic arguments: the selector stays concrete, so the
/// callee dispatches without forking on it.
contract LowLevelCallTest is Cheats {
    Callee internal callee;

    function setUp() public {
        callee = new Callee();
    }

    /// As in halmos, `assume(false)` rejects the inputs even through a low-level call, so only
    /// `cond` true is left, where the call succeeds.
    function check_cheat_by_signature(bool cond) public {
        (bool ok,) = address(vm).call(abi.encodeWithSignature("assume(bool)", cond));
        assert(ok == cond);
    }

    function check_dispatch_by_selector(uint256 x) public {
        (bool ok, bytes memory ret) = address(callee).call(abi.encodeWithSelector(Callee.f.selector, x));
        assert(ok);
        assert(abi.decode(ret, (uint256)) == x / 2);
    }

    function check_dispatch_by_signature(uint256 x, address y) public {
        (bool ok, bytes memory ret) =
            address(callee).call(abi.encodeWithSignature("h(uint256,address)", x, y));
        assert(ok);
        assert(abi.decode(ret, (uint256)) == x ^ uint160(y));
    }

    function check_dispatch_by_call(uint256 x) public {
        (bool ok, bytes memory ret) = address(callee).call(abi.encodeCall(Callee.g, (x)));
        assert(ok);
        assert(abi.decode(ret, (uint256)) == x / 3);
    }
}
