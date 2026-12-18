// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Returns its calldata's size and its last word.
contract Probe {
    fallback() external {
        assembly {
            mstore(0, calldatasize())
            mstore(32, calldataload(sub(calldatasize(), 32)))
            return(0, 64)
        }
    }
}

/// Calls whose input or output size is symbolic, with no bound small enough to copy.
contract CallSizesTest is Cheats {
    Probe internal probe;

    function setUp() public {
        probe = new Probe();
    }

    /// PASS: the callee reads the caller's memory, whatever the size.
    function check_an_input_of_symbolic_size(uint256 n) public {
        vm.assume(n >= 32 && n <= 20000);
        address target = address(probe);
        uint256 size;
        uint256 last;
        assembly {
            let p := mload(0x40)
            mstore(add(p, sub(n, 32)), 0x1234)
            let ok := call(gas(), target, 0, p, n, 0, 64)
            size := mload(0)
            last := mload(32)
        }
        assert(size == n && last == 0x1234);
    }

    /// PASS: of the callee's 64 bytes, only the first `m` are copied, and never more than 64.
    /// `m` has too many values to split on, so the copy's size stays symbolic.
    function check_an_output_of_symbolic_size(uint256 m) public {
        vm.assume(m <= 20000);
        address target = address(probe);
        uint256 second;
        uint256 third;
        assembly {
            let q := mload(0x40)
            mstore(q, not(0))
            mstore(add(q, 32), not(0))
            mstore(add(q, 64), not(0))
            mstore(add(q, 20000), 0x20)
            let ok := call(gas(), target, 0, add(q, 20000), 32, q, m)
            second := mload(add(q, 32))
            third := mload(add(q, 64))
        }
        assert(third == type(uint256).max);
        assert(m > 32 || second == type(uint256).max);
        assert(m < 64 || second == 0x20);
    }
}
