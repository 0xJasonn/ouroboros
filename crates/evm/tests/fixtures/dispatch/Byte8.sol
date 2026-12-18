// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// 8 functions: Solar at `--optimize-runs 999999` dispatches them through a `BYTE` table.
contract Byte8 {
    uint256 internal x;

    function f0(uint256 a) external { x = a + 0; }
    function f1(uint256 a) external { x = a + 1; }
    function f2(uint256 a) external { x = a + 2; }
    function f3(uint256 a) external { x = a + 3; }
    function f4(uint256 a) external { x = a + 4; }
    function f5(uint256 a) external { x = a + 5; }
    function f6(uint256 a) external { x = a + 6; }
    function f7(uint256 a) external { x = a + 7; }
}
