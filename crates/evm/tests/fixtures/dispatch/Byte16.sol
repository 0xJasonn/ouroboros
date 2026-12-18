// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// 16 functions: Solar at `--optimize-runs 999999` dispatches them through a `BYTE` table.
contract Byte16 {
    uint256 internal x;

    function f0(uint256 a) external { x = a + 0; }
    function f1(uint256 a) external { x = a + 1; }
    function f2(uint256 a) external { x = a + 2; }
    function f3(uint256 a) external { x = a + 3; }
    function f4(uint256 a) external { x = a + 4; }
    function f5(uint256 a) external { x = a + 5; }
    function f6(uint256 a) external { x = a + 6; }
    function f7(uint256 a) external { x = a + 7; }
    function f8(uint256 a) external { x = a + 8; }
    function f9(uint256 a) external { x = a + 9; }
    function f10(uint256 a) external { x = a + 10; }
    function f11(uint256 a) external { x = a + 11; }
    function f12(uint256 a) external { x = a + 12; }
    function f13(uint256 a) external { x = a + 13; }
    function f14(uint256 a) external { x = a + 14; }
    function f15(uint256 a) external { x = a + 15; }
}
