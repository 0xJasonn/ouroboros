// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;
contract Many {
    uint256 s;
    function f01(uint256 x) external { s = x + 1; }
    function f02(uint256 x) external { s = x + 2; }
    function f03(uint256 x) external { s = x + 3; }
    function f04(uint256 x) external { s = x + 4; }
    function f05(uint256 x) external { s = x + 5; }
    function f06(uint256 x) external payable { s = x + 6; }
    function f07(uint256 x) external { s = x + 7; }
    function f08(uint256 x) external { s = x + 8; }
    function f09(uint256 x) external { s = x + 9; }
    function f10(uint256 x) external { s = x + 10; }
    function f11(uint256 x) external { s = x + 11; }
    function f12(uint256 x) external view returns (uint256) { return s + x; }
}
