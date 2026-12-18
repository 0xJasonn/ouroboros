// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;
contract NonPayable {
    uint256 s;
    function set(uint256 x) external { s = x; }
    function get() external view returns (uint256) { return s; }
}
