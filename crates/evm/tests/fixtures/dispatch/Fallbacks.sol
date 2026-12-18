// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;
contract Fallbacks {
    uint256 public received;
    uint256 public fell;
    receive() external payable { received += msg.value; }
    fallback() external payable { fell += msg.data.length; }
    function ping() external pure returns (uint256) { return 1; }
}
