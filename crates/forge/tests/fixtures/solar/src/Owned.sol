// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Owned {
  address public immutable OWNER;
  uint256 public value;

  constructor(address owner) {
    OWNER = owner;
  }

  function set(uint256 v) external {
    require(msg.sender == OWNER, "not owner");
    value = v;
  }
}
