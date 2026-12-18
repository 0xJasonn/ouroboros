// SPDX-License-Identifier: MIT
pragma solidity >=0.4.24;
contract Small {
    uint256 public total;
    function add(uint256 x) public payable { total += x; }
    function reset() public { total = 0; }
    function get() public view returns (uint256) { return total; }
}
