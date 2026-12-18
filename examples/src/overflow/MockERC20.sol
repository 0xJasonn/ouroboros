// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Minimal checked ERC20 used as the external token of the ported protocols (not part of any incident).
/// `mint` is a harness hook.
contract MockERC20 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    function mint(address to, uint256 amount) external {
        totalSupply += amount;
        balanceOf[to] += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 a = allowance[from][msg.sender];
        if (a != type(uint256).max) allowance[from][msg.sender] = a - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// 512-bit (hi, lo) accumulator, so sums of balances in properties cannot wrap.
library Sum512 {
    function add(uint256 hi, uint256 lo, uint256 x) internal pure returns (uint256, uint256) {
        unchecked {
            uint256 nlo = lo + x;
            return (nlo < lo ? hi + 1 : hi, nlo);
        }
    }
}
