// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

contract Token {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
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
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) allowance[from][msg.sender] = allowed - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

contract Vault {
    address public owner;
    bool public paused;
    uint256 public totalShares;
    uint256 public reserve;
    mapping(address => uint256) public shares;
    Token public immutable token;

    constructor(Token t) { owner = msg.sender; token = t; }

    function deposit(uint256 amount) external {
        require(!paused);
        require(amount > 0);
        uint256 minted;
        if (totalShares == 0) {
            minted = amount;
        } else {
            minted = amount * totalShares / reserve;
        }
        token.transferFrom(msg.sender, address(this), amount);
        shares[msg.sender] += minted;
        totalShares += minted;
        reserve += amount;
    }

    function withdraw(uint256 s) external {
        require(s > 0 && shares[msg.sender] >= s);
        uint256 out = s * reserve / totalShares;
        if (s == shares[msg.sender]) {
            delete shares[msg.sender];
        } else {
            shares[msg.sender] -= s;
        }
        totalShares -= s;
        reserve -= out;
        token.transfer(msg.sender, out);
    }
}

contract Loop {
    function sumToN(uint256 n) external pure returns (uint256 r) {
        for (uint256 i = 1; i <= n; i++) r += i;
    }
}

/// Dispatch with nothing else: unchecked arithmetic, no memory or storage.
contract Arith {
    function arith(uint256 n) external pure returns (uint256 acc) {
        unchecked {
            acc = 1;
            for (uint256 i; i < n; ++i) acc = (acc * 31 + i) ^ (acc >> 3);
        }
    }
}

/// Memory traffic and KECCAK256: rewrite one word of a 256-byte buffer, then hash it.
contract HashMem {
    function hashMem(uint256 n) external pure returns (bytes32 h) {
        bytes memory buf = new bytes(256);
        for (uint256 i; i < n; ++i) {
            assembly {
                mstore(add(add(buf, 32), shl(5, and(i, 7))), h)
            }
            h = keccak256(buf);
        }
    }
}
