// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/*
 * Source: BeautyChain (BEC) token, Ethereum mainnet 0xC5d105E63711398aF9bbff092d4B6769C82F793D,
 *   Etherscan verified source (ContractName BecToken, solc v0.4.19), fetched with get_contract_source.
 *   Exploited 2018-04-22 (CVE-2018-10299, "batchOverflow").
 * Kept: PausableToken.batchTransfer verbatim (cnt bound, balance check, SafeMath.sub/add, loop),
 *   the balances mapping, totalSupply, paused flag.
 * Changed: 0.4 -> 0.8. SafeMath.sub/add (assert-based) became 0.8 checked arithmetic (same revert set).
 *   The bug line `uint256 amount = uint256(cnt) * _value;` (unchecked in 0.4) is wrapped in `unchecked {}`.
 *   Ownable/Pausable reduced to the `paused` flag; transfer/transferFrom/approve, name/symbol/decimals
 *   dropped (not involved). `setBalance` is a harness hook replacing the constructor's mint.
 * Fixed variant: the multiplication is checked (0.8 default); this is what SafeMath.mul would have done.
 */
contract BecVuln {
    mapping(address => uint256) public balances;
    uint256 public totalSupply;
    bool public paused;

    event Transfer(address indexed from, address indexed to, uint256 value);

    function setBalance(address a, uint256 v) external {
        balances[a] = v;
    }

    function batchTransfer(address[] memory _receivers, uint256 _value) public returns (bool) {
        require(!paused);
        uint256 cnt = _receivers.length;
        uint256 amount;
        unchecked {
            amount = uint256(cnt) * _value; // BUG: wraps (cnt = 2, _value = 2**255 -> 0)
        }
        require(cnt > 0 && cnt <= 20);
        require(_value > 0 && balances[msg.sender] >= amount);

        balances[msg.sender] = balances[msg.sender] - amount;
        for (uint256 i = 0; i < cnt; i++) {
            balances[_receivers[i]] = balances[_receivers[i]] + _value;
            emit Transfer(msg.sender, _receivers[i], _value);
        }
        return true;
    }
}

contract BecFixed {
    mapping(address => uint256) public balances;
    uint256 public totalSupply;
    bool public paused;

    event Transfer(address indexed from, address indexed to, uint256 value);

    function setBalance(address a, uint256 v) external {
        balances[a] = v;
    }

    function batchTransfer(address[] memory _receivers, uint256 _value) public returns (bool) {
        require(!paused);
        uint256 cnt = _receivers.length;
        uint256 amount = uint256(cnt) * _value; // FIX: checked multiplication
        require(cnt > 0 && cnt <= 20);
        require(_value > 0 && balances[msg.sender] >= amount);

        balances[msg.sender] = balances[msg.sender] - amount;
        for (uint256 i = 0; i < cnt; i++) {
            balances[_receivers[i]] = balances[_receivers[i]] + _value;
            emit Transfer(msg.sender, _receivers[i], _value);
        }
        return true;
    }
}
