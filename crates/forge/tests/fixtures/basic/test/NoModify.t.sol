// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Cheats} from "./Cheats.sol";

contract Empty {}

/// withdraw takes from a deposit only 0xbeef has, so from any sender but 0xbeef it can
/// take only 0, which leaves every slot as it was, the credit at a symbolic `to` too.
/// spawn writes no slot either, but deploys a contract.
contract Ledger {
    mapping(address => uint256) public deposits;
    mapping(address => uint256) public credit;
    uint256 public total = 100;
    uint256 public pokes;

    constructor() {
        deposits[address(0xbeef)] = 100;
    }

    function withdraw(uint256 amount, address to) external {
        deposits[msg.sender] -= amount;
        total -= amount;
        credit[to] += amount;
    }

    function poke() external {
        pokes += 1;
    }

    function spawn() external {
        new Empty();
    }
}

/// A withdraw changes nothing, so its states are the parent's: only pokes and spawns make
/// new ones.
/// @custom:halmos --invariant-depth 3
contract NoModifyTest {
    Ledger internal ledger;

    function setUp() public {
        ledger = new Ledger();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(ledger);
    }

    function invariant_poked_at_most_twice() public view {
        assert(ledger.pokes() < 3);
    }

    function invariant_total_kept() public view {
        assert(ledger.total() == 100);
    }
}

/// forget writes no slot, but makes the contract's storage start anew as symbolic.
contract Forgetful is Cheats {
    uint256 public unset;

    function forget() external {
        svm.enableSymbolicStorage(address(this));
    }
}

/// FAILs at depth 1: after forget, the slot never written may hold anything.
/// @custom:halmos --invariant-depth 1
contract NoModifyStartTest {
    Forgetful internal forgetful;

    function setUp() public {
        forgetful = new Forgetful();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(forgetful);
    }

    function invariant_unset_stays_zero() public view {
        assert(forgetful.unset() == 0);
    }
}
