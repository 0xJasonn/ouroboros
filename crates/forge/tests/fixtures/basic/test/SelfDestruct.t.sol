// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface DestructVm {
    function deal(address account, uint256 balance) external;
}

contract Killable {
    constructor() payable {}

    function kill(address payable to) external {
        selfdestruct(to);
    }
}

/// Creates a Killable and kills it in the same call: from Cancun (EIP-6780) only such an
/// account is deleted, when the transaction ends.
contract Factory {
    Killable public last;

    function makeAndKill() external {
        last = new Killable();
        last.kill(payable(address(this)));
    }
}

/// SELFDESTRUCT under Osaka, checked against forge 1.8.6.
contract SelfDestructTest {
    DestructVm internal constant vm = DestructVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Killable internal old;

    function setUp() public {
        old = new Killable();
        vm.deal(address(old), 1 ether);
    }

    // PASS: an account from an earlier transaction gives its balance away and keeps its code
    function check_an_old_account_survives(address payable to) public {
        uint256 before = to.balance;
        old.kill(to);
        if (to != address(old)) {
            assert(to.balance == before + 1 ether);
            assert(address(old).balance == 0);
        } else {
            // To itself, nothing changes.
            assert(address(old).balance == 1 ether);
        }
        assert(address(old).code.length > 0);
    }

    // FAIL: with `to` the account itself, the balance stays
    function check_an_old_account_survives_twin(address payable to) public {
        old.kill(to);
        assert(address(old).balance == 0);
    }

    // PASS: one created in this transaction burns a balance sent to itself, and keeps its
    // code until the transaction ends
    function check_a_new_account_burns_what_it_sends_itself() public {
        vm.deal(address(this), 1 ether);
        Killable k = new Killable{value: 1 ether}();
        k.kill(payable(address(k)));
        assert(address(k).balance == 0);
        assert(address(k).code.length > 0);
    }

    // PASS: in a static call it fails
    function check_a_static_selfdestruct_fails() public view {
        (bool ok,) = address(old).staticcall(abi.encodeCall(Killable.kill, (payable(address(this)))));
        assert(!ok);
    }
}

/// An invariant over a handler that creates and kills in one transaction: by the next one
/// the account is gone.
contract SelfDestructInvariantTest {
    Factory internal factory;

    function setUp() public {
        factory = new Factory();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(factory);
    }

    // FAIL: after makeAndKill, last has no code
    function invariant_the_last_has_code() public view {
        Killable last = factory.last();
        assert(address(last) == address(0) || address(last).code.length > 0);
    }
}
