// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Owned {
    address public owner;

    constructor() {
        owner = msg.sender;
    }

    function self() external view returns (address) {
        return address(this);
    }
}

/// Creates from a pranked symbolic sender, as halmos-sandbox's Odos test deploys its router
/// from `svm.createAddress("owner")`.
contract SymbolicCreatorTest is Cheats {
    /// forge's CREATE2 deployer's deployer, which has sent one transaction.
    address internal constant FACTORY_DEPLOYER = 0x3fAB184622Dc19b6109349B94811493BF2a45362;

    /// PASS: the constructor sees the sender, and the contract's address isn't the
    /// sender's, which the hash of the sender's address can't be.
    function check_a_symbolic_sender_deploys() public {
        address owner = svm.createAddress("owner");
        vm.prank(owner);
        Owned owned = new Owned();
        assert(owned.owner() == owner);
        assert(address(owned) != owner);
        assert(owned.self() == address(owned));
    }

    /// PASS: a sender no account has used yet deploys at the address of its nonce 0.
    function check_the_computed_address_is_the_account() public {
        address owner = svm.createAddress("owner");
        vm.assume(owner.code.length == 0 && owner != tx.origin && owner != FACTORY_DEPLOYER);
        vm.prank(owner);
        Owned owned = new Owned();
        bytes32 hash = keccak256(abi.encodePacked(bytes1(0xd6), bytes1(0x94), owner, bytes1(0x80)));
        assert(address(owned) == address(uint160(uint256(hash))));
    }

    /// PASS: the sender's nonce is kept, so its second contract is elsewhere.
    function check_two_creates_from_one_sender() public {
        address owner = svm.createAddress("owner");
        vm.startPrank(owner);
        Owned one = new Owned();
        Owned two = new Owned();
        assert(address(one) != address(two));
        assert(two.owner() == owner);
    }

    /// PASS: two symbolic senders that may be one account still deploy apart.
    function check_two_symbolic_senders() public {
        address a = svm.createAddress("a");
        address b = svm.createAddress("b");
        vm.prank(a);
        Owned one = new Owned();
        vm.prank(b);
        Owned two = new Owned();
        assert(address(one) != address(two));
    }

    /// PASS: vm.deployCode from a symbolic sender deploys as `new` does.
    function check_deploy_code_from_a_symbolic_sender() public {
        address owner = svm.createAddress("owner");
        vm.prank(owner);
        address deployed = vm.deployCode("Owned");
        assert(Owned(deployed).owner() == owner && deployed != owner);
    }

    /// FAIL for owner = this contract: a pranked symbolic sender may be the test contract,
    /// as in forge.
    function check_the_sender_may_be_this_contract() public {
        address owner = svm.createAddress("owner");
        vm.prank(owner);
        Owned owned = new Owned();
        assert(owned.owner() != address(this));
    }
}
