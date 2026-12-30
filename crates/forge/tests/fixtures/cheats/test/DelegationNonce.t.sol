// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface DelegationVm {
    struct SignedDelegation {
        uint8 v;
        bytes32 r;
        bytes32 s;
        uint64 nonce;
        address implementation;
    }

    function setNonceUnsafe(address account, uint64 newNonce) external;
    function signDelegation(address implementation, uint256 privateKey) external returns (SignedDelegation memory);
    function addr(uint256 privateKey) external pure returns (address);
}

DelegationVm constant vm = DelegationVm(address(uint160(uint256(keccak256("hevm cheat code")))));

uint256 constant KEY = 0xA11CE;

/// `a` and `b` leave states that differ in the nonce of `who` alone, which nothing reads but
/// the delegation `c` signs.
contract DelegationNonce {
    bool public called;
    bool public broken;
    address internal who = vm.addr(KEY);

    constructor() {
        vm.setNonceUnsafe(who, 1);
    }

    function a() external {
        called = true;
        vm.setNonceUnsafe(who, 2);
    }

    function b() external {
        called = true;
        vm.setNonceUnsafe(who, 5);
    }

    function c() external {
        if (called && vm.signDelegation(address(this), KEY).nonce == 5) broken = true;
    }
}

/// FAIL: b() then c(). Here and not in `basic`, as the tests' evm2 replay has no
/// `signDelegation`.
contract InvDelegationNonceTest {
    DelegationNonce internal handler;

    function setUp() public {
        handler = new DelegationNonce();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_ok() public view {
        assert(!handler.broken());
    }
}
