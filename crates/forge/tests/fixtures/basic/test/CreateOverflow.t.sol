// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface CreateVm {
    function deal(address account, uint256 balance) external;
    function getNonce(address account) external view returns (uint64 nonce);
}

contract Funded {
    constructor() payable {}
}

contract Destructs {
    constructor() payable {}

    function go(address to) external {
        selfdestruct(payable(to));
    }
}

/// A create whose address already holds wei, from a deal: the value it sends overflows that
/// balance only if the balance is high enough, and then wraps it, as forge 1.10.1 runs it.
/// Checked against forge 1.10.1 with concrete balances.
contract CreateOverflowTest {
    CreateVm internal constant vm = CreateVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// Where this contract's next CREATE deploys, for a nonce below 0x80.
    function next() internal view returns (address) {
        uint8 nonce = uint8(vm.getNonce(address(this)));
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xd6), bytes1(0x94), address(this), nonce)))));
    }

    function create(uint256 held) internal returns (address created, address at) {
        at = next();
        vm.deal(at, held);
        vm.deal(address(this), 1);
        bytes memory code = type(Funded).creationCode;
        assembly {
            created := create(1, add(code, 32), mload(code))
        }
    }

    // FAIL: at held = 2^256 - 1 the balance wraps to 0
    function check_a_create_onto_a_funded_address(uint256 held) public {
        (address created, address at) = create(held);
        assert(created == at);
        assert(at.balance >= held);
    }

    // PASS: it always deploys, and the account holds what it held and the value, modulo 2^256
    function check_a_create_onto_a_funded_address_twin(uint256 held) public {
        (address created, address at) = create(held);
        assert(created == at);
        unchecked {
            assert(at.balance == held + 1);
        }
    }

    // FAIL: a `SELFDESTRUCT` pays as a transfer does in evm2, so a full beneficiary stays full and
    // the wei past it is burned, where revm wraps the beneficiary's balance to 0
    function check_a_selfdestruct_to_a_full_account_saturates() public {
        vm.deal(address(this), 1);
        Destructs d = new Destructs{value: 1}();
        address full = address(0xF011);
        vm.deal(full, type(uint256).max);
        d.go(full);
        assert(full.balance != type(uint256).max);
    }
}
