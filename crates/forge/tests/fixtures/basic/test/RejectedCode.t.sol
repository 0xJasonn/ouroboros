// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface RejectedCodeVm {
    function mockCall(address callee, bytes calldata data, bytes calldata returnData) external;
    function expectCall(address callee, bytes calldata data) external;
    function expectRevert(bytes calldata revertData) external;
}

interface ValueSource {
    function value() external returns (uint256);
}

contract ReturnsEf {
    constructor() {
        assembly ("memory-safe") {
            mstore(0, shl(248, 0xef))
            return(0, 1)
        }
    }
}

contract CallsThenReturnsEf {
    constructor(ValueSource source) {
        require(source.value() == 1);
        assembly ("memory-safe") {
            mstore(0, shl(248, 0xef))
            return(0, 1)
        }
    }
}

/// A create whose code EIP-3541 rejects, checked against forge 1.10.1 with isolation on and
/// off: the failure is a halt, which has no data, so `expectRevert` never sees the code.
contract RejectedCodeTest {
    RejectedCodeVm internal constant vm =
        RejectedCodeVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant SOURCE = address(0x2001);

    function deploy(bytes memory initcode, bool salted) internal returns (address created) {
        assembly ("memory-safe") {
            switch salted
            case 0 { created := create(0, add(initcode, 32), mload(initcode)) }
            default { created := create2(0, add(initcode, 32), mload(initcode), 2) }
        }
    }

    // FAIL: the halt leaves no data, so nothing matches.
    function check_create(bool salted) public {
        vm.expectRevert(hex"ef");
        assert(deploy(type(ReturnsEf).creationCode, salted) != address(0));
    }

    // FAIL: as above, after a mocked call that counts.
    function check_create_after_a_mocked_call(bool salted) public {
        bytes memory value = abi.encodeCall(ValueSource.value, ());
        vm.mockCall(SOURCE, value, abi.encode(uint256(1)));
        vm.expectCall(SOURCE, value);
        vm.expectRevert(hex"ef");
        bytes memory initcode = abi.encodePacked(type(CallsThenReturnsEf).creationCode, abi.encode(SOURCE));
        assert(deploy(initcode, salted) != address(0));
    }
}

/// forge-config: default.isolate = false
contract RejectedCodeUnisolatedTest is RejectedCodeTest {}
