// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface ComputeCreateVm {
    function computeCreateAddress(address deployer, uint256 nonce) external pure returns (address);
    function computeCreate2Address(bytes32 salt, bytes32 initCodeHash, address deployer)
        external
        pure
        returns (address);
    function computeCreate2Address(bytes32 salt, bytes32 initCodeHash) external pure returns (address);
    function getNonce(address account) external view returns (uint64);
}

contract Predicted {}

/// `computeCreateAddress` and `computeCreate2Address`, as forge 1.8.6 computes them, with
/// the expected addresses from `cast compute-address` and `cast create2`. Checked against
/// concrete forge with `test_` copies: every test passes but `_fails`.
contract ComputeCreateTest {
    ComputeCreateVm internal constant vm = ComputeCreateVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant DEPLOYER = 0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38;
    bytes32 internal constant SALT = bytes32(uint256(0xc0));
    /// `keccak256(hex"6080")`.
    bytes32 internal constant CODE_HASH = 0x1a578b7a4b0b5755db6d121b4118d4bc68fe170dca840c59bc922f14175a76b0;

    function check_known_create_addresses() public pure {
        assert(vm.computeCreateAddress(DEPLOYER, 5) == 0xBb2180ebd78ce97360503434eD37fcf4a1Df61c3);
        assert(vm.computeCreateAddress(DEPLOYER, 300) == 0x39165a28984Bb114d2a97b1Dc014381AeD1E684d);
    }

    function check_known_create2_addresses() public pure {
        assert(vm.computeCreate2Address(SALT, CODE_HASH, DEPLOYER) == 0x65522aaA8152D6f4aA30E5221f31aCB17A8532ba);
        assert(vm.computeCreate2Address(SALT, CODE_HASH) == 0x502fF434Bc9dE873806dE25d840f41C96E3013E1);
    }

    function check_the_next_create_lands_where_predicted() public {
        address predicted = vm.computeCreateAddress(address(this), vm.getNonce(address(this)));
        assert(address(new Predicted()) == predicted);
    }

    function check_a_create2_lands_where_predicted(bytes32 salt) public {
        address predicted = vm.computeCreate2Address(salt, keccak256(type(Predicted).creationCode), address(this));
        assert(address(new Predicted{salt: salt}()) == predicted);
    }

    function check_a_symbolic_deployer_predicts_its_create2(bytes32 salt, address deployer) public pure {
        address predicted = vm.computeCreate2Address(salt, CODE_HASH, deployer);
        bytes32 hash = keccak256(abi.encodePacked(bytes1(0xff), deployer, salt, CODE_HASH));
        assert(predicted == address(uint160(uint256(hash))));
    }

    function check_a_nonce_past_64_bits_reverts() public view {
        (bool ok,) = address(vm).staticcall(abi.encodeCall(vm.computeCreateAddress, (DEPLOYER, 1 << 64)));
        assert(!ok);
        (ok,) = address(vm).staticcall(abi.encodeCall(vm.computeCreateAddress, (DEPLOYER, type(uint64).max)));
        assert(ok);
    }

    function check_a_symbolic_nonce_gives_one_address(uint32 nonce) public pure {
        address first = vm.computeCreateAddress(DEPLOYER, nonce);
        assert(first == vm.computeCreateAddress(DEPLOYER, nonce));
        assert(first != vm.computeCreateAddress(DEPLOYER, uint256(nonce) + 1));
    }

    function check_a_symbolic_nonce_reverts_past_64_bits(uint256 nonce) public view {
        (bool ok,) = address(vm).staticcall(abi.encodeCall(vm.computeCreateAddress, (DEPLOYER, nonce)));
        assert(ok == (nonce < 1 << 64));
    }

    function check_the_wrong_nonce_fails() public {
        address predicted = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 1);
        assert(address(new Predicted()) == predicted);
    }
}
