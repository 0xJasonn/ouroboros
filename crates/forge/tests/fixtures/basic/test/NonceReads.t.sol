// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The cheats these tests use, declared here as the shared `Vm` in `Cheats.sol` lacks `setNonce`.
interface NonceVm {
    function setNonce(address account, uint64 newNonce) external;
    function setNonceUnsafe(address account, uint64 newNonce) external;
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function computeCreateAddress(address deployer, uint256 nonce) external pure returns (address);
    function deal(address account, uint256 newBalance) external;
}

NonceVm constant vm = NonceVm(address(uint160(uint256(keccak256("hevm cheat code")))));

contract Child {}

contract Factory {
    function make() external returns (address) {
        return address(new Child());
    }
}

/// `a` and `b` leave states that differ in the nonce of `who` alone, and `c` breaks the
/// invariant only after `b`. `setNonceUnsafe` reads no nonce, so only what `isHigh` does may.
abstract contract NonceHandler {
    bool public called;
    bool public broken;
    address internal constant who = address(0xA11CE);

    constructor() {
        vm.deal(who, 1 ether);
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
        if (called && isHigh()) broken = true;
    }

    function isHigh() internal virtual returns (bool);
}

contract SetNonceReads is NonceHandler {
    function isHigh() internal override returns (bool) {
        try vm.setNonce(who, 3) {
            return false;
        } catch {
            return true;
        }
    }
}

/// `encodeWithSignature` pushes the selector at the top of a whole word.
contract EncodedSetNonceReads is NonceHandler {
    function isHigh() internal override returns (bool) {
        (bool set,) = address(vm).call(abi.encodeWithSignature("setNonce(address,uint64)", who, uint64(3)));
        return !set;
    }
}

contract EtchedCodeCreates is NonceHandler {
    bytes internal code = address(new Factory()).code;

    function isHigh() internal override returns (bool) {
        vm.etch(who, code);
        return Factory(who).make() == vm.computeCreateAddress(who, 5);
    }
}

/// FAIL: b() then c().
abstract contract NonceReads {
    NonceHandler internal handler;

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_ok() public view {
        assert(!handler.broken());
    }
}

contract InvSetNonceReadsTest is NonceReads {
    function setUp() public {
        handler = new SetNonceReads();
    }
}

contract InvEncodedSetNonceReadsTest is NonceReads {
    function setUp() public {
        handler = new EncodedSetNonceReads();
    }
}

contract InvEtchedCodeCreatesTest is NonceReads {
    function setUp() public {
        handler = new EtchedCodeCreates();
    }
}
