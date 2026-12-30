// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Declared here, as the shared `Vm` lacks it.
interface NonceReader {
    function getNonce(address account) external view returns (uint64);
}

contract Pinged {
    function ping() external {}
}

contract SenderHashTest is Cheats {
    address internal constant SENDER = address(0xBEEF01);
    Pinged internal pinged = new Pinged();

    /// PASS: the call bumped the sender's nonce.
    function check_a_pranked_sender_has_a_code_hash() public {
        vm.prank(SENDER);
        pinged.ping();
        assert(SENDER.codehash == keccak256(""));
    }

    /// PASS: the same for any address without code.
    function check_a_symbolic_pranked_sender_has_a_code_hash(address who) public {
        vm.assume(who.code.length == 0);
        vm.prank(who);
        pinged.ping();
        assert(who.codehash != 0);
    }

    /// FAIL: `who` may be the sender, which has a nonce and no code.
    function check_no_codeless_account_has_a_code_hash(address who) public {
        bool empty = who.codehash == 0;
        vm.prank(SENDER);
        pinged.ping();
        assert(!empty || who.codehash == 0);
    }

    /// FAIL: as above.
    function check_a_call_leaves_nonces_alone(address who) public {
        uint64 nonce = NonceReader(address(vm)).getNonce(who);
        vm.assume(who != address(this));
        vm.prank(SENDER);
        pinged.ping();
        assert(NonceReader(address(vm)).getNonce(who) == nonce);
    }

    /// FAIL: it isn't.
    function check_a_pranked_senders_code_hash_is_zero() public {
        vm.prank(SENDER);
        pinged.ping();
        assert(SENDER.codehash == 0);
    }

    /// PASS: nothing touched this one.
    function check_an_untouched_accounts_code_hash_is_zero() public view {
        assert(SENDER.codehash == 0);
    }
}

/// `a` and `b` leave the same storage, but `b` leaves `SENDER` a nonce.
contract SenderHash is Cheats {
    address internal constant SENDER = address(0xBEEF01);
    Pinged internal immutable pinged;
    bool internal called;
    bool public broken;

    constructor(Pinged pinged_) {
        pinged = pinged_;
    }

    function a() external {
        called = true;
    }

    function b() external {
        called = true;
        vm.prank(SENDER);
        pinged.ping();
    }

    function c() external {
        if (called && SENDER.codehash != 0) broken = true;
    }
}

/// FAIL: b() then c().
contract InvSenderHashTest {
    SenderHash internal handler;

    function setUp() public {
        handler = new SenderHash(new Pinged());
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_ok() public view {
        assert(!handler.broken());
    }
}

contract CollisionFactory {
    function make() external returns (bool made) {
        bytes memory code = type(Pinged).creationCode;
        assembly {
            made := iszero(iszero(create2(0, add(code, 32), mload(code), 0)))
        }
    }
}

/// `a` and `b` leave the same storage, but `b` leaves a nonce where the factory creates.
contract Collision is Cheats {
    CollisionFactory internal immutable factory;
    Pinged internal immutable pinged;
    address internal immutable target;
    bool internal called;
    bool public broken;

    constructor(CollisionFactory factory_, Pinged pinged_, bytes32 codeHash) {
        factory = factory_;
        pinged = pinged_;
        target = address(uint160(uint256(keccak256(abi.encodePacked(hex"ff", factory_, bytes32(0), codeHash)))));
    }

    function a() external {
        called = true;
    }

    function b() external {
        called = true;
        vm.prank(target);
        pinged.ping();
    }

    function c() external {
        if (called) {
            called = false;
            if (!factory.make()) broken = true;
        }
    }
}

/// FAIL: b() then c(). `deployCode`, as `new` would put the handler's prank in this contract,
/// beside a create, where every account's nonce counts.
contract InvCollisionTest is Cheats {
    Collision internal handler;

    function setUp() public {
        bytes memory args = abi.encode(
            vm.deployCode("SenderHash.t.sol:CollisionFactory"),
            vm.deployCode("SenderHash.t.sol:Pinged"),
            keccak256(type(Pinged).creationCode)
        );
        handler = Collision(vm.deployCode("SenderHash.t.sol:Collision", args));
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_ok() public view {
        assert(!handler.broken());
    }
}
