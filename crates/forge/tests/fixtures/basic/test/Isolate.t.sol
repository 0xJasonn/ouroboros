// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Cheats} from "./Cheats.sol";

contract TStore {
    function set(uint256 v) external {
        assembly {
            tstore(0, v)
        }
    }

    function get() external view returns (uint256 v) {
        assembly {
            v := tload(0)
        }
    }
}

/// A lock in transient storage that nothing releases.
contract Latch {
    function enter() external {
        assembly {
            if tload(0) { revert(0, 0) }
            tstore(0, 1)
        }
    }
}

contract Fails {
    function fail() external pure {
        revert();
    }
}

contract Made {}

contract Slots {
    function write(uint256 slot, uint256 value) external {
        assembly {
            sstore(slot, value)
        }
    }

    function read(uint256 slot) external view returns (uint256 value) {
        assembly {
            value := sload(slot)
        }
    }

    /// As `read`, by a `CALL`: a view function's caller uses `STATICCALL`.
    function readByCall(uint256 slot) external returns (uint256 value) {
        assembly {
            value := sload(slot)
        }
        emit Read(value);
    }

    event Read(uint256 value);
}

/// forge's `isolate`, on by default: each call the test makes runs as a transaction of its
/// own. Checked against forge 1.8 with `test_` copies of these functions.
contract IsolateTest is Cheats {
    TStore internal t;
    Latch internal latch;
    Fails internal fails;
    address internal constant ALICE = address(0xA11CE);

    function setUp() public {
        t = new TStore();
        latch = new Latch();
        fails = new Fails();
    }

    /// FAIL for any v but 0: the next call starts with no transient storage.
    function check_transient_storage_ends_with_the_call(uint256 v) public {
        t.set(v);
        assert(t.get() == v);
    }

    /// PASS: the second call doesn't see the lock the first left set.
    function check_a_lock_left_set_is_gone_by_the_next_call() public {
        latch.enter();
        latch.enter();
    }

    /// PASS: the test's own transient storage lasts while it runs.
    function check_the_tests_own_transient_storage_stays(uint256 v) public {
        assembly {
            tstore(1, v)
        }
        t.set(5);
        uint256 w;
        assembly {
            w := tload(1)
        }
        assert(w == v);
    }

    /// PASS: a call moves its sender's nonce, a prank's sender included, even if it fails;
    /// a static call doesn't. So Alice deploys at nonce 2.
    function check_each_call_moves_its_senders_nonce() public {
        vm.prank(ALICE);
        t.set(1);
        vm.prank(ALICE);
        (bool ok,) = address(fails).call(abi.encodeCall(Fails.fail, ()));
        assert(!ok);
        vm.prank(ALICE);
        (ok,) = address(t).staticcall(abi.encodeCall(TStore.get, ()));
        assert(ok);
        vm.prank(ALICE);
        Made made = new Made();
        assert(address(made) == created(ALICE, 2));
    }

    /// PASS: a slot of a `setArbitraryStorage` account written zero reads back zero in a
    /// static call, which runs in the test's transaction.
    function check_an_arbitrary_slot_written_zero_reads_zero_statically() public {
        Slots slots = new Slots();
        vm.setArbitraryStorage(address(slots));
        slots.write(5, 0);
        assert(slots.read(5) == 0);
    }

    /// FAIL: the next call starts with the slot cold, and a cold slot holding zero gets a
    /// generated value.
    function check_an_arbitrary_slot_written_zero_is_cold_in_the_next_call() public {
        Slots slots = new Slots();
        vm.setArbitraryStorage(address(slots));
        slots.write(5, 0);
        assert(slots.readByCall(5) == 0);
    }

    /// FAIL: a read before the mark warms the slot only for its own call.
    function check_a_read_before_the_mark_warms_only_its_call() public {
        Slots slots = new Slots();
        slots.readByCall(5);
        vm.setArbitraryStorage(address(slots));
        assert(slots.readByCall(5) == 0);
    }

    function created(address deployer, uint8 nonce) internal pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xd6), bytes1(0x94), deployer, bytes1(nonce))))));
    }
}

contract Refuses {
    constructor() {
        revert();
    }
}

/// Creates that can fail: a failed one moves only this contract's nonce.
contract NonceFactory {
    bool public hit;

    function fail() external {
        try new Refuses() {} catch {}
    }

    /// Reverts unless its create is at nonce 3, so only failed creates come before it.
    function make() external {
        require(address(new Made()) == created(address(this), 3));
        hit = true;
    }

    function created(address deployer, uint8 nonce) internal pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xd6), bytes1(0x94), deployer, bytes1(nonce))))));
    }
}

/// A state that differs from its parent only by a nonce a create reads is a state of its
/// own.
contract InvNonceTest {
    NonceFactory internal factory;

    function setUp() public {
        factory = new NonceFactory();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(factory);
    }

    /// FAIL: two failed creates, then one at the factory's nonce 3. The states after each
    /// failed create differ from their parents only by that nonce.
    /// @custom:halmos --invariant-depth 3
    function invariant_not_hit() public view {
        assert(!factory.hit());
    }
}

/// As `NonceFactory`, with each create pranked as Alice, who has no code.
contract PrankedNonceFactory is Cheats {
    address internal constant ALICE = address(0xA11CE);
    bool public hit;

    function fail() external {
        vm.prank(ALICE);
        try new Refuses() {} catch {}
    }

    /// Reverts unless Alice's create is at her nonce 2.
    function make() external {
        vm.prank(ALICE);
        require(address(new Made()) == created(ALICE, 2));
        hit = true;
    }

    function created(address deployer, uint8 nonce) internal pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xd6), bytes1(0x94), deployer, bytes1(nonce))))));
    }
}

/// An account with no code has a nonce a create reads, through a prank.
contract InvPrankedNonceTest {
    PrankedNonceFactory internal factory;

    function setUp() public {
        factory = new PrankedNonceFactory();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(factory);
    }

    /// FAIL: two failed creates as Alice, then one at her nonce 2.
    /// @custom:halmos --invariant-depth 3
    function invariant_not_hit() public view {
        assert(!factory.hit());
    }
}

/// forge-config: default.isolate = false
/// Turns `isolate` off for this contract's tests, as forge's inline config does. Checked
/// against forge 1.8 with `test_` copies of these functions.
contract InlineIsolateTest {
    TStore internal t;

    function setUp() public {
        t = new TStore();
    }

    /// PASS: without isolation the next call sees what the last one stored.
    function check_transient_storage_lasts_without_isolation(uint256 v) public {
        t.set(v);
        assert(t.get() == v);
    }

    /// forge-config: default.isolate = true
    /// FAIL for any v but 0: this test turns isolation back on.
    function check_a_test_turns_isolation_back_on(uint256 v) public {
        t.set(v);
        assert(t.get() == v);
    }

    /// forge-config: other.isolate = true
    /// PASS: a value for another profile doesn't apply.
    function check_another_profiles_value_doesnt_apply(uint256 v) public {
        t.set(v);
        assert(t.get() == v);
    }
}
