// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// The nonce cheats, kept out of `Cheats.sol`, whose every change moves the code of each
/// contract that imports it.
interface NonceCheats {
    function getNonce(address account) external view returns (uint64 nonce);
    function setNonce(address account, uint64 newNonce) external;
    function setNonceUnsafe(address account, uint64 newNonce) external;
    function resetNonce(address account) external;
}

/// The nonce cheats at forge's cheat address.
abstract contract Nonces is Cheats {
    NonceCheats internal constant nonces = NonceCheats(address(vm));
}

contract Made {}

/// `vm.getNonce`, `vm.setNonce`, `vm.setNonceUnsafe` and `vm.resetNonce`. Checked against forge 1.9 with
/// `test_` copies of these functions.
contract NonceTest is Nonces {
    address internal constant ALICE = address(0xA11CE);

    /// PASS: a new contract's nonce is 1 (EIP-161), and each create moves its creator's.
    function check_creates_move_nonces() public {
        uint64 before = nonces.getNonce(address(this));
        Made made = new Made();
        assert(nonces.getNonce(address(made)) == 1);
        assert(nonces.getNonce(address(this)) == before + 1);
    }

    /// FAIL for k = 2: the test contract starts at nonce 1.
    function check_two_creates_dont_reach_three(uint8 k) public {
        vm.assume(k < 4);
        for (uint8 i = 0; i < k; i++) {
            new Made();
        }
        assert(nonces.getNonce(address(this)) != 3);
    }

    /// PASS: a nonce set is read back, and the next create uses it.
    function check_set_nonce_is_read_back() public {
        nonces.setNonce(ALICE, 7);
        assert(nonces.getNonce(ALICE) == 7);
        nonces.setNonce(address(this), 100);
        new Made();
        assert(nonces.getNonce(address(this)) == 101);
    }

    /// PASS: `setNonce` refuses a lower nonce, with forge's message; `setNonceUnsafe`
    /// doesn't.
    function check_only_the_unsafe_set_lowers_a_nonce() public {
        nonces.setNonce(ALICE, 7);
        (bool ok, bytes memory data) =
            address(vm).call(abi.encodeWithSignature("setNonce(address,uint64)", ALICE, uint64(6)));
        assert(!ok);
        bytes memory message = abi.encodeWithSignature(
            "CheatcodeError(string)",
            "vm.setNonce: new nonce (6) must be strictly equal to or higher than the account's current nonce (7)"
        );
        assert(keccak256(data) == keccak256(message));
        nonces.setNonceUnsafe(ALICE, 3);
        assert(nonces.getNonce(ALICE) == 3);
    }

    /// FAIL for who = Alice, whose nonce was set.
    function check_a_symbolic_account_reads_its_nonce(address who) public {
        nonces.setNonce(ALICE, 7);
        assert(nonces.getNonce(who) != 7);
    }

    /// PASS: a reset gives a contract nonce 1 and an EOA nonce 0, an EOA that delegates its
    /// code (EIP-7702) included, as forge 1.9 does (1.8 told them apart by code alone).
    function check_a_reset_nonce_is_where_the_account_started() public {
        nonces.setNonce(address(this), 50);
        nonces.resetNonce(address(this));
        assert(nonces.getNonce(address(this)) == 1);
        nonces.setNonce(ALICE, 7);
        nonces.resetNonce(ALICE);
        assert(nonces.getNonce(ALICE) == 0);
        address bob = address(0xB0B);
        vm.etch(bob, abi.encodePacked(hex"ef0100", ALICE));
        nonces.setNonce(bob, 4);
        nonces.resetNonce(bob);
        assert(nonces.getNonce(bob) == 0);
    }

    /// FAIL for who = the contract this creates, which the replay reproduces only if it
    /// resets nonces too.
    function check_a_symbolic_reset_misses_a_contract(address who) public {
        Made made = new Made();
        nonces.setNonce(address(made), 9);
        nonces.resetNonce(who);
        assert(nonces.getNonce(address(made)) != 1);
    }
}

/// Sets its own nonce. It has no create, so only `vm.getNonce` reads that nonce.
contract NonceSetter is Nonces {
    function set() external {
        nonces.setNonce(address(this), 5);
    }
}

/// A state that differs from its parent only by a nonce `vm.getNonce` reads is a state of
/// its own.
contract InvGetNonceTest is Nonces {
    NonceSetter internal setter;

    function setUp() public {
        setter = new NonceSetter();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(setter);
    }

    /// FAIL: one call sets the nonce this reads.
    function invariant_nonce_unset() public view {
        assert(nonces.getNonce(address(setter)) != 5);
    }
}

/// forge-config: default.isolate = true
/// Under `isolate`, a call that can't pay its value is still a transaction, so it moves this
/// contract's nonce. Checked against forge 1.8 with `test_` copies of these functions.
contract IsolatedNonceTest is Nonces {
    address internal constant SINK = address(0x5171C);

    /// PASS
    function check_an_underfunded_call_moves_the_nonce() public {
        uint64 before = nonces.getNonce(address(this));
        (bool ok,) = SINK.call{value: address(this).balance + 1}("");
        assert(!ok);
        assert(nonces.getNonce(address(this)) == before + 1);
    }

    /// FAIL, which the replay reproduces only if it moves the nonce too.
    function check_an_underfunded_call_keeps_the_nonce() public {
        uint64 before = nonces.getNonce(address(this));
        (bool ok,) = SINK.call{value: address(this).balance + 1}("");
        assert(!ok);
        assert(nonces.getNonce(address(this)) == before);
    }

    /// PASS on one path: no nonce is read, so no call splits on which account its sender
    /// is.
    function check_pranked_calls_keep_one_path(address a, address b, address c) public {
        vm.prank(a);
        (bool ok,) = SINK.call("");
        vm.prank(b);
        (ok,) = SINK.call("");
        vm.prank(c);
        (ok,) = SINK.call("");
        assert(ok);
    }

    /// PASS: each pranked call moves its sender's nonce, which the read after both calls
    /// sees, `a` and `b` the same account or not.
    function check_pranked_symbolic_senders_move_their_nonces(address a, address b) public {
        uint64 before = nonces.getNonce(a);
        vm.prank(a);
        (bool ok,) = SINK.call("");
        vm.prank(b);
        (ok,) = SINK.call("");
        assert(nonces.getNonce(a) == before + (a == b ? 2 : 1));
    }

    /// FAIL for who = this contract, whose nonce the pranked call moves.
    function check_a_pranked_symbolic_sender_keeps_this_nonce(address who) public {
        uint64 before = nonces.getNonce(address(this));
        vm.prank(who);
        (bool ok,) = SINK.call("");
        assert(ok);
        assert(nonces.getNonce(address(this)) == before);
    }

    /// PASS: an account the pranked call gives a nonce exists, so its code hash is that of
    /// empty code (EIP-161).
    function check_a_pranked_symbolic_sender_exists(address who) public {
        vm.assume(who.code.length == 0);
        vm.prank(who);
        (bool ok,) = SINK.call("");
        assert(ok);
        assert(who.codehash == keccak256(""));
    }
}
