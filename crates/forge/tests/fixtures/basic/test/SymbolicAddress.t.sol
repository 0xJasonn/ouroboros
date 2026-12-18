// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Cheats} from "./Cheats.sol";

/// Holds a value, takes wei, and tells who called it.
contract Target {
    uint256 public x;

    constructor() payable {}

    receive() external payable {}

    function set(uint256 v) external {
        x = v;
    }

    function sender() external view returns (address) {
        return msg.sender;
    }

    function origin() external view returns (address) {
        return tx.origin;
    }
}

contract SymbolicAddressTest is Cheats {
    Target internal a;
    Target internal b;

    function setUp() public {
        a = new Target();
        b = new Target();
    }

    /// Rules out the addresses a call can't reach as an account.
    function ordinary(address who) internal pure {
        vm.assume(uint160(who) > 0x100);
        vm.assume(who != address(vm));
        vm.assume(who != address(svm));
        vm.assume(who != 0x000000000000000000636F6e736F6c652e6c6f67);
    }

    function dirty(address who) internal pure returns (uint256 word) {
        assembly {
            word := or(who, shl(200, 1))
        }
    }

    function check_deal_sets_the_balance(address who, uint256 v) public {
        vm.deal(who, v);
        assert(who.balance == v);
    }

    function check_deals_alias(address p, address q, uint256 v, uint256 w) public {
        vm.deal(p, v);
        vm.deal(q, w);
        assert(p.balance == (p == q ? w : v));
    }

    function check_a_deal_reaches_a_deployed_account(address who) public {
        vm.deal(who, 7);
        assert(address(a).balance != 7);
    }

    function check_high_bits_name_the_same_account(address who, uint256 v) public {
        vm.deal(who, v);
        uint256 word = dirty(who);
        uint256 held;
        assembly {
            held := balance(word)
        }
        assert(held == v);
    }

    function check_a_call_reaches_a_deployed_account(address who) public {
        ordinary(who);
        (bool ok,) = who.call(abi.encodeCall(Target.set, (5)));
        if (!ok) revert();
        assert(a.x() != 5);
    }

    function check_a_call_with_high_bits_reaches_a_deployed_account(address who) public {
        ordinary(who);
        bytes memory data = abi.encodeCall(Target.set, (5));
        uint256 word = dirty(who);
        bool ok;
        assembly {
            ok := call(gas(), word, 0, add(data, 32), mload(data), 0, 0)
        }
        if (!ok) revert();
        assert(b.x() != 5);
    }

    function check_a_fresh_account_takes_wei(address who, uint256 v) public {
        ordinary(who);
        vm.assume(who.code.length == 0);
        vm.assume(v <= address(this).balance);
        uint256 before = who.balance;
        (bool ok, bytes memory data) = who.call{value: v}("");
        assert(ok || before + v < before);
        assert(data.length == 0);
        if (ok && who != address(this)) assert(who.balance == before + v);
    }

    /// Only a precompile has no code and still returns a word: sha256, ripemd160 and
    /// identity do for this input.
    function check_a_codeless_callee_returning_a_word_is_a_precompile(address who) public {
        vm.assume(who.code.length == 0);
        (bool ok, bytes memory ret) = who.call(abi.encode(uint256(7)));
        assert(!(ok && ret.length == 32));
    }

    /// A symbolic callee is none of the addresses only tests have: forge's console answers
    /// a call it doesn't know by reverting.
    function check_a_call_never_reaches_the_console(address who) public {
        vm.assume(uint160(who) > 0x100);
        vm.assume(who.code.length == 0);
        (bool ok, bytes memory ret) = who.call(hex"01");
        assert(ok && ret.length == 0);
    }

    /// FAIL for who = this contract, the only account that answers `marker()` with its
    /// value: a symbolic callee may be the test contract, as in forge.
    function check_a_call_may_reach_this(address who) public {
        (bool ok, bytes memory ret) = who.call(abi.encodeWithSelector(this.marker.selector));
        assert(!(ok && ret.length == 32 && abi.decode(ret, (uint256)) == 0x5eed));
    }

    function marker() external pure returns (uint256) {
        return 0x5eed;
    }

    /// The branch checker can't find an `x` that takes the branch, so only the solver can
    /// tell whether the stuck log is reachable: one of `y` bytes, which past the sizes it
    /// splits into is stuck.
    function check_a_stuck_log_past_an_undecided_branch(uint256 x, uint256 y) public {
        if (x * x == 4) {
            assembly {
                log0(0, y)
            }
        }
    }

    function check_high_bits_on_a_concrete_account() public {
        vm.deal(address(a), 9);
        uint256 word = dirty(address(a));
        uint256 held;
        assembly {
            held := balance(word)
        }
        assert(held == 9);
    }

    /// The hevm address holds the one byte 0x00 under `forge test` 1.8.5 (probed, not
    /// inferred); svm holds it in ouroboros only.
    function check_an_account_with_one_byte_of_code(address who) public view {
        assert(who.code.length != 1);
    }

    function check_paying_oneself_never_overflows() public {
        vm.deal(address(a), type(uint256).max);
        vm.prank(address(a));
        (bool ok,) = address(a).call{value: 1}("");
        assert(ok);
        assert(address(a).balance == type(uint256).max);
    }

    function check_a_funded_fresh_account_has_the_empty_hash(address who) public {
        vm.assume(who.code.length == 0);
        vm.deal(who, 1);
        assert(who.codehash == keccak256(""));
    }

    function check_a_dealt_account_exists() public {
        vm.deal(address(0x1234), 1);
        assert(address(0x1234).codehash == keccak256(""));
    }

    /// Fails only if the replay's history contract holds block 0's hash too.
    function check_the_replay_has_the_history_contract(uint256 v) public view {
        (, bytes memory hash) = address(0x0000F90827F1C53a10cb7A02335B175320002935).staticcall(abi.encode(uint256(0)));
        assert(abi.decode(hash, (bytes32)) != keccak256("0") || v != 3);
    }

    function check_the_cheat_account_has_forges_code(address who) public view {
        assert(keccak256(address(vm).code) == keccak256(hex"00"));
        assert(address(vm).codehash == 0xb0450508e5a2349057c3b4c9c84524d62be4bb17e565dbe2df34725a26872291);
        if (who.code.length == 1) assert(who.code[0] == 0x00);
    }

    function check_a_fresh_codehash_follows_its_balance(address who, uint256 v) public {
        vm.assume(who.code.length == 0);
        vm.deal(who, v);
        bytes32 hash = who.codehash;
        assert(hash == 0 || hash == keccak256(""));
        if (v == 0 && hash == keccak256("")) {
            // Only an account with a nonce: the sender, or the CREATE2 deployer's deployer.
            assert(who == msg.sender || who == 0x3fAB184622Dc19b6109349B94811493BF2a45362);
        }
    }

    function check_an_account_with_a_nonce_has_the_empty_hash(address who) public view {
        assert(who.codehash != keccak256(""));
    }

    function check_a_deal_reaches_a_later_create(address who) public {
        vm.deal(who, 5);
        Target t = new Target();
        assert(address(t).balance != 5);
    }

    /// A transfer whose value overflows its recipient's balance succeeds, as forge 1.10.1
    /// runs it: the balance stops at `2^256 - 1`. Fails for every `who`, where revm's call
    /// fails and so passes.
    function check_a_transfer_that_overflows_saturates(address who) public {
        ordinary(who);
        vm.assume(who != address(this));
        vm.deal(who, type(uint256).max);
        (bool ok,) = who.call{value: 1}("");
        assert(!ok || who.balance != type(uint256).max);
    }

    /// A create's value wraps a balance it overflows, as forge 1.10.1 runs it. Fails where
    /// `who` is the address the create deploys at, where revm's create fails.
    function check_a_create_that_may_overflow_wraps(address who) public {
        vm.deal(who, type(uint256).max);
        try new Target{value: 1}() returns (Target t) {
            assert(address(t).balance == 1);
        } catch {}
    }

    function check_a_symbolic_prank(address s, address o) public {
        vm.prank(s);
        assert(a.sender() == s);
        vm.prank(s, o);
        assert(a.origin() == o);
    }

    /// The accounts forge's test executor adds, as `forge test` 1.8.5 shows them.
    function check_forges_system_accounts() public {
        address deployer = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
        address history = 0x0000F90827F1C53a10cb7A02335B175320002935;
        assert(deployer.codehash == 0x2fa86add0aed31f33a762c9d88e807c475bd51d0f52bd0955754b2608f7e4989);
        assert(0x3fAB184622Dc19b6109349B94811493BF2a45362.codehash == keccak256(""));
        assert(history.codehash == 0x6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d);
        (bool ok, bytes memory hash) = history.staticcall(abi.encode(uint256(0)));
        assert(ok && abi.decode(hash, (bytes32)) == keccak256("0"));
        // MSTORE8(0, 1) RETURN(0, 1): one byte of code.
        bytes memory initcode = hex"600160005360016000f3";
        (bool deployed, bytes memory created) = deployer.call(abi.encodePacked(bytes32(0), initcode));
        address expected = address(
            uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), deployer, bytes32(0), keccak256(initcode)))))
        );
        assert(deployed && address(bytes20(created)) == expected);
        assert(expected.code.length == 1);
    }

    function check_etch_takes_a_symbolic_account(address who) public {
        vm.etch(who, hex"00");
    }
}
