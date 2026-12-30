// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Create2Leaf {
    constructor() payable {}
}

/// Records who called it.
contract Create2Probe {
    address public last;

    function poke() external {
        last = msg.sender;
    }
}

contract Create2Pair {
    uint256 public a;
    uint256 public b;

    constructor(uint256 a_, uint256 b_) payable {
        a = a_;
        b = b_;
    }

    function self() external view returns (address) {
        return address(this);
    }

    function selfBalance() external view returns (uint256) {
        return address(this).balance;
    }

    function pay(address to, uint256 amount) external {
        payable(to).transfer(amount);
    }

    function poke(Create2Probe probe) external {
        probe.poke();
    }

    function spawn() external returns (address) {
        return address(new Create2Leaf());
    }

    function spawn2(bytes32 salt) external returns (address) {
        return address(new Create2Leaf{salt: salt, value: 1}());
    }

    function shout() external {
        emit Shout(address(this));
    }

    event Shout(address self);

    receive() external payable {}
}

contract Create2Test is Cheats {
    function predicted(bytes32 salt, uint256 a, uint256 b) internal view returns (address) {
        bytes32 codeHash = keccak256(abi.encodePacked(type(Create2Pair).creationCode, abi.encode(a, b)));
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, codeHash)))));
    }

    /// PASS: the address Solidity computes is the account's, which holds the arguments.
    function check_the_computed_address_is_the_account(uint256 a, uint256 b, bytes32 salt) public {
        Create2Pair pair = new Create2Pair{salt: salt}(a, b);
        address at = predicted(salt, a, b);
        assert(address(pair) == at);
        assert(Create2Pair(payable(at)).a() == a && Create2Pair(payable(at)).b() == b);
    }

    /// FAIL at salt 5, replayed.
    function check_a_salt_fails(bytes32 salt) public {
        Create2Pair pair = new Create2Pair{salt: salt}(uint256(salt), 0);
        assert(pair.a() != 5);
    }

    /// REVERT_ALL: the second create fails on every path, and Solidity reverts.
    function check_the_same_create_twice(uint256 a, bytes32 salt) public {
        new Create2Pair{salt: salt}(a, 0);
        new Create2Pair{salt: salt}(a, 0);
    }

    /// PASS: the second CREATE2 pushes 0.
    function check_the_second_create2_gives_zero(uint256 a, bytes32 salt) public {
        bytes memory code = abi.encodePacked(type(Create2Pair).creationCode, abi.encode(a, 0));
        address first;
        address second;
        assembly {
            first := create2(0, add(code, 32), mload(code), salt)
            second := create2(0, add(code, 32), mload(code), salt)
        }
        assert(first != address(0) && second == address(0));
    }

    /// PASS: where the salts are equal the second create reverts, and otherwise the
    /// addresses differ.
    function check_distinct_salts(bytes32 salt, bytes32 other) public {
        Create2Pair one = new Create2Pair{salt: salt}(1, 2);
        Create2Pair two = new Create2Pair{salt: other}(1, 2);
        assert(address(one) != address(two));
    }

    /// PASS: distinct arguments give distinct addresses.
    function check_distinct_arguments(uint256 a, uint256 b, bytes32 salt) public {
        vm.assume(a != b);
        Create2Pair one = new Create2Pair{salt: salt}(a, b);
        Create2Pair two = new Create2Pair{salt: salt}(b, a);
        assert(address(one) != address(two));
    }

    /// REVERT_ALL: equal arguments, swapped, are the same initcode, so the second create
    /// fails. Only the final query's axioms rule out the side where the addresses differ,
    /// the one passing path.
    function check_equal_arguments_swapped(uint256 a, uint256 b, bytes32 salt) public {
        vm.assume(a == b);
        new Create2Pair{salt: salt}(a, b);
        new Create2Pair{salt: salt}(b, a);
    }

    /// PASS: a created address is no precompile and no other small address.
    function check_no_small_address(bytes32 salt) public {
        Create2Leaf leaf = new Create2Leaf{salt: salt}();
        assert(uint160(address(leaf)) > 0x100);
    }

    /// PASS: ADDRESS inside the account is its address.
    function check_address_inside(bytes32 salt) public {
        Create2Pair pair = new Create2Pair{salt: salt}(0, 0);
        assert(pair.self() == address(pair));
    }

    /// PASS: a call from the account has it as msg.sender.
    function check_caller_of_a_callee(bytes32 salt) public {
        Create2Probe probe = new Create2Probe();
        Create2Pair pair = new Create2Pair{salt: salt}(0, 0);
        pair.poke(probe);
        assert(probe.last() == address(pair));
    }

    /// PASS: value sent at creation is the account's balance, inside and out, and what it
    /// pays onward leaves it.
    function check_value_and_selfbalance(bytes32 salt) public {
        vm.deal(address(this), 10);
        Create2Pair pair = new Create2Pair{salt: salt, value: 3}(0, 0);
        assert(pair.selfBalance() == 3 && address(pair).balance == 3);
        pair.pay(address(0xbeef), 1);
        assert(pair.selfBalance() == 2 && address(pair).balance == 2);
        assert(address(0xbeef).balance == 1);
    }

    /// BOUNDED: value sent to the account by a call is its balance, assuming the account's
    /// code fits in the 2300 gas `transfer` gives.
    function check_value_sent_to_the_account(bytes32 salt) public {
        vm.deal(address(this), 10);
        Create2Pair pair = new Create2Pair{salt: salt}(0, 0);
        payable(address(pair)).transfer(4);
        assert(address(pair).balance == 4 && pair.selfBalance() == 4);
    }

    /// PASS: the account deploys with its own value, at an address that hashes its own.
    function check_a_create2_from_the_account(bytes32 salt, bytes32 inner) public {
        vm.deal(address(this), 10);
        Create2Pair pair = new Create2Pair{salt: salt, value: 3}(0, 0);
        address leaf = pair.spawn2(inner);
        assert(leaf.balance == 1 && address(pair).balance == 2);
    }

    /// PASS: vm.deployCode with a symbolic salt returns the address Solidity computes.
    function check_deploy_code_with_a_salt(bytes32 salt) public {
        address deployed = vm.deployCode("Create2Pair", abi.encode(1, 2), salt);
        assert(deployed == predicted(salt, 1, 2));
        assert(Create2Pair(payable(deployed)).a() == 1);
    }

    /// Fails for an input equal to the new account's address, which the solver can only
    /// pick under its own hash, so the replay disagrees.
    function check_an_input_at_the_new_address(address other, bytes32 salt) public {
        vm.deal(address(this), 10);
        uint256 before = other.balance;
        new Create2Pair{salt: salt, value: 1}(0, 0);
        assert(other.balance == before);
    }

    /// PASS: a CREATE from the account deploys at the hash of its address and nonce 1.
    function check_a_create_from_the_account(bytes32 salt) public {
        Create2Pair pair = new Create2Pair{salt: salt}(0, 0);
        address leaf = pair.spawn();
        bytes32 hash = keccak256(abi.encodePacked(bytes1(0xd6), bytes1(0x94), address(pair), bytes1(0x01)));
        assert(leaf == address(uint160(uint256(hash))) && leaf != address(pair));
    }

    /// STUCK: ReservedAddress, in a cheat.
    function check_a_store_at_a_reserved_id() public {
        vm.store(address(uint160(uint256(0x00254371a7face8771372f5f480000000000000000))), 0, bytes32(uint256(1)));
    }

    /// STUCK: ReservedAddress.
    function check_a_call_to_a_reserved_id() public {
        (bool ok,) = address(uint160(uint256(0x00254371a7face8771372f5f480000000000000000))).call("");
        ok;
    }
}

contract Create2Spawner {
    function spawn(bytes32 salt) external {
        new Create2Pair{salt: salt}(0, 0);
    }
}

/// A target created at a symbolic address during the search.
contract InvCreate2TargetTest {
    Create2Spawner internal spawner;

    function setUp() public {
        spawner = new Create2Spawner();
    }

    /// ERROR: the search can't call a target at a symbolic address.
    function invariant_true() public pure {
        assert(true);
    }
}

contract Create2CountingSpawner {
    uint256 public spawned;

    function spawn(bytes32 salt) external {
        new Create2Pair{salt: salt}(0, 0);
        spawned += 1;
    }
}

/// Depth 2 can't be built: spawn() leaves a target at a symbolic address. Only an invariant
/// that needs depth 2 gets the ERROR.
contract InvCreate2EarlyFailTest {
    Create2CountingSpawner internal spawner;

    function setUp() public {
        spawner = new Create2CountingSpawner();
    }

    /// FAIL after spawn(), at depth 1.
    function invariant_never_spawned() public view {
        assert(spawner.spawned() == 0);
    }

    /// Holds at depth 1, which is all it needs.
    /// @custom:halmos --invariant-depth 1
    function invariant_true_at_depth_one() public pure {}

    /// ERROR: it needs depth 2.
    function invariant_true() public pure {}
}
