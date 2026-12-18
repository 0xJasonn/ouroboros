// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface MappingHookVm {
    function assume(bool condition) external pure;
    function registerSstoreHook(address target, bytes4 callback) external;
    function registerMappingSstoreHook(address target, bytes32 rootSlot, bytes4 callback) external;
}

contract MappedStore {
    bytes32 public constant SLOT_42 = 0x64d962e4eec2a0d2e4053fc69d3b480f61c5923c09e4bad52cdeec343ff95073;

    mapping(uint256 => uint256) internal values;
    mapping(uint256 => mapping(uint256 => uint256)) internal nested;

    function set(uint256 key, uint256 value) external {
        values[key] = value;
    }

    function setNested(uint256 outer, uint256 inner, uint256 value) external {
        nested[outer][inner] = value;
    }

    function get(uint256 key) external view returns (uint256) {
        return values[key];
    }

    function slotOf(uint256 key, uint256 root) external pure returns (bytes32) {
        return keccak256(abi.encode(key, root));
    }

    function store(bytes32 slot, uint256 value) external {
        assembly {
            sstore(slot, value)
        }
    }

    /// Stores at `SLOT_42`, a constant, after hashing `key`: the same slot when `key` is 42.
    function storeAtConstant(uint256 key, uint256 value) external {
        keccak256(abi.encode(key, uint256(0)));
        bytes32 slot = SLOT_42;
        assembly {
            sstore(slot, value)
        }
    }

    function offsetStore(uint256 key, uint256 value) external {
        bytes32 slot = bytes32(uint256(keccak256(abi.encode(key, uint256(0)))) + 1);
        assembly {
            sstore(slot, value)
        }
    }

    function packedStore(uint256 key, uint256 value) external {
        bytes32 slot = keccak256(abi.encodePacked(key));
        assembly {
            sstore(slot, value)
        }
    }

    function sizedStore(uint256 key, uint256 value, uint256 size) external {
        assembly {
            mstore(0, key)
            mstore(32, 0)
            sstore(keccak256(0, size), value)
        }
    }

    function setThenRevert(uint256 key, uint256 value) external {
        values[key] = value;
        revert("rolled back");
    }
}

contract OtherHasher {
    function slotOf(uint256 key) external pure returns (bytes32) {
        return keccak256(abi.encode(key, uint256(0)));
    }
}

contract DelegateTarget {
    function set(uint256 key, uint256 value) external {
        bytes32 slot = keccak256(abi.encode(key, uint256(41)));
        assembly {
            sstore(slot, value)
        }
    }
}

contract DelegatingProxy {
    function run(address implementation, uint256 key, uint256 value) external {
        (bool ok,) = implementation.delegatecall(abi.encodeCall(DelegateTarget.set, (key, value)));
        require(ok);
    }
}

/// `registerMappingSstoreHook`, as forge 1.8.6 runs it: a store at a slot whose 64-byte
/// Keccak chain the hooked account computed in this transaction, after the hook was
/// registered, calls back `(account, slot, root, keys, old, new)` for the chain's root.
/// Checked against concrete forge with `test_` copies: every test passes but `_fails`.
contract MappingHooksTest {
    MappingHookVm internal constant vm = MappingHookVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    MappedStore internal target;
    MappedStore internal raw;
    address internal account;
    bytes32 internal slot;
    bytes32 internal root;
    bytes32[] internal keys;
    uint256 internal old;
    uint256 internal written;
    uint256 internal calls;
    uint256 internal unexpected;

    modifier fromVm() {
        require(msg.sender == address(vm), "only the hook");
        _;
    }

    function setUp() public {
        target = new MappedStore();
        raw = new MappedStore();
        vm.registerMappingSstoreHook(address(target), bytes32(0), this.onStore.selector);
        vm.registerMappingSstoreHook(address(target), bytes32(uint256(1)), this.onStore.selector);
        vm.registerSstoreHook(address(raw), this.onRawStore.selector);
    }

    function onStore(
        address account_,
        bytes32 slot_,
        bytes32 root_,
        bytes32[] calldata keys_,
        bytes32 old_,
        bytes32 written_
    ) external fromVm {
        account = account_;
        slot = slot_;
        root = root_;
        keys = keys_;
        old = uint256(old_);
        written = uint256(written_);
        calls++;
    }

    function onUnexpected(address, bytes32, bytes32, bytes32[] calldata, bytes32, bytes32) external fromVm {
        unexpected++;
    }

    function onReverting(address, bytes32, bytes32, bytes32[] calldata, bytes32, bytes32) external pure {
        revert("hook failed");
    }

    function onRawStore(address, bytes32, bytes32, bytes32) external fromVm {}

    function check_a_mapping_store_calls_back(uint256 key, uint256 first, uint256 second) public {
        target.set(key, first);
        assert(calls == 1 && account == address(target) && root == bytes32(0));
        assert(keys.length == 1 && uint256(keys[0]) == key);
        assert(slot == keccak256(abi.encode(key, uint256(0))));
        assert(old == 0 && written == first);
        target.set(key, second);
        assert(calls == 2 && old == first && written == second);
    }

    /// The chain's root, not a registered hash on the way, picks the hook.
    function check_a_nested_store_resolves_to_its_root(uint256 inner, uint256 value) public {
        bytes32 middle = keccak256(abi.encode(uint256(11), uint256(1)));
        vm.registerMappingSstoreHook(address(target), middle, this.onUnexpected.selector);
        target.setNested(11, inner, value);
        assert(calls == 1 && root == bytes32(uint256(1)) && unexpected == 0);
        assert(keys.length == 2 && uint256(keys[0]) == 11 && uint256(keys[1]) == inner);
    }

    /// A hash from an earlier call of the same transaction counts.
    function check_a_hash_from_an_earlier_call_counts(uint256 key, uint256 value) public {
        bytes32 computed = target.slotOf(key, 0);
        target.store(computed, value);
        assert(calls == 1 && uint256(keys[0]) == key && slot == computed);
    }

    /// A store at a constant equal to a hash the target computed calls back.
    function check_a_constant_equal_to_a_hash_counts(uint256 value) public {
        target.storeAtConstant(42, value);
        assert(calls == 1 && uint256(keys[0]) == 42);
    }

    /// Another account's hash of the same input counts, as the value is the same.
    function check_an_equal_hash_from_another_account_counts(uint256 key, uint256 other, uint256 value) public {
        target.slotOf(key, 0);
        bytes32 equal = new OtherHasher().slotOf(other);
        vm.assume(key == other);
        target.store(equal, value);
        assert(calls == 1 && uint256(keys[0]) == key);
    }

    /// No hash the target computed: another account's, or one before the transaction.
    function check_another_accounts_hash_does_not_count(uint256 key, uint256 value) public {
        bytes32 other = new OtherHasher().slotOf(key);
        target.store(other, value);
        assert(calls == 0);
    }

    function check_offsets_and_packed_hashes_do_not_count(uint256 key, uint256 value) public {
        target.offsetStore(key, value);
        target.packedStore(key, value);
        assert(calls == 0);
    }

    /// Registering a hook forgets the target's hashes so far.
    function check_registering_forgets_earlier_hashes(uint256 key, uint256 value) public {
        bytes32 computed = target.slotOf(key, 72);
        vm.registerMappingSstoreHook(address(target), bytes32(uint256(72)), this.onUnexpected.selector);
        target.store(computed, value);
        assert(unexpected == 0);
    }

    /// Hashes go with the account whose storage the frame uses: a proxy's for a delegatecall.
    function check_a_delegatecall_hashes_for_the_proxy(uint256 key, uint256 value) public {
        DelegateTarget implementation = new DelegateTarget();
        DelegatingProxy proxy = new DelegatingProxy();
        vm.registerMappingSstoreHook(address(proxy), bytes32(uint256(41)), this.onStore.selector);
        vm.registerMappingSstoreHook(address(implementation), bytes32(uint256(41)), this.onUnexpected.selector);
        proxy.run(address(implementation), key, value);
        assert(calls == 1 && account == address(proxy) && unexpected == 0);
    }

    /// A raw and a mapping hook refuse each other, with an error the caller can catch.
    function check_raw_and_mapping_hooks_conflict() public {
        (bool ok,) =
            address(vm).call(abi.encodeCall(vm.registerSstoreHook, (address(target), this.onRawStore.selector)));
        assert(!ok);
        (ok,) = address(vm).call(
            abi.encodeCall(vm.registerMappingSstoreHook, (address(raw), bytes32(0), this.onStore.selector))
        );
        assert(!ok);
    }

    /// A reverted store's callback is undone with it; a failing callback fails the store.
    function check_reverts_undo_and_failing_callbacks_fail(uint256 key, uint256 value) public {
        (bool ok,) = address(target).call(abi.encodeCall(target.setThenRevert, (key, value)));
        assert(!ok && calls == 0);
        vm.registerMappingSstoreHook(address(target), bytes32(0), this.onReverting.selector);
        (ok,) = address(target).call(abi.encodeCall(target.set, (key, value)));
        assert(!ok && target.get(key) == 0);
    }

    /// FAIL at size 64: only a 64-byte hash counts.
    function check_a_symbolic_hash_size_fails(uint256 key, uint256 value, uint256 size) public {
        vm.assume(40 <= size && size <= 64);
        target.sizedStore(key, value, size);
        assert(calls == 0);
    }
}
