// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface StorageHooksVm {
    function registerSloadHook(address target, bytes4 callback) external;
    function registerSstoreHook(address target, bytes4 callback) external;
    function expectRevert(bytes calldata) external;
    function etch(address, bytes calldata) external;
    function mockCall(address, bytes calldata, bytes calldata) external;
    function getNonce(address) external view returns (uint64);
}

contract HookTarget {
    uint256 public value;
    mapping(address => uint256) public balances;

    function store(uint256 newValue) external {
        value = newValue;
    }

    function storeTwice(uint256 first, uint256 second) external {
        value = first;
        value = second;
    }

    function storeAndRevert(uint256 newValue) external {
        value = newValue;
        revert("target revert");
    }

    function setBalance(address account, uint256 newValue) external {
        balances[account] = newValue;
    }

    function storeAfterReturningCall(HookReturner returner, uint256 newValue)
        external
        returns (uint256 size)
    {
        returner.answer();
        assembly {
            sstore(0, newValue)
            size := returndatasize()
        }
    }
}

contract HookReturner {
    function answer() external pure returns (uint256) {
        return 42;
    }
}

contract HookCaller {
    function store(HookTarget target, uint256 newValue) external {
        target.store(newValue);
    }
}

contract HookImplementation {
    function store(uint256 newValue) external {
        assembly {
            sstore(0, newValue)
        }
    }
}

contract HookProxy {
    address internal immutable implementation;

    constructor(address implementation_) {
        implementation = implementation_;
    }

    function store(uint256 newValue) external {
        (bool ok,) = implementation.delegatecall(abi.encodeCall(HookImplementation.store, (newValue)));
        require(ok);
    }
}

contract HookConstructorTarget {
    uint256 public value;

    constructor(uint256 newValue) {
        value = newValue;
    }
}

contract HookRegistrar {
    StorageHooksVm internal constant vm =
        StorageHooksVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint256 public ghost;

    function registerThenRevert(address target) external {
        vm.registerSstoreHook(target, this.onStore.selector);
        revert("after registration");
    }

    function onStore(address, bytes32, bytes32, bytes32 newValue) external {
        require(msg.sender == address(vm), "only storage hook");
        ghost = uint256(newValue);
    }
}

/// `registerSloadHook` and `registerSstoreHook`, checked against forge 1.8.6: after a
/// storage access of the target's, a call from the vm address to the contract that
/// registered the hook, one frame deeper, that no hook runs inside, and that reverts the
/// target's frame with its data if it fails.
contract StorageHooksTest {
    StorageHooksVm internal constant vm =
        StorageHooksVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant SEVEN_REVERTS = address(0xBEEF);

    HookTarget internal target;
    HookTarget internal mappingTarget;
    HookTarget internal unhooked;
    HookCaller internal caller;
    HookProxy internal proxy;
    HookReturner internal returner;

    uint256 internal ghost;
    bytes32 internal lastSlot;
    address internal lastAccount;
    uint256 internal loads;
    uint256 internal nestedHooks;
    uint256 internal mappingGhost;

    modifier onlyHook() {
        require(msg.sender == address(vm), "only storage hook");
        _;
    }

    function setUp() public {
        target = new HookTarget();
        mappingTarget = new HookTarget();
        unhooked = new HookTarget();
        caller = new HookCaller();
        proxy = new HookProxy(address(new HookImplementation()));
        returner = new HookReturner();
        vm.registerSloadHook(address(target), this.onLoad.selector);
        vm.registerSstoreHook(address(target), this.onStore.selector);
        vm.registerSstoreHook(address(mappingTarget), this.onMappingStore.selector);
        vm.registerSstoreHook(address(proxy), this.onStore.selector);
        // Stores its calldata's first word in slot 0.
        vm.etch(SEVEN_REVERTS, hex"600035600055");
        vm.registerSstoreHook(SEVEN_REVERTS, this.sevenReverts.selector);
    }

    function onLoad(address account, bytes32 slot, bytes32 value) external onlyHook {
        lastAccount = account;
        lastSlot = slot;
        ghost = uint256(value);
        loads++;
    }

    function onStore(address account, bytes32 slot, bytes32, bytes32 newValue) external onlyHook {
        lastAccount = account;
        lastSlot = slot;
        ghost = uint256(newValue);
    }

    function onMappingStore(address, bytes32, bytes32 oldValue, bytes32 newValue) external onlyHook {
        unchecked {
            mappingGhost = mappingGhost - uint256(oldValue) + uint256(newValue);
        }
    }

    function reverting(address, bytes32, bytes32, bytes32) external onlyHook {
        ghost = 99;
        revert("replacement hook");
    }

    function panicking(address, bytes32, bytes32, bytes32) external onlyHook {
        ghost = 99;
        assert(false);
    }

    function nested(address, bytes32, bytes32, bytes32) external onlyHook {
        nestedHooks++;
    }

    function sevenReverts(address, bytes32, bytes32, bytes32 newValue) external view onlyHook {
        require(uint256(newValue) != 7, "seven");
    }

    function check_a_store_calls_back(uint256 x) public {
        target.store(x);
        assert(ghost == x);
        assert(lastAccount == address(target));
        assert(lastSlot == bytes32(0));
    }

    function check_a_load_calls_back(uint256 x) public {
        target.store(x);
        assert(target.value() == x);
        assert(loads == 1);
        assert(ghost == x);
    }

    function check_each_store_calls_back(uint256 x, uint256 y) public {
        target.storeTwice(x, y);
        assert(ghost == y);
        caller.store(target, x);
        assert(ghost == x);
        unhooked.store(y);
        assert(ghost == x);
    }

    function check_a_delegatecall_hooks_the_proxy(uint256 x) public {
        proxy.store(x);
        assert(lastAccount == address(proxy));
        assert(ghost == x);
    }

    function check_the_callback_sees_the_old_value(address who, uint256 x, uint256 y) public {
        mappingTarget.setBalance(who, x);
        mappingTarget.setBalance(who, y);
        assert(mappingGhost == y);
    }

    function check_a_wrong_old_value_fails(address who, uint256 x, uint256 y) public {
        mappingTarget.setBalance(who, x);
        mappingTarget.setBalance(who, y);
        assert(mappingGhost == x + y);
    }

    function check_a_revert_undoes_the_callback(uint256 x) public {
        (bool ok,) = address(target).call(abi.encodeCall(target.storeAndRevert, (x)));
        assert(!ok);
        assert(ghost == 0);
        assert(target.value() == 0);
    }

    function check_a_failed_callback_fails_the_store(uint256 x) public {
        vm.registerSstoreHook(address(target), this.panicking.selector);
        (bool ok,) = address(target).call(abi.encodeCall(target.store, (x)));
        assert(!ok);
        assert(ghost == 0);
        assert(target.value() == 0);
    }

    function check_the_callbacks_revert_data_reaches_the_caller() public {
        vm.registerSstoreHook(address(target), this.reverting.selector);
        vm.expectRevert("replacement hook");
        target.store(1);
        assert(target.value() == 0);
    }

    function check_a_callback_reverting_on_one_value(uint256 x) public {
        (bool ok,) = SEVEN_REVERTS.call(abi.encode(x));
        assert(ok == (x != 7));
    }

    function check_a_callback_reverting_on_one_value_fails(uint256 x) public {
        (bool ok,) = SEVEN_REVERTS.call(abi.encode(x));
        assert(ok);
    }

    function check_no_hook_runs_in_a_callback(uint256 x) public {
        vm.registerSstoreHook(address(this), this.nested.selector);
        target.store(x);
        assert(ghost == x);
        assert(nestedHooks == 0);
    }

    function check_a_callback_writes_under_a_staticcall() public {
        assert(target.value() == 0);
        assert(loads == 1);
        (bool ok,) = address(target).staticcall(abi.encodeCall(target.store, (1)));
        assert(!ok);
        assert(loads == 1);
    }

    function check_a_registration_survives_a_revert(uint256 x) public {
        HookRegistrar registrar = new HookRegistrar();
        (bool ok,) = address(registrar).call(abi.encodeCall(registrar.registerThenRevert, (address(unhooked))));
        assert(!ok);
        unhooked.store(x);
        assert(registrar.ghost() == x);
    }

    function check_a_constructor_store_calls_back(uint256 x) public {
        uint8 nonce = uint8(vm.getNonce(address(this)));
        address next = address(uint160(uint256(keccak256(abi.encodePacked(bytes2(0xd694), address(this), nonce)))));
        vm.registerSstoreHook(next, this.onStore.selector);
        HookConstructorTarget deployed = new HookConstructorTarget(x);
        assert(address(deployed) == next);
        assert(ghost == x);
    }

    function check_a_callback_skips_mocks(uint256 x) public {
        vm.mockCall(
            address(this),
            abi.encodeCall(this.onStore, (address(target), bytes32(0), bytes32(0), bytes32(x))),
            ""
        );
        target.store(x);
        assert(ghost == x);
    }

    function check_a_callback_keeps_the_return_data(uint256 x) public {
        assert(target.storeAfterReturningCall(returner, x) == 32);
    }
}

/// forge-config: default.isolate = false
contract StorageHooksUnisolatedTest is StorageHooksTest {}
