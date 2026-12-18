// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface MockFunctionVm {
    function mockFunction(address callee, address target, bytes calldata data) external;
    function mockCall(address callee, bytes calldata data, bytes calldata returnData) external;
    function expectCall(address callee, bytes calldata data) external;
    function clearMockedCalls() external;
}

contract PlainStore {
    uint256 public x;

    function set(uint256 v) external {
        x = v;
    }

    function get() external view returns (uint256) {
        return x;
    }
}

contract DoubleStore {
    uint256 public x;

    function set(uint256 v) external {
        x = 2 * v;
    }

    function get() external view returns (uint256) {
        return x + 1000;
    }
}

contract TripleStore {
    uint256 public x;

    function set(uint256 v) external {
        x = 3 * v;
    }
}

/// `mockFunction`, checked against forge 1.9: the target's code runs as the callee.
/// forge-config: default.isolate = false
contract MockFunctionTest {
    MockFunctionVm internal constant vm =
        MockFunctionVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    PlainStore internal store;
    DoubleStore internal twice;
    TripleStore internal thrice;

    function setUp() public {
        store = new PlainStore();
        twice = new DoubleStore();
        thrice = new TripleStore();
    }

    function check_the_target_runs_with_the_callee_storage(uint128 v) public {
        vm.mockFunction(address(store), address(twice), abi.encodePacked(PlainStore.set.selector));
        store.set(v);
        assert(store.x() == 2 * uint256(v));
        assert(twice.x() == 0);
    }

    // FAIL: when v isn't 0, the doubled value is stored.
    function check_a_redirect_decides_a_failure(uint128 v) public {
        vm.mockFunction(address(store), address(twice), abi.encodePacked(PlainStore.set.selector));
        store.set(v);
        assert(store.x() == v);
    }

    function check_whole_data_comes_before_the_selector(uint128 v) public {
        vm.mockFunction(address(store), address(twice), abi.encodePacked(PlainStore.set.selector));
        vm.mockFunction(address(store), address(thrice), abi.encodeCall(PlainStore.set, (1)));
        store.set(v);
        assert(store.x() == (v == 1 ? 3 : 2 * uint256(v)));
    }

    // FAIL: whole data matches only that input.
    function check_whole_data_matches_only_itself(uint128 v, uint128 w) public {
        vm.mockFunction(address(store), address(twice), abi.encodeCall(PlainStore.set, (v)));
        store.set(w);
        assert(store.x() == 2 * uint256(w));
    }

    function check_a_new_target_replaces_the_old() public {
        vm.mockFunction(address(store), address(twice), abi.encodePacked(PlainStore.set.selector));
        vm.mockFunction(address(store), address(thrice), abi.encodePacked(PlainStore.set.selector));
        store.set(1);
        assert(store.x() == 3);
    }

    function check_expected_calls_and_mocks_see_the_target() public {
        vm.mockFunction(address(store), address(twice), abi.encodePacked(PlainStore.get.selector));
        vm.expectCall(address(twice), abi.encodeCall(PlainStore.get, ()));
        assert(store.get() == 1000);
        vm.mockCall(address(twice), abi.encodeCall(PlainStore.get, ()), abi.encode(uint256(7)));
        assert(store.get() == 7);
    }

    function check_clearing_mocked_calls_keeps_it() public {
        vm.mockFunction(address(store), address(twice), abi.encodePacked(PlainStore.set.selector));
        vm.clearMockedCalls();
        store.set(3);
        assert(store.x() == 6);
    }
}

/// forge 1.9 redirects inside the transaction its isolation runs a top-level `CALL` as too, so
/// every verdict is the same as without isolation.
contract MockFunctionIsolatedTest is MockFunctionTest {}
