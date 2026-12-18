// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface ExpectCallVm {
    function expectCall(address callee, bytes calldata data) external;
    function expectCall(address callee, bytes calldata data, uint64 count) external;
    function expectCall(address callee, uint256 msgValue, bytes calldata data) external;
    function expectCall(address callee, uint256 msgValue, uint64 gas, bytes calldata data) external;
    function mockCall(address callee, bytes calldata data, bytes calldata returnData) external;
    function deal(address account, uint256 balance) external;
}

contract CallCounter {
    uint256 public n;

    function add(uint256 x) external payable {
        n += x;
    }

    function fail() external pure {
        revert("no");
    }
}

/// `expectCall`, checked against forge 1.8.6.
contract ExpectCallTest {
    ExpectCallVm internal constant vm =
        ExpectCallVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    CallCounter internal counter;

    function setUp() public {
        counter = new CallCounter();
    }

    function check_an_expected_call_is_made(uint256 x) public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (x)));
        counter.add(x);
    }

    // FAIL: when y isn't x.
    function check_an_expected_call_needs_its_data(uint256 x, uint256 y) public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (x)));
        counter.add(y);
    }

    function check_a_selector_matches_any_arguments(uint256 x) public {
        vm.expectCall(address(counter), abi.encodePacked(CallCounter.add.selector));
        counter.add(x);
    }

    // FAIL: unless called exactly twice.
    function check_a_count_is_exact(uint8 times) public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (1)), 2);
        for (uint8 i = 0; i < times % 4; i++) {
            counter.add(1);
        }
    }

    // FAIL: two expectations need two calls.
    function check_expectations_add_up(bool twice) public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (1)));
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (1)));
        counter.add(1);
        if (twice) {
            counter.add(1);
        }
    }

    // FAIL: when v is 0.
    function check_an_expected_value(bool pay) public {
        vm.deal(address(this), 1 ether);
        vm.expectCall(address(counter), 1, abi.encodeCall(CallCounter.add, (0)));
        counter.add{value: pay ? 1 : 0}(0);
    }

    function check_reverted_static_and_mocked_calls_count() public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.fail, ()));
        vm.expectCall(address(counter), abi.encodeWithSelector(counter.n.selector));
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (1)));
        (bool ok,) = address(counter).call(abi.encodeCall(CallCounter.fail, ()));
        assert(!ok);
        counter.n();
        vm.mockCall(address(counter), abi.encodeCall(CallCounter.add, (1)), "");
        counter.add(1);
        assert(counter.n() == 0);
    }

    // FAIL: a count of 0 forbids the call.
    function check_a_zero_count_forbids_the_call(uint256 x) public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (1)), 0);
        counter.add(x);
    }

    // FAIL: the expectation is for `callee`, which need not be the counter.
    function check_an_expectation_is_for_its_callee(address callee) public {
        vm.expectCall(callee, abi.encodeCall(CallCounter.add, (1)));
        counter.add(1);
    }

    // STUCK: gas isn't modelled.
    function check_an_expected_gas_is_unsupported() public {
        vm.expectCall(address(counter), 0, 50000, abi.encodeCall(CallCounter.add, (1)));
        counter.add{gas: 50000}(1);
    }

    // A test that reverts reports its revert, not the call it left unmet.
    function check_a_reverting_test_reports_its_revert(uint256 x) public {
        vm.expectCall(address(counter), abi.encodeCall(CallCounter.add, (1)));
        require(x != 3);
        counter.add(1);
    }
}
