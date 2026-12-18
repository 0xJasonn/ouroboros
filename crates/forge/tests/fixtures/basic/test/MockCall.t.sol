// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface MockVm {
    function mockCall(address callee, bytes calldata data, bytes calldata returnData) external;
    function mockCall(address callee, uint256 msgValue, bytes calldata data, bytes calldata returnData) external;
    function mockCall(address callee, bytes4 data, bytes calldata returnData) external;
    function mockCalls(address callee, bytes calldata data, bytes[] calldata returnData) external;
    function mockCallRevert(address callee, bytes calldata data, bytes calldata revertData) external;
    function clearMockedCalls() external;
    function deal(address account, uint256 balance) external;
    function prank(address sender) external;
}

contract Oracle {
    function price(uint256 id) external pure returns (uint256) {
        return id;
    }
}

contract SenderProbe {
    function sender() external view returns (address) {
        return msg.sender;
    }
}

/// `mockCall` and its overloads, checked against forge 1.8.6.
contract MockCallTest {
    MockVm internal constant vm = MockVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Oracle internal oracle;
    SenderProbe internal probe;

    function setUp() public {
        oracle = new Oracle();
        probe = new SenderProbe();
    }

    function check_a_mock_answers_with_symbolic_data(uint256 id) public {
        address mocked = address(0xdada);
        vm.mockCall(mocked, abi.encodeCall(Oracle.price, (id)), abi.encode(id ^ 1));
        assert(mocked.code.length == 1);
        assert(Oracle(mocked).price(id) == id ^ 1);
    }

    // FAIL: another input runs the code the mock gave, which returns nothing.
    function check_a_mock_matches_its_input_only(uint256 id, uint256 other) public {
        address mocked = address(0xdada);
        vm.mockCall(mocked, abi.encodeCall(Oracle.price, (id)), abi.encode(uint256(7)));
        (bool ok, bytes memory data) = mocked.call(abi.encodeCall(Oracle.price, (other)));
        assert(ok);
        assert(data.length == 32);
    }

    function check_the_longest_match_wins(uint256 id) public {
        vm.mockCall(address(oracle), Oracle.price.selector, abi.encode(uint256(1)));
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (5)), abi.encode(uint256(2)));
        assert(oracle.price(id) == (id == 5 ? 2 : 1));
    }

    function check_a_value_mock_needs_its_value(uint256 v) public {
        vm.deal(address(this), 10 ether);
        v = v % (2 ether);
        address payee = address(0xbeef);
        vm.mockCall(payee, 1 ether, abi.encodeCall(Oracle.price, (0)), abi.encode(uint256(9)));
        (bool ok, bytes memory data) = payee.call{value: v}(abi.encodeCall(Oracle.price, (0)));
        assert(ok);
        assert(data.length == (v == 1 ether ? 32 : 0));
        assert(payee.balance == v);
    }

    function check_a_mocked_revert_reverts() public {
        bytes memory no = abi.encodeWithSignature("Error(string)", "no");
        vm.mockCallRevert(address(oracle), abi.encodeCall(Oracle.price, (4)), no);
        (bool ok, bytes memory data) = address(oracle).call(abi.encodeCall(Oracle.price, (4)));
        assert(!ok);
        assert(keccak256(data) == keccak256(no));
    }

    function check_mocks_answer_in_turn_until_cleared() public {
        bytes[] memory answers = new bytes[](2);
        answers[0] = abi.encode(uint256(10));
        answers[1] = abi.encode(uint256(20));
        vm.mockCalls(address(oracle), abi.encodeCall(Oracle.price, (1)), answers);
        assert(oracle.price(1) == 10);
        assert(oracle.price(1) == 20);
        assert(oracle.price(1) == 20);
        vm.clearMockedCalls();
        assert(oracle.price(1) == 1);
    }

    function check_a_new_mock_replaces_the_old() public {
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(10)));
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(20)));
        assert(oracle.price(1) == 20);
    }

    function check_a_delegatecall_is_mocked_unless_a_value_is() public {
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(5)));
        vm.mockCall(address(oracle), 0, abi.encodeCall(Oracle.price, (2)), abi.encode(uint256(6)));
        (bool ok, bytes memory data) = address(oracle).delegatecall(abi.encodeCall(Oracle.price, (1)));
        assert(ok && abi.decode(data, (uint256)) == 5);
        (ok, data) = address(oracle).delegatecall(abi.encodeCall(Oracle.price, (2)));
        assert(ok && abi.decode(data, (uint256)) == 2);
        assert(oracle.price(2) == 6);
    }

    function check_a_mocked_call_spends_the_prank() public {
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(5)));
        vm.prank(address(0xabc));
        oracle.price(1);
        assert(probe.sender() == address(this));
    }

    // FAIL: the mock is for `callee`, which need not be the oracle.
    function check_a_mock_is_for_its_callee(address callee) public {
        vm.mockCall(callee, abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(99)));
        assert(oracle.price(1) == 99);
    }

    function check_a_value_mock_comes_before_one_without() public {
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(5)));
        vm.mockCall(address(oracle), 0, abi.encodeCall(Oracle.price, (1)), abi.encode(uint256(6)));
        assert(oracle.price(1) == 6);
    }

    // FAIL: at 5, where the longer mock answers.
    function check_the_longest_match_decides_a_failure(uint256 id) public {
        vm.mockCall(address(oracle), Oracle.price.selector, abi.encode(uint256(1)));
        vm.mockCall(address(oracle), abi.encodeCall(Oracle.price, (5)), abi.encode(uint256(2)));
        assert(oracle.price(id) != 2);
    }

    // FAIL: the second call gets the second answer.
    function check_the_second_answer_decides_a_failure(bool twice) public {
        bytes[] memory answers = new bytes[](2);
        answers[0] = abi.encode(uint256(10));
        answers[1] = abi.encode(uint256(20));
        vm.mockCalls(address(oracle), abi.encodeCall(Oracle.price, (1)), answers);
        uint256 price = oracle.price(1);
        if (twice) price = oracle.price(1);
        assert(price != 20);
    }

    // FAIL: a mock gives an account without code some.
    function check_a_mock_gives_code(uint256 id) public {
        vm.mockCall(address(0xdada), abi.encodeCall(Oracle.price, (id)), abi.encode(id));
        assert(address(0xdada).code.length == 0);
    }
}
