// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract StaticValueSink {
    receive() external payable {}
}

contract StaticValueHelper {
    function callWithValue(address target, uint256 amount) external returns (bool ok) {
        assembly {
            ok := call(gas(), target, amount, 0, 0, 0, 0)
        }
    }
}

/// A `CALL` with value inside a `STATICCALL` halts its frame, even when the caller couldn't
/// pay: in concrete forge 1.8.6 the `_holds` tests pass and the `_fails` one fails.
contract StaticCallValueTest {
    StaticValueSink internal sink;
    StaticValueHelper internal helper;

    function setUp() public {
        sink = new StaticValueSink();
        helper = new StaticValueHelper();
    }

    function staticCallWith(uint256 amount) internal view returns (bool ok) {
        (ok,) = address(helper).staticcall(
            abi.encodeCall(StaticValueHelper.callWithValue, (address(sink), amount))
        );
    }

    function check_symbolic_value_holds(uint256 amount) public view {
        assert(staticCallWith(amount) == (amount == 0));
    }

    function check_value_one_holds() public view {
        assert(!staticCallWith(1));
    }

    function check_symbolic_value_fails(uint256 amount) public view {
        assert(staticCallWith(amount));
    }
}
