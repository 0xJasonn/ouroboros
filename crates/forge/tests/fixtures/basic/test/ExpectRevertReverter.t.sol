// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface ReverterVm {
    function expectRevert(address reverter) external;
    function expectRevert(bytes calldata data, address reverter) external;
    function expectRevert(bytes4 data, address reverter) external;
    function expectPartialRevert(bytes4 data, address reverter) external;
}

error Refused(uint256);

contract RevertingInner {
    function fail() external pure {
        revert("inner");
    }

    function refuse() external pure {
        revert Refused(1);
    }

    function invalid() external pure {
        assembly {
            invalid()
        }
    }

    function pay() external payable {}
}

contract RevertingOuter {
    RevertingInner public inner = new RevertingInner();

    function bubble() external view {
        inner.fail();
    }

    function caughtThenOwn() external view {
        try inner.fail() {} catch {}
        revert("outer");
    }

    function delegated() external {
        (bool ok,) = address(inner).delegatecall(abi.encodeCall(RevertingInner.fail, ()));
        if (!ok) revert("outer");
    }

    function own() external pure {
        revert("outer");
    }

    function invalidThenOwn() external view {
        try inner.invalid() {} catch {}
        revert("outer");
    }

    function unpaidThenOwn() external {
        try inner.pay{value: 1}() {} catch {}
        revert("outer");
    }

    function pick(bool deep) external view {
        if (deep) inner.fail();
        revert("outer");
    }
}

contract RevertingConstructor {
    constructor() {
        revert("ctor");
    }
}

contract RevertingFactory {
    function make() external returns (address) {
        return address(new RevertingConstructor());
    }
}

/// `expectRevert` with a reverter, checked against forge 1.8.6 with isolation on and off:
/// the first account to fail from the cheat on must be the reverter, checked before the data.
contract ExpectRevertReverterTest {
    ReverterVm internal constant vm =
        ReverterVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    RevertingOuter internal outer;
    RevertingInner internal inner;

    function setUp() public {
        outer = new RevertingOuter();
        inner = outer.inner();
    }

    function check_its_own_revert() public {
        vm.expectRevert(address(outer));
        outer.own();
    }

    // FAIL
    function check_another_reverter_fails() public {
        vm.expectRevert(address(inner));
        outer.own();
    }

    function check_a_bubbled_revert_is_the_inner_ones() public {
        vm.expectRevert(address(inner));
        outer.bubble();
    }

    // FAIL
    function check_a_bubbled_revert_is_not_the_outer_ones() public {
        vm.expectRevert(address(outer));
        outer.bubble();
    }

    function check_a_caught_revert_still_is_the_first() public {
        vm.expectRevert(address(inner));
        outer.caughtThenOwn();
    }

    // FAIL
    function check_a_caught_revert_hides_the_outer_one() public {
        vm.expectRevert(address(outer));
        outer.caughtThenOwn();
    }

    function check_a_delegatecall_reverts_as_its_caller() public {
        vm.expectRevert(address(outer));
        outer.delegated();
    }

    // FAIL
    function check_a_delegatecall_is_not_its_code() public {
        vm.expectRevert(address(inner));
        outer.delegated();
    }

    function check_data_and_reverter() public {
        vm.expectRevert(bytes("outer"), address(outer));
        outer.own();
    }

    // FAIL
    function check_the_data_still_counts() public {
        vm.expectRevert(bytes("other"), address(outer));
        outer.own();
    }

    // FAIL: the whole data must be the selector.
    function check_a_selector_and_reverter() public {
        vm.expectRevert(Refused.selector, address(inner));
        inner.refuse();
    }

    function check_a_partial_selector_and_reverter() public {
        vm.expectPartialRevert(Refused.selector, address(inner));
        inner.refuse();
    }

    function check_any_failure_names_the_reverter() public {
        vm.expectRevert(address(inner));
        inner.invalid();
    }

    // FAIL: the inner call's failure came first, though it wasn't a revert.
    function check_a_caught_failure_comes_first() public {
        vm.expectRevert(address(outer));
        outer.invalidThenOwn();
    }

    // FAIL: a call the outer contract can't pay for fails as its callee, before it starts.
    function check_an_unpaid_call_comes_first() public {
        vm.expectRevert(address(outer));
        outer.unpaidThenOwn();
    }

    function check_a_create_reverts_as_the_created() public {
        RevertingFactory factory = new RevertingFactory();
        address made = address(
            uint160(uint256(keccak256(abi.encodePacked(bytes2(0xd694), address(factory), bytes1(0x01)))))
        );
        vm.expectRevert(made);
        factory.make();
    }

    // FAIL
    function check_a_create_is_not_its_factory() public {
        RevertingFactory factory = new RevertingFactory();
        vm.expectRevert(address(factory));
        factory.make();
    }

    // FAIL
    function check_no_revert_fails() public {
        vm.expectRevert(address(outer));
        outer.inner();
    }

    // FAIL when `reverter` isn't the outer contract.
    function check_a_symbolic_reverter(address reverter) public {
        vm.expectRevert(reverter);
        outer.own();
    }

    // FAIL when `deep` is false.
    function check_the_reverter_on_one_side(bool deep) public {
        vm.expectRevert(address(inner));
        outer.pick(deep);
    }
}

/// forge-config: default.isolate = false
contract ExpectRevertReverterUnisolatedTest is ExpectRevertReverterTest {}
