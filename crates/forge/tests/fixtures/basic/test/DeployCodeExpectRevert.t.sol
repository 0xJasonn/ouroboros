// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface DeployExpectVm {
    function expectRevert() external;
    function expectRevert(bytes calldata revertData) external;
    function deployCode(string calldata artifactPath) external returns (address);
    function deployCode(string calldata artifactPath, bytes calldata args) external returns (address);
}

contract RefusesZero {
    constructor(uint256 x) {
        require(x != 0, "zero");
    }
}

contract DeployHelper {
    DeployExpectVm internal constant vm = DeployExpectVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    // The create's revert meets the expectation set here, so `go` succeeds.
    function go() external {
        vm.expectRevert();
        vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(0)));
    }
}

/// `expectRevert` before a `deployCode`, as forge 1.10.1 runs it: the create is judged as a
/// `new` by the cheat's caller would be. A reverting constructor meets the expectation, and
/// `deployCode` returns address 1; a create that succeeds doesn't, and the cheat reverts.
/// Checked against forge 1.10.1 with `test_` copies: every test passes but `_fails`.
contract DeployCodeExpectRevertTest {
    DeployExpectVm internal constant vm = DeployExpectVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint256 public reached;

    function check_reverting_deploy_returns_address_one() public {
        vm.expectRevert();
        address made = vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(0)));
        assert(made == address(1));
    }

    // The data is the constructor's.
    function check_reverting_deploy_with_reason() public {
        vm.expectRevert(bytes("zero"));
        vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(0)));
    }

    function check_reverting_deploy_wrong_reason_fails() public {
        vm.expectRevert(bytes("other"));
        vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(0)));
    }

    // A deploy that succeeds is judged too: it didn't revert, so the cheat does.
    function check_succeeding_deploy_then_reverting_call_fails() public {
        vm.expectRevert();
        vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(1)));
        this.fail();
    }

    function check_succeeding_deploy_then_nothing_fails() public {
        vm.expectRevert();
        vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(1)));
    }

    // Called directly, the cheat succeeds and returns address 1; the expectation is gone.
    function check_caught_reverting_deploy_succeeds() public {
        vm.expectRevert();
        (bool ok, bytes memory out) = address(vm).call(
            abi.encodeWithSignature(
                "deployCode(string,bytes)", "DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(uint256(0))
            )
        );
        assert(ok && abi.decode(out, (address)) == address(1));
        try this.fail() {} catch {
            reached = 1;
        }
        assert(reached == 1);
    }

    function check_a_nonzero_argument_fails(uint256 x) public {
        vm.expectRevert(bytes("zero"));
        vm.deployCode("DeployCodeExpectRevert.t.sol:RefusesZero", abi.encode(x));
        assert(x == 0);
    }

    // With nothing deeper, the test frame's own revert is below the cheat's depth.
    function check_a_direct_revert_fails() public {
        vm.expectRevert();
        revert("direct");
    }

    // The helper's call succeeds, so asserting it failed fails.
    function check_a_helper_meets_it_fails() public {
        DeployHelper helper = new DeployHelper();
        (bool ok,) = address(helper).call(abi.encodeCall(helper.go, ()));
        assert(!ok);
    }

    function fail() external pure {
        revert("fail");
    }
}
