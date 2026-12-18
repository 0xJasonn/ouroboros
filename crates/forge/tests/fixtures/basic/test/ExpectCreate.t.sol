// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface ExpectCreateVm {
    function expectCreate(bytes calldata bytecode, address deployer) external;
    function expectCreate2(bytes calldata bytecode, address deployer) external;
    function prank(address) external;
    function deployCode(string calldata) external returns (address);
    function deployCode(string calldata, bytes32) external returns (address);
}

contract Created {
    uint256 public x = 1;
}

contract FailingConstructor {
    constructor() {
        revert("no");
    }
}

contract NoCode {
    constructor() {
        assembly {
            return(0, 0)
        }
    }
}

contract RejectedEfCode {
    constructor() {
        assembly ("memory-safe") {
            mstore(0, shl(248, 0xef))
            return(0, 1)
        }
    }
}

contract CreatedMaker {
    function make() external returns (address) {
        return address(new Created());
    }
}

/// `expectCreate` and `expectCreate2`, checked against forge 1.10.1 with isolation on and off.
contract ExpectCreateTest {
    ExpectCreateVm internal constant vm =
        ExpectCreateVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function check_a_create_meets_it() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        new Created();
    }

    // FAIL: no create.
    function check_a_missing_create_fails() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
    }

    // FAIL
    function check_another_deployer_fails() public {
        vm.expectCreate(type(Created).runtimeCode, address(1));
        new Created();
    }

    // FAIL
    function check_a_create_is_no_create2() public {
        vm.expectCreate2(type(Created).runtimeCode, address(this));
        new Created();
    }

    function check_a_create2_meets_it() public {
        vm.expectCreate2(type(Created).runtimeCode, address(this));
        new Created{salt: bytes32(0)}();
    }

    // FAIL
    function check_a_create2_is_no_create() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        new Created{salt: bytes32(0)}();
    }

    function check_a_nested_create_has_its_deployer() public {
        CreatedMaker maker = new CreatedMaker();
        vm.expectCreate(type(Created).runtimeCode, address(maker));
        maker.make();
    }

    // FAIL: only creates after the cheat count.
    function check_an_earlier_create_does_not_count() public {
        new Created();
        vm.expectCreate(type(Created).runtimeCode, address(this));
    }

    // FAIL: each expectation needs a create of its own.
    function check_two_expectations_need_two_creates() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        vm.expectCreate(type(Created).runtimeCode, address(this));
        new Created();
    }

    function check_two_creates_meet_two() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        vm.expectCreate(type(Created).runtimeCode, address(this));
        new Created();
        new Created();
    }

    function check_a_prank_is_the_deployer() public {
        vm.expectCreate(type(Created).runtimeCode, address(7));
        vm.prank(address(7));
        new Created();
    }

    // FAIL
    function check_a_pranked_create_is_not_the_test() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        vm.prank(address(7));
        new Created();
    }

    // FAIL: forge 1.10.1 counts only creates that deploy (#18155).
    function check_a_failed_create_has_no_code() public {
        vm.expectCreate("", address(this));
        try new FailingConstructor() {} catch {}
    }

    // FAIL: as above, for code EIP-3541 rejects.
    function check_a_rejected_create_has_no_code() public {
        vm.expectCreate("", address(this));
        bytes memory initcode = type(RejectedEfCode).creationCode;
        address made;
        assembly ("memory-safe") {
            made := create(0, add(initcode, 32), mload(initcode))
        }
        require(made == address(0), "rejected");
    }

    function check_empty_code_meets_it() public {
        vm.expectCreate("", address(this));
        new NoCode();
    }

    function check_deploy_code_is_a_create() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        vm.deployCode("ExpectCreate.t.sol:Created");
    }

    function check_salted_deploy_code_is_a_create2() public {
        vm.expectCreate2(type(Created).runtimeCode, address(this));
        vm.deployCode("ExpectCreate.t.sol:Created", bytes32(uint256(1)));
    }

    function check_a_create_in_a_reverted_call_counts() public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        try this.createThenRevert() {} catch {}
    }

    function createThenRevert() external {
        new Created();
        revert("y");
    }

    // FAIL when `deployer` isn't the test.
    function check_a_symbolic_deployer(address deployer) public {
        vm.expectCreate(type(Created).runtimeCode, deployer);
        new Created();
    }

    // FAIL when `x` is 5, by the assert: the create meets the expectation.
    function check_a_met_create_leaves_the_assert(uint256 x) public {
        vm.expectCreate2(type(Created).runtimeCode, address(this));
        new Created{salt: bytes32(0)}();
        assert(x != 5);
    }

    // FAIL when `made` is false.
    function check_a_create_on_one_side(bool made) public {
        vm.expectCreate(type(Created).runtimeCode, address(this));
        if (made) {
            new Created();
        }
    }
}

/// forge-config: default.isolate = false
contract ExpectCreateUnisolatedTest is ExpectCreateTest {}
