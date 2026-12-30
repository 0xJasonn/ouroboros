// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract ReproToken {
    mapping(address => uint256) public balanceOf;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }
}

contract ReproVault {
    uint256 public total;
    bool public broken;

    function deposit(uint256 amount) external {
        require(amount > 10);
        total += amount;
    }

    function sink() external {
        require(total > 50);
        broken = true;
    }
}

/// `setUp()` creates the vault after a call, which under forge's `isolate` raises the test
/// contract's nonce, so the vault is at another address where `setUp()` runs without it.
contract ReproSetUpTest {
    ReproVault vault;

    function setUp() public {
        ReproToken token = new ReproToken();
        token.mint(address(this), 100);
        vault = new ReproVault();
    }

    function targetContracts() external view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(vault);
    }

    function invariant_not_broken() external view {
        assert(!vault.broken());
    }
}

contract ReproFactory {
    address public child;

    function make() external {
        new ReproToken().mint(address(this), 1);
        child = address(new ReproToken());
    }
}

/// As `ReproSetUpTest`, in a call after `setUp()`: no forge test makes it as the fuzzer does.
contract ReproHandlerTest {
    ReproFactory factory;

    function setUp() public {
        factory = new ReproFactory();
    }

    function targetContracts() external view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(factory);
    }

    /// The factory's nonce is 3 at its second create under `isolate`, else 2.
    function invariant_child_elsewhere() external view {
        bytes32 hash = keccak256(abi.encodePacked(hex"d694", address(factory), hex"03"));
        assert(factory.child() != address(uint160(uint256(hash))));
    }
}

/// `ReproSetUpTest` under an `isolate` of its own, which its repro has to run under too.
/// forge-config: default.isolate = true
contract ReproInlineIsolateTest is ReproSetUpTest {}

contract ReproGate {
    bool public passed;

    function pass() external {
        if (tx.origin == msg.sender) passed = true;
    }
}

/// The sender of a fuzzer's call is its `tx.origin`, so it is a repro's too.
contract ReproOriginTest {
    ReproGate gate;

    function setUp() public {
        gate = new ReproGate();
    }

    function targetContracts() external view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(gate);
    }

    function invariant_not_passed() external view {
        assert(!gate.passed());
    }
}

/// Its repro has to inherit it, and would declare its test again.
contract ReproClashTest is ReproSetUpTest {
    function test_invariant_not_broken() external {}
}

/// Named as a repro is, but a user's own test: FAIL.
contract Repro_Vault_drain {
    function test_drain() external {}

    function check_drain(uint256 x) external pure {
        assert(x != 5);
    }
}
