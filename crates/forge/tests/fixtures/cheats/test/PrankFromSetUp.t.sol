// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

interface CarryVm {
    function startPrank(address) external;
    function prank(address) external;
    function readCallers() external returns (uint256, address, address);
}

contract Caller {
    function who() external view returns (address) {
        return msg.sender;
    }
}

/// forge 1.9.0 keeps a prank `setUp` left from one transaction to the next, so the test's calls get
/// it; in their own file so that `CheatParityTest`'s gas stays as forge reports it.
contract StartPrankFromSetUpTest {
    CarryVm internal constant vm = CarryVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Caller internal callee;

    function setUp() public {
        callee = new Caller();
        vm.startPrank(address(0xA11CE));
    }

    function carried() internal {
        (uint256 mode, address sender,) = vm.readCallers();
        require(mode == 4 && sender == address(0xA11CE), "readCallers");
        require(callee.who() == address(0xA11CE), "first call");
        require(callee.who() == address(0xA11CE), "second call");
    }

    function test_carried() public {
        carried();
    }

    function check_carried() public {
        carried();
    }
}

contract PrankFromSetUpTest {
    CarryVm internal constant vm = CarryVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Caller internal callee;

    function setUp() public {
        callee = new Caller();
        vm.prank(address(0xA11CE));
    }

    function carried() internal {
        (uint256 mode, address sender,) = vm.readCallers();
        require(mode == 3 && sender == address(0xA11CE), "readCallers");
        require(callee.who() == address(0xA11CE), "first call");
        require(callee.who() == address(this), "spent");
    }

    function test_carried() public {
        carried();
    }

    function check_carried() public {
        carried();
    }
}
