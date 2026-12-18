// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Under a project's `code_size_limit = 24576`, each test passes in concrete forge 1.8.6
/// except the `_fails` one. With forge's default, no limit in tests, only `_either` passes.
contract ProjectCodeLimitTest {
    function create(uint16 size) internal returns (address created) {
        // PUSH2 size, PUSH1 0, RETURN: deploys `size` zero bytes.
        bytes memory init = abi.encodePacked(hex"61", size, hex"6000f3");
        assembly {
            created := create(0, add(init, 32), mload(init))
        }
    }

    function check_code_at_the_limit_either() public {
        address created = create(24576);
        assert(created != address(0));
    }

    function check_code_past_the_limit_is_rejected() public {
        address created = create(24577);
        assert(created == address(0));
    }

    function check_code_past_the_limit_fails() public {
        address created = create(24577);
        assert(created != address(0));
    }
}

/// The same under a project's `memory_limit = 4096`, which applies to each frame.
contract ProjectMemoryLimitTest {
    receive() external payable {}

    fallback() external payable {
        assembly {
            switch callvalue()
            case 0 { mstore(4064, 1) }
            default { mstore8(4096, 1) }
        }
    }

    function check_memory_at_the_limit_either() public {
        (bool ok,) = address(this).call{value: 0}(hex"01");
        assert(ok);
    }

    function check_memory_past_the_limit_halts() public {
        (bool ok,) = address(this).call{value: 1}(hex"01");
        assert(!ok);
    }

    function check_memory_past_the_limit_fails() public {
        (bool ok,) = address(this).call{value: 1}(hex"01");
        assert(ok);
    }
}
