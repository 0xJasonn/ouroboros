// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// An external function makes callers link the library's address into their bytecode.
library Doubling {
    function twice(uint256 x) external pure returns (uint256) {
        return x * 2;
    }
}

/// A library linked against another.
library Quadrupling {
    function fourTimes(uint256 x) external pure returns (uint256) {
        return Doubling.twice(Doubling.twice(x));
    }
}

/// Needs both libraries linked, which forge does at test time: each is deployed through
/// the CREATE2 deployer before the test contract. Checked against forge 1.8 with `test_`
/// copies of these functions.
contract LinkedTest {
    address internal constant CREATE2_DEPLOYER = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    address internal constant LIBRARY_DEPLOYER = 0x1F95D37F27EA0dEA9C252FC09D5A6eaA97647353;

    /// PASS
    function check_twice(uint8 x) public pure {
        assert(Doubling.twice(x) == uint256(x) * 2);
    }

    /// PASS
    function check_four_times(uint8 x) public pure {
        assert(Quadrupling.fourTimes(x) == uint256(x) * 4);
    }

    /// FAIL for x = 3, which the replay reproduces only with the libraries deployed too.
    function check_four_times_misses_twelve(uint8 x) public pure {
        assert(Quadrupling.fourTimes(x) != 12);
    }

    /// PASS: each library is at the CREATE2 deployer's address for salt 0 and its creation
    /// code, with its own libraries linked.
    function check_libraries_are_where_create2_puts_them() public pure {
        assert(address(Doubling) == created(type(Doubling).creationCode));
        assert(address(Quadrupling) == created(type(Quadrupling).creationCode));
    }

    /// PASS: forge gives the library deployer the test contract's initial balance.
    function check_the_library_deployer_has_the_initial_balance() public view {
        assert(LIBRARY_DEPLOYER.balance == type(uint96).max);
    }

    function created(bytes memory code) internal pure returns (address) {
        return address(
            uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), CREATE2_DEPLOYER, bytes32(0), keccak256(code)))))
        );
    }
}
