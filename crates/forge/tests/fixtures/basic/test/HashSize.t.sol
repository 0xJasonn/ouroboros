// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Sizes of hashed and returned memory that the path doesn't fix: each is split into the
/// value of the path's model, then the smallest values.
contract HashSizeTest {
    bytes stored;

    /// Read back from storage, the length is a masked and shifted slot: constant on the path.
    function check_stored_bytes_hash_as_their_input(bytes calldata d) public {
        stored = d;
        assert(keccak256(stored) == keccak256(d));
    }

    /// Within the memory limit only n = 40 takes the branch: past the 32 smallest values,
    /// and the branch checker can't find it, so only the solver's model gives it. The
    /// constant is the hash of 40 zero bytes.
    function check_hash_of_a_size_only_a_model_gives(uint256 n) public pure {
        if (n * n == 1600) {
            bytes32 h;
            assembly {
                h := keccak256(0x80, n)
            }
            assert(h != 0xdaa77426c30c02a43d9fba4e841a6556c524d47030762eb14dc4af897e605d9b);
        }
    }

    /// The same for return data, of n = 96 bytes.
    function check_return_of_a_size_only_a_model_gives(uint256 n) public view {
        if (n * n == 9216) {
            (, bytes memory ret) = address(this).staticcall(abi.encodeCall(this.give, (n)));
            assert(ret.length != 96);
        }
    }

    function give(uint256 n) external pure {
        assembly {
            return(0, n)
        }
    }
}
