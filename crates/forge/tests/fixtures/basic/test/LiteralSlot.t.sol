// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A slot written as a constant, as solc folds `m0[3]` with via-IR and the optimizer:
/// `keccak256(3 . 0)`, an input the run never hashes itself (hevm #1103).
contract LiteralSlotTest {
    mapping(uint256 => uint256) m0;
    mapping(uint256 => uint256) m1;

    function write() internal {
        assembly {
            sstore(0x101e368776582e57ab3d116ffe2517c0a585cd5b23174b01e275c2d8329c3d83, 2)
        }
    }

    /// FAIL at k = 3: the constant is m0[3].
    function check_same_mapping(uint256 k) public {
        write();
        assert(m0[k] == 0);
    }

    /// PASS: no key of m1 hashes to the constant.
    function check_other_mapping(uint256 k) public {
        write();
        assert(m1[k] == 0);
    }
}
