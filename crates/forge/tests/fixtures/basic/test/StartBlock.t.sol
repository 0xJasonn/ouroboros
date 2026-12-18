// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The block a test starts in: forge's block 1 at time 1, or in Chimera mode under Echidna's
/// settings, its `initialTimestamp` and `initialBlockNumber`.
contract StartBlockTest {
    uint256 internal deployedAt = block.number;

    /// PASSES in Chimera mode, FAILS in forge's.
    function check_starts_at_echidnas_block() public view {
        assert(block.timestamp == 1524785992 && block.number == 4370000 && deployedAt == 4370000);
    }

    /// FAILS in Chimera mode, which the replay confirms only from the same block.
    function check_not_at_echidnas_block() public view {
        assert(block.number != 4370000);
    }

    /// PASSES in Chimera mode, whose chain has no EIP-2935 history contract, as Echidna's and
    /// Medusa's don't; FAILS in forge's, which deploys it.
    function check_no_history_contract() public view {
        assert(address(0x0000F90827F1C53a10cb7A02335B175320002935).code.length == 0);
    }
}
