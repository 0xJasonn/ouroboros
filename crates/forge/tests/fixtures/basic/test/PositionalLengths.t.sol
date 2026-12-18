// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `@custom:halmos --array-lengths` with bare lengths, as `forge test --symbolic` 1.8.6 reads
/// it: one length each for the dynamic arguments no name sets, in ABI order.
/// @custom:halmos --array-lengths named=1
contract PositionalLengthsTest {
    /// @custom:halmos --array-lengths 3
    function check_one_length(uint256[] memory values) public pure {
        assert(values.length == 3);
    }

    /// @custom:halmos --array-lengths 4,2
    function check_lengths_in_order(bytes memory first, uint256[] memory second) public pure {
        assert(first.length == 4 && second.length == 2);
    }

    /// @custom:halmos --array-lengths 7
    function check_a_name_comes_first(uint256[] memory named, uint256[] memory other) public pure {
        assert(named.length == 1 && other.length == 7);
    }

    /// @custom:halmos --array-lengths 3
    function check_the_length_fails(uint256[] memory values) public pure {
        assert(values.length != 3);
    }

    /// @custom:halmos --array-lengths 1,2
    function check_too_many_lengths(uint256[] memory values) public pure {
        assert(values.length == 1);
    }
}

/// forge's inline `symbolic.array_lengths`, one length each for the dynamic arguments in ABI
/// order: a function's line wins over its contract's, and one for the profile running over
/// `default`'s. Each verdict is `forge test --symbolic` 1.8.6's.
/// forge-config: default.symbolic.array_lengths = [5]
contract InlineArrayLengthsTest {
    struct Payload {
        uint256[] values;
        bytes note;
    }

    /// forge-config: default.symbolic.array_lengths = [2, 3]
    function check_inline_lengths(Payload memory payload) public pure {
        assert(payload.values.length == 2 && payload.note.length == 3);
    }

    function check_the_contracts_lengths(uint256[] memory values) public pure {
        assert(values.length == 5);
    }

    /// forge-config: default.symbolic.array_lengths = [1]
    /// forge-config: other.symbolic.array_lengths = [4]
    function check_the_profiles_lengths(uint256[] memory values) public pure {
        assert(values.length == 1);
    }
}
