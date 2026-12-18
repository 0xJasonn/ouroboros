// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Returns or reverts with `n` bytes of its memory: all ones in the first word, zero after,
/// the free memory pointer cleared.
contract Sized {
    function give(uint256 n) external pure {
        assembly {
            mstore(0, not(0))
            mstore(0x40, 0)
            return(0, n)
        }
    }

    /// As `give`, from the second word: all ones in it, zero before and after.
    function giveFromTheSecondWord(uint256 n) external pure {
        assembly {
            mstore(0, 0)
            mstore(0x20, not(0))
            mstore(0x40, 0)
            return(0x20, n)
        }
    }

    function fail(uint256 n) external pure {
        assembly {
            mstore(0, not(0))
            mstore(0x40, 0)
            revert(0, n)
        }
    }
}

/// Passes its calldata on to `target` and its return data back, as a proxy does: a copy of
/// symbolic size, then a return of it.
contract Forwarder {
    address internal immutable target;

    constructor(address target_) {
        target = target_;
    }

    fallback() external {
        address t = target;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := call(gas(), t, 0, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            if ok {
                return(0, returndatasize())
            }
            revert(0, returndatasize())
        }
    }
}

/// Copies `Sized.give(n)`'s return data in ways that halt past its end or must stop at a
/// buffer's.
contract Copier {
    /// Copies `k` bytes, which halts past the end.
    function copy(Sized sized, uint256 n, uint256 k) external {
        (bool ok,) = address(sized).call(abi.encodeCall(Sized.give, (n)));
        require(ok);
        assembly {
            returndatacopy(0, 0, k)
        }
    }

    /// Copies 2 bytes from the last offset there is, an end that wraps past 2^256.
    function copyWrapped(Sized sized, uint256 n) external {
        (bool ok,) = address(sized).call(abi.encodeCall(Sized.give, (n)));
        require(ok);
        assembly {
            returndatacopy(0, not(0), 2)
        }
    }

    /// The second word of the return data, copied on its own, or 0 if there is none. The
    /// call is in assembly: Solidity's would copy all the data to memory first.
    function secondWord(Sized sized, uint256 n) external returns (bytes32 word) {
        bytes memory data = abi.encodeCall(Sized.give, (n));
        assembly {
            if iszero(call(gas(), sized, 0, add(data, 32), mload(data), 0, 0)) {
                revert(0, 0)
            }
            if iszero(lt(n, 64)) {
                returndatacopy(0, 32, 32)
                word := mload(0)
            }
        }
    }

    /// The word after a 32-byte output buffer, which the call must leave as it was.
    function afterTheBuffer(Sized sized, uint256 n) external returns (bytes32 next) {
        bytes memory data = abi.encodeCall(Sized.give, (n));
        assembly {
            let out := mload(0x40)
            mstore(add(out, 32), 0x1234)
            pop(call(gas(), sized, 0, add(data, 32), mload(data), out, 32))
            next := mload(add(out, 32))
        }
    }
}

/// Return data whose size the path leaves symbolic, as a revert of attacker-chosen size has.
contract SymbolicReturnSizeTest is Cheats {
    Sized internal sized;
    Forwarder internal forwarder;
    Copier internal copier;

    function setUp() public {
        sized = new Sized();
        forwarder = new Forwarder(address(sized));
        copier = new Copier();
    }

    // PASS
    function check_a_revert_has_its_size(uint16 n) public {
        (bool ok, bytes memory data) = address(sized).call(abi.encodeCall(Sized.fail, (n)));
        assert(!ok);
        assert(data.length == n);
    }

    // FAIL: n of 100 or more
    function check_a_revert_has_its_size_twin(uint16 n) public {
        (, bytes memory data) = address(sized).call(abi.encodeCall(Sized.fail, (n)));
        assert(data.length < 100);
    }

    // PASS
    function check_returned_bytes_are_the_callees_memory(uint16 n) public {
        (bool ok, bytes memory data) = address(sized).call(abi.encodeCall(Sized.give, (n)));
        assert(ok && data.length == n);
        if (n > 0) {
            assert(uint8(data[0]) == 0xff);
            assert(uint8(data[n - 1]) == (n > 32 ? 0 : 0xff));
        }
    }

    // FAIL: n of 33 or more
    function check_returned_bytes_are_the_callees_memory_twin(uint16 n) public {
        (, bytes memory data) = address(sized).call(abi.encodeCall(Sized.give, (n)));
        if (n > 0) {
            assert(uint8(data[n - 1]) == 0xff);
        }
    }

    // PASS
    function check_forwarded_data_keeps_its_size(uint16 n) public {
        (bool ok, bytes memory data) = address(forwarder).call(abi.encodeCall(Sized.give, (n)));
        assert(ok && data.length == n);
        if (n > 40) {
            assert(uint8(data[31]) == 0xff && data[32] == 0);
        }
    }

    // PASS
    function check_a_copy_past_the_end_halts(uint16 n, uint16 k) public {
        (bool ok,) = address(copier).call(abi.encodeCall(Copier.copy, (sized, n, k)));
        assert(ok == (k <= n));
    }

    // PASS
    function check_a_copy_whose_end_wraps_halts(uint16 n) public {
        (bool ok,) = address(copier).call(abi.encodeCall(Copier.copyWrapped, (sized, n)));
        assert(!ok);
    }

    // PASS
    function check_a_call_copies_out_no_more_than_its_buffer(uint16 n) public {
        assert(copier.afterTheBuffer(sized, n) == bytes32(uint256(0x1234)));
    }

    // PASS
    function check_data_returned_from_an_offset_starts_there(uint16 n) public {
        (bool ok, bytes memory data) =
            address(sized).call(abi.encodeCall(Sized.giveFromTheSecondWord, (n)));
        assert(ok && data.length == n);
        if (n > 0) {
            assert(uint8(data[0]) == 0xff);
        }
    }

    // PASS: the second word of the data is zero, not the first word's ones
    function check_a_copy_from_an_offset_reads_from_there(uint16 n) public {
        assert(copier.secondWord(sized, n) == 0);
    }

    // PASS: only a revert of 40 bytes, one word of ones then zeros, is the one expected,
    // a length past those the size splits into
    function check_an_expected_revert_of_symbolic_size(uint16 n) public {
        vm.expectRevert(bytes.concat(bytes32(type(uint256).max), bytes8(0)));
        (bool ok,) = address(sized).call(abi.encodeCall(Sized.fail, (n)));
        assert(ok == (n == 40));
    }

    // PASS: a panic's data is 36 bytes, so at any other length it is a plain revert
    function check_panic_bytes_of_another_length_revert(uint8 n) public pure {
        if (n == 36) {
            return;
        }
        assembly {
            mstore(0, shl(224, 0x4e487b71))
            mstore(4, 1)
            revert(0, n)
        }
    }

    // FAIL: n = 36, a panic for a failed assertion
    function check_panic_bytes_of_another_length_revert_twin(uint8 n) public pure {
        assembly {
            mstore(0, shl(224, 0x4e487b71))
            mstore(4, 1)
            revert(0, n)
        }
    }

    // PASS
    function check_a_caught_revert_has_its_size(uint16 n) public {
        try sized.fail(n) {
            assert(false);
        } catch (bytes memory reason) {
            assert(reason.length == n);
        }
    }
}
