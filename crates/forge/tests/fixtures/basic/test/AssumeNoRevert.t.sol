// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface AssumeVm {
    struct PotentialRevert {
        address reverter;
        bool partialMatch;
        bytes revertData;
    }

    function assumeNoRevert() external pure;
    function assumeNoRevert(PotentialRevert calldata potentialRevert) external pure;
    function assumeNoRevert(PotentialRevert[] calldata potentialReverts) external pure;
}

error Expected(uint256 value);
error Other(uint256 value);

contract MaybeReverts {
    function maybe(uint256 x) external pure {
        require(x != 7, "seven");
    }

    function two(uint256 x) external pure {
        if (x == 7) revert Expected(x);
        if (x == 9) revert Other(x);
    }
}

contract Forwarder {
    MaybeReverts internal immutable target;

    constructor(MaybeReverts target_) {
        target = target_;
    }

    function two(uint256 x) external view {
        target.two(x);
    }
}

contract InvalidFallback {
    fallback() external {
        assembly {
            invalid()
        }
    }
}

/// `assumeNoRevert`, checked against forge 1.8.6: a revert it assumes away returns
/// `FOUNDRY::ASSUME`, which rejects the inputs only if the test reverts with it too.
contract AssumeNoRevertTest {
    AssumeVm internal constant vm = AssumeVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 internal constant MAGIC = keccak256("FOUNDRY::ASSUME");
    MaybeReverts internal target;
    MaybeReverts internal other;
    Forwarder internal forwarder;
    InvalidFallback internal invalid;

    function setUp() public {
        target = new MaybeReverts();
        other = new MaybeReverts();
        forwarder = new Forwarder(target);
        invalid = new InvalidFallback();
    }

    function filter(address reverter, bool partialMatch, bytes memory data)
        internal
        pure
        returns (AssumeVm.PotentialRevert memory)
    {
        return AssumeVm.PotentialRevert(reverter, partialMatch, data);
    }

    function check_a_revert_out_of_the_test_is_assumed_away(uint256 x) public view {
        vm.assumeNoRevert();
        target.maybe(x);
        assert(x != 7);
    }

    // FAIL: the test catches the revert, so nothing rejects the inputs.
    function check_a_caught_revert_still_fails(uint256 x) public {
        vm.assumeNoRevert();
        (bool ok,) = address(target).call(abi.encodeCall(MaybeReverts.maybe, (x)));
        assert(ok);
    }

    function check_the_caught_data_is_forges_marker(uint256 x) public view {
        vm.assumeNoRevert();
        try target.maybe(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) == MAGIC);
        }
    }

    // FAIL: at 9 the revert isn't the filter's.
    function check_an_unfiltered_revert_keeps_its_data(uint256 x) public {
        vm.assumeNoRevert(filter(address(target), true, abi.encodeWithSelector(Expected.selector)));
        try target.two(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) == MAGIC);
        }
    }

    function check_any_filter_may_match(uint256 x) public {
        AssumeVm.PotentialRevert[] memory filters = new AssumeVm.PotentialRevert[](2);
        filters[0] = filter(address(target), true, abi.encodeWithSelector(Expected.selector));
        filters[1] = filter(address(0), false, abi.encodeWithSelector(Other.selector, uint256(9)));
        vm.assumeNoRevert(filters);
        try target.two(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) == MAGIC);
        }
    }

    // FAIL: the filter names another reverter.
    function check_a_filter_names_its_reverter(uint256 x) public {
        vm.assumeNoRevert(filter(address(other), true, abi.encodeWithSelector(Expected.selector)));
        try target.two(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) == MAGIC);
        }
    }

    function check_the_reverter_is_the_first_to_revert(uint256 x) public {
        if (x == 9) return;
        vm.assumeNoRevert(filter(address(target), true, abi.encodeWithSelector(Expected.selector)));
        try forwarder.two(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) == MAGIC);
        }
    }

    function check_an_invalid_opcode_spends_the_assumption() public {
        vm.assumeNoRevert();
        (bool success,) = address(invalid).call("");
        assert(!success);
        (bool ok, bytes memory data) = address(target).call(abi.encodeCall(MaybeReverts.maybe, (7)));
        assert(!ok && keccak256(data) != MAGIC);
    }

    // VACUOUS: every input is assumed away.
    function check_every_input_assumed_away(uint256 x) public view {
        vm.assumeNoRevert();
        target.maybe(7);
        assert(x == 0);
    }

    // FAIL: at 7, as the filter names the forwarder, not the first to revert.
    function check_a_filter_on_a_later_reverter_fails(uint256 x) public {
        if (x == 9) return;
        vm.assumeNoRevert(filter(address(forwarder), true, abi.encodeWithSelector(Expected.selector)));
        try forwarder.two(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) == MAGIC);
        }
    }

    // FAIL: at 7, where the call returns the marker.
    function check_the_marker_decides_a_failure(uint256 x) public view {
        vm.assumeNoRevert();
        try target.maybe(x) {}
        catch (bytes memory data) {
            assert(keccak256(data) != MAGIC);
        }
    }
}
