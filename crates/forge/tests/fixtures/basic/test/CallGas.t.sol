// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface CallGasVm {
    function deal(address account, uint256 balance) external;
}

contract GasTarget {
    function ping() external pure returns (uint256) {
        return 1;
    }
}

/// Its first write costs far more than the 2300 gas `transfer` forwards.
contract CostlyReceiver {
    uint256 internal received;

    receive() external payable {
        received += msg.value;
    }
}

/// Calls that name their callee's gas, checked against forge 1.8.6. Gas isn't modelled: a
/// precompile's cost is known, so it runs out as in evm2; code is assumed to get enough,
/// which bounds the verdict.
contract CallGasTest {
    CallGasVm internal constant vm = CallGasVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    GasTarget internal target;

    function setUp() public {
        target = new GasTarget();
    }

    // sha256 of no input costs 60.
    function check_a_precompile_runs_out_of_the_gas_it_names() public view {
        (bool short,) = address(2).staticcall{gas: 59}("");
        (bool enough,) = address(2).staticcall{gas: 60}("");
        assert(!short && enough);
    }

    // FAIL: below 60.
    function check_a_symbolic_gas_splits(uint256 gas) public view {
        (bool ok,) = address(2).staticcall{gas: gas}("");
        assert(ok);
    }

    // identity of no input costs 15, which the 2300 a value brings covers.
    function check_value_brings_a_stipend() public {
        vm.deal(address(this), 1);
        (bool ok,) = address(4).call{value: 1, gas: 0}("");
        assert(ok);
    }

    // FAIL: below 3000, which `ecrecover` costs whatever its input.
    function check_ecrecover_costs_3000(bytes32 hash, uint8 v, bytes32 r, bytes32 s, uint256 gas)
        public
        view
    {
        (bool ok,) = address(1).staticcall{gas: gas}(abi.encode(hash, v, r, s));
        assert(ok);
    }

    // REVERT_ALL: `transfer` gives 2300, less than `ecrecover` costs.
    function check_a_transfer_to_ecrecover_runs_out() public {
        payable(address(1)).transfer(0);
    }

    // BOUNDED: code is assumed to get enough.
    function check_code_is_assumed_to_get_enough() public {
        (bool ok,) = address(target).call{gas: 5000}(abi.encodeCall(GasTarget.ping, ()));
        assert(ok);
    }

    // BOUNDED: the cost of a symbolic input is left open.
    function check_a_symbolic_input_leaves_the_cost_open(bytes32 x) public view {
        (bool ok,) = address(2).staticcall{gas: 100000}(abi.encode(x));
        assert(ok);
    }

    function check_ecrecover_needs_exactly_3000() public view {
        bytes memory input = abi.encode(bytes32(0), uint8(27), bytes32(0), bytes32(0));
        (bool short,) = address(1).staticcall{gas: 2999}(input);
        (bool enough,) = address(1).staticcall{gas: 3000}(input);
        assert(!short && enough);
    }

    function check_all_the_gas_left_needs_no_assumption() public view {
        assert(target.ping() == 1);
    }

    // MISMATCH: the path gives `transfer`'s callee enough gas and reaches the assert; in the
    // replay `receive()` runs out of gas, so the transfer and the test revert.
    function check_a_transfer_to_a_costly_receiver() public {
        CostlyReceiver receiver = new CostlyReceiver();
        vm.deal(address(this), 1);
        payable(address(receiver)).transfer(1);
        assert(false);
    }
}

contract GasCaller {
    GasTarget internal immutable target;

    constructor(GasTarget target_) {
        target = target_;
    }

    function poke() external {
        (bool ok,) = address(target).call{gas: 5000}(abi.encodeCall(GasTarget.ping, ()));
        require(ok);
    }
}

/// BOUNDED: `poke` calls code with the gas it names.
contract CallGasInvariantTest {
    GasCaller internal caller;

    function setUp() public {
        caller = new GasCaller(new GasTarget());
    }

    function invariant_holds() public view {
        assert(address(caller) != address(0));
    }
}
