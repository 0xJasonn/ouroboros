// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface Vm {
    function etch(address target, bytes calldata code) external;
}

/// Forwards any calldata to the gate, which no artifact describes, so the fuzzer can't
/// target it directly.
contract GateHandler {
    address immutable gate;

    constructor(address _gate) {
        gate = _gate;
    }

    function anything(bytes calldata data) external {
        (bool success,) = gate.call(data);
        require(success);
    }
}

/// The gate opens for its owner: `setOwner(handler)` (0x13af4035), then `unlock()`
/// (0xa69df4b5) from the handler. Its runtime code is this contract, compiled with solc
/// 0.8.28, optimizer on, cancun:
///
///     contract Gate {
///         address owner;
///         bool public open;
///         function setOwner(address o) external { owner = o; }
///         function unlock() external { require(msg.sender == owner); open = true; }
///     }
contract RawGateTest {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant GATE = address(0x6a7e);
    address[] internal targets;

    function setUp() public {
        vm.etch(
            GATE,
            hex"6080604052348015600e575f5ffd5b5060043610603a575f3560e01c806313af403514603e578063a69df4b514606c578063fcfff16f146072575b5f5ffd5b606a604936600460c0565b5f80546001600160a01b0319166001600160a01b0392909216919091179055565b005b606a6098565b5f54608490600160a01b900460ff1681565b604051901515815260200160405180910390f35b5f546001600160a01b0316331460ac575f5ffd5b5f805460ff60a01b1916600160a01b179055565b5f6020828403121560cf575f5ffd5b81356001600160a01b038116811460e4575f5ffd5b939250505056fea26469706673582212200b4270f1be10ccf4dd7d5b96bd079fe25c5dcd074c6de3f1ccc1e665a0cf597b64736f6c634300081c0033"
        );
        targets.push(address(new GateHandler(GATE)));
    }

    function targetContracts() public view returns (address[] memory) {
        return targets;
    }

    function invariant_gate_stays_shut() public view {
        (, bytes memory data) = GATE.staticcall(abi.encodeWithSignature("open()"));
        assert(!abi.decode(data, (bool)));
    }
}
