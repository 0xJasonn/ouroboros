// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

interface Vm {
    function prank(address) external;
}

contract Target {
    mapping(uint256 => uint256) public m;
    uint256 public last;

    function set(uint256 k, uint256 v) external {
        m[k] = v;
    }

    function get(uint256 k) external view returns (uint256) {
        return m[k];
    }

    function tset(uint256 v) external {
        assembly {
            tstore(0, v)
        }
    }

    function tget() external view returns (uint256 v) {
        assembly {
            v := tload(0)
        }
    }

    function noop(bytes calldata) external {}

    function look(address a) external {
        last = a.balance;
    }

    function clear3() external {
        m[10] = 0;
        m[11] = 0;
        m[12] = 0;
    }

    function back() external {
        IsolateGasTest(msg.sender).nothing();
    }
}

contract Made {
    uint256 public y = 1;
}

/// `setUp()` records the gas each isolated call, create and static call costs its caller, and
/// what isolation leaves visible; `test_show` emits both, so forge's numbers can be read off
/// its trace.
contract IsolateGasTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint256[] public deltas;
    uint256[] public values;
    uint256 own;
    Target t;

    event Recorded(uint256[] deltas, uint256[] values);

    function setUp() public {
        uint256 g = gasleft();
        t = new Target();
        deltas.push(g - gasleft());
        // A fresh slot, then the same slot: the target is warm here, the slot cold there.
        g = gasleft();
        t.set(1, 5);
        deltas.push(g - gasleft());
        g = gasleft();
        t.set(1, 6);
        deltas.push(g - gasleft());
        // Clearing it refunds, capped as a transaction's.
        g = gasleft();
        t.set(1, 0);
        deltas.push(g - gasleft());
        own = 7;
        // A static call makes this contract's own slots cold again.
        g = gasleft();
        t.get(1);
        deltas.push(g - gasleft());
        g = gasleft();
        uint256 o = own;
        deltas.push(g - gasleft());
        values.push(o);
        // Transient storage: the call starts without this frame's and drops its own.
        assembly {
            tstore(1, 9)
        }
        g = gasleft();
        t.tset(3);
        deltas.push(g - gasleft());
        values.push(t.tget());
        uint256 mine;
        assembly {
            mine := tload(1)
        }
        values.push(mine);
        // Calldata: to code, to an account with none (the floor binds), to a precompile.
        bytes memory big = new bytes(1000);
        for (uint256 i; i < 1000; i++) {
            big[i] = 0x01;
        }
        g = gasleft();
        t.noop(big);
        deltas.push(g - gasleft());
        g = gasleft();
        (bool ok,) = address(0x1234).call(big);
        deltas.push(g - gasleft());
        values.push(ok ? 1 : 0);
        g = gasleft();
        (ok,) = address(4).call(big);
        deltas.push(g - gasleft());
        // A pranked call, a create of a contract with storage, a call that reverts.
        vm.prank(address(0xBEEF));
        g = gasleft();
        t.set(2, 1);
        deltas.push(g - gasleft());
        g = gasleft();
        new Made();
        deltas.push(g - gasleft());
        g = gasleft();
        (ok,) = address(t).call(abi.encodeWithSignature("missing()"));
        deltas.push(g - gasleft());
        values.push(ok ? 1 : 0);
        // CREATE2 isn't isolated.
        g = gasleft();
        new Made{salt: bytes32(0)}();
        deltas.push(g - gasleft());
        // A call back into this contract starts without its transient storage.
        values.push(this.readT());
    }

    function readT() external returns (uint256 v) {
        assembly {
            v := tload(1)
        }
        own = v;
    }

    function setOwn(uint256 v) external {
        own = v;
    }

    function nothing() external {}

    function test_show() public {
        emit Recorded(deltas, values);
    }

    /// Refunds from an isolated call, capped as that call's transaction's, and from this frame.
    function test_refund() public {
        t.set(9, 5);
        t.set(9, 0);
        own = 0;
        // Three clears in one call: its refund is over a fifth of what its transaction spent.
        t.set(10, 1);
        t.set(11, 1);
        t.set(12, 1);
        t.clear3();
    }

    /// What a call merges back: this frame's original values, accounts it holds cold, the
    /// coinbase, which stays warm, and the call's sender, warm in the call.
    function test_original() public {
        own = 1;
        this.setOwn(1);
        // Dirty here: the original is the transaction's, not the call's.
        own = 5;
        address x = address(0xC0FFEE);
        uint256 b = x.balance;
        t.get(1);
        t.look(x);
        // Cold here though the call warmed it.
        b += x.balance;
        b += block.coinbase.balance;
        // Warm inside a call too: evm2 prewarms the coinbase for the whole transaction (EIP-3651).
        t.look(block.coinbase);
        t.back();
        own = b;
    }
}
