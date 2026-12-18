// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface Vm {
    function assume(bool condition) external pure;
}

/// Reads the vault of `ForkSlotsTest` at a key the call chooses and keeps the value.
contract SlotReader {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant VAULT = address(uint160(0xF0BB));
    uint256 public last;

    function read(uint256 key) external {
        vm.assume(key < 4);
        (bool ok, bytes memory data) = VAULT.staticcall(abi.encode(key));
        require(ok && data.length == 32);
        last = abi.decode(data, (uint256));
    }
}

/// The same vault from an invariant: no call keeps 8, as no slot below 4 holds it. The
/// branch checker's witness can give the unfetched slots any value, 8 among them, so a
/// failure judged by that witness alone would replay against the fork's real slots and
/// disagree.
contract ForkSlotsInvariantTest {
    SlotReader reader;

    function setUp() public {
        reader = new SlotReader();
    }

    function invariant_no_slot_kept_is_8() public view {
        assert(reader.last() != 8);
    }

    /// FAIL: `read(1)` keeps 9.
    function invariant_no_slot_kept_is_9() public view {
        assert(reader.last() != 9);
    }
}

/// Keeps a value read from the vault only when it is 8, which no slot below 4 holds.
contract EightReader {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant VAULT = address(uint160(0xF0BB));
    bool public kept;

    function read(uint256 key) external {
        vm.assume(key < 4);
        (bool ok, bytes memory data) = VAULT.staticcall(abi.encode(key));
        require(ok && data.length == 32 && abi.decode(data, (uint256)) == 8);
        kept = true;
    }
}

/// Every state after `read` has the unfetched slot hold 8, so none is reached on the fork's
/// real storage: the search drops them and reports that limit rather than a pass.
contract ForkEightInvariantTest {
    EightReader reader;

    function setUp() public {
        reader = new EightReader();
    }

    function invariant_nothing_kept() public view {
        assert(!reader.kept());
    }
}
