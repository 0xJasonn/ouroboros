// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface CloneCopyVm {
    function cloneAccount(address source, address target) external;
    function copyStorage(address from, address to) external;
    function load(address target, bytes32 slot) external view returns (bytes32);
    function store(address target, bytes32 slot, bytes32 value) external;
    function deal(address account, uint256 balance) external;
    function getNonce(address account) external view returns (uint64);
    function etch(address target, bytes calldata code) external;
    function assume(bool condition) external pure;
    function setArbitraryStorage(address target) external;
}

contract Cloned {
    uint256 public a = 1;
    uint256 public b = 2;

    function bump() external {
        a += 10;
    }
}

/// `cloneAccount` and `copyStorage`, as forge 1.8.6 runs them: they copy the source as its
/// journal holds it, so only the slots loaded in the running transaction, which `setUp`'s
/// storage isn't. `cloneAccount` also copies code (none if there is none), balance and
/// nonce, and keeps the target's other slots; `copyStorage` replaces the target's loaded
/// slots. A copy of arbitrary storage reads the source's generated values. Checked against
/// concrete forge with `test_` copies: every test passes but `_fails` and `_stuck`, which
/// concrete forge passes.
contract CloneCopyTest {
    CloneCopyVm internal constant vm = CloneCopyVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant T = address(0xBEEF);
    address internal constant S = address(0xA11CE);
    Cloned internal cloned;

    function setUp() public {
        cloned = new Cloned();
        vm.deal(address(cloned), 5);
    }

    function slot(address at, uint256 index) internal view returns (uint256) {
        return uint256(vm.load(at, bytes32(index)));
    }

    function check_a_clone_copies_code_balance_and_nonce() public {
        vm.cloneAccount(address(cloned), T);
        assert(T.code.length == address(cloned).code.length && T.balance == 5);
        assert(vm.getNonce(T) == vm.getNonce(address(cloned)));
    }

    function check_a_clone_copies_only_loaded_slots() public {
        vm.cloneAccount(address(cloned), T);
        assert(slot(T, 0) == 0);
        slot(address(cloned), 0);
        vm.cloneAccount(address(cloned), T);
        assert(slot(T, 0) == 1 && slot(T, 1) == 0);
    }

    function check_a_clone_copies_a_value_written_now() public {
        cloned.bump();
        vm.cloneAccount(address(cloned), T);
        assert(slot(T, 0) == 11 && Cloned(T).a() == 11);
    }

    function check_a_clone_copies_a_symbolic_value(uint256 value) public {
        vm.store(address(cloned), bytes32(uint256(5)), bytes32(value));
        vm.cloneAccount(address(cloned), T);
        assert(slot(T, 5) == value);
    }

    function check_a_clone_keeps_the_targets_other_slots() public {
        vm.store(T, bytes32(uint256(7)), bytes32(uint256(9)));
        vm.cloneAccount(address(cloned), T);
        assert(slot(T, 7) == 9);
    }

    function check_a_clone_of_no_code_clears_the_targets() public {
        vm.etch(T, hex"00");
        vm.cloneAccount(address(0xCAFE), T);
        assert(T.code.length == 0);
    }

    function check_a_clone_to_a_symbolic_target(address target) public {
        vm.assume(target == address(0xBEEF) || target == address(0xCAFE));
        vm.cloneAccount(address(cloned), target);
        assert(target.code.length == address(cloned).code.length && target.balance == 5);
    }

    function check_a_copy_copies_only_loaded_slots() public {
        vm.copyStorage(address(cloned), T);
        assert(slot(T, 0) == 0);
        slot(address(cloned), 0);
        vm.copyStorage(address(cloned), T);
        assert(slot(T, 0) == 1 && slot(T, 1) == 0);
    }

    function check_a_copy_moves_no_balance_or_code() public {
        cloned.bump();
        vm.copyStorage(address(cloned), T);
        assert(T.balance == 0 && T.code.length == 0 && slot(T, 0) == 11);
    }

    function check_a_copy_onto_arbitrary_storage_reverts() public {
        vm.setArbitraryStorage(T);
        (bool ok,) = address(vm).call(abi.encodeCall(vm.copyStorage, (address(cloned), T)));
        assert(!ok);
    }

    function check_a_clone_of_unloaded_slots_fails() public {
        vm.cloneAccount(address(cloned), T);
        assert(Cloned(T).a() == 1);
    }

    /// A slot the source hasn't loaded keeps the target's value.
    function check_a_copy_keeps_the_targets_other_slots() public {
        vm.store(T, bytes32(uint256(7)), bytes32(uint256(9)));
        vm.copyStorage(address(cloned), T);
        assert(slot(T, 7) == 9);
    }

    /// A copy of arbitrary storage reads the source's generated values, in either order.
    function check_a_copy_reads_the_sources_values() public {
        vm.setArbitraryStorage(S);
        vm.copyStorage(S, T);
        uint256 copied = slot(T, 5);
        assert(copied == slot(S, 5));
        uint256 source = slot(S, 6);
        assert(slot(T, 6) == source);
    }

    function check_a_copy_has_values_loaded_before_it() public {
        vm.setArbitraryStorage(S);
        uint256 source = slot(S, 3);
        vm.copyStorage(S, T);
        assert(slot(T, 3) == source);
    }

    function check_a_copy_at_a_symbolic_slot(uint256 k) public {
        vm.setArbitraryStorage(S);
        vm.copyStorage(S, T);
        uint256 copied = slot(T, k);
        assert(copied == slot(S, k));
    }

    function check_a_store_at_a_copy_stays() public {
        vm.setArbitraryStorage(S);
        vm.copyStorage(S, T);
        vm.store(T, bytes32(uint256(5)), bytes32(uint256(7)));
        assert(slot(T, 5) == 7);
    }

    /// As forge: the copy's read gives the source its generated value, over the store.
    function check_a_copy_overwrites_a_store_at_its_source() public {
        vm.setArbitraryStorage(S);
        vm.copyStorage(S, T);
        vm.store(S, bytes32(uint256(5)), bytes32(uint256(9)));
        uint256 copied = slot(T, 5);
        assert(slot(S, 5) == copied);
    }

    /// A generated value may be any: concrete forge's random one is almost never 1.
    function check_a_copied_value_can_be_one_fails() public {
        vm.setArbitraryStorage(S);
        vm.copyStorage(S, T);
        assert(slot(T, 5) != 1);
    }

    /// Whether the source had a value at `k` yet decides whether its slot turns warm.
    function check_a_copy_read_after_a_generated_one_stuck(uint256 k) public {
        vm.setArbitraryStorage(S);
        slot(S, 5);
        vm.copyStorage(S, T);
        slot(T, k);
    }
}
