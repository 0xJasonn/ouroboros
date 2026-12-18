// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface PrankDelegateVm {
    function prank(address msgSender) external;
    function prank(address msgSender, bool delegateCall) external;
    function prank(address msgSender, address txOrigin, bool delegateCall) external;
    function startPrank(address msgSender) external;
    function startPrank(address msgSender, bool delegateCall) external;
    function stopPrank() external;
}

contract DelegateWallet {
    uint256 public x;
    address public lastSender;
    address public lastOrigin;
}

contract DelegateLogic {
    uint256 public x;
    address public lastSender;
    address public lastOrigin;

    function set(uint256 value) external {
        x = value;
        lastSender = msg.sender;
        lastOrigin = tx.origin;
    }

    function self() external view returns (address) {
        return address(this);
    }
}

/// `prank(address,bool)` and the rest of forge's prank rules: a delegate prank runs a
/// `DELEGATECALL` in the pranked account, from it; any call that returns to the prank's
/// depth ends a `vm.prank`, a `DELEGATECALL` too, which a plain prank leaves as it is; a
/// prank no call or create got yet can't be replaced. Checked against forge 1.8.6 with
/// `test_` copies (every test passes but `_fails`), and the delegatecall that spends a
/// delegate prank against forge 1.9 (`fixtures/cheats`).
contract PrankDelegateTest {
    PrankDelegateVm internal constant vm =
        PrankDelegateVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    /// Slots `DelegateLogic` writes when a delegatecall runs here unpranked.
    uint256[3] internal pad;
    DelegateWallet internal wallet;
    DelegateLogic internal logic;

    function setUp() public {
        wallet = new DelegateWallet();
        logic = new DelegateLogic();
    }

    function delegate(bytes memory data) internal returns (bool ok, bytes memory out) {
        (ok, out) = address(logic).delegatecall(data);
    }

    function check_a_delegatecall_runs_in_the_pranked_account(uint256 value) public {
        vm.prank(address(wallet), true);
        (bool ok,) = delegate(abi.encodeCall(DelegateLogic.set, (value)));
        assert(ok && wallet.x() == value && wallet.lastSender() == address(wallet));
        assert(wallet.lastOrigin() == tx.origin && logic.x() == 0 && pad[0] == 0);
    }

    function check_address_this_is_the_pranked_account() public {
        vm.prank(address(wallet), true);
        (, bytes memory out) = delegate(abi.encodeCall(DelegateLogic.self, ()));
        assert(abi.decode(out, (address)) == address(wallet));
    }

    function check_a_delegate_prank_sets_the_origin() public {
        address origin = tx.origin;
        vm.prank(address(wallet), address(0xAB), true);
        delegate(abi.encodeCall(DelegateLogic.set, (7)));
        assert(wallet.lastOrigin() == address(0xAB) && tx.origin == origin);
    }

    function check_a_delegatecall_spends_a_delegate_prank() public {
        vm.prank(address(wallet), true);
        delegate(abi.encodeCall(DelegateLogic.set, (7)));
        delegate(abi.encodeCall(DelegateLogic.set, (8)));
        assert(wallet.x() == 7 && pad[0] == 8);
    }

    function check_a_delegate_prank_pranks_a_call() public {
        vm.prank(address(wallet), true);
        logic.set(3);
        assert(logic.lastSender() == address(wallet));
    }

    /// A plain `vm.prank` leaves a delegatecall's sender and account, but the delegatecall
    /// ends it, so the next call isn't pranked.
    function check_a_delegatecall_ends_a_plain_prank() public {
        vm.prank(address(wallet));
        delegate(abi.encodeCall(DelegateLogic.set, (7)));
        assert(pad[0] == 7 && pad[1] == uint256(uint160(msg.sender)));
        logic.set(3);
        assert(logic.lastSender() == address(this) && wallet.x() == 0);
    }

    function check_a_lasting_delegate_prank_lasts() public {
        vm.startPrank(address(wallet), true);
        delegate(abi.encodeCall(DelegateLogic.set, (7)));
        delegate(abi.encodeCall(DelegateLogic.set, (8)));
        vm.stopPrank();
        assert(wallet.x() == 8);
    }

    function check_an_eoa_cannot_be_delegate_pranked(address eoa) public {
        if (eoa.code.length != 0) {
            return;
        }
        (bool ok, bytes memory out) =
            address(vm).call(abi.encodeWithSignature("prank(address,bool)", eoa, true));
        assert(!ok);
        assert(
            keccak256(out)
                == keccak256(
                    abi.encodeWithSignature(
                        "CheatcodeError(string)", "vm.prank: cannot `prank` delegate call from an EOA"
                    )
                )
        );
        // A false flag asks for no code.
        vm.prank(eoa, false);
    }

    /// A prank no call or create got can't be replaced; since forge 1.9 the delegatecall a
    /// delegate prank asked for counts.
    function check_an_unused_prank_cannot_be_replaced() public {
        vm.startPrank(address(logic));
        (bool ok,) = address(vm).call(abi.encodeWithSignature("startPrank(address)", address(wallet)));
        assert(!ok);
        logic.set(1);
        vm.startPrank(address(wallet), true);
        delegate(abi.encodeCall(DelegateLogic.set, (7)));
        (ok,) = address(vm).call(abi.encodeWithSignature("startPrank(address)", address(logic)));
        assert(ok);
        vm.stopPrank();
    }

    /// A lasting prank a call got can't be replaced by a `vm.prank`, only a `vm.startPrank`.
    function check_a_lasting_prank_refuses_a_single_one() public {
        vm.startPrank(address(wallet));
        logic.set(1);
        (bool ok,) = address(vm).call(abi.encodeWithSignature("prank(address)", address(logic)));
        assert(!ok);
        vm.stopPrank();
    }

    function check_the_wallet_keeps_its_value_fails(uint256 value) public {
        vm.prank(address(wallet), true);
        delegate(abi.encodeCall(DelegateLogic.set, (value)));
        assert(wallet.x() == 0);
    }
}
