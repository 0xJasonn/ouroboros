// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Bugs that need a structure inside a `bytes` argument, which a fuzzer sees as noise.

address constant TREASURY = address(0x7EA5);

/// Commands as `abi.encode(uint8 op, address to, uint256 amount)`. A rescue to the
/// treasury pays out without checking what was credited.
contract Router {
    uint256 public credited;
    uint256 public paid;

    function execute(bytes calldata data) external {
        (uint8 op, address to, uint256 amount) = abi.decode(data, (uint8, address, uint256));
        require(amount <= 1e30);
        if (op == 1) {
            credited += amount;
        } else if (op == 2) {
            require(amount <= credited - paid);
            paid += amount;
        } else if (op == 3) {
            require(to == TREASURY);
            paid += amount;
        }
    }
}

/// FAILs in one call: execute with op 3, the treasury and an amount above 0, with the
/// default `bytes` lengths (1024 holds the 96 bytes).
/// @custom:halmos --invariant-depth 1
contract BytesCommandTest {
    Router internal router;

    function setUp() public {
        router = new Router();
    }

    function invariant_paid_within_credit() public view {
        assert(router.paid() <= router.credited());
    }
}

/// A swap path packed as in Uniswap V3: `token | uint24 fee | token | ...`, 20 + 23n bytes,
/// read by hand. A hop of `fee` 100 between the same two tokens isn't a pool, but the
/// swap credits it anyway.
contract Swapper {
    uint256 public minted;

    function swap(bytes memory path) external {
        require(path.length >= 43 && (path.length - 20) % 23 == 0);
        for (uint256 at = 0; at + 20 < path.length; at += 23) {
            address tokenIn = toAddress(path, at);
            uint24 fee = toUint24(path, at + 20);
            address tokenOut = toAddress(path, at + 23);
            if (fee == 100 && tokenIn == tokenOut && tokenIn != address(0)) {
                minted += 1;
            }
        }
    }

    function toAddress(bytes memory data, uint256 at) internal pure returns (address word) {
        require(data.length >= at + 20);
        assembly {
            word := shr(96, mload(add(add(data, 32), at)))
        }
    }

    function toUint24(bytes memory data, uint256 at) internal pure returns (uint24 word) {
        require(data.length >= at + 3);
        assembly {
            word := shr(232, mload(add(add(data, 32), at)))
        }
    }
}

/// BOUNDED with the default `bytes` lengths: none of 0, 65 and 1024 is 20 + 23n, so no path
/// parses, and the verdict names the lengths it tried.
/// @custom:halmos --invariant-depth 1
contract PackedPathDefaultTest {
    Swapper internal swapper;

    function setUp() public {
        swapper = new Swapper();
    }

    function invariant_nothing_minted() public view {
        assert(swapper.minted() == 0);
    }
}

/// FAILs with one- and two-hop lengths.
/// @custom:halmos --invariant-depth 1 --default-bytes-lengths 43,66
contract PackedPathTest {
    Swapper internal swapper;

    function setUp() public {
        swapper = new Swapper();
    }

    function invariant_nothing_minted() public view {
        assert(swapper.minted() == 0);
    }
}
