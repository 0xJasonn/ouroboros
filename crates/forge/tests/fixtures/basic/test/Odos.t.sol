// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Cheats} from "./Cheats.sol";

// The signature validator of Odos's limit order router, which an ERC-6492 signature let
// anyone drain in January 2025, from halmos-sandbox's test 116 (MIT). The router took it
// from Ambire's EIP6492.sol (MIT). Only the validator matters here; its final `ecrecover`
// branch calls the precompile directly, where the router used OpenZeppelin's `ECDSA`.

interface IERC1271Wallet {
    function isValidSignature(bytes32 hash, bytes calldata signature) external view returns (bytes4 magicValue);
}

error ERC1271Revert(bytes error);
error ERC6492DeployFailed(bytes error);
error InvalidSignatureLength();
error InvalidSignatureVValue();

contract UniversalSigValidator {
    bytes32 private constant ERC6492_DETECTION_SUFFIX = 0x6492649264926492649264926492649264926492649264926492649264926492;
    bytes4 private constant ERC1271_SUCCESS = 0x1626ba7e;

    function isValidSigImpl(address _signer, bytes32 _hash, bytes calldata _signature, bool allowSideEffects)
        public
        returns (bool)
    {
        uint256 contractCodeLen = address(_signer).code.length;
        bytes memory sigToValidate;
        bool isCounterfactual = _signature.length >= 32
            && bytes32(_signature[_signature.length - 32:_signature.length]) == ERC6492_DETECTION_SUFFIX;

        if (isCounterfactual) {
            address create2Factory;
            bytes memory factoryCalldata;
            (create2Factory, factoryCalldata, sigToValidate) =
                abi.decode(_signature[0:_signature.length - 32], (address, bytes, bytes));

            if (contractCodeLen == 0) {
                (bool success, bytes memory err) = create2Factory.call(factoryCalldata);
                if (!success) revert ERC6492DeployFailed(err);
            }
        } else {
            sigToValidate = _signature;
        }

        if (isCounterfactual || contractCodeLen > 0) {
            try IERC1271Wallet(_signer).isValidSignature(_hash, sigToValidate) returns (bytes4 magicValue) {
                bool isValid = magicValue == ERC1271_SUCCESS;

                if (contractCodeLen == 0 && isCounterfactual && !allowSideEffects) {
                    assembly {
                        mstore(0, isValid)
                        revert(31, 1)
                    }
                }

                return isValid;
            } catch (bytes memory err) {
                revert ERC1271Revert(err);
            }
        }

        if (_signature.length != 65) {
            revert InvalidSignatureLength();
        }
        bytes32 r = bytes32(_signature[0:32]);
        bytes32 s = bytes32(_signature[32:64]);
        uint8 v = uint8(_signature[64]);
        if (v != 27 && v != 28) {
            revert InvalidSignatureVValue();
        }
        return ecrecover(_hash, v, r, s) == _signer;
    }
}

contract OdosLimitOrderRouter is UniversalSigValidator {
    address public owner;

    constructor() {
        owner = msg.sender;
    }
}

contract OdosToken {
    mapping(address => uint256) public balanceOf;

    constructor(uint256 supply) {
        balanceOf[msg.sender] = supply;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

contract OdosTest is Cheats {
    bytes32 private constant ERC6492_DETECTION_SUFFIX = 0x6492649264926492649264926492649264926492649264926492649264926492;

    OdosLimitOrderRouter internal router;
    OdosToken internal token;
    address internal owner = address(0x0b0b);

    function setUp() public {
        vm.prank(owner);
        router = new OdosLimitOrderRouter();
        token = new OdosToken(1 ether);
        token.transfer(address(router), 1 ether);
    }

    /// The factory call's data is 100 bytes, where halmos-sandbox's is 1024: enough for a
    /// token transfer, and each query carries every byte.
    function universalSignature(bytes memory signature) internal pure returns (bytes memory) {
        if (svm.createBool("isCounterfactual")) {
            return abi.encodePacked(
                abi.encode(
                    svm.createAddress("create2Factory"),
                    svm.createBytes(100, "factoryCalldata"),
                    svm.createBytes(65, "sigToValidate")
                ),
                ERC6492_DETECTION_SUFFIX
            );
        }
        return signature;
    }

    /// A passer-by can't take the router's tokens. They can: the signer is a precompile,
    /// which has no code, so the factory call runs whatever the caller asks, yet still
    /// answers `isValidSignature` with data.
    function check_a_passer_by_cannot_drain_the_router(bytes memory signature) external {
        uint256 initial = token.balanceOf(address(router));
        address sender = svm.createAddress("sender");
        vm.assume(sender != owner);
        vm.prank(sender);
        router.isValidSigImpl(
            svm.createAddress("signer"),
            svm.createBytes32("hash"),
            universalSignature(signature),
            svm.createBool("allowSideEffects")
        );
        assert(token.balanceOf(address(router)) >= initial);
    }
}
