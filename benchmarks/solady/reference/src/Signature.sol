// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// ECDSA of Solady as a contract, for `make compare`. The library is fetched and
// is not part of this repository. A name that is ECDSA in other letters would write
// over its output on a disk that does not tell them apart.
import {ECDSA as Lib} from "solady/utils/ECDSA.sol";

contract Signature {
    function recover(bytes32 hash, bytes memory signature) external view returns (address) {
        return Lib.recover(hash, signature);
    }

    function recoverCalldata(bytes32 hash, bytes calldata signature) external view returns (address) {
        return Lib.recoverCalldata(hash, signature);
    }

    function recover(bytes32 hash, bytes32 r, bytes32 vs) external view returns (address) {
        return Lib.recover(hash, r, vs);
    }

    function recover(bytes32 hash, uint8 v, bytes32 r, bytes32 s) external view returns (address) {
        return Lib.recover(hash, v, r, s);
    }

    function tryRecover(bytes32 hash, bytes memory signature) external view returns (address) {
        return Lib.tryRecover(hash, signature);
    }

    function tryRecoverCalldata(bytes32 hash, bytes calldata signature) external view returns (address) {
        return Lib.tryRecoverCalldata(hash, signature);
    }

    function tryRecover(bytes32 hash, bytes32 r, bytes32 vs) external view returns (address) {
        return Lib.tryRecover(hash, r, vs);
    }

    function tryRecover(bytes32 hash, uint8 v, bytes32 r, bytes32 s) external view returns (address) {
        return Lib.tryRecover(hash, v, r, s);
    }

    function toEthSignedMessageHash(bytes32 hash) external pure returns (bytes32) {
        return Lib.toEthSignedMessageHash(hash);
    }

    function toEthSignedMessageHash(bytes memory s) external pure returns (bytes32) {
        return Lib.toEthSignedMessageHash(s);
    }

    function canonicalHash(bytes memory signature) external pure returns (bytes32) {
        return Lib.canonicalHash(signature);
    }

    function canonicalHashCalldata(bytes calldata signature) external pure returns (bytes32) {
        return Lib.canonicalHashCalldata(signature);
    }

    function canonicalHash(bytes32 r, bytes32 vs) external pure returns (bytes32) {
        return Lib.canonicalHash(r, vs);
    }

    function canonicalHash(uint8 v, bytes32 r, bytes32 s) external pure returns (bytes32) {
        return Lib.canonicalHash(v, r, s);
    }
}
