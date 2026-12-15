// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IMLDSAVerifier} from "./fireblocks/IMLDSAVerifier.sol";

/// Bind the proved calldata kernel to Fireblocks' key-by-address ABI.
/// The application must register genuine prepared keys and pin the kernel.
contract AdderVerifier is IMLDSAVerifier {
    address private immutable kernel;
    bytes32 private immutable kernelHash;

    constructor(address verifiedRuntime) {
        require(verifiedRuntime.code.length > 0);
        kernel = verifiedRuntime;
        kernelHash = verifiedRuntime.codehash;
    }

    function verify(address pkBlob, bytes calldata message, bytes calldata signature)
        external
        view
        returns (bool accepted)
    {
        address target = kernel;
        require(target.codehash == kernelHash);
        if (pkBlob.code.length != 20545 || signature.length != 2420) return false;
        // All input bytes are overwritten. Use temporary memory above the
        // free pointer and the scratch word for the only accepted result.
        assembly ("memory-safe") {
            let p := mload(0x40)
            extcodecopy(pkBlob, p, 1, 20544)
            calldatacopy(add(p, 20544), signature.offset, 2420)
            calldatacopy(add(p, 22964), message.offset, message.length)
            let ok := staticcall(gas(), target, p, add(22964, message.length), 0, 32)
            accepted := and(ok, and(eq(returndatasize(), 32), eq(mload(0), 1)))
        }
    }
}
