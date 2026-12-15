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

    function verify(address pkBlob, bytes calldata message, bytes calldata signature) external view returns (bool) {
        require(kernel.codehash == kernelHash);
        if (pkBlob.code.length != 20545 || signature.length != 2420) return false;
        bytes memory input = new bytes(20544 + 2420 + message.length);
        assembly ("memory-safe") {
            let p := add(input, 32)
            extcodecopy(pkBlob, p, 1, 20544)
            calldatacopy(add(p, 20544), signature.offset, 2420)
            calldatacopy(add(p, 22964), message.offset, message.length)
        }
        (bool ok, bytes memory result) = kernel.staticcall(input);
        return ok && result.length == 32 && abi.decode(result, (bool));
    }
}
