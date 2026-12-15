// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {HashDictionaryWire} from "./HashDictionaryWire.sol";

/// Benchmark-only transport outside the Lean theorem. Restore the exact
/// verify(bytes,bytes32) call in a single buffer, including the raw header.
contract ZeroRuns {
    address immutable verifier;

    constructor(address entry) {
        verifier = entry;
    }

    function verify(bytes calldata packet, bytes32 output) external view returns (uint256) {
        require(packet.length >= 38 && packet[5] == 0x03);
        bytes memory data = new bytes(206852);
        assembly ("memory-safe") {
            mstore(add(data, 32), shl(224, 0x6b406341))
            mstore(add(data, 36), 64)
            mstore(add(data, 68), output)
            mstore(add(data, 100), 206726)
        }
        HashDictionaryWire.decodeInto(packet, data, 100, 20992, 3835);
        (bool ok, bytes memory result) = verifier.staticcall(data);
        require(ok && result.length == 32);
        return abi.decode(result, (uint256));
    }
}
