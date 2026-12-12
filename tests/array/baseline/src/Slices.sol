// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Digest {
    function digest(uint256 off, uint256 n) external pure returns (bytes32) {
        bytes memory data = new bytes(n & 127);
        assembly ("memory-safe") {
            calldatacopy(add(data, 32), off, mload(data))
        }
        return keccak256(data);
    }
}

contract Tagged {
    function tagged(uint256 tag, uint256 off, uint256 n) external pure returns (bytes32, bytes32) {
        bytes32[2] memory digests;
        bytes memory data = new bytes(n & 127);
        for (uint256 i; i < 2; i++) {
            assembly ("memory-safe") {
                calldatacopy(add(data, 32), add(off, i), mload(data))
            }
            digests[i] = keccak256(abi.encodePacked(tag, data));
        }
        return (digests[0], digests[1]);
    }
}
