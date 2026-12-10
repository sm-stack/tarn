// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.0;

/// Two walks of a hash and the hash of their ends, written here for the
/// test `hops`: a walk takes at most five steps, by a remainder and by a
/// number less a mask.
contract Hops {
    function walk(uint256 a, bytes32 v, uint256 n) private pure returns (bytes32) {
        for (uint256 i; i < n; ++i) {
            v = keccak256(abi.encode(a, v));
        }
        return v;
    }

    function hops(uint256 a, uint256 h, bytes32 x0, bytes32 x1) external pure returns (bytes32) {
        unchecked {
            return keccak256(abi.encode(a, walk(a, x0, h % 6), walk(a + 1, x1, 5 - ((h >> 8) & 5))));
        }
    }
}
