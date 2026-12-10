// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.0;

/// Four walks of a hash and the hash of their ends, written here for the
/// test `leaf4`: each walk takes the steps two bits of `h` say, as a WOTS
/// chain does, and no more is the scheme's.
contract Leaf4 {
    function walk(uint256 a, bytes32 v, uint256 n) private pure returns (bytes32) {
        for (uint256 i; i < n; ++i) {
            v = keccak256(abi.encode(a, v));
        }
        return v;
    }

    function leaf4(uint256 a, uint256 h, bytes32 x0, bytes32 x1, bytes32 x2, bytes32 x3)
        external
        pure
        returns (bytes32)
    {
        unchecked {
            return keccak256(
                abi.encode(
                    a,
                    walk(a, x0, h & 3),
                    walk(a + 1, x1, (h >> 2) & 3),
                    walk(a + 2, x2, (h >> 4) & 3),
                    walk(a + 3, x3, (h >> 6) & 3)
                )
            );
        }
    }
}
