// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.0;

/// Two windows of an array hashed in place, written here for the test
/// `stretch`: one clamped to the array, one that ends inside it.
contract Stretch {
    function window(uint256[] memory a, uint256 start, uint256 count) private pure returns (bytes32 h) {
        unchecked {
            uint256 left = start < a.length ? a.length - start : 0;
            if (count > left) count = left;
            assembly ("memory-safe") {
                h := keccak256(add(add(a, 32), shl(5, start)), shl(5, count))
            }
        }
    }

    function stretch(uint256 start, uint256 count, uint256 x) external pure returns (bytes32, bytes32) {
        uint256[] memory a = new uint256[](8);
        unchecked {
            for (uint256 i; i < 8; ++i) {
                a[i] = x * (i + 1);
            }
        }
        return (window(a, start, count), window(a, start & 3, count & 3));
    }
}
