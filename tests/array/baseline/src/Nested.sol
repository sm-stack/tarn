// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Distribute {
    function distribute(uint256 seed, uint256 count) external pure returns (uint256 total, uint256 first) {
        if (count >= 16) assembly { mstore(0, 0x41) revert(31, 1) }
        uint256[] memory buckets = new uint256[](count);
        unchecked {
            for (uint256 i; i < count; i++) {
                uint256 payment = seed + i;
                for (uint256 j; j < i; j++) {
                    buckets[j] += payment;
                    total += buckets[j];
                }
            }
        }
        return (total, count == 0 ? 0 : buckets[0]);
    }
}

contract ScanRows {
    function scanRows(uint256 bits, uint256 invalid) external pure returns (uint256[4] memory filled) {
        uint256 width = (bits >> 32) & 15;
        if (width >= 9) assembly { mstore(0, 0x43) revert(31, 1) }
        for (uint256 i; i < 4; i++) {
            uint256 j;
            for (; j < width; j++) {
                uint256 p = i * 8 + j;
                if ((bits >> p) & 1 == 0) break;
                if ((invalid >> p) & 1 == 1) assembly { mstore(0, 0x42) revert(31, 1) }
            }
            filled[i] = j;
        }
    }
}
