// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Tariff {
    function tariff(uint256 zone) external pure returns (uint256, uint256, uint256, uint256) {
        uint256[8] memory rates = [uint256(9), 14, 22, 38, 45, 81, 127, 160];
        return (rates[zone & 7], 12, 0, 3);
    }
}

contract Score {
    function score(uint256 start, uint256 count) external pure returns (uint256, uint256) {
        uint256[6] memory weights = [uint256(1000), 500, 250, 125, 60, 30];
        uint256 total;
        for (uint256 i; i < (count & 7); i++) {
            uint256 index;
            unchecked { index = start + i; }
            if (index < weights.length) total += weights[index];
        }
        return (total, weights[start & 3]);
    }
}

contract Gates {
    function gates(uint256 start) external pure returns (uint256 total) {
        uint256[8] memory tolls = [uint256(9), 14, 22, 38, 45, 81, 127, 160];
        unchecked {
            for (uint256 i; i < 4; i++) {
                uint256 x = start + i;
                total += 3 * x + tolls[x & 7];
            }
        }
    }
}
