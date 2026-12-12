// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Scaled {
    function samples(uint256 n, uint256[8] calldata xs) internal pure returns (uint256[] memory) {
        uint256[] memory empty = new uint256[](1);
        if (n == 0) return empty;
        uint256[] memory out = new uint256[](n);
        for (uint256 i; i < n; ++i) {
            if (xs[i] == 0) revert();
            unchecked { out[i] = xs[i] * 3; }
        }
        return out;
    }

    function scaled(uint256 n, uint256[8] calldata xs) external pure returns (bytes32) {
        if (n >= 9) revert();
        return keccak256(abi.encodePacked(samples(n, xs)));
    }
}

contract Buckets {
    function buckets(uint256 n, uint256[8] calldata xs) external pure returns (uint256 total) {
        if (n >= 9) revert();
        unchecked {
            for (uint256 i; i < 8; ++i) {
                uint256[] memory row = new uint256[](n);
                uint256 j = xs[i] & 1;
                if (j < n) row[j] = xs[i];
                if (n > 0) total += row[0];
                if (n > 1) total += 3 * row[1];
            }
        }
    }
}
