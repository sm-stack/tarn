// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract OddTotals {
    function oddTotals(uint256[8] memory a) external pure returns (uint256 count, bytes32 digest) {
        unchecked {
            for (uint256 i = 1; i < a.length; ++i) {
                a[i] += a[i - 1];
                count += a[i] & 1;
            }
            uint256[] memory odd = new uint256[](count);
            uint256 j;
            for (uint256 i = 1; i < a.length; ++i) {
                if (a[i] & 1 == 1) odd[j++] = a[i];
            }
            digest = keccak256(abi.encodePacked(odd));
        }
    }
}

contract FilterPair {
    function filterPair(uint256 seed, uint256[8] memory a, uint256[8] memory b)
        external pure returns (uint256[6] memory stats)
    {
        unchecked {
            stats[0] = seed;
            for (uint256 i; i < 3; ++i) {
                for (uint256 j; j < a.length; ++j) {
                    uint256 x = a[j];
                    uint256 y = b[j];
                    if (x == 0) break;
                    uint256 next = (j + 1) & 7;
                    uint256 left = x * stats[0] + stats[1] + a[next];
                    uint256 right = y * stats[1] + stats[2] + b[next];
                    (uint256 lo, uint256 hi) = left < right ? (left, right) : (right, left);
                    uint256 out = uint256(keccak256(x & 1 == 0 ? abi.encode(lo, hi) : abi.encode(hi, lo)));
                    a[j] = out + x;
                    b[j] = lo + y;
                    stats[0] += out;
                    stats[1] += lo;
                    if (stats[2] < hi) stats[2] = hi;
                    stats[3] += left * left;
                }
            }
            stats[4] = a[0];
            stats[5] = b[0];
        }
    }
}
