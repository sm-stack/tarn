// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Sized {
    function addAll(uint256[] memory b, uint256 v) internal pure returns (uint256[] memory) {
        for (uint256 j; j < 40; ++j) {
            unchecked { b[j] += v; }
        }
        return b;
    }

    function addAt(uint256[] memory a, uint256 i, uint256 v) internal pure returns (uint256[] memory) {
        unchecked { a[i] += v; }
        return a;
    }

    function sized(uint256 n, uint256 v, uint256[40] calldata xs)
        external pure returns (uint256, uint256, uint256)
    {
        uint256[] memory c = new uint256[](40);
        c = addAll(c, v);
        uint256[] memory d = new uint256[](n & 63);
        if (d.length != 40) revert();
        for (uint256 i; i < c.length; ++i) {
            c = addAt(c, i, xs[i]);
            d = addAt(d, i, c[i]);
        }
        d = addAll(d, v);
        return (c[3], c[39], d[3]);
    }
}
