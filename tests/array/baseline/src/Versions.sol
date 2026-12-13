// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Shrink {
    function shrink(uint256 x, uint256 y) external pure returns (bytes32) {
        uint256[] memory a = new uint256[](4);
        a[0] = x;
        for (uint256 i; i < 2; ++i) {
            uint256[] memory b = new uint256[](x & (3 - i));
            unchecked { if (b.length != 0) b[0] = a[0] + y; }
            a = b;
        }
        return keccak256(abi.encodePacked(a));
    }
}

contract Snapshot {
    function snapshot(uint256 x, uint256 y, uint256 i, uint256 flag)
        external pure returns (uint256, uint256, uint256, uint256)
    {
        uint256[] memory a = new uint256[](3);
        a[1] = x;
        uint256[] memory b = new uint256[](a.length);
        for (uint256 j; j < a.length; ++j) b[j] = a[j];
        if (i < b.length) b[i] = y;
        uint256[] memory other = new uint256[](2);
        other[0] = y;
        uint256[] memory picked = flag == 0 ? b : other;
        return (i < picked.length ? picked[i] : 0, picked.length, i < a.length ? a[i] : 0, b[1]);
    }
}

contract ForkBuffer {
    function forkBuffer(uint256 x, uint256 y, uint256 i) external pure returns (bytes32, bytes32) {
        uint256[] memory a = new uint256[](x & 31);
        for (uint256 j; j < a.length; ++j) {
            unchecked { a[j] = x + j; }
        }
        uint256[] memory b = new uint256[](a.length);
        for (uint256 j; j < a.length; ++j) b[j] = a[j];
        unchecked { for (uint256 j; j < b.length; ++j) ++b[j]; }
        if (i < b.length) b[i] = y;
        return (keccak256(abi.encodePacked(a)), keccak256(abi.encodePacked(b)));
    }
}
