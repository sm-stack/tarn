// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Compact {
    function compact(uint256 x) external pure returns (uint256, bytes32) {
        uint256 n = x & 15;
        uint256[] memory a = new uint256[](0);
        for (uint256 i; i < n; ++i) {
            uint256[] memory b = new uint256[](n - i);
            b[0] = (a.length == 0 ? 0 : a[0]) + 1;
            a = b;
        }
        return (a.length, keccak256(abi.encodePacked(a)));
    }
}
