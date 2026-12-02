// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// What the `words` kernel computes, written as a library would write each.
contract Words {
    function words(uint256 a, uint256 b, uint256 c)
        external
        pure
        returns (
            uint256 average,
            uint256 smaller,
            uint256 floorSub,
            uint256 remainder,
            uint256 sumMod,
            uint256 packed,
            uint256 cleared
        )
    {
        unchecked {
            average = (a & b) + (a ^ b) / 2;
            smaller = a < b ? a : b;
            floorSub = a > b ? a - b : 0;
            packed = (a << 128) | (b & type(uint128).max);
            cleared = a & ~b;
        }
        // The opcodes, which give zero for a zero modulus where Solidity panics.
        assembly ("memory-safe") {
            remainder := mod(a, c)
            sumMod := addmod(a, b, c)
        }
    }
}
