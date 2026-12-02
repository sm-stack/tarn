// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The position of the highest set bit, as OpenZeppelin's `Math.log2` wrote
/// it before its table: a binary search with a branch at each step.
contract Log2 {
    function log2(uint256 value) external pure returns (uint256 result) {
        unchecked {
            if (value >> 128 > 0) {
                value >>= 128;
                result += 128;
            }
            if (value >> 64 > 0) {
                value >>= 64;
                result += 64;
            }
            if (value >> 32 > 0) {
                value >>= 32;
                result += 32;
            }
            if (value >> 16 > 0) {
                value >>= 16;
                result += 16;
            }
            if (value >> 8 > 0) {
                value >>= 8;
                result += 8;
            }
            if (value >> 4 > 0) {
                value >>= 4;
                result += 4;
            }
            if (value >> 2 > 0) {
                value >>= 2;
                result += 2;
            }
            if (value >> 1 > 0) {
                result += 1;
            }
        }
    }
}

/// The same search written by hand in Yul without a branch, as a fallback.
contract Log2Yul {
    fallback() external {
        assembly {
            let x := calldataload(4)
            let r := shl(7, lt(0xffffffffffffffffffffffffffffffff, x))
            r := or(r, shl(6, lt(0xffffffffffffffff, shr(r, x))))
            r := or(r, shl(5, lt(0xffffffff, shr(r, x))))
            r := or(r, shl(4, lt(0xffff, shr(r, x))))
            r := or(r, shl(3, lt(0xff, shr(r, x))))
            r := or(r, shl(2, lt(0xf, shr(r, x))))
            r := or(r, shl(1, lt(0x3, shr(r, x))))
            r := or(r, lt(0x1, shr(r, x)))
            mstore(0, r)
            return(0, 32)
        }
    }
}

/// What the `ints` kernel computes.
contract Ints {
    function ints(int256 a, int256 b)
        external
        pure
        returns (
            int256 quotient,
            int256 remainder,
            bool less,
            int256 shifted,
            uint256 magnitude,
            uint256 power,
            uint256 left
        )
    {
        // The opcodes: Solidity's own operators panic or refuse where these do not.
        assembly ("memory-safe") {
            quotient := sdiv(a, b)
            remainder := smod(a, b)
            shifted := sar(b, a)
            power := exp(a, b)
            left := shl(b, a)
        }
        less = a < b;
        unchecked {
            magnitude = a < 0 ? uint256(-a) : uint256(a);
        }
    }
}
