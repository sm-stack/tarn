// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

/// The product in leanVM's binary field of 2^128 elements, written as its
/// definition reads: K is GF(2)[x] modulo x^64 + x^4 + x^3 + x + 1, and an
/// element is c0 + c1 y over K with y^2 = x y + 1, c0 the low 64 bits of
/// the low 128 bits of a word. No library is known to compute this on the
/// EVM; this is what the kernels are run against.
contract Gf128 {
    /// The product of two polynomials over GF(2) of at most 64 bits each.
    function clmul(uint256 a, uint256 b) internal pure returns (uint256 acc) {
        unchecked {
            for (uint256 i = 0; i < 64; i++) {
                if ((a >> i) & 1 != 0) acc ^= b << i;
            }
        }
    }

    /// A polynomial of at most 128 bits modulo x^64 + x^4 + x^3 + x + 1.
    function reduce(uint256 p) internal pure returns (uint256) {
        unchecked {
            uint256 lo = p & 0xffffffffffffffff;
            uint256 hi = p >> 64;
            uint256 spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
            uint256 v = hi ^ spill;
            return (lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)) & 0xffffffffffffffff;
        }
    }

    function gf128Mul(uint256 a, uint256 b) external pure returns (uint256) {
        unchecked {
            uint256 a0 = a & 0xffffffffffffffff;
            uint256 a1 = (a >> 64) & 0xffffffffffffffff;
            uint256 b0 = b & 0xffffffffffffffff;
            uint256 b1 = (b >> 64) & 0xffffffffffffffff;
            uint256 e0 = clmul(a0, b0);
            uint256 e1 = clmul(a0, b1) ^ clmul(a1, b0);
            uint256 e2 = clmul(a1, b1);
            return reduce(e0 ^ e2) | (reduce(e1 ^ (e2 << 1)) << 64);
        }
    }
}
