// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

// BN254 scalar field modulus.
uint256 constant PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

/// What the `mix` kernel computes, written in Solidity: a matrix of sixteen
/// constants applied twice to four numbers.
contract Mix {
    function entry(uint256 i, uint256 j) internal pure returns (uint256) {
        return (4 * i + j + 1) * 0x01030507090b0d0f11131517191b1d1f21232527292b2d2f31333537393b3d;
    }

    function mixOnce(uint256[4] memory s) internal pure returns (uint256[4] memory r) {
        for (uint256 i = 0; i < 4; ++i) {
            uint256 left = addmod(mulmod(s[0], entry(i, 0), PRIME), mulmod(s[1], entry(i, 1), PRIME), PRIME);
            uint256 right = addmod(mulmod(s[2], entry(i, 2), PRIME), mulmod(s[3], entry(i, 3), PRIME), PRIME);
            r[i] = addmod(left, right, PRIME);
        }
    }

    function mix(uint256 a, uint256 b, uint256 c, uint256 d) external pure returns (uint256[4] memory) {
        return mixOnce(mixOnce([a, b, c, d]));
    }
}

/// What the `sixteen` kernel computes, written in Solidity: sixteen rounds
/// over two numbers, each with its constant.
contract Sixteen {
    function sixteen(uint256 x, uint256 y) external pure returns (uint256 a, uint256 b) {
        a = mulmod(x, y, PRIME);
        b = mulmod(a, a, PRIME);
        for (uint256 i = 0; i < 16; ++i) {
            // The byte i + 1, thirty-one times.
            uint256 c = (i + 1) * 0x01010101010101010101010101010101010101010101010101010101010101;
            uint256 z = addmod(addmod(a, b, PRIME), c, PRIME);
            uint256 z2 = mulmod(z, z, PRIME);
            a = mulmod(mulmod(z2, z2, PRIME), z, PRIME);
            b = z2;
        }
    }
}

/// What the `wide` kernel computes, written in Solidity: twenty words
/// mixed three times, each round from the words of the round before, and
/// their sum.
contract Wide {
    function wide(uint256 x, uint256 y) external pure returns (uint256 r) {
        unchecked {
            uint256[20] memory a;
            for (uint256 i = 0; i < 20; ++i) {
                a[i] = x * (i + 1) + y;
            }
            for (uint256 round = 0; round < 3; ++round) {
                uint256[20] memory b;
                for (uint256 i = 0; i < 20; ++i) {
                    b[i] = a[i] + a[(7 * i + 3) % 20] * a[(i + 11) % 20];
                }
                a = b;
            }
            for (uint256 i = 0; i < 20; ++i) {
                r += a[i];
            }
        }
    }
}
