// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

uint256 constant PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

/// What the `plain` kernel computes, written in Solidity with the sum taken
/// once and the constants worked out.
contract Plain {
    function plain(uint256 x, uint256 y) external pure returns (uint256) {
        uint256 s = addmod(x, y, PRIME);
        return addmod(addmod(mulmod(s, s, PRIME), mulmod(3, s, PRIME), PRIME), 5, PRIME);
    }
}

/// What the function `both` computes, written in Solidity.
contract Both {
    function both(uint256 x, uint256 y) external pure returns (uint256, uint256) {
        uint256 s = addmod(x, y, PRIME);
        return (addmod(addmod(mulmod(s, s, PRIME), mulmod(3, s, PRIME), PRIME), 5, PRIME), (PRIME - s) % PRIME);
    }
}

uint256 constant GOLDILOCKS = 0xffffffff00000001;

/// What the function `goldRound` computes, written in Solidity: arithmetic
/// modulo the Goldilocks prime.
contract Gold {
    function seventh(uint256 x) private pure returns (uint256) {
        uint256 x2 = mulmod(x, x, GOLDILOCKS);
        uint256 x4 = mulmod(x2, x2, GOLDILOCKS);
        return mulmod(mulmod(x4, x2, GOLDILOCKS), x, GOLDILOCKS);
    }

    function goldRound(uint256 a, uint256 b, uint256 c) external pure returns (uint256, uint256, uint256) {
        a = seventh(addmod(a, 0xb585f766f2144405, GOLDILOCKS));
        b = seventh(addmod(b, 0x7746a55f43921ad7, GOLDILOCKS));
        c = seventh(addmod(c, 0xb2fb0d31cee799b4, GOLDILOCKS));
        uint256 s = addmod(addmod(a, b, GOLDILOCKS), c, GOLDILOCKS);
        return (addmod(s, a, GOLDILOCKS), addmod(s, b, GOLDILOCKS), (GOLDILOCKS - addmod(s, c, GOLDILOCKS)) % GOLDILOCKS);
    }
}

/// What the contract `mixed` does: `both` modulo the BN254 scalar field's
/// order and `goldRound` modulo the Goldilocks prime, in one contract.
contract Mixed is Both, Gold {}

uint256 constant KOALA = 2130706433;

/// What `ext4Mul` and `ext5Mul` compute, written as they are: a `mulmod`
/// for each product and an `addmod` for each sum.
contract Koala {
    function ext4Mul(uint256[4] calldata a, uint256[4] calldata b) external pure returns (uint256[4] memory c) {
        uint256 hi0 = addmod(addmod(mulmod(a[1], b[3], KOALA), mulmod(a[2], b[2], KOALA), KOALA), mulmod(a[3], b[1], KOALA), KOALA);
        uint256 hi1 = addmod(mulmod(a[2], b[3], KOALA), mulmod(a[3], b[2], KOALA), KOALA);
        uint256 hi2 = mulmod(a[3], b[3], KOALA);
        c[0] = addmod(mulmod(a[0], b[0], KOALA), mulmod(3, hi0, KOALA), KOALA);
        c[1] = addmod(addmod(mulmod(a[0], b[1], KOALA), mulmod(a[1], b[0], KOALA), KOALA), mulmod(3, hi1, KOALA), KOALA);
        c[2] = addmod(addmod(addmod(mulmod(a[0], b[2], KOALA), mulmod(a[1], b[1], KOALA), KOALA), mulmod(a[2], b[0], KOALA), KOALA), mulmod(3, hi2, KOALA), KOALA);
        c[3] = addmod(addmod(addmod(mulmod(a[0], b[3], KOALA), mulmod(a[1], b[2], KOALA), KOALA), mulmod(a[2], b[1], KOALA), KOALA), mulmod(a[3], b[0], KOALA), KOALA);
    }

    function ext5Mul(uint256[5] calldata a, uint256[5] calldata b) external pure returns (uint256[5] memory c) {
        uint256 d5 = addmod(addmod(addmod(mulmod(a[1], b[4], KOALA), mulmod(a[2], b[3], KOALA), KOALA), mulmod(a[3], b[2], KOALA), KOALA), mulmod(a[4], b[1], KOALA), KOALA);
        uint256 d6 = addmod(addmod(mulmod(a[2], b[4], KOALA), mulmod(a[3], b[3], KOALA), KOALA), mulmod(a[4], b[2], KOALA), KOALA);
        uint256 d7 = addmod(mulmod(a[3], b[4], KOALA), mulmod(a[4], b[3], KOALA), KOALA);
        uint256 d8 = mulmod(a[4], b[4], KOALA);
        c[0] = addmod(addmod(mulmod(a[0], b[0], KOALA), d5, KOALA), KOALA - d8, KOALA);
        c[1] = addmod(addmod(mulmod(a[0], b[1], KOALA), mulmod(a[1], b[0], KOALA), KOALA), d6, KOALA);
        c[2] = addmod(addmod(addmod(addmod(addmod(mulmod(a[0], b[2], KOALA), mulmod(a[1], b[1], KOALA), KOALA), mulmod(a[2], b[0], KOALA), KOALA), KOALA - d5, KOALA), d7, KOALA), d8, KOALA);
        c[3] = addmod(addmod(addmod(addmod(addmod(mulmod(a[0], b[3], KOALA), mulmod(a[1], b[2], KOALA), KOALA), mulmod(a[2], b[1], KOALA), KOALA), mulmod(a[3], b[0], KOALA), KOALA), KOALA - d6, KOALA), d8, KOALA);
        c[4] = addmod(addmod(addmod(addmod(addmod(mulmod(a[0], b[4], KOALA), mulmod(a[1], b[3], KOALA), KOALA), mulmod(a[2], b[2], KOALA), KOALA), mulmod(a[3], b[1], KOALA), KOALA), mulmod(a[4], b[0], KOALA), KOALA), KOALA - d7, KOALA);
    }
}

/// The same with the reduction put off, as a verifier written by hand does
/// it: coefficients below 2^31 are multiplied and added as plain words and
/// each result reduced once. The arguments must be below the modulus.
contract KoalaLazy {
    function ext4Mul(uint256[4] calldata a, uint256[4] calldata b) external pure returns (uint256[4] memory c) {
        unchecked {
            c[0] = (a[0] * b[0] + 3 * (a[1] * b[3] + a[2] * b[2] + a[3] * b[1])) % KOALA;
            c[1] = (a[0] * b[1] + a[1] * b[0] + 3 * (a[2] * b[3] + a[3] * b[2])) % KOALA;
            c[2] = (a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + 3 * (a[3] * b[3])) % KOALA;
            c[3] = (a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0]) % KOALA;
        }
    }

    function ext5Mul(uint256[5] calldata a, uint256[5] calldata b) external pure returns (uint256[5] memory c) {
        unchecked {
            uint256 d5 = a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1];
            uint256 d6 = a[2] * b[4] + a[3] * b[3] + a[4] * b[2];
            uint256 d7 = a[3] * b[4] + a[4] * b[3];
            uint256 d8 = a[4] * b[4];
            // What is subtracted is at most 4 p^2: so much is added first.
            uint256 lift = 4 * KOALA * KOALA;
            c[0] = (a[0] * b[0] + d5 + lift - d8) % KOALA;
            c[1] = (a[0] * b[1] + a[1] * b[0] + d6) % KOALA;
            c[2] = (a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + d7 + d8 + lift - d5) % KOALA;
            c[3] = (a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0] + d8 + lift - d6) % KOALA;
            c[4] = (a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0] + lift - d7) % KOALA;
        }
    }
}
