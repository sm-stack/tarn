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
