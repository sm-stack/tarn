// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

// BN254 scalar field modulus.
uint256 constant PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

/// What the `pick` kernel computes, written in Solidity.
contract Pick {
    function pick(uint256 c, uint256 x) external pure returns (uint256) {
        return c % PRIME != 0 ? mulmod(x, x, PRIME) : addmod(x, x, PRIME);
    }
}

/// What the `pow` kernel computes, written in Solidity.
contract Pow {
    function pow(uint256 x, uint256 n) external pure returns (uint256 r) {
        r = 1;
        for (uint256 i = 0; i < n; ++i) {
            r = mulmod(r, x, PRIME);
        }
    }
}
