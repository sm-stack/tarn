// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

// BN254 scalar field modulus.
uint256 constant PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

/// What `sumChecked` computes, written in Solidity: the sum of an array of
/// words, within 2^256.
contract Sum {
    function sum(uint256[] calldata xs) external pure returns (uint256 total) {
        unchecked {
            for (uint256 i = 0; i < xs.length; ++i) {
                total += xs[i];
            }
        }
    }
}

/// What `hornerChecked` computes, written in Solidity: the polynomial with
/// these coefficients, lowest first, at `x`, modulo the field's order.
contract Horner {
    function horner(uint256 x, uint256[] calldata c) external pure returns (uint256 acc) {
        for (uint256 i = c.length; i > 0; --i) {
            acc = addmod(mulmod(acc, x, PRIME), c[i - 1], PRIME);
        }
    }
}

/// What `peek` computes, written in Solidity's assembly: a calldata word at
/// a computed offset, the length of the data and the value sent.
contract Peek {
    function peek(uint256 i) external payable returns (uint256 word, uint256 size, uint256 value) {
        assembly {
            word := calldataload(add(36, mul(i, 32)))
            size := calldatasize()
            value := callvalue()
        }
    }
}
