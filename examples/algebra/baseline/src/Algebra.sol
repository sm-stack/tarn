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
