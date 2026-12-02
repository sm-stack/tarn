// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// What the `checked` kernel computes: Solidity's own arithmetic, with the
/// panics it adds.
contract Checked {
    function checked(uint256 a, uint256 b, uint256 c, uint256 d) external pure returns (uint256) {
        return (a * b + c) / d;
    }
}
