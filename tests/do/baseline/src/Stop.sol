// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

/// What the `sumUntil` kernel computes, written in Solidity.
contract SumUntil {
    error TooBig();

    function sumUntil(uint256[] calldata xs, uint256 limit) external pure returns (uint256 acc) {
        for (uint256 i = 0; i < xs.length; ++i) {
            uint256 x = xs[i];
            if (x == 0) break;
            if (x > limit) revert TooBig();
            unchecked {
                acc += x;
            }
        }
    }
}

/// What the `firstOver` kernel computes, written in Solidity.
contract FirstOver {
    function firstOver(uint256[] calldata xs, uint256 limit) external pure returns (uint256 n) {
        for (uint256 i = 0; i < xs.length; ++i) {
            if (xs[i] > limit) break;
            unchecked {
                ++n;
            }
        }
    }
}

/// What the `mixUntil` kernel computes, written in Solidity.
contract MixUntil {
    function mixUntil(uint256[] calldata xs, uint256 salt) external pure returns (uint256 acc) {
        for (uint256 i = 0; i < xs.length; ++i) {
            uint256 x = xs[i];
            if (x == 0) break;
            unchecked {
                acc = acc * 3 + uint256(keccak256(abi.encode(salt, x)));
            }
        }
    }
}

/// What the `largest` kernel computes, written in Solidity.
contract Largest {
    function largest(uint256[] calldata xs, uint256 floor) external pure returns (uint256 m) {
        m = floor;
        for (uint256 i = 0; i < xs.length; ++i) {
            uint256 x = xs[i];
            if (x > m) m = x;
        }
    }
}

/// What the `sumOdd` kernel computes, written in Solidity.
contract SumOdd {
    error TooBig();

    function sumOdd(uint256[] calldata xs, uint256 limit) external pure returns (uint256 acc) {
        for (uint256 i = 0; i < xs.length; ++i) {
            uint256 x = xs[i];
            if (x == 0) break;
            if (x & 1 != 0) {
                if (x > limit) revert TooBig();
                unchecked {
                    acc += x;
                }
            }
        }
    }
}
