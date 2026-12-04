// SPDX-License-Identifier: MIT
// The statements inside `assembly` in `Theirs` are those of LeanSphincsLayeredAsm.sol
// (github.com/partylikeits1983/leanSPHINCS at 8c06e0d, MIT, Copyright (c) 2026 Nicolas Consigny),
// each piece behind a function of its own so that it can be called and measured alone.
pragma solidity ^0.8.28;

/// The verifier's levels of a tree, written out with the level a literal as it writes them, and
/// its chain 4k + 0 for a count of steps.
contract Theirs {
    function climb8(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur, bytes calldata path) external pure returns (bytes32) {
        assembly {
            let P := shr(64, pkSeed)
            mstore(0x20, treeWord)
            let pathPtr := path.offset
            let nodeAdrs := or(P, 3)
                {
                    let p := add(0x28, shl(4, and(shr(0, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 0), 0x10)
                    let j := shr(1, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 1))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(1, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 16), 0x10)
                    let j := shr(2, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 2))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(2, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 32), 0x10)
                    let j := shr(3, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 3))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(3, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 48), 0x10)
                    let j := shr(4, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 4))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(4, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 64), 0x10)
                    let j := shr(5, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 5))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(5, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 80), 0x10)
                    let j := shr(6, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 6))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(6, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 96), 0x10)
                    let j := shr(7, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 7))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(7, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 112), 0x10)
                    let j := shr(8, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 8))))
                    cur := keccak256(0x08, 0x40)
                }
            mstore(0x00, and(cur, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000))
            return(0x00, 0x20)
        }
    }

    function climb4(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur, bytes calldata path) external pure returns (bytes32) {
        assembly {
            let P := shr(64, pkSeed)
            mstore(0x20, treeWord)
            let pathPtr := path.offset
            let nodeAdrs := or(P, 3)
                {
                    let p := add(0x28, shl(4, and(shr(0, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 0), 0x10)
                    let j := shr(1, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 1))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(1, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 16), 0x10)
                    let j := shr(2, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 2))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(2, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 32), 0x10)
                    let j := shr(3, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 3))))
                    cur := keccak256(0x08, 0x40)
                }
                {
                    let p := add(0x28, shl(4, and(shr(3, leaf), 1)))
                    mstore(p, cur)
                    calldatacopy(xor(p, 0x10), add(pathPtr, 48), 0x10)
                    let j := shr(4, leaf)
                    mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, 4))))
                    cur := keccak256(0x08, 0x40)
                }
            mstore(0x00, and(cur, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000))
            return(0x00, 0x20)
        }
    }

    /// `a` is the prefix word of the chain at step 0; `n` the steps it has left.
    function chain(uint256 a, bytes32 sigma, uint256 n) external pure returns (bytes32) {
        assembly {
            mstore(0x20, 0)
            let val := sigma
            switch n
            case 0 {} // x = 3: end = σ
            case 1 {
                mstore(0x00, or(a, 0x40)) // step 2 → 3
                mstore(0x28, val)
                val := keccak256(0x08, 0x30)
            }
            case 2 {
                mstore(0x00, or(a, 0x20)) // step 1 → 2
                mstore(0x28, val)
                val := keccak256(0x08, 0x30)
                mstore8(0x1F, 0x41) // step 2 → 3
                mstore(0x28, val)
                val := keccak256(0x08, 0x30)
            }
            default {
                mstore(0x00, a) // step 0 → 1
                mstore(0x28, val)
                val := keccak256(0x08, 0x30)
                mstore8(0x1F, 0x21) // step 1 → 2
                mstore(0x28, val)
                val := keccak256(0x08, 0x30)
                mstore8(0x1F, 0x41) // step 2 → 3
                mstore(0x28, val)
                val := keccak256(0x08, 0x30)
            }
            mstore(0x00, val)
            return(0x00, 0x20)
        }
    }
}

/// The verifier's level of a tree with the level a variable, for a height that is given.
contract Looped {
    function climb(bytes32 pkSeed, bytes32 treeWord, uint256 leaf, bytes32 cur, uint256 height, bytes calldata path)
        external
        pure
        returns (bytes32)
    {
        assembly {
            let P := shr(64, pkSeed)
            mstore(0x20, treeWord)
            let pathPtr := path.offset
            let nodeAdrs := or(P, 3)
            for { let l := 0 } lt(l, height) { l := add(l, 1) } {
                let p := add(0x28, shl(4, and(shr(l, leaf), 1)))
                mstore(p, cur)
                calldatacopy(xor(p, 0x10), add(pathPtr, shl(4, l)), 0x10)
                let j := shr(add(l, 1), leaf)
                mstore(0x00, or(nodeAdrs, or(or(shl(56, and(j, 0xFF)), shl(48, shr(8, j))), shl(24, add(l, 1)))))
                cur := keccak256(0x08, 0x40)
            }
            mstore(0x00, and(cur, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000))
            return(0x00, 0x20)
        }
    }
}

/// The chain as `Pieces.lean` has it, on whole words: what the kernel is run against. Not the
/// scheme's chain, whose hash takes 48 bytes.
contract Aligned {
    function chain(bytes32 adrs, bytes32 sigma, uint256 h, uint256 shift) external pure returns (bytes32 value) {
        bytes32 high = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000;
        uint256 digit = shift < 256 ? (h >> shift) & 3 : 0;
        value = sigma & high;
        for (uint256 step = digit; step < 3; step++) {
            value = keccak256(abi.encodePacked(adrs | bytes32(step << 69), value)) & high;
        }
    }
}
