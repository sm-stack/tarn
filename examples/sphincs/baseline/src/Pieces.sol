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

/// The verifier's chains of a one-time signature and the hash of their ends: its `chainBlock`, and
/// the statements of its `layerRoot` that call it and hash, after the two stores its caller makes.
contract Leaf {
    function leaf(bytes32 h, bytes32 pkSeed, uint256 leafIndex, bytes32 treeWord, bytes calldata sig)
        external
        pure
        returns (bytes32)
    {
        assembly {
            function chainBlock(h_, chainAdrs, wots, off) {
                let nb := xor(byte(shr(6, off), h_), 0xFF)
                let ptr := add(wots, off) // σ_{4k}
                let slot := add(0x88, off) // end_{4k}
                // hi = i = 4k + r < 64 is one byte, at bits 24..31: shl(24, 4k) = shl(20, off).
                let a := or(chainAdrs, shl(20, off))
                {
                    // chain 4k + 0
                    let val := calldataload(ptr) // σ_i; unmasked, see MASKING
                    switch and(nb, 3)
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
                    mstore(slot, val)
                }
                {
                    // chain 4k + 1
                    let val := calldataload(add(ptr, 16)) // σ_i; unmasked, see MASKING
                    switch and(shr(2, nb), 3)
                    case 0 {} // x = 3: end = σ
                    case 1 {
                        mstore(0x00, or(or(a, shl(24, 1)), 0x40)) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    case 2 {
                        mstore(0x00, or(or(a, shl(24, 1)), 0x20)) // step 1 → 2
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x41) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    default {
                        mstore(0x00, or(a, shl(24, 1))) // step 0 → 1
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x21) // step 1 → 2
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x41) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    mstore(add(slot, 16), val)
                }
                {
                    // chain 4k + 2
                    let val := calldataload(add(ptr, 32)) // σ_i; unmasked, see MASKING
                    switch and(shr(4, nb), 3)
                    case 0 {} // x = 3: end = σ
                    case 1 {
                        mstore(0x00, or(or(a, shl(24, 2)), 0x40)) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    case 2 {
                        mstore(0x00, or(or(a, shl(24, 2)), 0x20)) // step 1 → 2
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x41) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    default {
                        mstore(0x00, or(a, shl(24, 2))) // step 0 → 1
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x21) // step 1 → 2
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x41) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    mstore(add(slot, 32), val)
                }
                {
                    // chain 4k + 3 (nb is one byte, so shr(6, nb) needs no mask)
                    let val := calldataload(add(ptr, 48)) // σ_i; unmasked, see MASKING
                    switch shr(6, nb)
                    case 0 {} // x = 3: end = σ
                    case 1 {
                        mstore(0x00, or(or(a, shl(24, 3)), 0x40)) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    case 2 {
                        mstore(0x00, or(or(a, shl(24, 3)), 0x20)) // step 1 → 2
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x41) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    default {
                        mstore(0x00, or(a, shl(24, 3))) // step 0 → 1
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x21) // step 1 → 2
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                        mstore8(0x1F, 0x41) // step 2 → 3
                        mstore(0x28, val)
                        val := keccak256(0x08, 0x30)
                    }
                    mstore(add(slot, 48), val)
                }
            }

            let P := shr(64, pkSeed)
            // What the verifier's caller stores before `layerRoot`: the layer's address bytes 8..15.
            mstore(0x20, treeWord)
            mstore(0x80, treeWord)
            let leafLo := or(shl(56, and(leafIndex, 0xFF)), shl(48, shr(8, leafIndex)))
            let chainAdrs := or(P, or(leafLo, 1)) // type CHAIN, step 0
            let wots := sig.offset
            chainBlock(h, chainAdrs, wots, 0)
            chainBlock(h, chainAdrs, wots, 64)
            chainBlock(h, chainAdrs, wots, 128)
            chainBlock(h, chainAdrs, wots, 192)
            chainBlock(h, chainAdrs, wots, 256)
            chainBlock(h, chainAdrs, wots, 320)
            chainBlock(h, chainAdrs, wots, 384)
            chainBlock(h, chainAdrs, wots, 448)
            chainBlock(h, chainAdrs, wots, 512)
            chainBlock(h, chainAdrs, wots, 576)
            chainBlock(h, chainAdrs, wots, 640)
            chainBlock(h, chainAdrs, wots, 704)
            chainBlock(h, chainAdrs, wots, 768)
            chainBlock(h, chainAdrs, wots, 832)
            chainBlock(h, chainAdrs, wots, 896)
            chainBlock(h, chainAdrs, wots, 960)
            mstore(0x60, or(P, or(leafLo, 2)))
            let cur := keccak256(0x68, 0x420)
            mstore(0x00, and(cur, 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000))
            return(0x00, 0x20)
        }
    }
}
