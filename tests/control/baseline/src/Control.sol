// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

// BN254 scalar field modulus.
uint256 constant PRIME = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

/// What the `rounds` kernel computes, written in Solidity.
contract Rounds {
    // Sixteen constants: the byte i + 1, thirty-two times.
    bytes constant TABLE =
        hex"0101010101010101010101010101010101010101010101010101010101010101"
        hex"0202020202020202020202020202020202020202020202020202020202020202"
        hex"0303030303030303030303030303030303030303030303030303030303030303"
        hex"0404040404040404040404040404040404040404040404040404040404040404"
        hex"0505050505050505050505050505050505050505050505050505050505050505"
        hex"0606060606060606060606060606060606060606060606060606060606060606"
        hex"0707070707070707070707070707070707070707070707070707070707070707"
        hex"0808080808080808080808080808080808080808080808080808080808080808"
        hex"0909090909090909090909090909090909090909090909090909090909090909"
        hex"0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a"
        hex"0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"
        hex"0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c"
        hex"0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d"
        hex"0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e"
        hex"0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f"
        hex"1010101010101010101010101010101010101010101010101010101010101010";

    function rounds(uint256 x, uint256 n) external pure returns (uint256) {
        require(n < 17);
        bytes memory table = TABLE;
        x %= PRIME;
        for (uint256 r = n; r > 0; --r) {
            // Entry r - 1: the word r words past the length.
            uint256 c;
            assembly ("memory-safe") {
                c := mload(add(table, shl(5, r)))
            }
            uint256 y = addmod(x, c, PRIME);
            uint256 y2 = mulmod(y, y, PRIME);
            x = mulmod(mulmod(y2, y2, PRIME), y, PRIME);
        }
        return x;
    }
}

uint256 constant GOLDILOCKS = 0xffffffff00000001;

/// What the `goldRounds` kernel computes, written in Solidity: arithmetic
/// modulo the Goldilocks prime. The last constant is above it.
contract GoldRounds {
    bytes constant TABLE =
        hex"000000000000000000000000000000000000000000000000b585f766f2144405"
        hex"0000000000000000000000000000000000000000000000007746a55f43921ad7"
        hex"000000000000000000000000000000000000000000000000b2fb0d31cee799b4"
        hex"0000000000000000000000000000000000000000000000000f6760a4803427d7"
        hex"000000000000000000000000000000000000000000000000e10d666650f4e012"
        hex"0000000000000000000000000000000000000000000000008cae14cb07d09bf1"
        hex"000000000000000000000000000000000000000000000000d438539c95f63e9f"
        hex"000000000000000000000000000000000000000000000000ffffffff00000005";

    function goldRounds(uint256 x, uint256 n) external pure returns (uint256) {
        require(n < 9);
        bytes memory table = TABLE;
        x %= GOLDILOCKS;
        for (uint256 r = n; r > 0; --r) {
            // Entry r - 1: the word r words past the length.
            uint256 c;
            assembly ("memory-safe") {
                c := mload(add(table, shl(5, r)))
            }
            uint256 y = addmod(x, c, GOLDILOCKS);
            uint256 y2 = mulmod(y, y, GOLDILOCKS);
            uint256 y4 = mulmod(y2, y2, GOLDILOCKS);
            x = mulmod(mulmod(y4, y2, GOLDILOCKS), y, GOLDILOCKS);
        }
        return x;
    }
}

/// `x ^ n + (x + 1) ^ n` modulo the prime: one function, called twice.
contract TwoPowers {
    function power(uint256 x, uint256 n) internal pure returns (uint256 r) {
        r = 1;
        for (uint256 i = 0; i < n; ++i) {
            r = mulmod(r, x, PRIME);
        }
    }

    function twoPowers(uint256 x, uint256 n) external pure returns (uint256) {
        return addmod(power(x, n), power(addmod(x, 1, PRIME), n), PRIME);
    }
}

/// From `x`, `m` times `acc := acc ^ n + x ^ n` modulo the prime: a loop
/// that calls a function, which calls the function that holds a loop.
contract Tower {
    function power(uint256 x, uint256 n) internal pure returns (uint256 r) {
        r = 1;
        for (uint256 i = 0; i < n; ++i) {
            r = mulmod(r, x, PRIME);
        }
    }

    function both(uint256 a, uint256 x, uint256 n) internal pure returns (uint256) {
        return addmod(power(a, n), power(x, n), PRIME);
    }

    function tower(uint256 x, uint256 n, uint256 m) external pure returns (uint256 acc) {
        acc = x % PRIME;
        for (uint256 i = 0; i < m; ++i) {
            acc = both(acc, x, n);
        }
    }
}

/// `picked(c, x) + picked(d, x)` modulo the prime, where `picked` is `x * x`
/// if `c` is not zero and `x + x` if it is: a function that branches,
/// called twice.
contract TwoPicks {
    function picked(uint256 c, uint256 x) internal pure returns (uint256) {
        return c % PRIME != 0 ? mulmod(x, x, PRIME) : addmod(x, x, PRIME);
    }

    function twoPicks(uint256 c, uint256 d, uint256 x) external pure returns (uint256) {
        return addmod(picked(c, x), picked(d, x), PRIME);
    }
}

/// `wayOf(n, x) + wayOf(k, x)` in words, where `wayOf` is `x + 1`, `3 * x`,
/// `x ^ 5` or `~x` as `n` is 0, 1, 2 or any other word: a function with a
/// chain of tests of one word, called twice.
contract TwoWays {
    function wayOf(uint256 n, uint256 x) internal pure returns (uint256) {
        unchecked {
            if (n == 0) return x + 1;
            if (n == 1) return x * 3;
            if (n == 2) return x ^ 5;
            return ~x;
        }
    }

    function twoWays(uint256 n, uint256 k, uint256 x) external pure returns (uint256) {
        unchecked {
            return wayOf(n, x) + wayOf(k, x);
        }
    }
}

/// Seven more than `x`, `3 * x`, `x ^ 5` or `~x` as `n` is 0, 1, 2 or any
/// other word: a chain of tests of one word whose first side computes
/// nothing.
contract SkipWay {
    function skipWay(uint256 n, uint256 x) external pure returns (uint256) {
        unchecked {
            if (n == 0) return 7 + x;
            if (n == 1) return 7 + x * 3;
            if (n == 2) return 7 + (x ^ 5);
            return 7 + ~x;
        }
    }
}

/// From `x`, `n` times `y := keccak256(y, c)` with the turn's constant from
/// the table of `Rounds`: a loop that reads a table and calls a function
/// that writes memory.
contract HashRounds {
    bytes constant TABLE =
        hex"0101010101010101010101010101010101010101010101010101010101010101"
        hex"0202020202020202020202020202020202020202020202020202020202020202"
        hex"0303030303030303030303030303030303030303030303030303030303030303"
        hex"0404040404040404040404040404040404040404040404040404040404040404"
        hex"0505050505050505050505050505050505050505050505050505050505050505"
        hex"0606060606060606060606060606060606060606060606060606060606060606"
        hex"0707070707070707070707070707070707070707070707070707070707070707"
        hex"0808080808080808080808080808080808080808080808080808080808080808"
        hex"0909090909090909090909090909090909090909090909090909090909090909"
        hex"0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a"
        hex"0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"
        hex"0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c"
        hex"0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d"
        hex"0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e"
        hex"0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f"
        hex"1010101010101010101010101010101010101010101010101010101010101010";

    function hashed(uint256 a, uint256 b) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(a, b)));
    }

    function hashRounds(uint256 x, uint256 n) external pure returns (uint256 y) {
        require(n < 17);
        bytes memory table = TABLE;
        y = x;
        for (uint256 r = n; r > 0; --r) {
            uint256 c;
            assembly ("memory-safe") {
                c := mload(add(table, shl(5, r)))
            }
            y = hashed(y, c);
        }
    }
}

/// `keccak256(keccak256(a, b), b)`.
contract TwoHashes {
    function twoHashes(uint256 a, uint256 b) external pure returns (uint256) {
        return uint256(keccak256(abi.encode(keccak256(abi.encode(a, b)), b)));
    }
}

/// The sum and the difference of two words, twice, in one hash of 92
/// bytes: 24 of `a`, the first 16 of each of the four, and the first 4 of
/// `c`.
contract LandThen {
    function landed(uint256 a, uint256 b, uint256 c) internal pure returns (uint256) {
        unchecked {
            return uint256(
                keccak256(
                    abi.encodePacked(
                        bytes24(uint192(a)),
                        bytes16(bytes32(a + b)),
                        bytes16(bytes32(a - b)),
                        bytes16(bytes32(b + c)),
                        bytes16(bytes32(b - c)),
                        bytes4(bytes32(c))
                    )
                )
            );
        }
    }

    function landThen(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        return landed(a, b, c);
    }

    /// That hash twice, the second with `a` and `c` exchanged.
    function landIn(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        return landed(a, b, c) ^ landed(c, b, a);
    }
}

/// The complements of two words, each hashed with the other word as often
/// as two bits of `n` say, three times at most, and the same once more by
/// the next four bits with the words exchanged, in one hash of 88 bytes:
/// 24 of `a` and the first 16 of each of the four.
contract LandWays {
    function mixedBy(uint256 y, uint256 x, uint256 n) internal pure returns (uint256) {
        for (uint256 i = 0; i < n; i++) {
            x = uint256(keccak256(abi.encodePacked(bytes16(bytes32(y)), bytes16(bytes32(x)))));
        }
        return x;
    }

    function landWays(uint256 n, uint256 a, uint256 b) external pure returns (uint256) {
        uint256 m = n >> 4;
        return uint256(
            keccak256(
                abi.encodePacked(
                    bytes24(uint192(a)),
                    bytes16(bytes32(mixedBy(b, ~a, n & 3))),
                    bytes16(bytes32(mixedBy(a, ~b, (n >> 2) & 3))),
                    bytes16(bytes32(mixedBy(a, ~b, m & 3))),
                    bytes16(bytes32(mixedBy(b, ~a, (m >> 2) & 3)))
                )
            )
        );
    }
}

/// By the low bit of `t`: `a / b` where the rest of `t` is not zero and
/// `a + b` where it is, or `b / a`. It reverts with no data where the
/// quotient it takes has a divisor of zero.
contract PickPair {
    function pickPair(uint256 t, uint256 a, uint256 b) external pure returns (uint256) {
        unchecked {
            if (t & 1 != 0) {
                if (t >> 1 == 0) return a + b;
                require(b != 0);
                return a / b;
            }
            require(a != 0);
            return b / a;
        }
    }
}

/// By the low bit of `t`: `a + 1`, `a / b` and `b - 1`, or `3 a`, `b / a`
/// and `b ^ a`; and whether both quotients have a divisor. A quotient by
/// zero is zero, as DIV gives it.
contract PickApart {
    function pickApart(uint256 t, uint256 a, uint256 b) external pure returns (uint256 x, uint256 y, uint256 z, bool both) {
        unchecked {
            both = a != 0 && b != 0;
            if (t & 1 != 0) {
                x = a + 1;
                y = b == 0 ? 0 : a / b;
                z = b - 1;
            } else {
                x = a * 3;
                y = a == 0 ? 0 : b / a;
                z = b ^ a;
            }
        }
    }
}

/// `blend` of its own result and `b`, where `blend(a, b)` is the square of
/// `13 (3 a + 5 b) + 17 (7 a + 11 b)` modulo the prime.
contract BlendTwice {
    function blend(uint256 a, uint256 b) internal pure returns (uint256) {
        uint256 x = addmod(mulmod(3, a, PRIME), mulmod(5, b, PRIME), PRIME);
        uint256 y = addmod(mulmod(7, a, PRIME), mulmod(11, b, PRIME), PRIME);
        uint256 z = addmod(mulmod(13, x, PRIME), mulmod(17, y, PRIME), PRIME);
        return mulmod(z, z, PRIME);
    }

    function blendTwice(uint256 a, uint256 b) external pure returns (uint256) {
        return blend(blend(a, b), b);
    }
}

/// The eighteen words of nine calls of `twoOf`, as the digits of a number in
/// base 3, the first made the highest: all modulo 2^256.
contract LateSum {
    function twoOf(uint256 x, uint256 k) internal pure returns (uint256, uint256) {
        unchecked {
            return (x ^ k, x + k);
        }
    }

    function lateSum(uint256 x) external pure returns (uint256 s) {
        unchecked {
            for (uint256 k = 1; k <= 9; k++) {
                (uint256 a, uint256 b) = twoOf(x, k);
                s = (s * 3 + a) * 3 + b;
            }
        }
    }
}

/// `(a / b + 1) / b`, each quotient by a function that requires its
/// divisor not to be zero: it reverts with no data where `b` is zero.
contract AskTwice {
    function checkedDiv(uint256 a, uint256 b) internal pure returns (uint256) {
        require(b > 0);
        return a / b;
    }

    function askTwice(uint256 a, uint256 b) external pure returns (uint256) {
        unchecked {
            return checkedDiv(checkedDiv(a, b) + 1, b);
        }
    }
}

/// Where `a < b`, `b / a` by a function that requires its divisor, which
/// reverts with no data; else `a - b`, which reverts with an error where
/// it is 1000 or more.
contract SideAsk {
    error TooBig();

    function checkedDiv(uint256 a, uint256 b) internal pure returns (uint256) {
        require(b > 0);
        return a / b;
    }

    function sideAsk(uint256 a, uint256 b) external pure returns (uint256) {
        unchecked {
            if (a < b) return checkedDiv(b, a);
            uint256 d = a - b;
            if (d >= 1000) revert TooBig();
            return d;
        }
    }
}

/// `x` where `c` is not zero, else `y`: a branch on an argument as it is.
contract PickWord {
    function pickWord(uint256 c, uint256 x, uint256 y) external pure returns (uint256) {
        return c != 0 ? x : y;
    }
}

/// For each of the low 18 bits of `x` that is set, `a` grows by the bit's
/// place and `b` is tripled: 18 tests that each choose two values.
contract BitPairs {
    function bitPairs(uint256 x) external pure returns (uint256 a, uint256 b) {
        unchecked {
            a = x;
            b = 1;
            for (uint256 i = 0; i < 18; ++i) {
                if (x & (1 << i) != 0) {
                    a += i + 1;
                    b *= 3;
                }
            }
        }
    }
}
