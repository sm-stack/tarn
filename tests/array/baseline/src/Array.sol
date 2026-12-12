// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// The baselines of `tests/array`, written here from the Lean functions of
// `formal/Arr/Functions.lean`, statement by statement: the call's array is
// copied to memory where the function copies it, and nothing is marked
// `unchecked` or written in assembly.

uint256 constant P = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

contract SortUnique {
    /// Sorted, each word kept once: how many, and their hash.
    function sortUnique(uint256[] calldata xs) external pure returns (uint256, bytes32) {
        uint256 n = xs.length;
        uint256[] memory raw = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            raw[i] = xs[i];
        }
        for (uint256 i = 1; i < n; i++) {
            uint256 key = raw[i];
            uint256 j = i;
            while (j > 0 && raw[j - 1] > key) {
                raw[j] = raw[j - 1];
                j--;
            }
            raw[j] = key;
        }
        uint256 nUnique = 0;
        for (uint256 i = 0; i < n; i++) {
            if (i == 0 || raw[i] != raw[i - 1]) {
                nUnique++;
            }
        }
        uint256[] memory pos = new uint256[](nUnique);
        uint256 u = 0;
        for (uint256 i = 0; i < n; i++) {
            if (i == 0 || raw[i] != raw[i - 1]) {
                pos[u] = raw[i];
                u++;
            }
        }
        return (nUnique, keccak256(abi.encodePacked(pos)));
    }
}

contract Layer {
    /// The hash of each two words, and the hash of those: how many, and it.
    function layer(bytes32[] calldata xs) external pure returns (uint256, bytes32) {
        uint256 n = xs.length;
        bytes32[] memory hs = new bytes32[](n);
        for (uint256 i = 0; i < n; i++) {
            hs[i] = xs[i];
        }
        uint256 m = n / 2;
        bytes32[] memory out = new bytes32[](m);
        for (uint256 i = 0; i < m; i++) {
            out[i] = keccak256(abi.encodePacked(hs[2 * i], hs[2 * i + 1]));
        }
        return (m, keccak256(abi.encodePacked(out)));
    }
}

contract BatchInv {
    /// `x` to the power `e` modulo `P`, by the bits of `e`.
    function powP(uint256 x, uint256 e) internal pure returns (uint256 acc) {
        uint256 b = x;
        acc = 1;
        for (uint256 i = 0; i < 254; i++) {
            if (e % 2 == 1) {
                acc = mulmod(acc, b, P);
            }
            b = mulmod(b, b, P);
            e = e / 2;
        }
    }

    /// The inverse modulo `P` of each word, by one power: the hash of them.
    function batchInv(uint256[] calldata xs) external pure returns (bytes32) {
        uint256 n = xs.length;
        uint256[] memory pre = new uint256[](n);
        uint256 acc = 1;
        for (uint256 i = 0; i < n; i++) {
            pre[i] = acc;
            acc = mulmod(acc, xs[i], P);
        }
        uint256 inv = powP(acc, P - 2);
        for (uint256 k = 0; k < n; k++) {
            uint256 i = n - 1 - k;
            pre[i] = mulmod(inv, pre[i], P);
            inv = mulmod(inv, xs[i], P);
        }
        return keccak256(abi.encodePacked(pre));
    }
}

contract RunMax {
    /// The largest word so far in the place of each word below it, up to
    /// the first zero: how many words before it, the largest, and the hash
    /// of them all.
    function runMax(uint256[] calldata xs) external pure returns (uint256, uint256, bytes32) {
        uint256 n = xs.length;
        uint256[] memory a = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            a[i] = xs[i];
        }
        uint256 best = 0;
        uint256 seen = 0;
        for (uint256 i = 0; i < n; i++) {
            if (a[i] == 0) {
                break;
            }
            if (a[i] < best) {
                a[i] = best;
            } else {
                best = a[i];
            }
            seen++;
        }
        return (seen, best, keccak256(abi.encodePacked(a)));
    }
}

contract PackRuns {
    error UnpairedZero();

    /// Pack each pair of equal samples together. Singletons must be nonzero.
    function packRuns(uint256[] calldata xs) external pure returns (uint256, bytes32, bytes32) {
        uint256 n = xs.length;
        if (n >= 2 ** 32) revert();
        uint256[] memory samples = xs;
        uint256[] memory widths = new uint256[](n);
        uint256 used = 0;
        uint256 i = 0;
        while (i < n) {
            uint256 x = samples[i];
            bytes32 digest;
            uint256 width;
            if (i + 1 < n && samples[i + 1] == x) {
                digest = keccak256(abi.encodePacked(x, x));
                width = 2;
                i += 2;
            } else {
                if (x == 0) revert UnpairedZero();
                digest = keccak256(abi.encodePacked(x));
                width = 1;
                i++;
            }
            samples[used] = uint256(digest);
            widths[used] = width;
            used++;
        }
        return (used, keccak256(abi.encodePacked(samples)), keccak256(abi.encodePacked(widths)));
    }
}

contract Window {
    function window(uint256[4] calldata xs) external pure returns (bytes32, uint256, uint256) {
        uint256[4] memory samples = xs;
        uint256 packed = (samples[0] & 65535) | ((samples[3] & 65535) << 16);
        uint256 upper = (packed >> 16) & 65535;
        return (keccak256(abi.encodePacked(samples)), packed, addmod(upper % 257, samples[1], 257));
    }
}
