// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract MerkleTest is Beside {
    string constant MEMORY = "verify(bytes32[],bytes32,bytes32)";
    string constant CALLDATA = "verifyCalldata(bytes32[],bytes32,bytes32)";

    function setUp() public {
        install("merkle", "Merkle");
    }

    function proof(uint256 seed, uint256 n) private pure returns (bytes32[] memory path) {
        path = new bytes32[](n);
        for (uint256 i = 0; i < n; i++) {
            path[i] = keccak256(abi.encode(seed, i));
        }
    }

    function root(bytes32[] memory path, bytes32 leaf) private pure returns (bytes32 node) {
        node = leaf;
        for (uint256 i = 0; i < path.length; i++) {
            node = node < path[i] ? keccak256(abi.encode(node, path[i])) : keccak256(abi.encode(path[i], node));
        }
    }

    function answers(bytes memory args, bool wanted) private view {
        (bool ok, bytes memory out) = same(MEMORY, args);
        require(ok && abi.decode(out, (bool)) == wanted, "verify");
        (ok, out) = same(CALLDATA, args);
        require(ok && abi.decode(out, (bool)) == wanted, "verifyCalldata");
    }

    function testFuzz_verify(uint256 seed, bytes32 leaf, uint8 size, uint8 at, uint256 flip) public view {
        bytes32[] memory path = proof(seed, size % 40);
        bytes32 top = root(path, leaf);
        answers(abi.encode(path, top, leaf), true);
        if (flip == 0) return;
        answers(abi.encode(path, top ^ bytes32(flip), leaf), false);
        answers(abi.encode(path, top, leaf ^ bytes32(flip)), false);
        if (path.length == 0) return;
        path[at % path.length] ^= bytes32(flip);
        answers(abi.encode(path, top, leaf), false);
    }

    /// Siblings that are equal, zero or the greatest word.
    function test_edges() public view {
        bytes32[5] memory words = [bytes32(0), bytes32(uint256(1)), bytes32(uint256(1) << 255), bytes32(MAX - 1), bytes32(MAX)];
        for (uint256 i = 0; i < 5; i++) {
            for (uint256 j = 0; j < 5; j++) {
                bytes32[] memory path = new bytes32[](2);
                (path[0], path[1]) = (words[j], words[i]);
                answers(abi.encode(path, root(path, words[i]), words[i]), true);
            }
            answers(abi.encode(new bytes32[](0), words[i], words[i]), true);
        }
    }

    /// Offsets and lengths that no encoder writes. Tarn's decoder refuses an
    /// offset that is no multiple of 32 or points into the head, with no data,
    /// and solc's takes it. Everything else ends the same way.
    function encoded(uint256 offset, uint256 length, bytes32 a, bytes32 b, bytes32 c) private view {
        bytes memory args = abi.encode(offset, a, b, length, c);
        if (offset % 32 == 0 && offset >= 96) {
            same(CALLDATA, args);
        } else {
            (bool ok, bytes memory out) = TARN.staticcall(data(CALLDATA, args));
            require(!ok && out.length == 0, "an offset that is not canonical");
        }
        // solc copies the array for `verify` and panics where a length is too
        // large for its memory. Tarn reverts there with no data.
        (bool taken,) = TARN.staticcall(data(MEMORY, args));
        (bool wanted,) = original(2).staticcall(data(MEMORY, args));
        require(!taken || wanted, "only Tarn takes it");
        require(taken || !wanted || offset % 32 != 0 || offset < 96, "only solc takes it");
    }

    function testFuzz_encoding(uint256 offset, uint256 length, bytes32 a, bytes32 b, bytes32 c) public view {
        encoded(offset, length, a, b, c);
        encoded(offset % 256, length % 4, a, b, c);
        encoded(offset % 8 * 32, length % 4, a, b, c);
        encoded(96, length % 4, a, b, c);
        encoded(96, sized(length), a, b, c);
        encoded(sized(offset), 0, a, b, c);
        encoded(sized(offset) >> 5 << 5, 0, a, b, c);
    }

    function test_malformed() public {
        malformed(CALLDATA, abi.encode(proof(1, 2), bytes32(0), bytes32(0)));
    }

    function test_gas() public {
        head();
        uint256[7] memory sizes = [uint256(0), 1, 2, 3, 4, 10, 32];
        for (uint256 k = 0; k < 2; k++) {
            for (uint256 i = 0; i < 7; i++) {
                bytes32[] memory path = proof(7, sizes[i]);
                bytes32 leaf = keccak256("leaf");
                row(
                    string.concat(k == 0 ? "verify, " : "verifyCalldata, ", vm.toString(sizes[i]), sizes[i] == 1 ? " level" : " levels"),
                    k == 0 ? MEMORY : CALLDATA,
                    abi.encode(path, root(path, leaf), leaf)
                );
            }
        }
    }
}
