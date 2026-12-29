// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract HashTest is Beside {
    string constant ARRAY = "hash(bytes32[])";
    string constant EQ_WORD = "eq(bytes32,bytes)";
    string constant EQ_BYTES = "eq(bytes,bytes32)";

    function setUp() public {
        install("hash", "Hash");
    }

    /// `hash` of `n` words.
    function words(uint256 n) private pure returns (string memory name) {
        name = "hash(bytes32";
        for (uint256 i = 1; i < n; i++) {
            name = string.concat(name, ",bytes32");
        }
        name = string.concat(name, ")");
    }

    function some(uint256 seed, uint256 n) private pure returns (bytes32[] memory out) {
        out = new bytes32[](n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = keccak256(abi.encode(seed, i));
        }
    }

    function text(uint256 seed, uint256 n) private pure returns (bytes memory out) {
        out = new bytes(n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = bytes1(uint8(uint256(keccak256(abi.encode(seed, i / 32))) >> (i % 32 * 8)));
        }
    }

    function digest(string memory method, bytes memory args, bytes32 wanted) private view {
        (bool ok, bytes memory out) = same(method, args);
        require(ok && abi.decode(out, (bytes32)) == wanted, method);
    }

    /// 1 to 14 words. solc has no stack for 13 and 14 without the IR.
    function testFuzz_words(uint256 seed, bytes32 x) public {
        for (uint256 n = 1; n <= 14; n++) {
            first = n < 13 ? 0 : 2;
            bytes32[] memory xs = some(seed, n);
            xs[seed % n] = x;
            bytes memory args = abi.encodePacked(xs);
            digest(words(n), args, keccak256(args));
        }
        first = 0;
    }

    function testFuzz_array(uint256 seed, uint8 size) public view {
        bytes32[] memory xs = some(seed, size % 40);
        digest(ARRAY, abi.encode(xs), keccak256(abi.encodePacked(xs)));
    }

    function testFuzz_eq(bytes32 a, uint8 size, uint256 flip) public view {
        equal(a, abi.encode(a), true);
        equal(a, abi.encode(a ^ bytes32(flip)), flip == 0);
        // Another length is never equal, whatever the first word is.
        bytes memory other = bytes.concat(a, text(flip, size % 40));
        equal(a, other, other.length == 32);
        equal(a, text(flip, size % 32), false);
        equal(0, new bytes(size % 40), size % 40 == 32);
    }

    function equal(bytes32 a, bytes memory b, bool wanted) private view {
        (bool ok, bytes memory out) = same(EQ_WORD, abi.encode(a, b));
        require(ok && abi.decode(out, (bool)) == wanted, EQ_WORD);
        (ok, out) = same(EQ_BYTES, abi.encode(b, a));
        require(ok && abi.decode(out, (bool)) == wanted, EQ_BYTES);
    }

    /// The bytes from `start` to `end`, both cut to the length.
    function part(bytes memory b, uint256 start, uint256 end) private pure returns (bytes memory out) {
        if (end > b.length) end = b.length;
        if (start >= end) return "";
        out = new bytes(end - start);
        for (uint256 i = 0; i < out.length; i++) {
            out[i] = b[start + i];
        }
    }

    function slices(bytes memory b, uint256 start, uint256 end) private view {
        bytes32 wanted = keccak256(part(b, start, end));
        digest("hash(bytes,uint256,uint256)", abi.encode(b, start, end), wanted);
        digest("hashCalldata(bytes,uint256,uint256)", abi.encode(b, start, end), wanted);
        wanted = keccak256(part(b, start, MAX));
        digest("hash(bytes,uint256)", abi.encode(b, start), wanted);
        digest("hashCalldata(bytes,uint256)", abi.encode(b, start), wanted);
        digest("hash(bytes)", abi.encode(b), keccak256(b));
        digest("hashCalldata(bytes)", abi.encode(b), keccak256(b));
    }

    function testFuzz_slices(uint256 seed, uint8 size, uint256 start, uint256 end) public view {
        bytes memory b = text(seed, size % 130);
        slices(b, start % 140, end % 140);
        slices(b, start, end);
        slices(b, sized(start), sized(end));
    }

    function test_edges() public view {
        bytes memory b = text(3, 65);
        uint256[11] memory at = [uint256(0), 1, 31, 32, 33, 64, 65, 66, 2 ** 64, 2 ** 255, MAX];
        for (uint256 i = 0; i < 11; i++) {
            for (uint256 j = 0; j < 11; j++) {
                slices(b, at[i], at[j]);
                slices("", at[i], at[j]);
            }
        }
    }

    /// Offsets and lengths that no encoder writes: Tarn refuses some that solc
    /// takes, with no data, and gives no other answer.
    function testFuzz_encoding(uint256 offset, uint256 length, bytes32 a, bytes32 b) public view {
        encoded(offset, length, a, b);
        encoded(offset % 256, length % 96, a, b);
        encoded(offset % 8 * 32, length % 96, a, b);
        encoded(32, length % 96, a, b);
        encoded(32, sized(length), a, b);
    }

    function encoded(uint256 offset, uint256 length, bytes32 a, bytes32 b) private view {
        bytes memory args = abi.encode(offset, length, a, b);
        string[3] memory methods = ["hash(bytes)", "hashCalldata(bytes)", ARRAY];
        for (uint256 i = 0; i < 3; i++) {
            (bool taken, bytes memory out) = TARN.staticcall(data(methods[i], args));
            (bool wanted, bytes memory answer) = original(2).staticcall(data(methods[i], args));
            if (taken) {
                require(wanted && keccak256(out) == keccak256(answer), "only Tarn takes it");
            } else {
                require(out.length == 0, "an error of its own");
                require(offset % 32 != 0 || offset < 32 || length > 64 || !wanted, "only solc takes it");
            }
        }
    }

    function test_malformed() public {
        malformed(words(1), abi.encode(1));
        malformed(words(5), abi.encode(1, 2, 3, 4, 5));
        malformed(ARRAY, abi.encode(some(1, 2)));
        malformed(EQ_WORD, abi.encode(bytes32(MAX), abi.encode(MAX)));
        malformed("hashCalldata(bytes,uint256,uint256)", abi.encode(text(1, 32), 3, 9));
    }

    function test_gas() public {
        head();
        for (uint256 n = 1; n <= 14; n++) {
            first = n < 13 ? 0 : 2;
            row(string.concat("hash, ", vm.toString(n), n == 1 ? " word" : " words"), words(n), abi.encodePacked(some(1, n)));
        }
        first = 0;
        uint256[4] memory sizes = [uint256(0), 1, 8, 32];
        for (uint256 i = 0; i < 4; i++) {
            row(string.concat("hash of bytes32[], ", vm.toString(sizes[i])), ARRAY, abi.encode(some(1, sizes[i])));
        }
        bytes memory word = abi.encode(some(1, 1)[0]);
        row("eq of a word and bytes", EQ_WORD, abi.encode(some(1, 1)[0], word));
        row("eq of a word and bytes, another length", EQ_WORD, abi.encode(some(1, 1)[0], text(1, 40)));
        row("eq of bytes and a word", EQ_BYTES, abi.encode(word, some(1, 1)[0]));
        bytes memory b = text(1, 256);
        string[2] memory names = ["hash", "hashCalldata"];
        for (uint256 i = 0; i < 2; i++) {
            row(string.concat(names[i], ", 256 bytes"), string.concat(names[i], "(bytes)"), abi.encode(b));
            row(string.concat(names[i], ", 256 bytes from 100"), string.concat(names[i], "(bytes,uint256)"), abi.encode(b, 100));
            row(string.concat(names[i], ", 256 bytes from 300"), string.concat(names[i], "(bytes,uint256)"), abi.encode(b, 300));
            row(
                string.concat(names[i], ", 256 bytes from 100 to 200"), string.concat(names[i], "(bytes,uint256,uint256)"),
                abi.encode(b, 100, 200)
            );
            row(
                string.concat(names[i], ", 256 bytes from 100 to 300"), string.concat(names[i], "(bytes,uint256,uint256)"),
                abi.encode(b, 100, 300)
            );
        }
    }
}
