// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

/// sha2/ beside the SHA2-256 helpers of EfficientHashLib of Solady. `sha256` of
/// Solidity says what each answer has to be.
contract Sha2Test is Beside {
    string constant WORD = "sha2(bytes32)";
    string constant ALL = "sha2(bytes)";
    string constant FROM = "sha2(bytes,uint256)";
    string constant PART = "sha2(bytes,uint256,uint256)";

    function setUp() public {
        with("Sha");
    }

    function with(string memory wrapper) private {
        installFile("sha2/.tarn/out/sha2.hex", wrapper);
    }

    function text(uint256 seed, uint256 n) private pure returns (bytes memory out) {
        out = new bytes(n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = bytes1(uint8(uint256(keccak256(abi.encode(seed, i / 32))) >> (i % 32 * 8)));
        }
    }

    function digest(string memory method, bytes memory args, bytes memory hashed) private view {
        (bool ok, bytes memory out) = same(method, args);
        require(ok && out.length == 32 && abi.decode(out, (bytes32)) == sha256(hashed), method);
    }

    /// The bytes from `start` to `end`, both cut to the length.
    function part(bytes memory b, uint256 start, uint256 end) private pure returns (bytes memory out) {
        if (end > b.length) end = b.length;
        if (start >= end) return "";
        out = new bytes(end - start);
        for (uint256 i = start; i < end; i++) {
            out[i - start] = b[i];
        }
    }

    function every(bytes memory b, uint256 start, uint256 end) private view {
        digest(ALL, abi.encode(b), b);
        digest(FROM, abi.encode(b, start), part(b, start, MAX));
        digest(PART, abi.encode(b, start, end), part(b, start, end));
    }

    function testFuzz_word(bytes32 x) public {
        digest(WORD, abi.encode(x), abi.encode(x));
        with("ShaMemory");
        digest(WORD, abi.encode(x), abi.encode(x));
    }

    function testFuzz_bytes(uint256 seed, uint8 size, uint8 start, uint8 end) public {
        bytes memory b = text(seed, size);
        every(b, start, end);
        with("ShaMemory");
        every(b, start, end);
    }

    /// Every length around a block of 64 bytes, and offsets of any size.
    function testLengths() public view {
        for (uint256 n = 0; n < 132; n++) {
            every(text(n, n), n / 3, n - n / 5);
        }
        bytes memory b = text(1, 70);
        uint256[18] memory all = edges();
        for (uint256 i = 0; i < 18; i++) {
            for (uint256 j = 0; j < 18; j++) {
                every(b, all[i], all[j]);
            }
        }
        every(text(2, 5000), 17, 4999);
    }

    function testMalformed() public {
        malformed(WORD, abi.encode(uint256(5)));
        malformed(ALL, abi.encode(text(3, 64)));
        malformed(FROM, abi.encode(text(3, 64), 5));
        malformed(PART, abi.encode(text(3, 64), 5, 30));
        sameCall("no calldata", "");
        sameCall("another selector", hex"deadbeef");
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
        bytes memory input = data(ALL, abi.encode(offset, length, a, b));
        (bool taken, bytes memory out) = TARN.staticcall(input);
        (bool wanted, bytes memory answer) = original(2).staticcall(input);
        if (taken) {
            require(wanted && keccak256(out) == keccak256(answer), "only Tarn takes it");
        } else {
            require(out.length == 0, "an error of its own");
            require(offset % 32 != 0 || offset < 32 || length > 64 || !wanted, "only solc takes it");
        }
    }

    function testGas() public {
        rows();
        emit log("With the helpers that read the memory:");
        with("ShaMemory");
        rows();
    }

    function rows() private {
        head();
        row("sha2(bytes32)", WORD, abi.encode(uint256(5)));
        row("sha2(bytes), none", ALL, abi.encode(""));
        row("sha2(bytes), 3 bytes", ALL, abi.encode("abc"));
        row("sha2(bytes), 256 bytes", ALL, abi.encode(text(1, 256)));
        row("sha2(bytes,uint256), 100 of 256 bytes", FROM, abi.encode(text(1, 256), 156));
        row("sha2(bytes,uint256,uint256), 100 of 256 bytes", PART, abi.encode(text(1, 256), 56, 156));
        row("sha2(bytes,uint256,uint256), an empty part", PART, abi.encode(text(1, 256), 156, 56));
    }
}
