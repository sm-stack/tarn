// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract Base64Test is Beside {
    string constant ENCODE = "encode(bytes)";
    string constant SAFE = "encode(bytes,bool)";
    string constant MODE = "encode(bytes,bool,bool)";
    string constant DECODE = "decode(string)";

    function setUp() public {
        install("base64", "Codec");
    }

    function answer(string memory method, bytes memory args) private view returns (bytes memory) {
        (bool ok, bytes memory out) = same(method, args);
        require(ok, method);
        return abi.decode(out, (bytes));
    }

    function roundTrip(bytes memory b, bool safe, bool bare) private view returns (bytes memory text) {
        text = answer(MODE, abi.encode(b, safe, bare));
        uint256 n = bare ? (4 * b.length + 2) / 3 : 4 * ((b.length + 2) / 3);
        require(text.length == n, "length");
        require(keccak256(answer(DECODE, abi.encode(text))) == keccak256(b), "round trip");
    }

    function every(bytes memory b) private view {
        bytes memory standard = roundTrip(b, false, false);
        bytes memory safe = roundTrip(b, true, false);
        require(keccak256(answer(ENCODE, abi.encode(b))) == keccak256(standard), ENCODE);
        require(keccak256(answer(SAFE, abi.encode(b, false))) == keccak256(standard), SAFE);
        require(keccak256(answer(SAFE, abi.encode(b, true))) == keccak256(safe), SAFE);
        roundTrip(b, false, true);
        roundTrip(b, true, true);
    }

    function vector(bytes memory b, string memory text) private view {
        require(keccak256(answer(ENCODE, abi.encode(b))) == keccak256(bytes(text)), "RFC 4648");
        every(b);
    }

    function test_vectors() public view {
        vector("", "");
        vector("f", "Zg==");
        vector("fo", "Zm8=");
        vector("foo", "Zm9v");
        vector("foob", "Zm9vYg==");
        vector("fooba", "Zm9vYmE=");
        vector("foobar", "Zm9vYmFy");
        vector(hex"fbff", "+/8=");
        require(keccak256(roundTrip(hex"fbff", true, true)) == keccak256("-_8"), "file safe");
        require(keccak256(answer(DECODE, abi.encode("+,8="))) == keccak256(hex"fbff"), "RFC 3501");
    }

    /// Solady leaves the answer for malformed text unspecified. Compare the
    /// pinned builds on these short tails and misplaced equals signs.
    function test_tails() public view {
        string[10] memory tails = ["A", "=", "AA", "AAA", "A===", "====", "AA=A", "AA===", "Zm9vZ", "Zm9vZg"];
        for (uint256 i = 0; i < tails.length; i++) {
            answer(DECODE, abi.encode(tails[i]));
        }
    }

    function sample(uint256 n) private pure returns (bytes memory b) {
        b = new bytes(n);
        for (uint256 i = 0; i < n; i++) {
            b[i] = bytes32(~i)[31];
        }
    }

    /// Three decoded words end at a quartet boundary again after 96 bytes.
    function test_lengths() public view {
        for (uint256 n = 0; n <= 100; n++) {
            every(sample(n));
        }
        every(sample(4097));
    }

    function testFuzz_roundTrip(bytes memory b) public view {
        every(b);
    }

    /// Include mixed alphabets and nonzero unused bits in a short last group.
    function testFuzz_decode(bytes memory b) public view {
        bytes memory chars = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/-_,";
        for (uint256 i = 0; i < b.length; i++) {
            b[i] = chars[uint8(b[i]) % chars.length];
        }
        answer(DECODE, abi.encode(b));
        answer(DECODE, abi.encode(bytes.concat(b, "=")));
        answer(DECODE, abi.encode(bytes.concat(b, "==")));
    }

    /// The string reader follows the offset even without alignment or
    /// trailing zeros. The word of length and the whole string must fit.
    function test_stringLayout() public view {
        bytes memory args = abi.encodePacked(uint256(33), hex"ff", uint256(4), "Zm9v");
        require(keccak256(answer(DECODE, args)) == keccak256("foo"), "offset");
        (bool ok,) = same(DECODE, abi.encodePacked(uint256(33), hex"ff", uint256(4), "Zm9"));
        require(!ok, "short string");
        (ok,) = same(DECODE, abi.encode(MAX, uint256(0)));
        require(!ok, "large offset");
    }

    function test_malformed() public {
        malformed(ENCODE, abi.encode(sample(32)));
        malformed(SAFE, abi.encode(sample(32), true));
        malformed(MODE, abi.encode(sample(32), false, true));
        malformed(DECODE, abi.encode("Zg=="));
        (bool ok,) = same(SAFE, abi.encode("foo", uint256(2)));
        require(!ok, "bad bool");
        (ok,) = same(MODE, abi.encode("foo", true, MAX));
        require(!ok, "bad padding flag");
        // Bytes following the input, including its ABI padding, are immaterial.
        same(ENCODE, abi.encode(32, 1, MAX));
        same(ENCODE, abi.encode(32, 2, MAX));
    }

    function test_gas() public {
        head();
        row("encode, 0", ENCODE, abi.encode(""));
        row("encode, 1", ENCODE, abi.encode("f"));
        row("encode, 2", ENCODE, abi.encode("fo"));
        row("encode, 3", ENCODE, abi.encode("foo"));
        row("encode, 32", ENCODE, abi.encode(sample(32)));
        row("encode, 1024", ENCODE, abi.encode(sample(1024)));
        row("encode, 32, file safe", SAFE, abi.encode(sample(32), true));
        row("encode, 32, no padding", MODE, abi.encode(sample(32), false, true));
        row("encode, 32, file safe, no padding", MODE, abi.encode(sample(32), true, true));
        row("decode, 0", DECODE, abi.encode(""));
        row("decode, 4, two pads", DECODE, abi.encode("Zg=="));
        row("decode, 4, one pad", DECODE, abi.encode("Zm8="));
        row("decode, 4", DECODE, abi.encode("Zm9v"));
        row("decode, 3, file safe", DECODE, abi.encode("-_8"));
        row("decode, 44", DECODE, abi.encode(answer(ENCODE, abi.encode(sample(32)))));
        row("decode, 1368", DECODE, abi.encode(answer(ENCODE, abi.encode(sample(1024)))));
    }
}
