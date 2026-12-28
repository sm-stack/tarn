// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract BitTest is Beside {
    string constant FFS = "ffs(uint256)";
    string constant PREFIX = "commonBitPrefix(uint256,uint256)";

    function setUp() public {
        install("bit", "Bit");
    }

    function ones() private pure returns (string[8] memory) {
        return [
            "fls(uint256)", "clz(uint256)", FFS, "popCount(uint256)", "countZeroBytes(uint256)", "isPo2(uint256)",
            "reverseBits(uint256)", "reverseBytes(uint256)"
        ];
    }

    function twos() private pure returns (string[3] memory) {
        return [PREFIX, "commonNibblePrefix(uint256,uint256)", "commonBytePrefix(uint256,uint256)"];
    }

    function one(uint256 x) external view {
        string[8] memory all = ones();
        for (uint256 i = 0; i < 8; i++) {
            same(all[i], abi.encode(x));
        }
    }

    function two(uint256 x, uint256 y) external view {
        string[3] memory all = twos();
        for (uint256 i = 0; i < 3; i++) {
            same(all[i], abi.encode(x, y));
        }
    }

    function testFuzz_one(uint256 x, uint256 mask, uint8 n) public view {
        this.one(x);
        this.one(sized(x));
        this.one(x << n);
        // Words with few bits and with few zero bits.
        this.one(x & mask & (x >> 7));
        this.one(x | mask | (x >> 7));
    }

    function testFuzz_two(uint256 x, uint256 y, uint8 n) public view {
        this.two(x, y);
        // The same down to bit `n`.
        this.two(x, x ^ (y >> n));
        this.two(x, x);
    }

    function test_edges() public view {
        this.one(0);
        this.one(MAX);
        for (uint256 i = 0; i < 256; i++) {
            this.one(1 << i);
            this.one(MAX >> i);
            this.one(MAX << i);
            this.one(~(uint256(1) << i));
            // A byte that is 0, and one that is 0x80.
            this.one(~(uint256(255) << (i & 248)));
            this.one(uint256(128) << (i & 248));
            this.two(MAX, MAX ^ (1 << i));
            this.two(0, 1 << i);
        }
        this.two(0, 0);
        this.two(0, MAX);
        this.two(MAX, MAX);
    }

    function test_malformed() public {
        malformed(FFS, abi.encode(6));
        malformed(PREFIX, abi.encode(6, 7));
    }

    function test_gas() public {
        head();
        uint256 x = 0x00000000000000000123456789abcdef0011223344556677000000000000f000;
        string[8] memory names =
            ["fls", "clz", "ffs", "popCount", "countZeroBytes", "isPo2", "reverseBits", "reverseBytes"];
        for (uint256 i = 0; i < 8; i++) {
            row(names[i], ones()[i], abi.encode(x));
        }
        string[3] memory pairs = ["commonBitPrefix", "commonNibblePrefix", "commonBytePrefix"];
        for (uint256 i = 0; i < 3; i++) {
            row(pairs[i], twos()[i], abi.encode(x, x ^ 0xabcdef));
        }
    }
}
