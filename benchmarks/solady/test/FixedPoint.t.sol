// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract FixedPointTest is Beside {
    string constant MUL = "mulWad(uint256,uint256)";
    string constant MUL_UP = "mulWadUp(uint256,uint256)";
    string constant DIV = "divWad(uint256,uint256)";
    string constant DIV_UP = "divWadUp(uint256,uint256)";
    string constant FULL = "fullMulDiv(uint256,uint256,uint256)";
    string constant FULL_UP = "fullMulDivUp(uint256,uint256,uint256)";
    string constant SQRT = "sqrt(uint256)";
    string constant CBRT = "cbrt(uint256)";
    string constant EXP = "expWad(int256)";
    string constant LN = "lnWad(int256)";
    string constant RPOW = "rpow(uint256,uint256,uint256)";

    int256 constant EXP_MIN = -41446531673892822313;
    int256 constant EXP_MAX = 135305999368893231589;

    function setUp() public {
        install("fixed-point", "FixedPoint");
    }

    function two(uint256 x, uint256 y) external view {
        same(MUL, abi.encode(x, y));
        same(MUL_UP, abi.encode(x, y));
        same(DIV, abi.encode(x, y));
        same(DIV_UP, abi.encode(x, y));
    }

    function three(uint256 x, uint256 y, uint256 d) external view {
        same(FULL, abi.encode(x, y, d));
        same(FULL_UP, abi.encode(x, y, d));
        same(RPOW, abi.encode(x, y, d));
    }

    function one(uint256 x) external view {
        same(SQRT, abi.encode(x));
        same(CBRT, abi.encode(x));
        same(EXP, abi.encode(x));
        same(LN, abi.encode(x));
    }

    function testFuzz_two(uint256 x, uint256 y) public view {
        this.two(x, y);
        (x, y) = (sized(x), sized(y));
        this.two(x, y);
        // On either side of where the product stops to fit.
        unchecked {
            uint256 most = y == 0 ? x : MAX / y;
            this.two(most, y);
            this.two(most + 1, y);
        }
    }

    function testFuzz_three(uint256 x, uint256 y, uint256 d) public view {
        this.three(x, y, d);
        (x, y, d) = (sized(x), sized(y), sized(d));
        this.three(x, y, d);
        // A quotient that is a word, exact and one off, whatever the product.
        unchecked {
            this.three(x, y, x > y ? x : y);
            this.three(x, d, d + 1);
            uint256 whole = y == 0 ? 0 : x * y;
            this.three(whole, d, y);
            this.three(whole + 1, d, y);
        }
    }

    function testFuzz_roots(uint256 x) public view {
        this.one(x);
        this.one(sized(x));
        // Squares and cubes, and what is next to them.
        uint256 r = uint128(x);
        uint256 c = (x >> 128) % 48740834812604276470692694;
        unchecked {
            for (uint256 off = 0; off < 3; off++) {
                same(SQRT, abi.encode(r * r + off - 1));
                same(CBRT, abi.encode(c * c * c + off - 1));
            }
        }
        (, bytes memory out) = same(SQRT, abi.encode(r * r));
        require(abi.decode(out, (uint256)) == r, "not the root of a square");
        (, out) = same(CBRT, abi.encode(c * c * c));
        require(abi.decode(out, (uint256)) == c, "not the root of a cube");
    }

    /// `exp` where it is neither 0 nor too large, and `ln` of each size.
    function testFuzz_exp(uint256 x) public view {
        same(EXP, abi.encode(EXP_MIN + int256(x % uint256(EXP_MAX - EXP_MIN))));
        same(EXP, abi.encode(int256(x) >> (x % 256)));
        same(LN, abi.encode(sized(x) >> 1));
    }

    /// Powers that end below and above a word.
    function testFuzz_rpow(uint256 x, uint256 y, uint256 b) public view {
        same(RPOW, abi.encode(1e27 + x % 1e25, y % 5000, uint256(1e27)));
        same(RPOW, abi.encode(x % 4e18, y % 64, uint256(1e18)));
        same(RPOW, abi.encode(sized(x), y % 8, sized(b)));
        same(RPOW, abi.encode(x % 3, y, b % 3));
    }

    function test_edges() public view {
        uint256[18] memory e = edges();
        for (uint256 i = 0; i < 18; i++) {
            this.one(e[i]);
            for (uint256 j = 0; j < 18; j++) {
                this.two(e[i], e[j]);
                for (uint256 k = 0; k < 18; k++) {
                    this.three(e[i], e[j], e[k]);
                }
            }
        }
        for (uint256 i = 0; i < 256; i++) {
            this.one(1 << i);
            this.one((1 << i) - 1);
            this.one(MAX << i);
        }
        for (uint256 x = 0; x < 1100; x++) {
            this.one(x);
        }
        for (int256 off = -3; off < 4; off++) {
            same(EXP, abi.encode(EXP_MIN + off));
            same(EXP, abi.encode(EXP_MAX + off));
        }
    }

    function test_errors() public view {
        fails(MUL, abi.encode(MAX, 2), "MulWadFailed()");
        fails(MUL_UP, abi.encode(2, MAX), "MulWadFailed()");
        fails(DIV, abi.encode(1, 0), "DivWadFailed()");
        fails(DIV, abi.encode(MAX / 1e18 + 1, 1), "DivWadFailed()");
        fails(DIV_UP, abi.encode(MAX, 1), "DivWadFailed()");
        fails(FULL, abi.encode(MAX, 2, 1), "FullMulDivFailed()");
        fails(FULL, abi.encode(1, 1, 0), "FullMulDivFailed()");
        // The quotient is a word, and rounded up it is none.
        fails(FULL_UP, abi.encode(535006138814359, 432862656469423142931042426214547535783388063929571229938474969, 2), "FullMulDivFailed()");
        fails(EXP, abi.encode(EXP_MAX), "ExpOverflow()");
        fails(LN, abi.encode(0), "LnWadUndefined()");
        fails(LN, abi.encode(int256(-1)), "LnWadUndefined()");
        fails(RPOW, abi.encode(2 ** 128, 2, 1), "RPowOverflow()");
        fails(RPOW, abi.encode(2 ** 100, 3, 1), "RPowOverflow()");
    }

    function test_malformed() public {
        malformed(MUL, abi.encode(3e18, 7e18));
        malformed(FULL, abi.encode(3e18, 7e18, 5e18));
        malformed(LN, abi.encode(3e18));
        malformed(RPOW, abi.encode(11e17, 5, 1e18));
    }

    function test_gas() public {
        head();
        row("mulWad", MUL, abi.encode(3e18, 7e18));
        row("mulWad, too large, reverts", MUL, abi.encode(MAX, 7e18));
        row("mulWadUp", MUL_UP, abi.encode(3e18 + 1, 7e18 + 1));
        row("divWad", DIV, abi.encode(3e18, 7e18));
        row("divWad by 0, reverts", DIV, abi.encode(3e18, 0));
        row("divWadUp", DIV_UP, abi.encode(3e18, 7e18));
        row("fullMulDiv, of 256 bits", FULL, abi.encode(3e18, 7e18, 5e18));
        row("fullMulDiv, of 512 bits", FULL, abi.encode(uint256(3) << 200, uint256(7) << 180, uint256(5) << 150));
        row("fullMulDiv, too large, reverts", FULL, abi.encode(MAX, 2, 1));
        row("fullMulDivUp, of 256 bits", FULL_UP, abi.encode(3e18, 7e18 + 1, 5e18));
        row("fullMulDivUp, of 512 bits", FULL_UP, abi.encode(uint256(3) << 200, uint256(7) << 180, (uint256(5) << 150) + 1));
        row("sqrt", SQRT, abi.encode(2e18));
        row("sqrt, of 256 bits", SQRT, abi.encode(MAX));
        row("cbrt", CBRT, abi.encode(2e18));
        row("cbrt, of 256 bits", CBRT, abi.encode(MAX));
        row("expWad", EXP, abi.encode(int256(1e18)));
        row("expWad, below 1", EXP, abi.encode(int256(-1e18)));
        row("expWad, 0", EXP, abi.encode(EXP_MIN));
        row("expWad, too large, reverts", EXP, abi.encode(EXP_MAX));
        row("lnWad", LN, abi.encode(int256(2e18)));
        row("lnWad, below 1", LN, abi.encode(int256(5e17)));
        row("lnWad of 0, reverts", LN, abi.encode(int256(0)));
        row("rpow, exponent 0", RPOW, abi.encode(11e17, 0, 1e18));
        row("rpow, exponent 1", RPOW, abi.encode(11e17, 1, 1e18));
        row("rpow, exponent 255", RPOW, abi.encode(1001e15, 255, 1e18));
        row("rpow, exponent 256", RPOW, abi.encode(1001e15, 256, 1e18));
        row("rpow, exponent 511", RPOW, abi.encode(1001e15, 511, 1e18));
        row("rpow, exponent 512", RPOW, abi.encode(1001e15, 512, 1e18));
    }
}
