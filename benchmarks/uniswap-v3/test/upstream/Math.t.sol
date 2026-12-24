// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// The proved bytes beside the libraries of v3-core from solc: the same call
// ends the same way with the same bytes. `make compare` runs this after `make
// reference`, and `make check` does not, as it needs the original.

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function toString(uint256 value) external pure returns (string memory);
    function etch(address target, bytes calldata code) external;
}

contract MathTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address constant TARN = address(0x7A);
    address constant ORIGINAL = address(0x01616);
    address constant FASTER = address(0x01617);
    address constant NOTHING = address(0x01618);

    uint256 constant Q96 = 2 ** 96;
    uint160 constant MIN_RATIO = 4295128739;
    uint160 constant MAX_RATIO = 1461446703485210103287273052203988822378723970342;
    int24 constant MAX_TICK = 887272;

    string constant MULDIV = "mulDiv(uint256,uint256,uint256)";
    string constant MULDIV_UP = "mulDivRoundingUp(uint256,uint256,uint256)";
    string constant DIV_UP = "divRoundingUp(uint256,uint256)";
    string constant MSB = "mostSignificantBit(uint256)";
    string constant LSB = "leastSignificantBit(uint256)";
    string constant RATIO = "getSqrtRatioAtTick(int24)";
    string constant TICK = "getTickAtSqrtRatio(uint160)";
    string constant INPUT = "getNextSqrtPriceFromInput(uint160,uint128,uint256,bool)";
    string constant OUTPUT = "getNextSqrtPriceFromOutput(uint160,uint128,uint256,bool)";
    string constant AMOUNT0 = "getAmount0Delta(uint160,uint160,uint128,bool)";
    string constant AMOUNT1 = "getAmount1Delta(uint160,uint160,uint128,bool)";
    string constant SIGNED0 = "getAmount0Delta(uint160,uint160,int128)";
    string constant SIGNED1 = "getAmount1Delta(uint160,uint160,int128)";
    string constant DELTA = "addDelta(uint128,int128)";
    string constant STEP = "computeSwapStep(uint160,uint160,uint128,int256,uint24)";

    function setUp() public {
        vm.etch(TARN, code("out/Witness.hex"));
        vm.etch(ORIGINAL, code("reference/upstream/out/b1-200/Harness.bin-runtime"));
        vm.etch(FASTER, code("reference/upstream/out/b1-800/Harness.bin-runtime"));
        vm.etch(NOTHING, hex"00");
    }

    function code(string memory file) private view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(file)));
    }

    /// Both end the same way, with the same bytes.
    function same(string memory method, bytes memory args) private view returns (bool ok, bytes memory out) {
        bytes memory data = bytes.concat(bytes4(keccak256(bytes(method))), args);
        bytes memory wanted;
        bool returned;
        (returned, wanted) = ORIGINAL.staticcall(data);
        (ok, out) = TARN.staticcall(data);
        require(ok == returned, string.concat(method, ": one of them reverts"));
        require(keccak256(out) == keccak256(wanted), string.concat(method, ": another answer"));
    }

    /// A word of any size: random words alone are nearly all of 250 bits.
    function sized(uint256 x, uint256 bits) private pure returns (uint256) {
        return (x << 8) >> (8 + (256 - bits) + (x >> 248) % (bits + 1) % 249);
    }

    function price(uint256 x) private pure returns (uint160) {
        return uint160(MIN_RATIO + uint160(sized(x, 160)) % (MAX_RATIO - MIN_RATIO));
    }

    /// A price not far from `p`, as the next tick of a swap is.
    function near(uint256 p, uint256 x) private pure returns (uint160) {
        uint256 width = p >> (x >> 252);
        uint256 q = x & 1 == 0 ? p + (x >> 8) % (width + 1) : p - (x >> 8) % (width + 1);
        return uint160(q < MIN_RATIO ? MIN_RATIO : q > MAX_RATIO ? MAX_RATIO : q);
    }

    /*//////////////////////////// fuzzed ////////////////////////////*/

    function testFuzz_mulDiv(uint256 a, uint256 b, uint256 d) public view {
        same(MULDIV, abi.encode(a, b, d));
        same(MULDIV_UP, abi.encode(a, b, d));
        (a, b, d) = (sized(a, 256), sized(b, 256), sized(d, 256));
        same(MULDIV, abi.encode(a, b, d));
        same(MULDIV_UP, abi.encode(a, b, d));
        // An exact quotient, and one next to it.
        unchecked {
            uint256 whole = b == 0 ? 0 : a * b;
            same(MULDIV_UP, abi.encode(whole, d, b));
            same(MULDIV_UP, abi.encode(whole + 1, d, b));
        }
    }

    function testFuzz_bits(uint256 x, uint256 y) public view {
        same(DIV_UP, abi.encode(x, sized(y, 256)));
        same(MSB, abi.encode(sized(x, 256)));
        same(LSB, abi.encode(x));
        same(LSB, abi.encode(x << (y % 256)));
    }

    function testFuzz_tick(int24 any, uint256 x) public view {
        same(RATIO, abi.encode(any));
        int24 tick = any % (MAX_TICK + 1);
        (bool ok, bytes memory out) = same(RATIO, abi.encode(tick));
        require(ok, "a tick in range reverts");
        uint160 ratio = abi.decode(out, (uint160));
        // At the price of a tick, and on either side of it.
        same(TICK, abi.encode(ratio - 1));
        same(TICK, abi.encode(ratio));
        same(TICK, abi.encode(ratio + 1));
        same(TICK, abi.encode(price(x)));
        same(TICK, abi.encode(uint160(x)));
    }

    function testFuzz_next(uint256 p, uint256 l, uint256 amount, bool zeroForOne) public view {
        same(INPUT, abi.encode(uint160(p), uint128(l), amount, zeroForOne));
        same(OUTPUT, abi.encode(uint160(p), uint128(l), amount, zeroForOne));
        (p, l, amount) = (price(p), sized(l, 128), sized(amount, 256));
        same(INPUT, abi.encode(p, l, amount, zeroForOne));
        same(OUTPUT, abi.encode(p, l, amount, zeroForOne));
        // What the pool can hold is where an output returns.
        uint256 held = zeroForOne ? (l * (p >> 32)) >> 64 : (l * Q96) / p;
        same(OUTPUT, abi.encode(p, l, amount % (held + 2), zeroForOne));
    }

    function testFuzz_amounts(uint256 a, uint256 b, uint256 l, bool up) public view {
        same(AMOUNT0, abi.encode(uint160(a), uint160(b), uint128(l), up));
        same(AMOUNT1, abi.encode(uint160(a), uint160(b), uint128(l), up));
        (a, b, l) = (price(a), near(price(a), b), sized(l, 128));
        same(AMOUNT0, abi.encode(a, b, l, up));
        same(AMOUNT1, abi.encode(a, b, l, up));
    }

    function testFuzz_signed(uint256 a, uint256 b, int128 l, uint128 x) public view {
        same(SIGNED0, abi.encode(uint160(a), uint160(b), l));
        same(SIGNED1, abi.encode(uint160(a), uint160(b), l));
        (a, b) = (price(a), near(price(a), b));
        same(SIGNED0, abi.encode(a, b, l));
        same(SIGNED1, abi.encode(a, b, l));
        same(DELTA, abi.encode(x, l));
        same(DELTA, abi.encode(sized(x, 128), l >> (x % 128)));
    }

    function testFuzz_step(uint256 p, uint256 t, uint256 l, int256 amount, uint24 fee) public view {
        same(STEP, abi.encode(uint160(p), uint160(t), uint128(l), amount, fee));
        (p, t, l) = (price(p), near(price(p), t), sized(l, 128));
        int256 some = amount >> (uint256(amount) % 256);
        same(STEP, abi.encode(p, t, l, some, fee % 1e6));
        same(STEP, abi.encode(p, t, l, some, uint24(3000)));
        same(STEP, abi.encode(p, t, l, some >> 64, uint24(500)));
        same(STEP, abi.encode(p, t, l, some, fee));
    }

    /// Words that are none of their types: both refuse them with no data.
    function testFuzz_words(uint256 a, uint256 b, uint256 c, uint256 d, uint256 e) public view {
        string[15] memory all = methods();
        for (uint256 i = 0; i < all.length; i++) {
            same(all[i], abi.encode(a, b, c, d, e));
            // Too short for some of them.
            same(all[i], abi.encode(a % 2 ** 128, b % 2 ** 128));
        }
    }

    /// How many of 1,000 such inputs return, so that the tests above are known
    /// to compare answers and not reverts alone.
    function test_mix() public {
        string[6] memory names = [MULDIV, INPUT, OUTPUT, AMOUNT0, SIGNED0, STEP];
        uint256[6] memory returned;
        for (uint256 i = 0; i < 1000; i++) {
            uint256 a = uint256(keccak256(abi.encode(i, 1)));
            uint256 b = uint256(keccak256(abi.encode(i, 2)));
            uint256 c = uint256(keccak256(abi.encode(i, 3)));
            uint256 d = uint256(keccak256(abi.encode(i, 4)));
            uint256 p = price(a);
            uint256 l = sized(b, 128);
            bytes[6] memory args = [
                abi.encode(sized(a, 256), sized(b, 256), sized(c, 256)),
                abi.encode(p, l, sized(c, 256), i % 2 == 0),
                abi.encode(p, l, sized(c, 128), i % 2 == 0),
                abi.encode(p, near(p, d), l, i % 2 == 0),
                abi.encode(p, near(p, d), int128(int256(l) >> 1)),
                abi.encode(p, near(p, d), l, int256(c) >> (c % 256), uint24(3000))
            ];
            for (uint256 j = 0; j < 6; j++) {
                (bool ok,) = same(names[j], args[j]);
                if (ok) returned[j]++;
            }
        }
        for (uint256 j = 0; j < 6; j++) {
            emit log(string.concat("| ", names[j], " | ", vm.toString(returned[j]), " |"));
            require(returned[j] > 100, "too few of these return");
        }
    }

    /*//////////////////////////// chosen ////////////////////////////*/

    function methods() private pure returns (string[15] memory) {
        return [
            MULDIV, MULDIV_UP, DIV_UP, MSB, LSB, RATIO, TICK, INPUT, OUTPUT, AMOUNT0, AMOUNT1, SIGNED0, SIGNED1, DELTA, STEP
        ];
    }

    function edges() private pure returns (uint256[14] memory) {
        return [
            0, 1, 2, 3, Q96 - 1, Q96, 2 ** 128 - 1, 2 ** 128, 2 ** 160 - 1, 2 ** 160, 2 ** 255 - 1, 2 ** 255,
            type(uint256).max - 1, type(uint256).max
        ];
    }

    function test_edgesOfWords() public view {
        uint256[14] memory xs = edges();
        for (uint256 i = 0; i < 14; i++) {
            same(MSB, abi.encode(xs[i]));
            same(LSB, abi.encode(xs[i]));
            for (uint256 j = 0; j < 14; j++) {
                same(DIV_UP, abi.encode(xs[i], xs[j]));
                for (uint256 k = 0; k < 14; k++) {
                    same(MULDIV, abi.encode(xs[i], xs[j], xs[k]));
                    same(MULDIV_UP, abi.encode(xs[i], xs[j], xs[k]));
                }
            }
        }
        for (uint256 i = 0; i < 256; i++) {
            same(MSB, abi.encode(1 << i));
            same(LSB, abi.encode(1 << i));
            same(MSB, abi.encode(type(uint256).max >> i));
            same(LSB, abi.encode(type(uint256).max << i));
        }
    }

    /// Each bit of a tick by itself, both ends, and what lies past them.
    function test_edgesOfTicks() public view {
        for (uint256 i = 0; i < 23; i++) {
            int24 bit = int24(uint24(1 << i));
            for (int24 off = -1; off < 2; off++) {
                same(RATIO, abi.encode(bit + off));
                same(RATIO, abi.encode(-bit - off));
            }
        }
        same(RATIO, abi.encode(type(int24).min));
        for (int24 off = -2; off < 3; off++) {
            same(RATIO, abi.encode(MAX_TICK + off));
            same(RATIO, abi.encode(-MAX_TICK + off));
        }
        for (uint160 off = 0; off < 3; off++) {
            same(TICK, abi.encode(MIN_RATIO + off));
            same(TICK, abi.encode(MIN_RATIO - off));
            same(TICK, abi.encode(MAX_RATIO + off));
            same(TICK, abi.encode(MAX_RATIO - off));
        }
        for (uint256 i = 0; i < 160; i++) {
            same(TICK, abi.encode(uint160(1 << i)));
            same(TICK, abi.encode(uint160((1 << i) - 1)));
        }
    }

    function test_edgesOfSteps() public view {
        uint160[4] memory prices = [MIN_RATIO, uint160(Q96), uint160(Q96 + Q96 / 100), MAX_RATIO - 1];
        uint128[4] memory ls = [uint128(0), 1, 1e18, type(uint128).max];
        int256[8] memory amounts =
            [int256(0), 1, -1, 1e18, -1e18, type(int128).max, type(int256).max, type(int256).min];
        uint24[5] memory fees = [uint24(0), 500, 999999, 1000000, type(uint24).max];
        for (uint256 i = 0; i < 4; i++) {
            for (uint256 j = 0; j < 4; j++) {
                for (uint256 k = 0; k < 4; k++) {
                    for (uint256 m = 0; m < 8; m++) {
                        for (uint256 n = 0; n < 5; n++) {
                            same(STEP, abi.encode(prices[i], prices[j], ls[k], amounts[m], fees[n]));
                        }
                        same(INPUT, abi.encode(prices[i], ls[k], amounts[m], j < 2));
                        same(OUTPUT, abi.encode(prices[i], ls[k], amounts[m], j < 2));
                    }
                }
            }
        }
        same(DELTA, abi.encode(uint128(0), type(int128).min));
        same(DELTA, abi.encode(type(uint128).max, int128(1)));
        same(DELTA, abi.encode(type(uint128).max, type(int128).min));
    }

    /*////////////////////////////// gas //////////////////////////////*/

    /// Gas of one call, less that of the same call to a code that is only STOP.
    function test_gas() public {
        uint160 one = uint160(Q96);
        uint160 up = 79623317895830914510639640423; // tick 100
        emit log("| Function | Tarn | B1, 200 | B1, 800 |");
        emit log("| --- | ---: | ---: | ---: |");
        row("mulDiv, of 256 bits", MULDIV, abi.encode(3e18, 7e18, 5e18));
        row("mulDiv, of 512 bits", MULDIV, abi.encode(uint256(3) << 200, uint256(7) << 180, uint256(5) << 150));
        row("mulDivRoundingUp, of 512 bits", MULDIV_UP, abi.encode(uint256(3) << 200, uint256(7) << 180, (uint256(5) << 150) + 1));
        row("mulDiv, too large, reverts", MULDIV, abi.encode(type(uint256).max, 2, 1));
        row("divRoundingUp", DIV_UP, abi.encode(10, 3));
        row("mostSignificantBit", MSB, abi.encode(uint256(1) << 200));
        row("leastSignificantBit", LSB, abi.encode(uint256(1) << 200));
        row("getSqrtRatioAtTick, 0", RATIO, abi.encode(int24(0)));
        row("getSqrtRatioAtTick, 60", RATIO, abi.encode(int24(60)));
        row("getSqrtRatioAtTick, -200040", RATIO, abi.encode(int24(-200040)));
        row("getSqrtRatioAtTick, 524287", RATIO, abi.encode(int24(524287)));
        row("getTickAtSqrtRatio, between two ticks", TICK, abi.encode(up + up / 40000));
        row("getTickAtSqrtRatio, at a tick", TICK, abi.encode(up));
        row("getNextSqrtPriceFromInput, token0", INPUT, abi.encode(one, uint128(1e18), 1e15, true));
        row("getNextSqrtPriceFromInput, token1", INPUT, abi.encode(one, uint128(1e18), 1e15, false));
        row("getNextSqrtPriceFromOutput, token0", OUTPUT, abi.encode(one, uint128(1e18), 1e15, false));
        row("getNextSqrtPriceFromOutput, token1", OUTPUT, abi.encode(one, uint128(1e18), 1e15, true));
        row("getAmount0Delta, rounded up", AMOUNT0, abi.encode(one, up, uint128(1e18), true));
        row("getAmount1Delta, rounded up", AMOUNT1, abi.encode(one, up, uint128(1e18), true));
        row("getAmount0Delta, signed", SIGNED0, abi.encode(one, up, int128(-1e18)));
        row("getAmount1Delta, signed", SIGNED1, abi.encode(one, up, int128(-1e18)));
        row("addDelta, more", DELTA, abi.encode(uint128(1e18), int128(1e17)));
        row("addDelta, less", DELTA, abi.encode(uint128(1e18), int128(-1e17)));
        row("computeSwapStep, input to the target, token1", STEP, abi.encode(one, up, uint128(1e18), int256(1e18), uint24(3000)));
        row("computeSwapStep, input to the target, token0", STEP, abi.encode(up, one, uint128(1e18), int256(1e18), uint24(3000)));
        row("computeSwapStep, input ends, token1", STEP, abi.encode(one, up, uint128(1e18), int256(1e15), uint24(3000)));
        row("computeSwapStep, input ends, token0", STEP, abi.encode(up, one, uint128(1e18), int256(1e15), uint24(3000)));
        row("computeSwapStep, output to the target, token1 in", STEP, abi.encode(one, up, uint128(1e18), int256(-1e18), uint24(3000)));
        row("computeSwapStep, output ends, token1 in", STEP, abi.encode(one, up, uint128(1e18), int256(-1e15), uint24(3000)));
        row("computeSwapStep, output ends, token0 in", STEP, abi.encode(up, one, uint128(1e18), int256(-1e15), uint24(3000)));
    }

    /// Forge prints it as a line of a log.
    event log(string line);

    function row(string memory name, string memory method, bytes memory args) private {
        same(method, args);
        bytes memory data = bytes.concat(bytes4(keccak256(bytes(method))), args);
        uint256 none = spent(NOTHING, data);
        emit log(
            string.concat(
                "| ",
                name,
                " | ",
                vm.toString(spent(TARN, data) - none),
                " | ",
                vm.toString(spent(ORIGINAL, data) - none),
                " | ",
                vm.toString(spent(FASTER, data) - none),
                " |"
            )
        );
    }

    function spent(address to, bytes memory data) private view returns (uint256 used) {
        // The account is warm from here on, and nothing of the answer is copied.
        assembly {
            pop(extcodesize(to))
            used := gas()
            pop(staticcall(gas(), to, add(data, 32), mload(data), 0, 0))
            used := sub(used, gas())
        }
    }
}
