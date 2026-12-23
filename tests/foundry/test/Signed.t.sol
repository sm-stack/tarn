// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {ISigned, SignedDeploy} from "../out/src/SignedDeploy.sol";
import {ITicks, TicksDeploy} from "../out/src/TicksDeploy.sol";

interface Vm {
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }

    function load(address target, bytes32 slot) external view returns (bytes32);
    function store(address target, bytes32 slot, bytes32 value) external;
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function sign(uint256 key, bytes32 digest) external pure returns (uint8 v, bytes32 r, bytes32 s);
}

/// tests/signed as one writes it in Solidity.
contract SignedTwin {
    struct TickInfo {
        uint128 liquidityGross;
        int128 liquidityNet;
        uint256 feeGrowthOutside;
        int56 tickCumulativeOutside;
        int24 next;
        int8 level;
        bool initialized;
    }

    struct Range {
        int24 lower;
        int24 upper;
        uint24 fee;
    }

    struct Signature {
        uint8 v;
        bytes32 r;
        bytes32 s;
    }

    struct MarketState {
        uint128 supplyAssets;
        uint128 supplyShares;
        uint128 borrowAssets;
        uint128 borrowShares;
        uint128 lastUpdate;
        uint128 fee;
    }

    error Below(int24 tick, int24 least);

    event Moved(int24 indexed tick, int128 net, Range range);

    uint160 sqrtPriceX96;
    int24 tick;
    uint16 observationIndex;
    bool unlocked;
    mapping(int24 => TickInfo) public ticks;
    mapping(address => int256) owed;
    mapping(bytes32 => MarketState) market;
    address signer;

    function add24(int24 a, int24 b) external pure returns (int24) { return a + b; }
    function sub24(int24 a, int24 b) external pure returns (int24) { return a - b; }
    function mul24(int24 a, int24 b) external pure returns (int24) { return a * b; }
    function div24(int24 a, int24 b) external pure returns (int24) { return a / b; }
    function mod24(int24 a, int24 b) external pure returns (int24) { return a % b; }
    function add256(int256 a, int256 b) external pure returns (int256) { return a + b; }
    function sub256(int256 a, int256 b) external pure returns (int256) { return a - b; }
    function mul256(int256 a, int256 b) external pure returns (int256) { return a * b; }
    function div256(int256 a, int256 b) external pure returns (int256) { return a / b; }
    function mod256(int256 a, int256 b) external pure returns (int256) { return a % b; }

    function rank(int24 a, int24 b) external pure returns (bool, bool, bool, bool, bool, bool) {
        return (a < b, a <= b, a > b, a >= b, a == b, a != b);
    }

    function constants(int24 a) external pure returns (int24, int24, int24, int24) {
        return (a / -60, a % 60, a * -3, -a);
    }

    function between(uint256 a, uint256 b) external pure returns (uint256) { return (a + b) - (a - b); }

    function toI24(int256 x) external pure returns (int24) {
        require(int24(x) == x);
        return int24(x);
    }

    function toU160(int256 x) external pure returns (uint256) {
        require(x >= 0 && x <= int256(uint256(type(uint160).max)));
        return uint256(x);
    }

    function fromU256(uint256 x) external pure returns (int128) {
        require(x <= uint256(uint128(type(int128).max)));
        return int128(uint128(x));
    }

    function widen(int24 x) external pure returns (int256) { return x; }

    function setTick(int24 at, int128 net, int56 cumulative, int24 next, int8 level) external {
        if (at < -887272) revert Below(at, -887272);
        TickInfo storage t = ticks[at];
        t.liquidityNet += net;
        t.tickCumulativeOutside = cumulative;
        t.next = next;
        t.level = level;
        t.initialized = true;
        tick = at;
    }

    function owe(address who, int256 amount) external { owed[who] += amount; }

    function move(Range calldata range, int128 net) external {
        require(range.lower < range.upper, "the lower tick of a range is below the upper");
        emit Moved(range.lower, net, range);
    }

    function sign(Signature calldata signature, bytes32 digest) external returns (address found) {
        found = ecrecover(digest, signature.v, signature.r, signature.s);
        require(found != address(0), "invalid signature");
        signer = found;
    }

    function store(bytes32 id, MarketState calldata state) external { market[id] = state; }

    function rate(IIrm irm, bytes32 id) external returns (uint256) { return irm.borrowRate(market[id]); }

    function spacing(IOracle oracle, int24 at) external view returns (int24) { return oracle.spacing(at) + at; }

    function price(uint160 sqrtPriceX96_, uint24 fee) external {
        uint256 sum = uint256(sqrtPriceX96_) + fee;
        require(sum <= type(uint160).max);
        sqrtPriceX96 = uint160(sum);
    }
}

interface IIrm {
    function borrowRate(SignedTwin.MarketState calldata market) external returns (uint256);
}

interface IOracle {
    function spacing(int24 tick) external view returns (int24);
}

/// Answers with the digest of what it is sent, or with the word it is given.
contract Models {
    int256 public word;

    function set(int256 word_) external { word = word_; }

    function borrowRate(SignedTwin.MarketState calldata) external pure returns (uint256) {
        return uint256(keccak256(msg.data));
    }

    function spacing(int24) external view returns (int256) { return word; }
}

/// Two contracts that have to answer every call alike.
abstract contract Twins {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address ours;
    address theirs;

    /// Success, what is returned or reverted with, and the logs.
    function same(bytes memory data) internal returns (bool ok, bytes memory answer) {
        vm.recordLogs();
        (ok, answer) = ours.call(data);
        Vm.Log[] memory left = vm.getRecordedLogs();
        (bool twin, bytes memory expected) = theirs.call(data);
        Vm.Log[] memory right = vm.getRecordedLogs();

        require(ok == twin && keccak256(answer) == keccak256(expected), string.concat("answer of ", hex_(data)));
        require(left.length == right.length, "logs");
        for (uint256 i = 0; i < left.length; i++) {
            require(keccak256(abi.encode(left[i].topics, left[i].data)) == keccak256(abi.encode(right[i].topics, right[i].data)), "log");
        }
    }

    function sameSlot(uint256 slot) internal view {
        require(vm.load(ours, bytes32(slot)) == vm.load(theirs, bytes32(slot)), "slot");
    }

    function member(bytes32 key, uint256 mapping_) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(key, mapping_)));
    }

    function hex_(bytes memory data) private pure returns (string memory) {
        bytes memory digits = "0123456789abcdef";
        bytes memory out = new bytes(2 * data.length);
        for (uint256 i = 0; i < data.length; i++) {
            out[2 * i] = digits[uint8(data[i]) >> 4];
            out[2 * i + 1] = digits[uint8(data[i]) & 15];
        }
        return string(out);
    }
}

contract SignedTest is Twins {
    Models models;

    function setUp() external {
        ours = address(SignedDeploy.deploy());
        theirs = address(new SignedTwin());
        models = new Models();
    }

    /// Words next to every limit of an `int24` and of an `int256`. Most are no
    /// `int24`, among them a negative one without the copies of its sign.
    function words() internal pure returns (int256[17] memory) {
        return [int256(0), 1, 2, 59, 60, 2 ** 23 - 1, 2 ** 23, 2 ** 24 - 1, type(int256).max, type(int256).max / 2,
            -1, -2, -60, -887272, -(2 ** 23), -(2 ** 23) - 1, type(int256).min];
    }

    function testOperators() external {
        string[12] memory names = ["add24", "sub24", "mul24", "div24", "mod24", "rank", "add256", "sub256", "mul256", "div256",
            "mod256", "between"];
        int256[17] memory xs = words();
        for (uint256 k = 0; k < names.length; k++) {
            string memory types = k < 6 ? "(int24,int24)" : k < 11 ? "(int256,int256)" : "(uint256,uint256)";
            for (uint256 i = 0; i < xs.length; i++) {
                for (uint256 j = 0; j < xs.length; j++) {
                    same(abi.encodeWithSignature(string.concat(names[k], types), xs[i], xs[j]));
                }
            }
        }
    }

    function testFuzzOperators(uint256 k, int256 a, int256 b, uint8 shift) external {
        string[5] memory names = ["add", "sub", "mul", "div", "mod"];
        same(abi.encodeWithSignature(string.concat(names[k % 5], "24(int24,int24)"), int24(a), int24(b)));
        same(abi.encodeWithSignature(string.concat(names[k % 5], "256(int256,int256)"), a >> shift, b >> (255 - shift)));
    }

    /// By name: the panics that a signed type has and an unsigned one has not.
    function testPanics() external {
        (, bytes memory least) = same(abi.encodeCall(ISigned.div24, (type(int24).min, -1)));
        (, bytes memory zero) = same(abi.encodeCall(ISigned.mod256, (type(int256).min, 0)));
        (bool fits, bytes memory none) = same(abi.encodeCall(ISigned.mod256, (type(int256).min, -1)));
        (bool ok, bytes memory dirty) = same(abi.encodeWithSignature("add24(int24,int24)", uint256(uint24(int24(-1))), 0));

        require(keccak256(least) == keccak256(abi.encodeWithSignature("Panic(uint256)", 0x11)));
        require(keccak256(zero) == keccak256(abi.encodeWithSignature("Panic(uint256)", 0x12)));
        require(fits && abi.decode(none, (int256)) == 0);
        require(!ok && dirty.length == 0);
    }

    function testCasts() external {
        int256[17] memory xs = words();
        for (uint256 i = 0; i < xs.length; i++) {
            for (uint256 bits = 0; bits < 256; bits += 8) {
                same(abi.encodeCall(ISigned.toI24, (xs[i] >> bits)));
                same(abi.encodeCall(ISigned.toU160, (xs[i] >> bits)));
                same(abi.encodeCall(ISigned.fromU256, (uint256(xs[i]) >> bits)));
            }
            same(abi.encodeWithSignature("widen(int24)", xs[i]));
            same(abi.encodeWithSignature("constants(int24)", xs[i]));
        }
    }

    /// Fields with a sign that share a slot, under a key with one.
    function testFuzzTicks(int24 at, int128 net, int128 more, int56 cumulative, int24 next, int8 level, uint256 dirt) external {
        uint256 base = member(bytes32(uint256(int256(at))), 1);
        // The slots hold other fields, which a write has to leave alone. The
        // byte of the flag is 0: Tarn reads only 1 as true.
        bytes32 full = bytes32(dirt & ~(uint256(0xff) << 88));
        for (uint256 i = 0; i < 3; i += 2) {
            vm.store(ours, bytes32(base + i), full);
            vm.store(theirs, bytes32(base + i), full);
        }

        same(abi.encodeCall(ISigned.setTick, (at, net, cumulative, next, level)));
        same(abi.encodeCall(ISigned.setTick, (at, more, -1, type(int24).min, -128)));
        same(abi.encodeCall(ISigned.ticks, (at)));

        for (uint256 i = 0; i < 3; i++) sameSlot(base + i);
        sameSlot(0);
    }

    function testFuzzOwed(address who, int256 a, int256 b) external {
        same(abi.encodeCall(ISigned.owe, (who, a)));
        same(abi.encodeCall(ISigned.owe, (who, b)));

        sameSlot(member(bytes32(uint256(uint160(who))), 2));
    }

    /// A struct with narrow members, where each word may be too large.
    function testStructs() external {
        uint256[6] memory xs = [uint256(0), 7, type(uint24).max, uint256(type(uint24).max) + 1, type(uint128).max, uint256(type(uint128).max) + 1];
        for (uint256 i = 0; i < 6; i++) {
            for (uint256 j = 0; j < 6; j++) {
                same(abi.encodeWithSignature("move((int24,int24,uint24),int128)", -5, 7, xs[i], xs[j]));
                same(abi.encodeWithSignature("move((int24,int24,uint24),int128)", xs[i], xs[j], 3000, -1));
                for (uint256 at = 0; at < 6; at++) {
                    uint256[6] memory m = [uint256(1), 2, 3, 4, 5, 6];
                    (m[at], m[(at + 1) % 6]) = (xs[i], xs[j]);
                    bytes32 id = keccak256(abi.encode(at, i, j));
                    same(abi.encodeWithSignature("store(bytes32,(uint128,uint128,uint128,uint128,uint128,uint128))", id, m));
                    for (uint256 k = 0; k < 3; k++) sameSlot(member(id, 3) + k);
                    same(abi.encodeCall(ISigned.rate, (address(models), id)));
                }
            }
        }
    }

    function testSignature() external {
        bytes32 digest = keccak256("digest");
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(7, digest);
        string memory call = "sign((uint8,bytes32,bytes32),bytes32)";

        (bool ok,) = same(abi.encodeWithSignature(call, v, r, s, digest));
        (, bytes memory invalid) = same(abi.encodeWithSignature(call, 29, r, s, digest));
        (, bytes memory wide) = same(abi.encodeWithSignature(call, uint256(v) + 256, r, s, digest));

        sameSlot(4);
        require(ok && wide.length == 0);
        require(keccak256(invalid) == keccak256(abi.encodeWithSignature("Error(string)", "invalid signature")));
    }

    /// An answer that is no `int24` reverts, as one to Solidity does.
    function testAnswer() external {
        int256[17] memory xs = words();
        for (uint256 i = 0; i < xs.length; i++) {
            models.set(xs[i]);
            same(abi.encodeCall(ISigned.spacing, (address(models), 60)));
        }
        same(abi.encodeCall(ISigned.spacing, (address(1), 60)));
        same(abi.encodeWithSignature("price(uint160,uint24)", type(uint160).max, 1));
        same(abi.encodeWithSignature("price(uint160,uint24)", type(uint160).max, 0));
        same(abi.encodeWithSignature("price(uint160,uint24)", 5, uint256(1) << 24));
        sameSlot(0);
    }
}

interface ISwapCallback {
    function uniswapV3SwapCallback(int256, int256, bytes calldata) external;
}

/// tests/ticks as one writes it in Solidity, with casts that check.
contract TicksTwin {
    struct TickInfo {
        uint128 liquidityGross;
        int128 liquidityNet;
        uint256 feeGrowthOutside;
        int56 tickCumulativeOutside;
        uint32 secondsOutside;
        bool initialized;
    }

    event Swap(address indexed sender, int256 amount0, int256 amount1, uint128 liquidity, int24 tick);

    error TickOrder(int24 tickLower, int24 tickUpper);
    error TickMisaligned(int24 tick);
    error Locked();
    error AmountSpecified(int256 amount);

    uint160 sqrtPriceX96;
    int24 tick;
    uint16 observationIndex;
    bool unlocked;
    uint128 liquidity;
    mapping(int24 => TickInfo) ticks;
    mapping(address => int256) owed;

    function unsigned(int256 x) private pure returns (uint128) {
        require(x >= 0 && x <= int256(uint256(type(uint128).max)));
        return uint128(uint256(x));
    }

    function initialize(int24 at) external {
        if (at < -887220 || at >= 887220) revert TickMisaligned(at);
        tick = at;
        unlocked = true;
    }

    function update(int24 at, int128 net) private {
        ticks[at].liquidityNet += net;
        ticks[at].initialized = true;
    }

    function mint(int24 tickLower, int24 tickUpper, int128 amount) external {
        if (tickLower >= tickUpper || tickLower < -887220 || tickUpper > 887220) revert TickOrder(tickLower, tickUpper);
        if (tickLower % 60 != 0 || tickUpper % 60 != 0) revert TickOrder(tickLower, tickUpper);
        update(tickLower, amount);
        update(tickUpper, -amount);
        uint256 sum = uint256(liquidity) + unsigned(tickLower <= tick && tick < tickUpper ? amount : int128(0));
        require(sum <= type(uint128).max);
        liquidity = uint128(sum);
    }

    function swap(bool zeroForOne, int256 amountSpecified) external returns (int256 amount0, int256 amount1) {
        if (amountSpecified <= 0) revert AmountSpecified(amountSpecified);
        if (!unlocked) revert Locked();
        int256 remaining = amountSpecified;
        int24 at = tick;
        uint128 active = liquidity;
        for (uint256 i = 0; i < 16; i++) {
            int256 cost = int256(uint256(active));
            if (remaining < cost) break;
            remaining -= cost;
            at += zeroForOne ? int24(-60) : int24(60);
            if (ticks[at].initialized) {
                int128 net = ticks[at].liquidityNet;
                active = unsigned(cost + (zeroForOne ? -net : net));
            }
        }
        tick = at;
        liquidity = active;
        int256 given = amountSpecified - remaining;
        owed[msg.sender] += given;
        (amount0, amount1) = zeroForOne ? (given, -given) : (-given, given);
        emit Swap(msg.sender, amount0, amount1, active, at);
    }

    function settle(int256 amount, bytes calldata data) external {
        int256 left = owed[msg.sender];
        if (amount <= 0 || amount > left) revert AmountSpecified(amount);
        owed[msg.sender] = left - amount;
        ISwapCallback(msg.sender).uniswapV3SwapCallback(amount, -amount, data);
    }

    function richest(address[] calldata who) external view returns (address best, bool any) {
        int256 most;
        for (uint256 i = 0; i < who.length; i++) {
            if (owed[who[i]] > most) (best, most, any) = (who[i], owed[who[i]], true);
        }
    }
}

contract TicksTest is Twins {
    bytes32 seen;

    function uniswapV3SwapCallback(int256 amount0, int256 amount1, bytes calldata) external {
        require(amount0 == -amount1, "signs");
        // The first of the two calls leaves what the second has to match.
        if (seen == 0) seen = keccak256(msg.data);
        else require(seen == keccak256(msg.data), "callback");
    }

    function setUp() external {
        ours = address(TicksDeploy.deploy());
        theirs = address(new TicksTwin());
    }

    function swap(bool down, int256 amount) private {
        same(abi.encodeCall(ITicks.swap, (down, amount)));
        sameSlot(0);
        sameSlot(1);
        sameSlot(member(bytes32(uint256(uint160(address(this)))), 3));
    }

    /// What a swap leaves is what `settle` takes, down to nothing.
    function testSettleTakesWhatASwapLeaves() external {
        same(abi.encodeCall(ITicks.initialize, (0)));
        same(abi.encodeCall(ITicks.mint, (-60, 60, 1000)));
        swap(true, 1500);

        (bool ok,) = same(abi.encodeCall(ITicks.settle, (1000, "")));
        (bool again,) = same(abi.encodeCall(ITicks.settle, (1, "")));

        require(ok && !again);
    }

    /// Down over ticks with and without liquidity, and up again past them.
    function testSwapCrossesTicks() external {
        same(abi.encodeCall(ITicks.initialize, (-30)));
        same(abi.encodeCall(ITicks.mint, (-120, 120, 1000)));
        same(abi.encodeCall(ITicks.mint, (-600, -60, 7000)));

        swap(true, 500);
        swap(true, 999);
        swap(true, 1000);
        swap(true, 20000);
        swap(true, type(int256).max);
        swap(false, 100000);
        swap(false, type(int256).max);
        swap(false, 0);
        swap(true, type(int256).min);
    }

    function testFuzzSwaps(int24 start, int24[4] calldata lower, int24[4] calldata width, uint96[4] calldata amount, uint256 ways, int256[4] calldata takes)
        external
    {
        same(abi.encodeCall(ITicks.initialize, (start % 2000)));
        for (uint256 i = 0; i < 4; i++) {
            int24 from = (lower[i] % 30) * 60;
            same(abi.encodeCall(ITicks.mint, (from, from + (width[i] % 20) * 60, int128(uint128(amount[i])))));
        }
        for (uint256 i = 0; i < 4; i++) swap(ways >> i & 1 == 1, takes[i] >> (ways >> (8 * i + 8) & 127));
    }

    function testMintRefuses() external {
        same(abi.encodeCall(ITicks.initialize, (887220)));
        same(abi.encodeCall(ITicks.initialize, (-887221)));
        same(abi.encodeCall(ITicks.swap, (true, 1)));
        same(abi.encodeCall(ITicks.initialize, (0)));
        same(abi.encodeCall(ITicks.mint, (60, 60, 1)));
        same(abi.encodeCall(ITicks.mint, (-887280, 60, 1)));
        same(abi.encodeCall(ITicks.mint, (-59, 60, 1)));
        same(abi.encodeCall(ITicks.mint, (-60, 61, 1)));
        same(abi.encodeCall(ITicks.mint, (-60, 60, -1)));
        same(abi.encodeCall(ITicks.mint, (-60, 60, type(int128).min)));
        same(abi.encodeCall(ITicks.mint, (-60, 60, type(int128).max)));
        same(abi.encodeCall(ITicks.mint, (-60, 60, type(int128).max)));
        same(abi.encodeWithSignature("mint(int24,int24,int128)", uint256(type(uint24).max), 60, 1));
        swap(true, 1);
    }

    function testCallback() external {
        bytes32 slot = bytes32(member(bytes32(uint256(uint160(address(this)))), 3));
        vm.store(ours, slot, bytes32(uint256(50)));
        vm.store(theirs, slot, bytes32(uint256(50)));

        (bool ok,) = same(abi.encodeCall(ITicks.settle, (20, "data of the swap")));
        (bool more,) = same(abi.encodeCall(ITicks.settle, (31, "")));

        require(ok && !more && seen != 0);
        sameSlot(uint256(slot));
    }

    /// The address and the flag that a loop carries.
    function testFuzzRichest(address[5] calldata who, int256[5] calldata owes) external {
        address[] memory all = new address[](5);
        for (uint256 i = 0; i < 5; i++) {
            bytes32 slot = bytes32(member(bytes32(uint256(uint160(who[i]))), 3));
            vm.store(ours, slot, bytes32(uint256(owes[i])));
            vm.store(theirs, slot, bytes32(uint256(owes[i])));
            all[i] = who[i];
        }

        same(abi.encodeCall(ITicks.richest, (all)));
        same(abi.encodeCall(ITicks.richest, (new address[](0))));
    }
}
