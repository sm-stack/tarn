// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// The proved bytes beside the original from solc 0.8.34, call by call. Both
// have the same address, and start each call from the same storage: that of the
// original. A call has to give the same
// answer or the same revert data, the same events of the pool and of the
// tokens, the same input of the callback and the same storage, slot for slot.
// `make compare` runs this after `make reference`. `make check` does not, as
// it needs the original.
struct Log {
    bytes32[] topics;
    bytes data;
    address emitter;
}

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function exists(string calldata path) external view returns (bool);
    function parseJsonAddress(string calldata json, string calldata key) external pure returns (address);
    function toString(uint256 value) external pure returns (string memory);
    function warp(uint256 timestamp) external;
    function etch(address target, bytes calldata code) external;
    function record() external;
    function accesses(address target) external returns (bytes32[] memory reads, bytes32[] memory writes);
    function load(address target, bytes32 slot) external view returns (bytes32);
    function store(address target, bytes32 slot, bytes32 value) external;
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function snapshotState() external returns (uint256);
    function revertToState(uint256 id) external returns (bool);
}

interface IPool {
    function initialize(uint160 sqrtPriceX96) external;
    function mint(address to, int24 lower, int24 upper, uint128 amount, bytes calldata data)
        external
        returns (uint256, uint256);
    function burn(int24 lower, int24 upper, uint128 amount) external returns (uint256, uint256);
    function collect(address to, int24 lower, int24 upper, uint128 amount0, uint128 amount1)
        external
        returns (uint128, uint128);
    function swap(address to, bool zeroForOne, int256 amount, uint160 limit, bytes calldata data)
        external
        returns (int256, int256);
    function flash(address to, uint256 amount0, uint256 amount1, bytes calldata data) external;
    function increaseObservationCardinalityNext(uint16 next) external;
    function setFeeProtocol(uint8 part0, uint8 part1) external;
    function collectProtocol(address to, uint128 amount0, uint128 amount1) external returns (uint128, uint128);
    function observe(uint32[] calldata secondsAgos) external view returns (int56[] memory, uint160[] memory);
    function snapshotCumulativesInside(int24 lower, int24 upper) external view returns (int56, uint160, uint32);
    function slot0() external view returns (uint160, int24, uint16, uint16, uint16, uint8, bool);
    function feeGrowthGlobal0X128() external view returns (uint256);
    function feeGrowthGlobal1X128() external view returns (uint256);
    function protocolFees() external view returns (uint128, uint128);
    function liquidity() external view returns (uint128);
    function ticks(int24 tick)
        external
        view
        returns (uint128, int128, uint256, uint256, int56, uint160, uint32, bool);
    function tickBitmap(int16 position) external view returns (uint256);
    function positions(bytes32 key) external view returns (uint128, uint256, uint256, uint128, uint128);
    function observations(uint256 index) external view returns (uint32, int56, uint160, bool);
    function factory() external view returns (address);
    function token0() external view returns (address);
    function token1() external view returns (address);
    function fee() external view returns (uint24);
    function tickSpacing() external view returns (int24);
    function maxLiquidityPerTick() external view returns (uint128);
}

/// A token that can answer in other ways than it should.
contract Token {
    event Transfer(address from, address to, uint256 amount);

    mapping(address => uint256) public balances;
    /// Of `transfer`: 0 true, 1 nothing, 2 false, 3 revert, 4 the word 2,
    /// 5 one byte, 6 two words. Of `balanceOf`: 7 one byte, 8 revert.
    uint256 public mode;

    function set(uint256 mode_) external {
        mode = mode_;
    }

    function give(address to, uint256 amount) external {
        balances[to] += amount;
    }

    function balanceOf(address who) external view returns (uint256) {
        uint256 m = mode;
        if (m == 7) {
            assembly {
                return(0, 1)
            }
        }
        require(m != 8, "balance");
        return balances[who];
    }

    function transfer(address to, uint256 amount) external {
        uint256 m = mode;
        require(m != 3, "transfer");
        balances[msg.sender] -= amount;
        balances[to] += amount;
        emit Transfer(msg.sender, to, amount);
        assembly {
            mstore(0, 1)
            mstore(32, 7)
            switch m
            case 1 { return(0, 0) }
            case 2 { mstore(0, 0) }
            case 4 { mstore(0, 2) }
            case 5 { return(31, 1) }
            case 6 { return(0, 64) }
            return(0, 32)
        }
    }
}

/// Deploys the pool as the factory does, owns the factory if it is the first,
/// calls the pool and pays for what it is asked.
contract Actor {
    event Asked(address pool, uint256 amount0, uint256 amount1, bytes data);
    event Again(bool ok, bytes out);

    Token token0;
    Token token1;
    address public owner;
    uint24 fee;
    int24 spacing;
    /// What is left of what the pool asks for, and what it is called with
    /// again from inside.
    uint256 short0;
    uint256 short1;
    uint256 more;
    bytes again;

    constructor(Token token0_, Token token1_, address owner_) {
        (token0, token1, owner) = (token0_, token1_, owner_ == address(0) ? address(this) : owner_);
    }

    function set(uint24 fee_, int24 spacing_) external {
        (fee, spacing) = (fee_, spacing_);
    }

    function plan(uint256 short0_, uint256 short1_, uint256 more_, bytes calldata again_) external {
        (short0, short1, more, again) = (short0_, short1_, more_, again_);
    }

    function parameters() external view returns (address, address, address, uint24, int24) {
        return (address(this), address(token0), address(token1), fee, spacing);
    }

    function deploy(bytes memory code) external returns (address pool) {
        assembly {
            pool := create(0, add(code, 32), mload(code))
        }
    }

    function send(address pool, bytes memory data) external returns (bool ok, bytes memory out) {
        return pool.call(data);
    }

    function viaDelegate(address pool, bytes memory data) external returns (bool ok, bytes memory out) {
        return pool.delegatecall(data);
    }

    function pay(uint256 amount0, uint256 amount1) private {
        amount0 = amount0 > short0 ? amount0 - short0 : 0;
        amount1 = amount1 > short1 ? amount1 - short1 : 0;
        if (amount0 > 0) token0.give(msg.sender, amount0);
        if (amount1 > 0) token1.give(msg.sender, amount1);
        bytes memory data = again;
        if (data.length > 0) {
            (bool ok, bytes memory out) = msg.sender.call(data);
            emit Again(ok, out);
        }
    }

    function uniswapV3MintCallback(uint256 owed0, uint256 owed1, bytes calldata data) external {
        emit Asked(msg.sender, owed0, owed1, data);
        require(more != 1, "no");
        pay(owed0, owed1);
    }

    function uniswapV3SwapCallback(int256 delta0, int256 delta1, bytes calldata data) external {
        emit Asked(msg.sender, uint256(delta0), uint256(delta1), data);
        require(more != 1, "no");
        pay(delta0 > 0 ? uint256(delta0) : 0, delta1 > 0 ? uint256(delta1) : 0);
    }

    // Tokens lent went to an address that keeps them, so they are paid too.
    function uniswapV3FlashCallback(uint256 fee0, uint256 fee1, bytes calldata data) external {
        emit Asked(msg.sender, fee0, fee1, data);
        require(more != 1, "no");
        (uint256 lent0, uint256 lent1) = data.length == 64 ? abi.decode(data, (uint256, uint256)) : (0, 0);
        pay(lent0 + fee0 + more, lent1 + fee1 + more);
    }
}

/// Puts the code of each facet at its address, where the pool is a router and
/// facets. The constructor of the pool reverts if one is missing or has other code.
function placeFacets(Vm vm) {
    if (!vm.exists("out/facets.json")) return;
    string memory list = vm.readFile("out/facets.json");
    for (uint256 i = 0; vm.exists(string.concat("out/Facet", vm.toString(i), ".hex")); i++) {
        string memory at = string.concat("$[", vm.toString(i), "]");
        bytes memory code = vm.parseBytes(string.concat("0x", vm.readFile(string.concat("out/Facet", vm.toString(i), ".hex"))));
        vm.etch(vm.parseJsonAddress(list, string.concat(at, ".address")), code);
    }
}

/// The two codes at one address, and one call on each.
abstract contract Pair {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint160 constant ONE = 2 ** 96;
    uint160 constant MIN = 4295128739;
    uint160 constant MAX = 1461446703485210103287273052203988822378723970342;
    int24 constant TOP = 887272;
    address constant KEEPS = address(0xBEEF);

    string constant TARN = "out/Creation.hex";
    string constant SOLC = "../reference/upstream/out/b1-200/UniswapV3Pool.bin";

    Token token0;
    Token token1;
    /// The owner of the factory, who deploys the pool, and someone else.
    Actor owner;
    Actor other;
    address pool;
    bytes tarn;
    bytes solc;
    uint256 time;

    struct Seen {
        bool ok;
        bytes answer;
        bytes32 logs;
        bytes32[] slots;
        bytes32[] values;
    }

    function hexed(string memory path) internal view returns (bytes memory) {
        bytes memory text = bytes(vm.readFile(path));
        if (text.length > 1 && text[1] == "x") return vm.parseBytes(string(text));
        return vm.parseBytes(string.concat("0x", string(text)));
    }

    function arrange(uint24 fee, int24 spacing) internal {
        token0 = new Token();
        token1 = new Token();
        owner = new Actor(token0, token1, address(0));
        other = new Actor(token0, token1, address(owner));
        owner.set(fee, spacing);
        time = 1_700_000_000;
        vm.warp(time);
        placeFacets(vm);
        // Both are created from one state, so at one address.
        uint256 before = vm.snapshotState();
        bytes memory given = abi.encode(address(owner), token0, token1, fee, spacing);
        address made = owner.deploy(bytes.concat(hexed(TARN), given));
        require(made != address(0), "Tarn: no pool");
        bytes memory code = made.code;
        vm.revertToState(before);
        pool = owner.deploy(hexed(SOLC));
        require(pool == made, "two addresses");
        (tarn, solc) = (code, pool.code);
    }

    function start(uint160 price) internal {
        arrange(3000, 60);
        must(owner, abi.encodeCall(IPool.initialize, (price)));
    }

    function pass(uint256 seconds_) internal {
        time += seconds_;
        vm.warp(time);
    }

    function run(Actor who, bytes memory data) private returns (Seen memory s) {
        vm.record();
        vm.recordLogs();
        (s.ok, s.answer) = who.send(pool, data);
        (, s.slots) = vm.accesses(pool);
        s.values = new bytes32[](s.slots.length);
        for (uint256 i; i < s.slots.length; i++) s.values[i] = vm.load(pool, s.slots[i]);
        Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i; i < logs.length; i++) {
            s.logs = keccak256(abi.encode(s.logs, logs[i].emitter, logs[i].topics, logs[i].data));
        }
    }

    function agree(Seen memory s) private view {
        for (uint256 i; i < s.slots.length; i++) {
            require(vm.load(pool, s.slots[i]) == s.values[i], "storage");
        }
    }

    /// One call on both. The state goes on from that of the original.
    function same(Actor who, bytes memory data) internal returns (bool ok, bytes memory answer) {
        uint256 before = vm.snapshotState();
        Seen memory b = run(who, data);
        vm.revertToState(before);

        before = vm.snapshotState();
        vm.etch(pool, tarn);
        Seen memory a = run(who, data);
        agree(b);
        vm.revertToState(before);

        require(keccak256(pool.code) == keccak256(solc), "the original is back");
        run(who, data);
        agree(a);
        require(a.ok == b.ok, "outcome");
        require(keccak256(a.answer) == keccak256(b.answer), "answer");
        require(a.logs == b.logs, "events");
        return (b.ok, b.answer);
    }

    function must(Actor who, bytes memory data) internal returns (bytes memory answer) {
        bool ok;
        (ok, answer) = same(who, data);
        require(ok, "reverts");
    }

    function fails(Actor who, bytes memory data, bytes memory why) internal {
        (bool ok, bytes memory answer) = same(who, data);
        require(!ok, "returns");
        require(keccak256(answer) == keccak256(why), "another reason");
    }

    function trade(bool zeroForOne, int256 amount, uint160 limit) internal pure returns (bytes memory) {
        return abi.encodeCall(IPool.swap, (KEEPS, zeroForOne, amount, limit, "more data"));
    }

    function swap(bool zeroForOne, int256 amount, uint160 limit) internal returns (bool ok) {
        (ok,) = same(other, trade(zeroForOne, amount, limit));
    }

    function ago(uint32 a, uint32 b, uint32 c) internal pure returns (bytes memory) {
        uint32[] memory list = new uint32[](3);
        (list[0], list[1], list[2]) = (a, b, c);
        return abi.encodeCall(IPool.observe, (list));
    }

    function named(string memory error_) internal pure returns (bytes memory) {
        return abi.encodeWithSignature(string.concat(error_, "()"));
    }

    function panic() internal pure returns (bytes memory) {
        return abi.encodeWithSignature("Panic(uint256)", 0x11);
    }

    function key(address who, int24 lower, int24 upper) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked(who, lower, upper));
    }

    function mint(address to, int24 lower, int24 upper, uint128 amount) internal pure returns (bytes memory) {
        return abi.encodeCall(IPool.mint, (to, lower, upper, amount, "some data"));
    }

    function burn(int24 lower, int24 upper, uint128 amount) internal pure returns (bytes memory) {
        return abi.encodeCall(IPool.burn, (lower, upper, amount));
    }

    function collect(int24 lower, int24 upper) internal pure returns (bytes memory) {
        return abi.encodeCall(IPool.collect, (KEEPS, lower, upper, type(uint128).max, type(uint128).max));
    }

    function lend(uint256 amount0, uint256 amount1) internal pure returns (bytes memory) {
        return abi.encodeCall(IPool.flash, (KEEPS, amount0, amount1, abi.encode(amount0, amount1)));
    }

    /// Every getter, for a range and an index.
    function look(int24 lower, int24 upper, uint256 index) internal {
        must(other, abi.encodeCall(IPool.slot0, ()));
        must(other, abi.encodeCall(IPool.feeGrowthGlobal0X128, ()));
        must(other, abi.encodeCall(IPool.feeGrowthGlobal1X128, ()));
        must(other, abi.encodeCall(IPool.protocolFees, ()));
        must(other, abi.encodeCall(IPool.liquidity, ()));
        must(other, abi.encodeCall(IPool.ticks, (lower)));
        must(other, abi.encodeCall(IPool.ticks, (upper)));
        must(other, abi.encodeCall(IPool.tickBitmap, (int16(lower >> 8))));
        must(other, abi.encodeCall(IPool.positions, (key(address(owner), lower, upper))));
        must(other, abi.encodeCall(IPool.positions, (key(address(other), lower, upper))));
        same(other, abi.encodeCall(IPool.observations, (index)));
        same(other, abi.encodeCall(IPool.snapshotCumulativesInside, (lower, upper)));
    }
}

contract PoolTest is Pair {
    function test_immutables() public {
        uint24[4] memory fees = [uint24(100), 500, 3000, 10000];
        int24[4] memory spacings = [int24(1), 10, 60, 200];
        for (uint256 i; i < 4; i++) {
            arrange(fees[i], spacings[i]);
            must(other, abi.encodeCall(IPool.factory, ()));
            must(other, abi.encodeCall(IPool.token0, ()));
            must(other, abi.encodeCall(IPool.token1, ()));
            require(abi.decode(must(other, abi.encodeCall(IPool.fee, ())), (uint24)) == fees[i], "fee");
            require(abi.decode(must(other, abi.encodeCall(IPool.tickSpacing, ())), (int24)) == spacings[i], "spacing");
            must(other, abi.encodeCall(IPool.maxLiquidityPerTick, ()));
        }
    }

    function test_aPoolWithoutAPriceIsLocked() public {
        arrange(3000, 60);
        fails(owner, mint(address(owner), -60, 60, 1), named("LOK"));
        fails(owner, burn(-60, 60, 1), named("LOK"));
        fails(owner, collect(-60, 60), named("LOK"));
        fails(owner, lend(1, 1), named("LOK"));
        fails(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (4)), named("LOK"));
        fails(owner, trade(true, 1, MIN + 1), named("LOK"));
        fails(owner, trade(true, 0, MIN + 1), named("AS"));
        fails(owner, ago(0, 0, 0), named("I"));
        fails(owner, abi.encodeCall(IPool.setFeeProtocol, (4, 4)), named("LOK"));
        fails(owner, abi.encodeCall(IPool.collectProtocol, (KEEPS, 1, 1)), named("LOK"));
        look(-60, 60, 0);
    }

    function test_initialize() public {
        arrange(3000, 60);
        fails(owner, abi.encodeCall(IPool.initialize, (0)), named("R"));
        fails(owner, abi.encodeCall(IPool.initialize, (MIN - 1)), named("R"));
        fails(owner, abi.encodeCall(IPool.initialize, (MAX)), named("R"));
        must(owner, abi.encodeCall(IPool.initialize, (MAX - 1)));
        fails(owner, abi.encodeCall(IPool.initialize, (ONE)), named("AI"));
        look(-60, 60, 0);
    }

    function test_mintAroundBelowAndAbove() public {
        start(ONE);
        int24[2][6] memory ranges =
            [[int24(-600), 600], [int24(-1200), -600], [int24(600), 1200], [int24(0), 60], [int24(-60), 0], [int24(-887220), 887220]];
        for (uint256 i; i < 6; i++) {
            pass(12);
            must(owner, mint(address(owner), ranges[i][0], ranges[i][1], 1e18));
            must(other, mint(address(owner), ranges[i][0], ranges[i][1], 7));
            look(ranges[i][0], ranges[i][1], i);
        }
        for (uint256 i; i < 6; i++) {
            pass(12);
            must(owner, burn(ranges[i][0], ranges[i][1], 5e17));
            must(owner, burn(ranges[i][0], ranges[i][1], 5e17 + 7));
            must(owner, collect(ranges[i][0], ranges[i][1]));
            look(ranges[i][0], ranges[i][1], i);
        }
    }

    function test_whatMintRefuses() public {
        start(ONE);
        fails(owner, mint(address(owner), -60, 60, 0), "");
        fails(owner, mint(address(owner), 60, 60, 1), named("TLU"));
        fails(owner, mint(address(owner), -887280, 60, 1), named("TLM"));
        fails(owner, mint(address(owner), -60, 887280, 1), named("TUM"));
        fails(owner, mint(address(owner), -61, 60, 1), "");
        fails(owner, mint(address(owner), -60, 61, 1), "");
        fails(owner, mint(address(owner), -60, 60, 2 ** 127), "");
        fails(owner, mint(address(owner), -60, 60, 2 ** 127 - 1), named("LO"));
        // Before the sum is compared with what a tick may have, it is made.
        owner.plan(1, 0, 0, "");
        fails(owner, mint(address(owner), -60, 60, 1e18), named("M0"));
        owner.plan(0, 1, 0, "");
        fails(owner, mint(address(owner), -60, 60, 1e18), named("M1"));
        owner.plan(0, 0, 1, "");
        fails(owner, mint(address(owner), -60, 60, 1e18), abi.encodeWithSignature("Error(string)", "no"));
        owner.plan(0, 0, 0, "");
        token0.set(7);
        fails(owner, mint(address(owner), -60, 60, 1e18), "");
        token0.set(8);
        fails(owner, mint(address(owner), -60, 60, 1e18), "");
        token0.set(0);
        must(owner, mint(address(owner), -60, 60, 1e18));
    }

    function test_whatBurnRefuses() public {
        start(ONE);
        fails(owner, burn(-60, 60, 0), named("NP"));
        fails(owner, burn(-60, 60, 1), panic());
        fails(owner, burn(-60, 60, 2 ** 127), "");
        must(owner, mint(address(owner), -60, 60, 1e18));
        fails(owner, burn(-60, 60, 1e18 + 1), panic());
        fails(other, burn(-60, 60, 1), panic());
        fails(owner, burn(60, -60, 1), named("TLU"));
        must(owner, burn(-60, 60, 0));
    }

    function test_theLock() public {
        start(ONE);
        must(owner, mint(address(owner), -600, 600, 1e18));
        bytes[9] memory calls = [
            mint(address(owner), -60, 60, 1),
            burn(-600, 600, 1),
            collect(-600, 600),
            lend(1, 1),
            abi.encodeCall(IPool.increaseObservationCardinalityNext, (9)),
            abi.encodeCall(IPool.setFeeProtocol, (4, 4)),
            abi.encodeCall(IPool.collectProtocol, (KEEPS, 1, 1)),
            abi.encodeCall(IPool.initialize, (ONE)),
            trade(true, 1000, MIN + 1)
        ];
        // From both callbacks, and what is read in one: `unlocked` is false.
        for (uint256 i; i < 9; i++) {
            owner.plan(0, 0, 0, calls[i]);
            must(owner, trade(i % 2 == 0, 1000, i % 2 == 0 ? MIN + 1 : MAX - 1));
            must(owner, mint(address(owner), -600, 600, 1e18));
            must(owner, lend(1000, 2000));
        }
        owner.plan(0, 0, 0, abi.encodeCall(IPool.slot0, ()));
        must(owner, mint(address(owner), -600, 600, 1e18));
        owner.plan(0, 0, 0, abi.encodeCall(IPool.liquidity, ()));
        must(owner, lend(1000, 2000));
        owner.plan(0, 0, 0, "");
        must(owner, burn(-600, 600, 1));
    }

    function test_feesOfSwapsAndLoans() public {
        start(ONE);
        must(owner, mint(address(owner), -600, 600, 1e20));
        must(other, mint(address(other), -1200, 60, 3e20));
        must(owner, abi.encodeCall(IPool.setFeeProtocol, (4, 10)));
        for (uint256 i; i < 4; i++) {
            pass(12);
            require(swap(i % 2 == 0, 1e18, i % 2 == 0 ? MIN + 1 : MAX - 1), "swap");
            must(owner, lend(1e17 * i, 3e17));
            must(owner, burn(-600, 600, 0));
            must(other, burn(-1200, 60, 1e18));
            look(-600, 600, i);
        }
        must(owner, collect(-600, 600));
        must(other, abi.encodeCall(IPool.collect, (KEEPS, -1200, 60, 5, 0)));
        must(other, collect(-1200, 60));
        must(owner, abi.encodeCall(IPool.collectProtocol, (KEEPS, 5, type(uint128).max)));
        must(owner, abi.encodeCall(IPool.collectProtocol, (KEEPS, type(uint128).max, type(uint128).max)));
        must(owner, abi.encodeCall(IPool.collectProtocol, (KEEPS, type(uint128).max, type(uint128).max)));
        look(-1200, 60, 0);
    }

    function test_pricesOverManyTicks() public {
        start(ONE);
        for (int24 i = -5; i < 5; i++) must(owner, mint(address(owner), i * 60, i * 60 + 120, 1e18));
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (6)));
        for (uint256 i; i < 8; i++) {
            pass(100);
            require(swap(i % 3 != 0, 6e15, i % 3 != 0 ? MIN + 1 : MAX - 1), "swap");
            int24 at = (int24(int256(i)) - 5) * 60;
            must(owner, burn(at, at + 120, 1e18));
            must(owner, collect(at, at + 120));
            must(owner, mint(address(owner), at, at + 120, 4e17));
            look(at, at + 120, i);
        }
    }

    /// Forty ticks in use, sixty apart. An exact input and an exact output,
    /// each way, as far as the first, the tenth, the twentieth and the
    /// thirtieth of them.
    function test_swapsAcrossTicks() public {
        start(ONE);
        for (int24 i = -40; i < 40; i++) must(owner, mint(address(owner), i * 60, i * 60 + 60, 1e18));
        must(owner, abi.encodeCall(IPool.setFeeProtocol, (4, 6)));
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (3)));
        uint8[4] memory crossed = [1, 10, 20, 30];
        for (uint256 i; i < 4; i++) {
            for (uint256 way; way < 4; way++) {
                pass(12);
                bool down = way % 2 == 0;
                int256 size = int256(uint256(crossed[i])) * 3e15 + 1e15;
                must(owner, trade(down, way < 2 ? size : -size, down ? MIN + 1 : MAX - 1));
                must(other, ago(0, 5, 12));
                // Back to where it was, by the limit.
                pass(12);
                must(owner, trade(!down, 1e24, ONE));
                look(-60, 60, way);
            }
        }
    }

    /// Until nothing is left on the way, to the last price of each side.
    function test_swapsToTheEnds() public {
        start(ONE);
        must(owner, mint(address(owner), -887220, 887220, 1e6));
        must(owner, mint(address(owner), -887220, -886800, 1e6));
        pass(12);
        must(owner, trade(true, type(int128).max, MIN + 1));
        pass(12);
        must(owner, trade(false, type(int128).max, MAX - 1));
        must(owner, trade(true, -5, MIN + 1));
        same(owner, trade(true, type(int256).min, MIN + 1));
        same(owner, trade(false, type(int256).max, MAX - 1));
    }

    function test_whatSwapRefuses() public {
        start(ONE);
        bytes memory limit = abi.encodeWithSignature("Error(string)", "SPL");
        fails(owner, trade(true, 0, MIN + 1), named("AS"));
        fails(owner, trade(true, 1, ONE), limit);
        fails(owner, trade(true, 1, MIN), limit);
        fails(owner, trade(false, 1, ONE), limit);
        fails(owner, trade(false, 1, MAX), limit);
        // No liquidity: the price moves and nothing is paid.
        must(owner, trade(true, 1e18, ONE / 2));
        must(owner, trade(false, 1e18, ONE));
        must(owner, mint(address(owner), -600, 600, 1e18));
        owner.plan(1, 0, 0, "");
        fails(owner, trade(true, 1e15, MIN + 1), named("IIA"));
        owner.plan(0, 1, 0, "");
        fails(owner, trade(false, 1e15, MAX - 1), named("IIA"));
        owner.plan(0, 0, 1, "");
        fails(owner, trade(false, 1e15, MAX - 1), abi.encodeWithSignature("Error(string)", "no"));
        owner.plan(0, 0, 0, "");
        for (uint256 mode = 1; mode < 9; mode++) {
            token1.set(mode);
            same(owner, trade(true, 1e15, MIN + 1));
            same(owner, trade(false, 1e15, MAX - 1));
        }
    }

    function test_observe() public {
        start(ONE);
        must(owner, ago(0, 0, 0));
        fails(owner, ago(1, 0, 0), named("OLD"));
        must(owner, mint(address(owner), -600, 600, 1e18));
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (7)));
        for (uint256 i; i < 12; i++) {
            pass(100 + i);
            must(owner, trade(i % 3 == 0, 1e16, i % 3 == 0 ? MIN + 1 : MAX - 1));
            pass(i);
            for (uint32 s; s < 800; s += 97) same(other, ago(s, s + 50, 0));
            must(other, abi.encodeCall(IPool.observe, (new uint32[](0))));
        }
        // Past 2^32 seconds.
        pass(2 ** 32 - 1_700_000_000 % 2 ** 32 - 50);
        must(owner, trade(true, 1e10, MIN + 1));
        pass(100);
        for (uint32 s; s < 400; s += 45) same(other, ago(s, 100, 101));
    }

    /// Arrays that Solidity does not encode.
    function test_whatObserveDecodes() public {
        start(ONE);
        bytes4 observe = IPool.observe.selector;
        fails(owner, abi.encodePacked(observe), "");
        fails(owner, abi.encodePacked(observe, uint256(32)), "");
        fails(owner, abi.encodePacked(observe, uint256(32), uint256(1)), "");
        fails(owner, abi.encodePacked(observe, uint256(32), uint256(1), uint256(2 ** 32)), "");
        fails(owner, abi.encodePacked(observe, uint256(2 ** 64), uint256(0)), "");
        fails(owner, abi.encodePacked(observe, uint256(2 ** 256 - 1), uint256(0)), "");
        fails(owner, abi.encodePacked(observe, uint256(32), uint256(2 ** 64)), "");
        must(owner, abi.encodePacked(observe, uint256(32), uint256(0)));
        must(owner, abi.encodePacked(observe, uint256(64), uint256(9), uint256(1), uint256(0)));
        must(owner, abi.encodePacked(observe, uint256(0), uint256(0)));
        must(owner, abi.encodePacked(observe, uint256(33), uint8(0), uint256(1), uint256(0)));
    }

    function test_whatFlashRefuses() public {
        start(ONE);
        fails(owner, lend(0, 0), named("L"));
        must(owner, mint(address(owner), -600, 600, 1e18));
        must(owner, lend(0, 0));
        owner.plan(1, 0, 0, "");
        fails(owner, lend(1000, 1000), named("F0"));
        owner.plan(0, 1, 0, "");
        fails(owner, lend(1000, 1000), named("F1"));
        owner.plan(0, 0, 1, "");
        fails(owner, lend(1000, 1000), abi.encodeWithSignature("Error(string)", "no"));
        owner.plan(0, 0, 1e15, "");
        must(owner, lend(1000, 1000));
        fails(owner, lend(1e30, 0), named("TF"));
        owner.plan(0, 0, 0, "");
        for (uint256 mode = 1; mode < 9; mode++) {
            token1.set(mode);
            same(owner, lend(1000, 1000));
        }
    }

    function test_answersOfTheTokens() public {
        start(ONE);
        must(owner, mint(address(owner), -600, 600, 1e18));
        must(owner, burn(-600, 600, 1e17));
        bytes[7] memory why = [bytes(""), "", named("TF"), named("TF"), "", "", ""];
        bytes memory data = abi.encodeCall(IPool.collect, (KEEPS, -600, 600, 10, 10));
        for (uint256 mode; mode < 7; mode++) {
            token0.set(mode);
            if (mode < 2 || mode == 6) must(owner, data);
            else fails(owner, data, why[mode]);
        }
    }

    function test_theOracle() public {
        start(ONE);
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (0)));
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (5)));
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (4)));
        must(owner, abi.encodeCall(IPool.increaseObservationCardinalityNext, (40)));
        for (uint256 i; i < 8; i++) {
            pass(i % 3 == 0 ? 0 : 1000);
            must(owner, mint(address(owner), -600, 600, 1e18));
            look(-600, 600, i);
        }
        // Past 2^32 seconds.
        pass(2 ** 32 - 5000);
        must(owner, mint(address(owner), -600, 600, 1e18));
        look(-600, 600, 1);
        fails(owner, abi.encodeCall(IPool.observations, (65535)), "");
        must(owner, abi.encodeCall(IPool.observations, (65534)));
        fails(owner, abi.encodeCall(IPool.snapshotCumulativesInside, (-60, 60)), "");
        fails(owner, abi.encodeCall(IPool.snapshotCumulativesInside, (60, 60)), named("TLU"));
    }

    function test_theOwnerOfTheFactory() public {
        start(ONE);
        fails(other, abi.encodeCall(IPool.setFeeProtocol, (4, 4)), "");
        fails(other, abi.encodeCall(IPool.collectProtocol, (KEEPS, 1, 1)), "");
        for (uint8 i; i < 12; i++) same(owner, abi.encodeCall(IPool.setFeeProtocol, (i, 11 - i)));
        fails(owner, abi.encodeCall(IPool.setFeeProtocol, (3, 4)), "");
        must(owner, abi.encodeCall(IPool.setFeeProtocol, (0, 10)));
        must(owner, abi.encodeCall(IPool.collectProtocol, (KEEPS, 1, 1)));
    }

    function test_noDelegateCall() public {
        start(ONE);
        must(owner, mint(address(owner), -600, 600, 1e18));
        // The proxy has the pool's storage as far as these get.
        bytes32 slot = vm.load(pool, bytes32(0));
        vm.store(address(owner), bytes32(0), slot);
        bytes[5] memory calls = [
            burn(-600, 600, 0), abi.encodeCall(IPool.snapshotCumulativesInside, (-600, 600)), lend(1, 1),
            trade(true, 1000, MIN + 1), ago(0, 0, 0)
        ];
        for (uint256 i; i < 5; i++) {
            (bool ok, bytes memory out) = owner.viaDelegate(pool, calls[i]);
            vm.etch(pool, tarn);
            (bool ok_, bytes memory out_) = owner.viaDelegate(pool, calls[i]);
            vm.etch(pool, solc);
            require(!ok && !ok_ && out.length == 0 && out_.length == 0, "delegated");
        }
    }

    /// Nothing is sent with a call, and no other selector is known.
    function test_theEntry() public {
        start(ONE);
        fails(owner, "", "");
        fails(owner, hex"1698ee", "");
        fails(owner, hex"deadbeef", "");
        fails(owner, abi.encodePacked(IPool.burn.selector, uint256(1)), "");
        fails(owner, abi.encodePacked(IPool.burn.selector, uint256(2 ** 23), uint256(1), uint256(1)), "");
        fails(owner, abi.encodePacked(IPool.positions.selector), "");
    }
}

/// Calls drawn from one number, on a pool that swaps move.
contract RandomTest is Pair {
    uint256 state;

    function draw(uint256 below) internal returns (uint256) {
        state = uint256(keccak256(abi.encode(state)));
        return state % below;
    }

    function amount() internal returns (uint128) {
        uint256 bits = draw(8) == 0 ? 128 : 70;
        return uint128(uint256(keccak256(abi.encode(draw(2 ** 255)))) >> (256 - draw(bits + 1)));
    }

    function tick(int24 spacing) internal returns (int24 t) {
        t = (int24(int256(draw(9))) - 4) * spacing;
        uint256 kind = draw(24);
        if (kind == 0) t += 1;
        if (kind == 1) t = (TOP / spacing) * spacing;
        if (kind == 2) t = -(TOP / spacing) * spacing;
        if (kind == 3) t = TOP + 1;
    }

    function testFuzz_sameCalls(uint256 seed) public {
        // Arrange
        state = seed;
        uint256 kind = draw(4);
        int24 spacing = [int24(1), 10, 60, 200][kind];
        arrange([uint24(100), 500, 3000, 10000][kind], spacing);
        uint160 price = draw(4) == 0 ? uint160(MIN + draw(MAX - MIN)) : uint160(uint256(ONE) * (990 + draw(20)) / 1000);
        must(owner, abi.encodeCall(IPool.initialize, (price)));
        must(owner, mint(address(owner), -4 * spacing, 4 * spacing, 1e19));

        // Act, Assert
        for (uint256 i; i < 16; i++) {
            pass(draw(3) == 0 ? 0 : draw(5000));
            Actor who = draw(3) == 0 ? other : owner;
            (int24 a, int24 b) = (tick(spacing), tick(spacing));
            if (a > b && draw(16) != 0) (a, b) = (b, a);
            uint256 what = draw(12);
            bytes memory data;
            if (what < 3) data = abi.encodeCall(IPool.mint, (address(who), a, b, amount(), random()));
            else if (what < 5) data = burn(a, b, draw(3) == 0 ? 0 : amount());
            else if (what == 5) data = abi.encodeCall(IPool.collect, (KEEPS, a, b, amount(), amount()));
            else if (what == 6) data = lend(amount(), amount());
            else if (what == 7) data = abi.encodeCall(IPool.setFeeProtocol, (uint8(draw(12)), uint8(draw(12))));
            else if (what == 8) data = abi.encodeCall(IPool.collectProtocol, (KEEPS, amount(), amount()));
            else if (what == 9) data = abi.encodeCall(IPool.increaseObservationCardinalityNext, (uint16(draw(12))));
            else {
                int256 size = int256(uint256(amount()));
                if (draw(3) == 0) size = -size;
                uint160 limit = what == 10 ? MIN + 1 : MAX - 1;
                if (draw(3) == 0) limit = uint160(uint256(ONE) * (960 + draw(80)) / 1000);
                data = abi.encodeCall(IPool.swap, (KEEPS, what == 10, size, limit, random()));
            }
            same(who, data);
            if (draw(4) == 0) look(a, b, draw(12));
            if (draw(3) == 0) same(other, ago(uint32(draw(20000)), uint32(draw(200)), uint32(draw(40000))));
        }
    }

    function random() internal returns (bytes memory out) {
        out = new bytes(draw(100));
        for (uint256 i; i < out.length; i++) out[i] = bytes1(uint8(draw(256)));
    }
}
