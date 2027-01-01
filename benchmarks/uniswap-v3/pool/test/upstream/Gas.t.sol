// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// What each call costs on the proved bytes, on the original from solc 0.8.34
// and on the pool as deployed on mainnet. Each pool has tokens and a caller of
// its own and gets the same calls, each a transaction. The gas is that of the
// call to the pool as its caller sees it, with what the tokens and the
// callback spend, which is the same for all. `make gas` prints the table.
import {Vm, IPool, placeFacets} from "./Pool.t.sol";

interface Text {
    function toString(uint256 value) external pure returns (string memory);
}

contract Token {
    mapping(address => uint256) public balanceOf;

    function give(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// Deploys a pool as the factory does and pays for what it is asked.
contract User {
    Token public token0;
    Token public token1;

    constructor() {
        (token0, token1) = (new Token(), new Token());
        token0.give(address(this), 1e30);
        token1.give(address(this), 1e30);
    }

    function owner() external view returns (address) {
        return address(this);
    }

    function parameters() external view returns (address, address, address, uint24, int24) {
        return (address(this), address(token0), address(token1), 3000, 60);
    }

    function deploy(bytes memory code, bool tarn) external returns (address pool, uint256 spent) {
        // B0 and B1 call parameters() on the deployer during construction.
        if (tarn) {
            code = bytes.concat(code, abi.encode(address(this), token0, token1, uint24(3000), int24(60)));
        }
        spent = gasleft();
        assembly {
            pool := create(0, add(code, 32), mload(code))
        }
        spent -= gasleft();
        require(pool != address(0), "no pool");
    }

    function send(address pool, bytes memory data) external returns (bool ok, bytes memory out, uint256 spent) {
        spent = gasleft();
        (ok, out) = pool.call(data);
        spent -= gasleft();
    }

    function pay(uint256 amount0, uint256 amount1) private {
        if (amount0 > 0) token0.transfer(msg.sender, amount0);
        if (amount1 > 0) token1.transfer(msg.sender, amount1);
    }

    function uniswapV3MintCallback(uint256 owed0, uint256 owed1, bytes calldata) external {
        pay(owed0, owed1);
    }

    function uniswapV3SwapCallback(int256 delta0, int256 delta1, bytes calldata) external {
        pay(delta0 > 0 ? uint256(delta0) : 0, delta1 > 0 ? uint256(delta1) : 0);
    }

    function uniswapV3FlashCallback(uint256 fee0, uint256 fee1, bytes calldata) external {
        pay(1000 + fee0, 2000 + fee1);
    }
}

contract GasTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint160 constant ONE = 2 ** 96;
    uint160 constant MIN = 4295128739;
    uint160 constant MAX = 1461446703485210103287273052203988822378723970342;
    /// In the place of the caller, who has another address for each pool.
    address constant OWNER = address(0x0123456789012345678901234567890123456789);

    /// Forge prints it as a line of a log.
    event log(string line);

    User[5] users;
    address[5] pools;

    function test_gas() public {
        string[5] memory files = [
            "out/Creation.hex",
            "../reference/upstream/out/b1-200/UniswapV3Pool.bin",
            "../reference/upstream/out/b1-2000/UniswapV3Pool.bin",
            "../reference/upstream/out/b1-999999/UniswapV3Pool.bin",
            "../reference/upstream/out/b0.creation.hex"
        ];
        placeFacets(vm);
        uint256[5] memory spent;
        emit log("| Call | Tarn | B1, 200 runs | B1, 2,000 runs | B1, 999,999 runs | B0 |");
        emit log("| --- | ---: | ---: | ---: | ---: | ---: |");
        for (uint256 i = 0; i < 5; i++) {
            bytes memory text = bytes(vm.readFile(files[i]));
            string memory code = text[1] == "x" ? string(text) : string.concat("0x", string(text));
            users[i] = new User();
            (pools[i], spent[i]) = users[i].deploy(vm.parseBytes(code), i == 0);
        }
        row("creation, Tarn router only", spent);
        for (uint256 i = 0; i < 5; i++) spent[i] = pools[i].code.length;
        row("runtime bytes, Tarn router only", spent);

        vm.warp(1_700_000_000);
        same("initialize", abi.encodeCall(IPool.initialize, (ONE)));
        same("mint, around the price", abi.encodeCall(IPool.mint, (OWNER, -600, 600, 1e18, "")));
        vm.warp(1_700_000_012);
        same("mint, again", abi.encodeCall(IPool.mint, (OWNER, -600, 600, 1e18, "")));
        same("mint, below the price", abi.encodeCall(IPool.mint, (OWNER, -1200, -600, 5e18, "")));
        same("mint, above the price", abi.encodeCall(IPool.mint, (OWNER, 600, 1200, 5e18, "")));
        same("flash", abi.encodeCall(IPool.flash, (address(2), 1000, 2000, "")));
        same("swap, within a tick", trade(true, 1e15, MIN + 1));
        same("swap, within a tick, exact output", trade(false, -1e15, MAX - 1));
        same("setFeeProtocol", abi.encodeCall(IPool.setFeeProtocol, (4, 5)));
        same("flash, with a part for the protocol", abi.encodeCall(IPool.flash, (address(2), 1000, 2000, "")));
        same("burn, nothing", abi.encodeCall(IPool.burn, (-600, 600, 0)));
        same("burn, a part", abi.encodeCall(IPool.burn, (-600, 600, 5e17)));
        same("collect", abi.encodeCall(IPool.collect, (address(2), -600, 600, 1e30, 1e30)));
        same("burn, all", abi.encodeCall(IPool.burn, (-1200, -600, 5e18)));
        same("collectProtocol", abi.encodeCall(IPool.collectProtocol, (address(2), 1e30, 1e30)));
        same("increaseObservationCardinalityNext, by 4", abi.encodeCall(IPool.increaseObservationCardinalityNext, (5)));
        same("snapshotCumulativesInside", abi.encodeCall(IPool.snapshotCumulativesInside, (-600, 600)));
        same("slot0", abi.encodeCall(IPool.slot0, ()));
        same("liquidity", abi.encodeCall(IPool.liquidity, ()));
        same("feeGrowthGlobal0X128", abi.encodeCall(IPool.feeGrowthGlobal0X128, ()));
        same("feeGrowthGlobal1X128", abi.encodeCall(IPool.feeGrowthGlobal1X128, ()));
        same("protocolFees", abi.encodeCall(IPool.protocolFees, ()));
        same("ticks", abi.encodeCall(IPool.ticks, (-600)));
        same("tickBitmap", abi.encodeCall(IPool.tickBitmap, (-1)));
        same("positions", abi.encodeCall(IPool.positions, (bytes32(uint256(1)))));
        same("observations", abi.encodeCall(IPool.observations, (0)));
        same("fee", abi.encodeCall(IPool.fee, ()));
        same("tickSpacing", abi.encodeCall(IPool.tickSpacing, ()));
        same("maxLiquidityPerTick", abi.encodeCall(IPool.maxLiquidityPerTick, ()));
        same("token0", hexed(IPool.token0.selector));
        same("token1", hexed(IPool.token1.selector));
        same("factory", hexed(IPool.factory.selector));
        ticks();
        same("mint, nothing, reverts", abi.encodeCall(IPool.mint, (OWNER, -600, 600, 0, "")));
        same("mint, off the spacing, reverts", abi.encodeCall(IPool.mint, (OWNER, -601, 600, 1, "")));
        same("burn, more than is there, reverts", abi.encodeCall(IPool.burn, (-600, 600, 1e30)));
        same("initialize, again, reverts", abi.encodeCall(IPool.initialize, (ONE)));
    }

    /// Swaps over so many ticks in use, on a price with forty of them each way,
    /// each way back, and the oracle after them.
    function ticks() private {
        vm.warp(1_700_001_000);
        for (int24 i = -40; i < 40; i++) quiet(abi.encodeCall(IPool.mint, (OWNER, i * 60, i * 60 + 60, 1e18, "")));
        quiet(abi.encodeCall(IPool.increaseObservationCardinalityNext, (60)));
        uint8[4] memory crossed = [1, 10, 20, 30];
        quiet(trade(true, 1e24, ONE - 1));
        for (uint256 i = 0; i < 4; i++) {
            string memory name = Text(address(vm)).toString(uint256(crossed[i]));
            string memory over = string.concat("swap, over ", name, i == 0 ? " tick" : " ticks");
            int24 below = -60 * int24(uint24(crossed[i])) - 30;
            vm.warp(1_700_002_000 + 100 * i);
            same(over, trade(true, 1e24, priceAt(below)));
            vm.warp(1_700_002_050 + 100 * i);
            same(string.concat(over, ", back up"), trade(false, 1e24, ONE));
        }
        vm.warp(1_700_003_000);
        same("swap, exact output of 30e15", trade(true, -30e15, MIN + 1));
        same("observe, now", ago(1, 0));
        same("observe, one time between two observations", ago(1, 800));
        same("observe, five times", ago(5, 700));
        same("swap, amount 0, reverts", trade(true, 0, MIN + 1));
        same("observe, too long ago, reverts", ago(1, 1_000_000));
    }

    function trade(bool zeroForOne, int256 amount, uint160 limit) private pure returns (bytes memory) {
        return abi.encodeCall(IPool.swap, (address(2), zeroForOne, amount, limit, ""));
    }

    function ago(uint256 count, uint32 first) private pure returns (bytes memory) {
        uint32[] memory list = new uint32[](count);
        for (uint256 i = 0; i < count; i++) list[i] = first + uint32(60 * i);
        return abi.encodeCall(IPool.observe, (list));
    }

    /// 1.0001^(tick/2) in 96 bits, near enough for a limit between two ticks.
    function priceAt(int24 tick) private pure returns (uint160) {
        uint256 price = ONE;
        for (int24 i = tick; i < 0; i++) price = price * 99995000374968752734 / 1e20;
        return uint160(price);
    }

    /// A call that is in no row.
    function quiet(bytes memory data) private {
        for (uint256 i = 0; i < 5; i++) {
            (bool ok,,) = users[i].send(pools[i], own(data, address(users[i])));
            require(ok, "a call between");
        }
    }

    function hexed(bytes4 selector) private pure returns (bytes memory) {
        return abi.encodePacked(selector);
    }

    function same(string memory name, bytes memory data) private {
        uint256[5] memory spent;
        bool ok0;
        bytes memory out0;
        for (uint256 i = 0; i < 5; i++) {
            bool ok;
            bytes memory out;
            (ok, out, spent[i]) = users[i].send(pools[i], own(data, address(users[i])));
            if (i == 0) (ok0, out0) = (ok, out);
            require(ok == ok0, name);
            // The addresses of the pools are not the same, nor are the strings
            // of 0.7.6 the custom errors of the others.
            require(!ok || out.length == out0.length, name);
        }
        row(name, spent);
    }

    function own(bytes memory data, address user) private pure returns (bytes memory out) {
        out = bytes.concat(data);
        if (out.length < 36) return out;
        address first;
        assembly {
            first := mload(add(out, 36))
        }
        if (first == OWNER) {
            assembly {
                mstore(add(out, 36), user)
            }
        }
    }

    function row(string memory name, uint256[5] memory spent) private {
        string memory line = string.concat("| ", name, " |");
        for (uint256 i = 0; i < 5; i++) {
            line = string.concat(line, " ", Text(address(vm)).toString(spent[i]), " |");
        }
        emit log(line);
    }
}
