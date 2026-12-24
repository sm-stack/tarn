// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// The two baselines beside each other: the pool as deployed on mainnet and the
// `0.8` branch from solc 0.8.34. The same calls give the same answers, and the
// gas of each is printed. No Lean is in this file. `make baseline` runs it.

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function toString(uint256 value) external pure returns (string memory);
    function warp(uint256 timestamp) external;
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
    function slot0() external view returns (uint160, int24, uint16, uint16, uint16, uint8, bool);
    function liquidity() external view returns (uint128);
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
        (Token a, Token b) = (new Token(), new Token());
        (token0, token1) = address(a) < address(b) ? (a, b) : (b, a);
        token0.give(address(this), 1e30);
        token1.give(address(this), 1e30);
    }

    function parameters() external view returns (address, address, address, uint24, int24) {
        return (address(this), address(token0), address(token1), 3000, 60);
    }

    function deploy(bytes memory code) external returns (address pool, uint256 spent) {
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

contract BaselineTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint160 constant ONE = 2 ** 96;
    /// In the place of the caller, who has another address for each pool.
    address constant OWNER = address(0x0123456789012345678901234567890123456789);

    /// Forge prints it as a line of a log.
    event log(string line);

    User[4] users;
    address[4] pools;

    function test_theTwoBaselinesAgree() public {
        string[4] memory files = [
            "reference/upstream/out/b0.creation.hex",
            "reference/upstream/out/b1-200/UniswapV3Pool.bin",
            "reference/upstream/out/b1-625/UniswapV3Pool.bin",
            "reference/upstream/out/b1-800/UniswapV3Pool.bin"
        ];
        uint256[4] memory spent;
        for (uint256 i = 0; i < 4; i++) {
            users[i] = new User();
            (pools[i], spent[i]) = users[i].deploy(vm.parseBytes(vm.readFile(files[i])));
        }
        emit log("| Call | B0 | B1, 200 | B1, 625 | B1, 800 |");
        emit log("| --- | ---: | ---: | ---: | ---: |");
        row("creation, the frame alone", spent);

        vm.warp(1_700_000_000);
        same("initialize", abi.encodeCall(IPool.initialize, (ONE)));
        same("mint, around the price", abi.encodeCall(IPool.mint, (OWNER, -600, 600, 1e18, "")));
        vm.warp(1_700_000_012);
        same("mint, again", abi.encodeCall(IPool.mint, (OWNER, -600, 600, 1e18, "")));
        same("mint, below the price", abi.encodeCall(IPool.mint, (OWNER, -1200, -600, 5e18, "")));
        same("swap, within one tick", abi.encodeCall(IPool.swap, (address(2), true, 1e15, ONE / 2, "")));
        vm.warp(1_700_000_024);
        same("swap, exact output", abi.encodeCall(IPool.swap, (address(2), false, -1e15, ONE * 2, "")));
        same("swap, over a tick", abi.encodeCall(IPool.swap, (address(2), true, 1e17, ONE / 2, "")));
        same("flash", abi.encodeCall(IPool.flash, (address(2), 1000, 2000, "")));
        same("burn, a part", abi.encodeCall(IPool.burn, (-600, 600, 5e17)));
        same("collect", abi.encodeCall(IPool.collect, (address(2), -600, 600, 1e30, 1e30)));
        same("burn, all", abi.encodeCall(IPool.burn, (-1200, -600, 5e18)));
        same("burn, more than is there, reverts", abi.encodeCall(IPool.burn, (-600, 600, 1e30)));
        same("swap, to the limit", abi.encodeCall(IPool.swap, (address(2), false, 1e24, ONE * 2, "")));
        same("slot0", abi.encodeCall(IPool.slot0, ()));
        same("liquidity", abi.encodeCall(IPool.liquidity, ()));
    }

    function same(string memory name, bytes memory data) private {
        uint256[4] memory spent;
        bool ok0;
        bytes memory out0;
        for (uint256 i = 0; i < 4; i++) {
            bool ok;
            bytes memory out;
            (ok, out, spent[i]) = users[i].send(pools[i], own(data, address(users[i])));
            if (i == 0) (ok0, out0) = (ok, out);
            require(ok == ok0, name);
            // Strings of 0.7.6 are custom errors in the other.
            require(!ok || keccak256(out) == keccak256(out0), name);
        }
        row(name, spent);
    }

    function own(bytes memory data, address user) private pure returns (bytes memory out) {
        out = bytes.concat(data);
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

    function row(string memory name, uint256[4] memory spent) private {
        string memory line = string.concat("| ", name, " |");
        for (uint256 i = 0; i < 4; i++) {
            line = string.concat(line, " ", vm.toString(spent[i]), " |");
        }
        emit log(line);
    }
}
