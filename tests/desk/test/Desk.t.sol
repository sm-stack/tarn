// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

// `tarn build` writes this file, with the router and the facets it proved.
import {IDesk, DeskDeploy} from "../out/DeskDeploy.sol";

interface Vm {
    function etch(address target, bytes calldata code) external;
    function warp(uint256 time) external;
}

/// Says yes to every transfer.
contract Token {
    fallback() external {
        assembly {
            mstore(0, 1)
            return(0, 32)
        }
    }
}

/// Forge creates no contract over the limit of a deployed code.
contract DeskTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint256 constant ONE = 1e18;
    IDesk made;

    string[] names;
    address[] tokens;

    function setUp() external {
        add("Usdc", hex"13ca62dbc4afef37a72aaa8a20fc12eab1d7f38c");
        add("Usdt", hex"144776b2514025958cf9af17c0723fc80c3f6e18");
        add("Dai", hex"13a50f601d64415509353de30fe74d26af840f1a");
        add("Weth", hex"305eac87aa571f505ee02c5078a2231a600a0ca2");
        add("Wbtc", hex"1538083d39e66fda4916a5b41d89066e6ca863bf");
        add("Wsteth", hex"87c687e44f098ffc0fab7c997677b9237e07ce1e");
        add("Reth", hex"811ce6c4964aa8c53b1570869cde85564fc1722f");
        add("Cbeth", hex"132abbf29e0b0a88c40a0d1dea1b57822f013189");
        add("Link", hex"e8ca75d07752ffb27d2b0afb78fb9d257dcca000");
        add("Uni", hex"9d9943fcdbb7e3c605563fa17e5b9760c6c56866");
        add("Aave", hex"3923e4551a73bb9eae1305c31bdebca94056de49");
        made = DeskDeploy.deploy(address(this));
    }

    function add(string memory name, bytes20 token) private {
        names.push(name);
        tokens.push(address(token));
        vm.etch(address(token), type(Token).runtimeCode);
    }

    function ask(string memory method, uint256 i, uint256 amount) private returns (uint256) {
        (bool ok, bytes memory data) = address(made).call(abi.encodeWithSignature(string.concat(method, names[i], "(uint256)"), amount));
        require(ok && data.length == 32, string.concat(method, names[i]));
        return abi.decode(data, (uint256));
    }

    /// Every method of every token, in the router or in a facet.
    function testEveryToken() external {
        for (uint256 i = 0; i < tokens.length; i++) {
            uint256 last = 0;
            for (uint256 used = 0; used <= ONE; used += ONE / 10) {
                uint256 rate = ask("rate", i, used);
                require(rate > last, "a rate that falls");
                last = rate;
            }
            vm.warp(1000 * (i + 1));
            require(ask("deposit", i, 10 * ONE) == 10 * ONE, "the first");
            require(ask("deposit", i, 5 * ONE) == 15 * ONE, "and the second");
            require(ask("withdraw", i, ONE) == 14 * ONE, "a part back");
            require(made.heldOf(tokens[i], address(this)) == 14 * ONE, "and what is left");
        }
    }

    /// The router tells an error of a facet with its data.
    function testErrors() external {
        made.setPaused(true);
        for (uint256 i = 0; i < tokens.length; i++) {
            (bool ok, bytes memory data) = address(made).call(abi.encodeWithSignature(string.concat("deposit", names[i], "(uint256)"), ONE));
            require(!ok && data.length == 4 && bytes4(data) == IDesk.Paused.selector, "Paused");
            (ok, data) = address(made).call(abi.encodeWithSignature(string.concat("withdraw", names[i], "(uint256)"), ONE));
            require(!ok && keccak256(data) == keccak256(abi.encodeWithSignature("Panic(uint256)", 0x11)), "more than there is");
        }
    }
}
