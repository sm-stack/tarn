// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {TokenCalls} from "./TokenCalls.sol";

/// erc20/ beside a token that inherits ERC20 of Solady.
contract ERC20Test is TokenCalls {
    function setUp() public {
        install("erc20", "Token");
        vm.warp(1_800_000_000);
        fund(ALICE, 1000);
    }

    function fund(address who, uint256 amount) internal override {
        gives(who, "mint(address,uint256)", abi.encode(who, amount), "");
    }

    function metadata() internal pure override returns (string memory, string memory) {
        return ("Token", "TKN");
    }

    function change(address who, address to, uint256 amount, bool up) internal override {
        if (up) same(who, "mint(address,uint256)", abi.encode(to, amount));
        else same(who, "burn(uint256)", abi.encode(amount));
    }

    function testMintAndBurn() public {
        gives(BOB, "mint(address,uint256)", abi.encode(BOB, 5), "");
        require(word("totalSupply()", "") == 1005, "minted");
        fails(BOB, "burn(uint256)", abi.encode(6), "InsufficientBalance()");
        gives(BOB, "burn(uint256)", abi.encode(2), "");
        require(word("totalSupply()", "") == 1003 && word("balanceOf(address)", abi.encode(BOB)) == 3, "burnt");
        fails(BOB, "mint(address,uint256)", abi.encode(BOB, MAX - 1002), "TotalSupplyOverflow()");
        gives(BOB, "mint(address,uint256)", abi.encode(BOB, MAX - 1003), "");
        require(word("totalSupply()", "") == MAX, "all that there can be");
        malformed(ALICE, "mint(address,uint256)", abi.encode(BOB, 5));
        malformed(ALICE, "burn(uint256)", abi.encode(5));
    }

    function testGas() public {
        tokenGas();
        row("mint", BOB, 0, data("mint(address,uint256)", abi.encode(BOB, 5)));
        row("mint, too much, reverts", BOB, 0, data("mint(address,uint256)", abi.encode(BOB, MAX)));
        row("burn", BOB, 0, data("burn(uint256)", abi.encode(5)));
        row("burn, too much, reverts", BOB, 0, data("burn(uint256)", abi.encode(5000)));
    }
}
