// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {TokenCalls} from "./TokenCalls.sol";

/// Takes no ether.
contract Refuses {}

/// Withdraws again while it is paid, as often as it has tokens for.
contract Again {
    receive() external payable {
        (, bytes memory held) = msg.sender.staticcall(abi.encodeWithSignature("balanceOf(address)", address(this)));
        uint256 left = abi.decode(held, (uint256));
        if (left >= msg.value) {
            (bool ok,) = msg.sender.call(abi.encodeWithSignature("withdraw(uint256)", msg.value));
            require(ok);
        }
        // And asks for more than it has, which has to fail.
        (bool more,) = msg.sender.call(abi.encodeWithSignature("withdraw(uint256)", 1 + left));
        require(!more);
    }
}

/// weth/ beside WETH of Solady.
contract WETHTest is TokenCalls {
    function setUp() public {
        install("weth", "Wrapped");
        vm.warp(1_800_000_000);
        address[4] memory all = [ALICE, BOB, CAROL, PERMIT2];
        for (uint256 i = 0; i < 4; i++) {
            vm.deal(all[i], 1000);
        }
        fund(ALICE, 1000);
    }

    function fund(address who, uint256 amount) internal override {
        (bool ok, bytes memory out) = sameCall(who, amount, "deposit()", data("deposit()", ""));
        require(ok && out.length == 0, "deposit");
    }

    function metadata() internal pure override returns (string memory, string memory) {
        return ("Wrapped Ether", "WETH");
    }

    function change(address who, address, uint256 amount, bool up) internal override {
        if (up) sameCall(who, amount % (who.balance + 1), "deposit()", amount % 2 == 0 ? bytes("") : data("deposit()", ""));
        else same(who, "withdraw(uint256)", abi.encode(amount));
        require(word("totalSupply()", "") == HERE.balance, "each token has its ether");
    }

    function testDepositAndWithdraw() public {
        (bool ok,) = sameCall(BOB, 10, "no calldata", "");
        require(ok && word("balanceOf(address)", abi.encode(BOB)) == 10, "receive");
        // Any calldata that names no method is refused, with ether or without.
        (ok,) = sameCall(BOB, 10, "one byte", hex"00");
        require(!ok, "no fallback");
        (ok,) = sameCall(BOB, 10, "another selector", hex"deadbeef");
        require(!ok, "no fallback");
        fails(BOB, "withdraw(uint256)", abi.encode(11), "InsufficientBalance()");
        gives(BOB, "withdraw(uint256)", abi.encode(4), "");
        require(BOB.balance == 994 && HERE.balance == 1006 && word("totalSupply()", "") == 1006, "paid");
        gives(BOB, "withdraw(uint256)", abi.encode(0), "");
        malformed(BOB, "deposit()", "");
        malformed(BOB, "withdraw(uint256)", abi.encode(3));
    }

    function testRefused() public {
        address refuses = address(new Refuses());
        vm.deal(refuses, 5);
        fund(refuses, 5);
        fails(refuses, "withdraw(uint256)", abi.encode(5), "ETHTransferFailed()");
        require(word("balanceOf(address)", abi.encode(refuses)) == 5, "the tokens stay");
    }

    function testReentrancy() public {
        address again = address(new Again());
        vm.deal(again, 12);
        fund(again, 12);
        gives(again, "withdraw(uint256)", abi.encode(4), "");
        require(again.balance == 12 && word("balanceOf(address)", abi.encode(again)) == 0, "paid once for each");
        require(HERE.balance == 1000 && word("totalSupply()", "") == 1000, "and ALICE has hers");
    }

    function testGas() public {
        tokenGas();
        row("deposit", BOB, 5, data("deposit()", ""));
        row("receive", BOB, 5, "");
        row("withdraw", BOB, 0, data("withdraw(uint256)", abi.encode(5)));
        row("withdraw, too much, reverts", BOB, 0, data("withdraw(uint256)", abi.encode(5000)));
    }
}
