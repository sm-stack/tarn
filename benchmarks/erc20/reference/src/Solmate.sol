// SPDX-License-Identifier: AGPL-3.0-only
pragma solidity ^0.8.20;

// Solmate at 89365b88, AGPL-3.0-only, https://github.com/transmissions11/solmate
// This file extends that library, so it has the library's licence and not the
// one of the repository around it.
import {ERC20} from "solmate/tokens/ERC20.sol";

/// The library's ERC20 with the constructor, the owner and the mint of ../../formal/Main.lean.
contract SolmateToken is ERC20 {
    address public immutable owner;

    error OwnableUnauthorizedAccount(address account);

    constructor(address owner_, uint256 amount) ERC20("Benchmark Token", "BENCH", 18) {
        owner = owner_;
        _mint(owner_, amount);
    }

    function mint(address to, uint256 amount) external {
        if (msg.sender != owner) revert OwnableUnauthorizedAccount(msg.sender);
        _mint(to, amount);
    }
}
