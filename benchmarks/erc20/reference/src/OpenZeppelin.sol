// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// OpenZeppelin Contracts v5.7.0, MIT, https://github.com/OpenZeppelin/openzeppelin-contracts
import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";

/// The library's ERC20 with the constructor, the owner and the mint of ../../formal/Main.lean.
contract OpenZeppelinToken is ERC20 {
    address public immutable owner;

    error OwnableUnauthorizedAccount(address account);

    constructor(address owner_, uint256 amount) ERC20("Benchmark Token", "BENCH") {
        owner = owner_;
        _mint(owner_, amount);
    }

    function mint(address to, uint256 amount) external {
        if (msg.sender != owner) revert OwnableUnauthorizedAccount(msg.sender);
        _mint(to, amount);
    }
}
