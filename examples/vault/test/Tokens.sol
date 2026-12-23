// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {IVault} from "../out/VaultDeploy.sol";

// Tokens for the tests alone: anybody can mint.
contract Token {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function approve(address spender, uint256 amount) external {
        allowance[msg.sender][spender] = amount;
    }

    function move(address from, address to, uint256 amount) internal {
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
    }

    function spend(address from, address to, uint256 amount) internal {
        allowance[from][msg.sender] -= amount;
        move(from, to, amount);
    }

    function transfer(address to, uint256 amount) external virtual returns (bool) {
        move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external virtual returns (bool) {
        spend(from, to, amount);
        return true;
    }
}

/// Moves the tokens and returns no data.
contract MuteToken is Token {
    function transfer(address to, uint256 amount) external override returns (bool) {
        move(msg.sender, to, amount);
        assembly {
            return(0, 0)
        }
    }

    function transferFrom(address from, address to, uint256 amount) external override returns (bool) {
        spend(from, to, amount);
        assembly {
            return(0, 0)
        }
    }
}

/// Says no without a revert.
contract RefusingToken is Token {
    function transferFrom(address, address, uint256) external pure override returns (bool) {
        return false;
    }
}

/// Holds shares itself and redeems some during a transfer.
contract CallingToken is Token {
    IVault vault;
    uint256 shares;
    bool public refused;

    function arm(IVault vault_, uint256 shares_) external {
        (vault, shares) = (vault_, shares_);
    }

    function transfer(address to, uint256 amount) external override returns (bool) {
        try vault.redeem(shares, address(this)) {} catch (bytes memory data) {
            refused = bytes4(data) == IVault.ReentrantCall.selector;
        }
        move(msg.sender, to, amount);
        return true;
    }
}
