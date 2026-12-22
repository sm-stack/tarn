// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The same steps in the same order as Main.lean.
contract Reference {
    uint256 public totalSupply;
    mapping(address => uint256) balances;

    event Transfer(address indexed from, address indexed to, uint256 value);

    constructor(address owner, uint256 amount) {
        totalSupply = amount;
        balances[owner] = amount;
        emit Transfer(address(0), owner, amount);
    }

    function balanceOf(address who) external view returns (uint256) { return balances[who]; }

    function batchTransfer(address[] calldata to, uint256[] calldata amounts) external returns (uint256 total) {
        require(to.length == amounts.length);
        for (uint256 i = 0; i < to.length; ++i) {
            address dst = to[i];
            uint256 amount = amounts[i];
            total += amount;
            balances[dst] += amount;
            emit Transfer(msg.sender, dst, amount);
        }
        balances[msg.sender] -= total;
    }
}
