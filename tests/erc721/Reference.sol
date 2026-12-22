// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The same steps in the same order as Main.lean.
contract Reference {
    address immutable minter;
    mapping(uint256 => address) owners;
    mapping(address => uint256) balances;
    mapping(uint256 => address) approvals;

    event Transfer(address indexed from, address indexed to, uint256 indexed id);
    event Approval(address indexed owner, address indexed approved, uint256 indexed id);

    constructor(address who) { minter = who; }

    function balanceOf(address who) external view returns (uint256) {
        require(who != address(0));
        return balances[who];
    }

    function ownerOf(uint256 id) public view returns (address owner) {
        owner = owners[id];
        require(owner != address(0));
    }

    function getApproved(uint256 id) external view returns (address) {
        ownerOf(id);
        return approvals[id];
    }

    function approve(address who, uint256 id) external {
        address owner = ownerOf(id);
        require(owner == msg.sender);
        approvals[id] = who;
        emit Approval(owner, who, id);
    }

    function transferFrom(address src, address dst, uint256 id) external {
        require(ownerOf(id) == src);
        require(dst != address(0));
        require(msg.sender == src || msg.sender == approvals[id]);
        delete approvals[id];
        balances[src] -= 1;
        balances[dst] += 1;
        owners[id] = dst;
        emit Transfer(src, dst, id);
    }

    function mint(address dst, uint256 id) external {
        require(msg.sender == minter);
        require(dst != address(0));
        require(owners[id] == address(0));
        balances[dst] += 1;
        owners[id] = dst;
        emit Transfer(address(0), dst, id);
    }
}
