// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The same steps in the same order as Main.lean.
contract Reference {
    uint256 public totalSupply;
    mapping(address => uint256) balances;
    mapping(address => mapping(address => uint256)) allowances;
    mapping(address => uint256) public nonces;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    constructor(address owner, uint256 amount) {
        totalSupply = amount;
        balances[owner] = amount;
        emit Transfer(address(0), owner, amount);
    }

    function balanceOf(address who) external view returns (uint256) { return balances[who]; }

    function allowance(address owner, address spender) external view returns (uint256) {
        return allowances[owner][spender];
    }

    function DOMAIN_SEPARATOR() public view returns (bytes32) {
        return keccak256(abi.encode(
            keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
            keccak256("Tarn Permit"), keccak256("1"), block.chainid, address(this)));
    }

    function permit(address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s)
        external
    {
        require(block.timestamp <= deadline);
        require(uint256(s) <= 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0);
        uint256 nonce = nonces[owner];
        bytes32 body = keccak256(abi.encode(
            keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)"),
            owner, spender, value, nonce, deadline));
        address signer = ecrecover(keccak256(abi.encodePacked("\x19\x01", DOMAIN_SEPARATOR(), body)), v, r, s);
        require(signer != address(0));
        require(signer == owner);
        nonces[owner] = nonce + 1;
        allowances[owner][spender] = value;
        emit Approval(owner, spender, value);
    }

    function transferFrom(address src, address dst, uint256 amount) external returns (bool) {
        allowances[src][msg.sender] -= amount;
        balances[src] -= amount;
        balances[dst] += amount;
        emit Transfer(src, dst, amount);
        return true;
    }
}
