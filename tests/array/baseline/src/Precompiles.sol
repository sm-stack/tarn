// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract Power {
    function power(uint256 x, uint256 e, uint256 m) external view returns (uint256) {
        (bool ok, bytes memory out) = address(5).staticcall(abi.encode(32, 32, 32, x, e, m));
        require(ok);
        return abi.decode(out, (uint256));
    }
}

contract Sha {
    function digest(uint256 off, uint256 n) external pure returns (bytes32) {
        bytes memory input = new bytes(n & 127);
        assembly ("memory-safe") { calldatacopy(add(input, 32), off, mload(input)) }
        return sha256(input);
    }
}
