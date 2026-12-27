// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface ISignatureValidator {
    function isValidSignature(bytes calldata data, bytes calldata signature) external view returns (bytes4);
}

interface IERC165 {
    function supportsInterface(bytes4 id) external view returns (bool);
}

interface IOracle {
    function quote(uint256[] calldata amounts, bytes32[] calldata ids) external view returns (uint256);
    function note(bytes calldata path) external view returns (uint256);
}

interface ITarget {
    function batch(address[] calldata targets, uint256[] calldata values, bytes calldata data) external;
    function pay(uint8 kind, address[] calldata targets) external returns (bool);
}

/// What tests/encode/formal/Main.lean says, as one would write it here.
contract Encode {
    event SafeSetup(address indexed initiator, address[] owners, uint256 threshold, address initializer, address fallbackHandler);
    event SafeMultiSigTransaction(address to, uint256 value, bytes data, uint8 operation, bytes signatures);
    event Batched(bytes4 indexed kind, uint256[] values, address[] targets);

    function narrow(uint256 x) private pure returns (uint8) {
        require(x <= type(uint8).max);
        return uint8(x);
    }

    function front(bytes32 x) private pure returns (bytes4) {
        require(bytes32(bytes4(x)) == x);
        return bytes4(x);
    }

    function setup(address[] calldata owners, uint256 threshold, address initializer, address fallbackHandler) external {
        emit SafeSetup(msg.sender, owners, threshold, initializer, fallbackHandler);
    }

    function execute(address to, uint256 value, bytes calldata data, uint256 operation, bytes calldata signatures) external {
        emit SafeMultiSigTransaction(to, value, data, narrow(operation), signatures);
    }

    function batched(bytes32 kind, uint256[] calldata values, address[] calldata targets) external {
        emit Batched(front(kind), values, targets);
    }

    function approved(address owner, bytes calldata data, bytes calldata signature) external view returns (bytes32) {
        return ISignatureValidator(owner).isValidSignature(data, signature);
    }

    function knows(address who, bytes32 id) external view returns (bool) {
        return IERC165(who).supportsInterface(front(id));
    }

    function quote(address oracle, uint256[] calldata amounts, bytes32[] calldata ids) external view returns (uint256) {
        return IOracle(oracle).quote(amounts, ids);
    }

    function noted(address oracle, bytes calldata path) external view returns (uint256) {
        uint256 x = IOracle(oracle).note(path);
        try IOracle(oracle).note(path) returns (uint256 y) {
            return x + y;
        } catch {
            return x;
        }
    }

    function batch(address target, address[] calldata targets, uint256[] calldata values, bytes calldata data) external {
        ITarget(target).batch(targets, values, data);
    }

    function pay(address target, uint256 kind, address[] calldata targets) external returns (bool) {
        return ITarget(target).pay(narrow(kind), targets);
    }
}
