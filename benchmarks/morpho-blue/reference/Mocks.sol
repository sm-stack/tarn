// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// What the calls of `make compare` go to. The bench sets the storage of each.

/// A token without allowances. `kind` says how a transfer answers: 0 with
/// true, 1 with nothing, 2 with false and 3 with a revert.
contract Token {
    mapping(address => uint256) public balanceOf;
    uint256 public kind;

    event Transfer(address indexed from, address indexed to, uint256 value);

    function transfer(address to, uint256 value) external {
        move(msg.sender, to, value);
    }

    function transferFrom(address from, address to, uint256 value) external {
        move(from, to, value);
    }

    function move(address from, address to, uint256 value) internal {
        uint256 how = kind;
        require(how != 3, "refused");
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
        assembly {
            if iszero(eq(how, 1)) {
                mstore(0, iszero(how))
                return(0, 32)
            }
        }
    }
}

/// The price of a unit of collateral, or a revert.
contract Oracle {
    uint256 internal value;
    bool internal silent;

    function price() external view returns (uint256) {
        require(!silent, "no price");
        return value;
    }
}

/// A rate that depends on nothing. It keeps the hash of what it was asked, so
/// that two callers that say something different of the market are told apart.
contract Rate {
    uint256 internal rate;
    bytes32 internal asked;

    fallback() external {
        asked = keccak256(msg.data);
        uint256 answer = rate;
        assembly {
            mstore(0, answer)
            return(0, 32)
        }
    }
}

/// An account with code. It sends on what it is told to, and when it is
/// called back it calls again with the bytes that came with the callback.
contract Actor {
    event Again(bool ok, bytes answer);

    function run(address to, bytes calldata data) external returns (bytes memory) {
        (bool ok, bytes memory answer) = to.call(data);
        if (!ok) {
            assembly {
                revert(add(answer, 32), mload(answer))
            }
        }
        return answer;
    }

    fallback() external {
        (, bytes memory data) = abi.decode(msg.data[4:], (uint256, bytes));
        require(data.length != 1, "called back");
        if (data.length > 3) {
            (bool ok, bytes memory answer) = msg.sender.call(data);
            emit Again(ok, answer);
        }
    }
}
