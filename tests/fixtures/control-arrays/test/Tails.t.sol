// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {ITails} from "../.adder/out/ITails.sol";
import {TailsDeploy} from "../.adder/out/TailsDeploy.sol";

contract TailsTest {
    ITails private target;

    function setUp() public {
        target = TailsDeploy.deploy();
    }

    function testSquares() external view {
        for (uint256 n; n <= 8; ++n) {
            uint256[] memory xs = target.squares(n);
            require(xs.length == n);
            for (uint256 i; i < n; ++i) require(xs[i] == i * i);
        }
    }

    function testVector() external view {
        (uint256 tag, uint256[] memory xs) = target.vector(type(uint256).max);
        require(xs.length == 3 && xs[0] == tag && xs[1] == 0 && xs[2] == 1);
    }

    function testLongPair() external view {
        bytes memory first = new bytes(1025);
        bytes memory second = new bytes(513);
        first[0] = 0xab;
        first[1024] = 0xcd;
        second[512] = 0xef;
        (bool ok, bytes memory raw) = address(target).staticcall(
            abi.encodeCall(target.both, (first, second))
        );
        require(ok && keccak256(raw) == keccak256(abi.encode(first, second)));
    }

    function testBytes() external view {
        bytes memory second = abi.encodePacked(bytes32("b"), hex"fe");
        for (uint256 n; n <= 65; ++n) {
            bytes memory first = new bytes(n);
            if (n > 0) first[n - 1] = 0xff;
            (uint256 tag, bytes memory copied) = target.tagged(42, first);
            require(tag == 42 && keccak256(copied) == keccak256(first));
            (bool ok, bytes memory raw) = address(target).staticcall(
                abi.encodeCall(target.both, (first, second))
            );
            require(ok && keccak256(raw) == keccak256(abi.encode(first, second)));
        }
        (bytes memory a, bytes memory b) = target.both("", "");
        require(a.length == 0 && b.length == 0);
    }
}
