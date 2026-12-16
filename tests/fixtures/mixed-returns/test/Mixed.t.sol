// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {IMixed} from "../.adder/out/IMixed.sol";
import {MixedDeploy} from "../.adder/out/MixedDeploy.sol";

contract MixedTest {
    IMixed private target;

    function setUp() public {
        target = MixedDeploy.deploy();
    }

    function testStaticRoutes() external view {
        require(target.next(41) == 42);
        (uint256 sum, uint256 product) = target.pair(7, 8);
        require(sum == 15 && product == 56);
        target.ping();
        require(target.equal(bytes32("same"), bytes32("same")));
        require(!target.equal(bytes32("a"), bytes32("b")));
    }

    function testDynamicRoutes() external view {
        uint256[] memory xs = new uint256[](3);
        xs[1] = type(uint256).max;
        xs[2] = 9;
        require(keccak256(abi.encode(target.words(xs))) == keccak256(abi.encode(xs)));
        bytes memory payload = abi.encodePacked(bytes32("a full word"), hex"00fe");
        require(keccak256(target.echo(payload)) == keccak256(payload));
        require(target.echo("").length == 0);
        require(target.words(new uint256[](0)).length == 0);
    }
}
