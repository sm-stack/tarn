// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

import {INarrow, NarrowDeploy} from "../out/NarrowDeploy.sol";

// Each answer goes into a variable of its own type, which solc would refuse
// if the interface had a wider one.
contract NarrowTest {
    INarrow narrow;

    function setUp() external {
        narrow = NarrowDeploy.deploy(0);
    }

    function testTheLargestFits() external {
        uint128 low = narrow.low(type(uint128).max - 1);
        uint24 fee = narrow.fee();
        narrow.keep(type(uint160).max);
        uint160 who = narrow.who();

        require(low == type(uint128).max && fee == 3000 && who == type(uint160).max);
    }

    function testOneMoreReverts() external {
        narrow.keep(uint256(type(uint160).max) + 1);

        refused(abi.encodeCall(narrow.low, (type(uint128).max)));
        refused(abi.encodeCall(narrow.who, ()));
        require(narrow.all() == uint256(type(uint160).max) + 1);
    }

    function refused(bytes memory data) internal {
        (bool ok, bytes memory answer) = address(narrow).call(data);
        require(!ok && answer.length == 0);
    }
}
