// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

// `tarn export --sol` writes this file, with the bytes that were proved.
import {I@NAME@, @NAME@Deploy} from "../out/@NAME@Deploy.sol";

contract @NAME@Test {
    function testIncrement() external {
        I@NAME@ counter = @NAME@Deploy.deploy(41);
        require(counter.count() == 41, "the constructor sets the count");

        require(counter.increment() == 42, "increment returns the new count");

        require(counter.count() == 42, "increment stores it");
    }

    function testLimit() external {
        I@NAME@ counter = @NAME@Deploy.deploy(100);

        (bool ok, bytes memory data) = address(counter).call(abi.encodeCall(counter.increment, ()));

        require(!ok, "no increment at the limit");
        bytes memory expected = abi.encodeWithSelector(I@NAME@.LimitReached.selector, 100);
        require(keccak256(data) == keccak256(expected), "the error says where the count is");
    }
}
