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
}
