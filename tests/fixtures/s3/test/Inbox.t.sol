// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

import {IInbox} from "../.adder/out/IInbox.sol";
import {InboxDeploy} from "../.adder/out/InboxDeploy.sol";

contract InboxTest {
    IInbox inbox;

    function setUp() public {
        inbox = InboxDeploy.deploy();
    }

    function testReceipt() public view {
        bytes32[] memory proof = new bytes32[](2);
        proof[1] = keccak256("leaf");
        (IInbox.Tuple1 memory receipt, bytes32 node) =
            inbox.inspect(address(this), proof[1], true, hex"1234", proof, 1);
        require(receipt.field0 == address(this));
        require(receipt.field1 == keccak256(hex"1234"));
        require(receipt.field2 && node == proof[1]);
        (receipt,) = inbox.inspect(address(this), proof[1], true, hex"1234", proof, 0);
        require(!receipt.field2);
    }

    function testBounds() public view {
        bytes32[] memory proof = new bytes32[](0);
        (bool ok,) = address(inbox).staticcall(abi.encodeCall(
            IInbox.inspect, (address(this), bytes32(0), true, hex"1234", proof, 0)
        ));
        require(!ok);
    }
}
