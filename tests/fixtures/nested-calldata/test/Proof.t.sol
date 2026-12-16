// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {IProof} from "../.adder/out/IProof.sol";
import {ProofDeploy} from "../.adder/out/ProofDeploy.sol";

interface Vm {
    function expectRevert(bytes calldata reason) external;
}

contract ProofTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    IProof proof;

    function setUp() public {
        proof = ProofDeploy.deploy();
    }

    function testProof() public {
        bytes[] memory nodes = new bytes[](2);
        nodes[0] = hex"1234";
        nodes[1] = hex"56";
        require(proof.nodeAt(nodes, 1) == keccak256(nodes[1]));
        require(proof.inspect(IProof.Tuple1(hex"01", nodes)) == keccak256(nodes[0]));
        vm.expectRevert(abi.encodeWithSelector(IProof.InvalidNode.selector, uint256(0), keccak256(nodes[0])));
        proof.inspect(IProof.Tuple1(hex"00", nodes));
    }

    function testRow() public view {
        uint256[][] memory rows = new uint256[][](1);
        rows[0] = new uint256[](1);
        rows[0][0] = 42;
        require(proof.row(rows) == 42);
    }
}
