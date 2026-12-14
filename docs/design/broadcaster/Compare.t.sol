// SPDX-License-Identifier: MIT
pragma solidity >=0.8.30;

interface Vm {
    function etch(address, bytes calldata) external;
    function readFileBinary(string calldata) external view returns (bytes memory);
}

contract Compare {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function testVectors() external {
        vm.etch(address(0x1001), vm.readFileBinary("solidity.bin"));
        vm.etch(address(0x1002), vm.readFileBinary("adder.bin"));
        (bytes[] memory inputs, bytes[] memory sol, bytes[] memory lean) =
            abi.decode(vm.readFileBinary("vectors.bin"), (bytes[], bytes[], bytes[]));
        require(inputs.length > 0);
        for (uint256 i; i < inputs.length; ++i) {
            check(address(0x1001), inputs[i], sol[i]);
            check(address(0x1002), inputs[i], lean[i]);
        }
    }

    function check(address target, bytes memory data, bytes memory expected) private view {
        (bool ok, bytes memory result) = target.staticcall(data);
        if (expected.length == 0) require(!ok);
        else require(ok && keccak256(result) == keccak256(expected));
    }
}
