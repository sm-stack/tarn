// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {TableSumsDeploy} from "../out/src/TableSumsDeploy.sol";
import {TableSumsCodes} from "../out/src/TableSumsCodes.sol";

interface Vm {
    function etch(address target, bytes calldata code) external;
}

/// `verify` is internal, so a call of its own shows what it reverts with.
contract Checker {
    function verify(address main) external view {
        TableSumsCodes.verify(main);
    }

    function verify(address main, address[1] calldata satellites) external view {
        TableSumsCodes.verify(main, satellites);
    }
}

/// A bundle deployed from its export, and the check of all its codes.
contract CodesTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    Checker checker;
    address main;
    address satellite;
    bytes32 mainHash;
    bytes32 satelliteHash;

    function setUp() public {
        checker = new Checker();
        main = address(TableSumsDeploy.deploy());
        satellite = TableSumsCodes.satellites()[0];
        mainHash = main.codehash;
        satelliteHash = satellite.codehash;
    }

    function test_a_deployed_bundle_passes() public view {
        (bool ok, bytes memory answer) = main.staticcall(abi.encode(uint256(3)));
        (uint256 a, uint256 b) = abi.decode(answer, (uint256, uint256));
        require(ok && a == 126 && b == 748, "the bundle does not run");

        checker.verify(main);
        checker.verify(main, [satellite]);
    }

    function test_one_changed_byte_of_the_satellite_is_refused() public {
        vm.etch(satellite, flipped(satellite.code));

        refused(main, satellite, wrong("sat_0", satellite, satellite, satelliteHash, satellite.codehash));
    }

    function test_a_satellite_without_code_is_refused() public {
        vm.etch(satellite, "");
        // It has the nonce of its creation, so it is not empty.
        require(satellite.codehash == keccak256(""), "not the hash of no code");

        refused(main, satellite, wrong("sat_0", satellite, satellite, satelliteHash, satellite.codehash));
    }

    /// The copy has the right code, but Main does not call it.
    function test_the_satellite_at_another_address_is_refused() public {
        address copy = address(0xc0de);
        vm.etch(copy, satellite.code);

        refused(main, copy, wrong("sat_0", copy, satellite, satelliteHash, satelliteHash));
    }

    function test_one_changed_byte_of_main_is_refused() public {
        vm.etch(main, flipped(main.code));

        refused(main, satellite, wrong("tableSums", main, main, mainHash, main.codehash));
    }

    function test_main_at_an_address_without_code_is_refused() public view {
        address nobody = address(0xdead);
        require(nobody.codehash == 0, "not an empty account");

        refused(nobody, satellite, wrong("tableSums", nobody, nobody, mainHash, nobody.codehash));
    }

    /// The last byte, so that a hash of a prefix would pass.
    function flipped(bytes memory code) private pure returns (bytes memory) {
        code[code.length - 1] ^= 0x01;
        return code;
    }

    function wrong(string memory name, address account, address pinned, bytes32 expected, bytes32 actual)
        private
        pure
        returns (bytes memory)
    {
        return abi.encodeWithSelector(
            TableSumsCodes.CodeMismatch.selector, name, account, pinned, expected, actual
        );
    }

    function refused(address at, address given, bytes memory why) private view {
        (bool ok, bytes memory data) =
            address(checker).staticcall(abi.encodeWithSignature("verify(address,address[1])", at, [given]));
        require(!ok, "accepted");
        require(keccak256(data) == keccak256(why), "another error");
        if (given != satellite) return;
        // The short form reads the same satellite from the library.
        (ok, data) = address(checker).staticcall(abi.encodeWithSignature("verify(address)", at));
        require(!ok && keccak256(data) == keccak256(why), "the short form differs");
    }
}
