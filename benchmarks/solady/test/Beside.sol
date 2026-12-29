// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function toString(uint256 value) external pure returns (string memory);
    function toString(int256 value) external pure returns (string memory);
    function etch(address target, bytes calldata code) external;
    function sign(uint256 key, bytes32 digest) external pure returns (uint8 v, bytes32 r, bytes32 s);
    function addr(uint256 key) external pure returns (address);
}

/// The proved bytes of one library beside four builds of the original: each
/// call has to end the same way in all five, with the same bytes. `make
/// compare` runs these after `make reference`.
abstract contract Beside {
    // Helpers that make many calls are external: their memory is free after each.
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address constant TARN = address(0x7A);
    address constant NOTHING = address(0x01618);
    uint256 constant MAX = type(uint256).max;

    /// The builds that are compared start here. The two without the IR come first,
    /// and leave out what solc has no stack for.
    uint256 internal first;

    /// Forge prints it as a line of a log.
    event log(string line);

    function builds() private pure returns (string[4] memory) {
        return ["upstream", "osaka", "ir", "ir-clz"];
    }

    function original(uint256 i) internal pure returns (address) {
        return address(uint160(0x5000 + i));
    }

    function install(string memory project, string memory wrapper) internal {
        installFile(string.concat(project, "/out/Witness.hex"), wrapper);
    }

    function installFile(string memory runtime, string memory wrapper) internal {
        vm.etch(TARN, code(runtime));
        for (uint256 i = 0; i < 4; i++) {
            vm.etch(original(i), code(string.concat("reference/upstream/out/", builds()[i], "/", wrapper, ".bin-runtime")));
        }
        vm.etch(NOTHING, hex"00");
    }

    function code(string memory file) private view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(file)));
    }

    function data(string memory method, bytes memory args) internal pure returns (bytes memory) {
        return bytes.concat(bytes4(keccak256(bytes(method))), args);
    }

    function same(string memory method, bytes memory args) internal view returns (bool ok, bytes memory out) {
        return sameCall(method, data(method, args));
    }

    function sameCall(string memory name, bytes memory input) internal view returns (bool ok, bytes memory out) {
        (ok, out) = TARN.staticcall(input);
        for (uint256 i = first; i < 4; i++) {
            (bool returned, bytes memory wanted) = original(i).staticcall(input);
            require(ok == returned, string.concat(name, ": one of them reverts"));
            require(keccak256(out) == keccak256(wanted), string.concat(name, ": another answer"));
        }
    }

    /// Calldata that is too short, one byte at a time, with bytes behind it, and
    /// with value.
    function malformed(string memory method, bytes memory args) internal {
        bytes memory all = data(method, args);
        for (uint256 n = 0; n <= all.length; n++) {
            bytes memory part = new bytes(n);
            for (uint256 i = 0; i < n; i++) {
                part[i] = all[i];
            }
            sameCall(method, part);
        }
        sameCall(method, bytes.concat(all, hex"c0ffee"));
        (bool ok, bytes memory out) = TARN.call{value: 1}(all);
        require(!ok && out.length == 0, string.concat(method, " takes ether"));
        for (uint256 i = 0; i < 4; i++) {
            (ok, out) = original(i).call{value: 1}(all);
            require(!ok && out.length == 0, string.concat(method, ": the original takes ether"));
        }
    }

    /// It reverts with the selector of this error and nothing else.
    function fails(string memory method, bytes memory args, string memory err) internal view {
        (bool ok, bytes memory out) = same(method, args);
        require(!ok && keccak256(out) == keccak256(abi.encodePacked(bytes4(keccak256(bytes(err))))), err);
    }

    /// A word of any size: random words alone are nearly all of 250 bits.
    function sized(uint256 x) internal pure returns (uint256) {
        return (x << 8) >> (8 + (x >> 248) % 249);
    }

    function edges() internal pure returns (uint256[18] memory) {
        return [
            0, 1, 2, 3, 7, 1e18 - 1, 1e18, 1e18 + 1, 2 ** 96, 2 ** 128 - 1, 2 ** 128, 2 ** 128 + 1,
            MAX / 1e18, MAX / 1e18 + 1, 2 ** 255 - 1, 2 ** 255, MAX - 1, MAX
        ];
    }

    function head() internal {
        emit log("| Call | Tarn | upstream | osaka | ir | ir-clz | Against the cheapest |");
        emit log("| --- | ---: | ---: | ---: | ---: | ---: | ---: |");
    }

    /// Gas of one call, less that of the same call to a code that is only STOP.
    function row(string memory name, string memory method, bytes memory args) internal {
        same(method, args);
        bytes memory input = data(method, args);
        // Warm from here on, as the others are after `same`.
        (bool ok,) = NOTHING.staticcall(input);
        require(ok);
        uint256 none = spent(NOTHING, input);
        uint256 ours = spent(TARN, input) - none;
        string memory line = string.concat("| ", name, " | ", vm.toString(ours));
        uint256 least = MAX;
        for (uint256 i = 0; i < first; i++) {
            line = string.concat(line, " | none");
        }
        for (uint256 i = first; i < 4; i++) {
            uint256 used = spent(original(i), input) - none;
            if (used < least) least = used;
            line = string.concat(line, " | ", vm.toString(used));
        }
        int256 change = (int256(ours) - int256(least)) * 1000 / int256(least);
        uint256 size = uint256(change < 0 ? -change : change);
        emit log(
            string.concat(
                line, " | ", change < 0 ? "-" : "+", vm.toString(size / 10), ".", vm.toString(size % 10), "% |"
            )
        );
    }

    function spent(address to, bytes memory input) private view returns (uint256 used) {
        // Nothing of the answer is copied.
        assembly {
            used := gas()
            pop(staticcall(gas(), to, add(input, 32), mload(input), 0, 0))
            used := sub(used, gas())
        }
    }
}
