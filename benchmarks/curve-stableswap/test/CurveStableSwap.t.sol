// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {Reference} from "./Reference.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function getEvmVersion() external pure returns (string memory);
    function setEvmVersion(string calldata) external;
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function lastCallGas() external view returns (Gas memory);
    function deal(address, uint256) external;
    function envOr(string calldata, bool) external view returns (bool);
    function etch(address, bytes calldata) external;
}

contract CurveStableSwapTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    int256 constant LOW = -41446531673892822313;
    int256 constant HIGH = 135305999368893231589;
    event log_named_uint(string key, uint256 value);

    address adder;
    address baseline;

    function artifact(string memory path) private view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(string.concat(".adder/", path, ".hex"))));
    }

    function deploy(bytes memory init) private returns (address target, uint256 gasUsed) {
        assembly ("memory-safe") {
            let ptr := add(init, 32)
            let n := mload(init)
            let before := gas()
            target := create(0, ptr, n)
            gasUsed := sub(before, gas())
        }
        require(target.code.length != 0, "deployment failed");
    }

    function setUp() public {
        vm.setEvmVersion("osaka");
        vm.deal(address(this), 1 ether);
        (baseline,) = deploy(type(Reference).creationCode);
        if (vm.envOr("ADDER_FAST", false)) {
            adder = address(0xADD3);
            vm.etch(adder, artifact("test/CurveStableSwap"));
        } else {
            (adder,) = deploy(artifact("out/CurveStableSwap.creation"));
            require(adder.codehash == keccak256(artifact("out/CurveStableSwap")), "runtime mismatch");
        }
        require(adder.code.length > 0);
    }

    function testDeployment() public {
        if (vm.envOr("ADDER_FAST", false)) {
            require(adder.codehash == keccak256(artifact("test/CurveStableSwap")));
            return;
        }
        (, uint256 leanCost) = deploy(artifact("out/CurveStableSwap.creation"));
        (, uint256 solCost) = deploy(type(Reference).creationCode);
        emit log_named_uint("Adder bytes", adder.code.length);
        emit log_named_uint("Solidity bytes", baseline.code.length);
        emit log_named_uint("Adder CREATE", leanCost);
        emit log_named_uint("Solidity CREATE", solCost);
    }

    function testFork() public pure {
        require(keccak256(bytes(vm.getEvmVersion())) == keccak256("osaka"), "expected Osaka");
    }

    function testSelectors() public pure {
        require(Reference.get_y.selector == 0xaa3ded9b);
        require(Reference.get_D.selector == 0x50e7277d);
        require(Reference.get_y_D.selector == 0x7982c340);
        require(Reference.exp.selector == 0xe46751e3);
    }

    function compare(bytes memory input) private view returns (bool, bytes memory) {
        (bool ok, bytes memory data) = baseline.staticcall(input);
        (bool success, bytes memory actual) = adder.staticcall(input);
        require(ok == success, "status mismatch");
        require(keccak256(actual) == keccak256(data), "result or revert data mismatch");
        return (ok, data);
    }

    function successWord(bytes memory input) private view returns (uint256) {
        (bool ok, bytes memory data) = compare(input);
        require(ok && data.length == 32, "expected uint256");
        return abi.decode(data, (uint256));
    }

    function rejected(bytes memory input, uint256 panic) private view {
        (bool ok, bytes memory data) = compare(input);
        bytes memory expected = panic == 0 ? bytes("") : abi.encodeWithSignature("Panic(uint256)", panic);
        require(!ok && keccak256(data) == keccak256(expected), "wrong failure");
    }

    function measure(string memory label, bytes memory input) private returns (uint256) {
        (bool ok, bytes memory data) = baseline.staticcall(input);
        uint256 solGas = vm.lastCallGas().gasTotalUsed;
        (bool success, bytes memory actual) = adder.staticcall(input);
        uint256 leanGas = vm.lastCallGas().gasTotalUsed;
        require(ok && success && data.length == 32 && keccak256(actual) == keccak256(data), label);
        emit log_named_uint(string.concat(label, " Adder"), leanGas);
        emit log_named_uint(string.concat(label, " Solidity"), solGas);
        return abi.decode(data, (uint256));
    }

    function fixture(string memory name, bytes memory input) private view {
        bytes memory raw = vm.readFileBinary(string.concat("fixtures/", name, ".bin"));
        require(keccak256(raw) == keccak256(input), name);
    }

    function coin(uint256 i) private pure returns (int128) {
        require(i < 8);
        // forge-lint: disable-next-line(unsafe-typecast)
        return int128(int256(i));
    }

    function pool(string memory label, uint256[] memory xp, uint256 amp, string memory suffix) private {
        uint256 n = xp.length;
        int128 j = coin(n - 1);
        bytes memory inv = abi.encodeCall(Reference.get_D, (xp, amp, n));
        uint256 d = measure(string.concat(label, " D"), inv);
        bytes memory swap = abi.encodeCall(Reference.get_y, (0, j, xp[0] + 10000e18, xp, amp, d, n));
        bytes memory withdrawal = abi.encodeCall(Reference.get_y_D, (amp, j, xp, d * 99 / 100, n));
        require(measure(string.concat(label, " y"), swap) < xp[n - 1]);
        require(measure(string.concat(label, " y_D"), withdrawal) < xp[n - 1]);
        if (bytes(suffix).length != 0) {
            fixture(string.concat("d", suffix), inv);
            fixture(string.concat("swap", suffix), swap);
            fixture(string.concat("withdraw", suffix), withdrawal);
        }
    }

    function filled(uint256 n, uint256 x) private pure returns (uint256[] memory xp) {
        xp = new uint256[](n);
        for (uint256 k; k < n; ++k) {
            xp[k] = x;
        }
    }

    function testPoolGas() public {
        pool("USDC/USDT", filled(2, 5e24), 20000, "2");
        uint256[] memory xp = filled(2, 120000e18);
        xp[1] = 80000e18;
        pool("stETH/ETH", xp, 5000, "");
        pool("3pool balanced", filled(3, 5e24), 200000, "");
        xp = filled(3, 5e23);
        xp[0] = 9e24;
        pool("3pool 90/5/5", xp, 200000, "3");
        xp = filled(4, 1e24);
        xp[0] = 4e24;
        xp[1] = 3e24;
        xp[2] = 2e24;
        pool("4pool", xp, 40000, "4");
        xp = filled(8, 1e24);
        xp[0] = 2e24;
        pool("8 coins", xp, 20000, "");
    }

    function testExpGas() public {
        int256[4] memory values = [int256(-1e18), 0, 1e18, 100e18];
        string[4] memory labels = ["exp-1", "exp0", "exp1", "exp100"];
        for (uint256 i; i < values.length; ++i) {
            bytes memory input = abi.encodeCall(Reference.exp, (values[i]));
            fixture(labels[i], input);
            uint256 y = measure(labels[i], input);
            if (i == 1) require(y == 1e18);
        }
        measure("exp low", abi.encodeCall(Reference.exp, (LOW)));
        measure("exp high-1", abi.encodeCall(Reference.exp, (HIGH - 1)));
    }

    function testExpEdges() public view {
        require(successWord(abi.encodeCall(Reference.exp, (type(int256).min))) == 0);
        require(successWord(abi.encodeCall(Reference.exp, (LOW - 1))) == 0);
        require(successWord(abi.encodeCall(Reference.exp, (LOW))) == 0);
        require(successWord(abi.encodeCall(Reference.exp, (LOW + 1))) == 1);
        require(successWord(abi.encodeCall(Reference.exp, (-1e18))) == 367879441171442321);
        require(successWord(abi.encodeCall(Reference.exp, (1e18))) == 2718281828459045235);
        require(successWord(abi.encodeCall(Reference.exp, (HIGH - 1))) > 0);
        rejected(abi.encodeCall(Reference.exp, (HIGH)), 0);
        rejected(abi.encodeCall(Reference.exp, (type(int256).max)), 0);
    }

    function testLengthsAndIndices() public view {
        uint256[] memory xp = filled(2, 1000);
        rejected(abi.encodeCall(Reference.get_y, (1, 1, 1010, xp, 20000, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y, (-1, 0, 1010, xp, 20000, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y, (1, type(int128).min, 1010, xp, 20000, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y, (2, 1, 1010, xp, 20000, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y, (0, 2, 1010, xp, 20000, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y_D, (20000, -1, xp, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y_D, (20000, 2, xp, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y_D, (20000, 1, xp, 2000, 3)), 0);
        rejected(abi.encodeCall(Reference.get_y, (0, 1, 1010, xp, 20000, 2000, 3)), 0);
        rejected(abi.encodeCall(Reference.get_D, (xp, 20000, 1)), 0);
        rejected(abi.encodeCall(Reference.get_D, (xp, 20000, 3)), 0);
        xp = filled(9, 1000);
        rejected(abi.encodeCall(Reference.get_D, (xp, 20000, 9)), 0);
        rejected(abi.encodeCall(Reference.get_y, (0, 1, 1010, xp, 20000, 2000, 2)), 0);
        rejected(abi.encodeCall(Reference.get_y_D, (20000, 1, xp, 2000, 2)), 0);
        xp = filled(8, 1000);
        require(successWord(abi.encodeCall(Reference.get_y_D, (20000, 0, xp, 2000, 2))) == 1000);
        require(successWord(abi.encodeCall(Reference.get_y, (1, 0, 1000, xp, 20000, 2000, 2))) == 1000);
    }

    function testCalldata() public {
        rejected(hex"ffffffff", 0);
        rejected(hex"", 0);
        rejected(hex"e46751e30000", 0);
        uint256[] memory xp = filled(2, 1000);
        uint256 dirty = 1 << 128;
        rejected(abi.encodeWithSelector(Reference.get_y.selector, dirty, 1, 1000, xp, 20000, 2000, 2), 0);
        rejected(abi.encodeWithSelector(Reference.get_y.selector, 0, dirty + 1, 1000, xp, 20000, 2000, 2), 0);
        rejected(abi.encodeWithSelector(Reference.get_y_D.selector, 20000, dirty, xp, 2000, 2), 0);
        bytes memory data = abi.encodeCall(Reference.get_D, (xp, 20000, 2));
        (bool ok, bytes memory a) = baseline.call{value: 1}(data);
        (bool success, bytes memory b) = adder.call{value: 1}(data);
        require(!ok && !success && a.length == 0 && b.length == 0);
        assembly ("memory-safe") {
            mstore(data, sub(mload(data), 1))
        }
        rejected(data, 0);
        rejected(abi.encodeWithSelector(Reference.get_D.selector, 32, 0, 0), 0);
        rejected(
            abi.encodePacked(Reference.get_D.selector, uint256(97), uint256(0), uint256(0), bytes1(0), uint256(0)), 0
        );
        rejected(abi.encodeWithSelector(Reference.get_D.selector, 96, 1000, 0, type(uint256).max), 0);
    }

    function testArithmetic() public view {
        uint256 max = type(uint256).max;
        require(successWord(abi.encodeCall(Reference.get_D, (filled(0, 0), max, 0))) == 0);
        require(successWord(abi.encodeCall(Reference.get_D, (filled(2, 0), max, 2))) == 0);
        require(successWord(abi.encodeCall(Reference.get_D, (filled(1, 1000), 100, 1))) == 1000);
        uint256[] memory xp = filled(2, 1000);
        rejected(abi.encodeCall(Reference.get_D, (xp, 49, 2)), 0x11);
        rejected(abi.encodeCall(Reference.get_D, (xp, max, 2)), 0x11);
        rejected(abi.encodeCall(Reference.get_D, (xp, max / 2, 2)), 0x11);
        rejected(abi.encodeCall(Reference.get_y, (0, 1, 0, xp, 20000, 2000, 2)), 0x12);
        rejected(abi.encodeCall(Reference.get_y, (0, 1, max, xp, 20000, 2000, 2)), 0x11);
        rejected(abi.encodeCall(Reference.get_y_D, (0, 0, xp, 2000, 2)), 0x12);
        rejected(abi.encodeCall(Reference.get_y_D, (20000, 0, xp, max, 2)), 0x11);
        rejected(abi.encodeCall(Reference.get_D, (filled(2, max), 100, 2)), 0x11);
        xp[0] = 0;
        rejected(abi.encodeCall(Reference.get_D, (xp, 100, 2)), 0x12);
        rejected(abi.encodeCall(Reference.get_y_D, (20000, 1, xp, 2000, 2)), 0x12);
        xp[1] = max;
        rejected(abi.encodeCall(Reference.get_D, (xp, 100, 2)), 0x11);
        xp = filled(4, 9);
        xp[0] = 80039;
        xp[1] = 4;
        xp[2] = 2;
        rejected(abi.encodeCall(Reference.get_D, (xp, 7613, 4)), 0);
    }

    function testFuzzExp(int256 x, uint256 seed) public view {
        compare(abi.encodeCall(Reference.exp, (x)));
        // The interval width is positive and fits in 69 bits.
        // forge-lint: disable-next-line(unsafe-typecast)
        successWord(abi.encodeCall(Reference.exp, (LOW + int256(seed % uint256(HIGH - LOW)))));
    }

    function testFuzzPools(uint8 count, uint96 seed, uint32 a, uint8 index) public view {
        uint256 n = 2 + count % 7;
        uint256 amp = 100 + uint256(a) % 1000000;
        uint256[] memory xp = new uint256[](n);
        for (uint256 k; k < n; ++k) {
            xp[k] = 1e22 + uint256(keccak256(abi.encode(seed, k))) % 9e22;
        }
        (bool ok, bytes memory result) = compare(abi.encodeCall(Reference.get_D, (xp, amp, n)));
        if (!ok) return; // Integer iteration can cycle.
        uint256 d = abi.decode(result, (uint256));
        uint256 i = index % n;
        int128 j = coin((i + 1 + seed % (n - 1)) % n);
        compare(abi.encodeCall(Reference.get_y, (coin(i), j, xp[i] + seed % 1e21, xp, amp, d, n)));
        compare(abi.encodeCall(Reference.get_y_D, (amp, j, xp, d * 95 / 100, n)));
    }

    function testFuzzSmall(uint16 x, uint16 y, uint16 z, uint16 amp, uint16 d) public view {
        uint256[] memory xp = filled(3, x);
        xp[1] = y;
        xp[2] = z;
        compare(abi.encodeCall(Reference.get_D, (xp, amp, 3)));
        compare(abi.encodeCall(Reference.get_y_D, (amp, 1, xp, d, 3)));
        compare(abi.encodeCall(Reference.get_y, (2, 0, x, xp, amp, d, 3)));
    }

    function testFuzzEncoding(uint8 slot, uint256 word, uint16 cut) public view {
        bytes memory input = abi.encodeCall(Reference.get_y, (0, 1, 1200, filled(2, 1000), 20000, 2000, 2));
        // Mutate a whole ABI word, then truncate the same call.
        uint256 offset = 36 + (uint256(slot) % 10) * 32;
        assembly ("memory-safe") {
            mstore(add(input, offset), word)
        }
        compare(input);
        uint256 length = cut % input.length;
        assembly ("memory-safe") {
            mstore(input, length)
        }
        compare(input);
    }

    function testFuzzArithmetic(uint256 a, uint256 b, uint256 amp, uint256 d) public view {
        uint256[] memory xp = filled(2, a);
        xp[1] = b;
        compare(abi.encodeCall(Reference.get_D, (xp, amp, 2)));
        compare(abi.encodeCall(Reference.get_y_D, (amp, 0, xp, d, 2)));
        compare(abi.encodeCall(Reference.get_y, (0, 1, a, xp, amp, d, 2)));
    }
}
