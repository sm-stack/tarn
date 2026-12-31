// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

import {P384Verifier} from "base/src/P384Verifier.sol";
import {IP384Verifier} from "base/src/IP384Verifier.sol";
import {ECDSA384Curve as Curve} from "base/src/ECDSA384Curve.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function lastCallGas() external view returns (Gas memory);
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
}

contract NitroP384Test {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string key, uint256 value);

    address referenceImpl;
    address hinted;
    address jacobian;

    function initCode(string memory name) internal view returns (bytes memory) {
        string memory path = string.concat(name, "/out/Witness.hex");
        bytes memory code = vm.parseBytes(string.concat("0x", vm.readFile(path)));
        require(code.length < 24576, "runtime too large");
        return abi.encodePacked(hex"61", uint16(code.length), hex"80600a5f395ff3", code);
    }

    function deploy(bytes memory init) internal returns (address target, uint256 cost) {
        assembly {
            let start := gas()
            target := create(0, add(init, 32), mload(init))
            cost := sub(start, gas())
        }
        require(target.code.length > 0 && target.code.length <= 24576, "deployment failed");
    }

    function setUp() public {
        (referenceImpl,) = deploy(type(P384Verifier).creationCode);
        (hinted,) = deploy(initCode("hinted"));
        (jacobian,) = deploy(initCode("jacobian"));
    }

    function deployment(string memory name, bytes memory init) internal {
        (address target, uint256 cost) = deploy(init);
        emit log_named_uint(string.concat(name, " CREATE gas"), cost);
        emit log_named_uint(string.concat(name, " runtime bytes"), target.code.length);
    }

    // EIP-7883 raises the minimum MODEXP charge from 200 to 500.
    function testOsakaModexpFloor() public view {
        bytes memory input = abi.encodePacked(uint256(1), uint256(1), uint256(1), hex"020811");
        (bool under,) = address(5).staticcall{gas: 499}(input);
        (bool exact, bytes memory result) = address(5).staticcall{gas: 500}(input);
        require(!under && exact && result.length == 1 && result[0] == 0x01, "MODEXP pricing");
    }

    function testDeployment() public {
        deployment("Solidity", type(P384Verifier).creationCode);
        deployment("Hinted", initCode("hinted"));
        deployment("Jacobian", initCode("jacobian"));
    }

    function measured(string memory label, address target, bytes memory data) internal {
        (bool ok, bytes memory result) = target.staticcall(data);
        uint256 used = vm.lastCallGas().gasTotalUsed;
        require(ok && abi.decode(result, (bool)), label);
        emit log_named_uint(string.concat(label, " execution gas"), used);
        emit log_named_uint(string.concat(label, " calldata bytes"), data.length);
    }

    function fixture(string memory name) internal {
        bytes memory full = vm.readFileBinary(string.concat("hinted/fixtures/", name, ".bin"));
        bytes memory compact = vm.readFileBinary(string.concat("jacobian/fixtures/", name, ".bin"));
        (bytes memory h, bytes memory sig, bytes memory q, bytes memory hints) = decode(full);
        require(keccak256(full) == keccak256(encode(h, sig, q, hints)));
        require(keccak256(compact) == keccak256(encode(h, sig, q, "")));
        emit log_named_uint(string.concat(name, " hint bytes"), hints.length);
        measured("Solidity", referenceImpl, full);
        measured("Hinted", hinted, full);
        measured("Jacobian", jacobian, compact);
        expect(jacobian, full, Outcome.Accept);
    }

    function testCa1() public {
        fixture("ca1");
    }

    function testCa2() public {
        fixture("ca2");
    }

    function testCa3() public {
        fixture("ca3");
    }

    function testLeaf() public {
        fixture("leaf");
    }

    function testCose() public {
        fixture("cose");
    }

    enum Outcome {
        Reject,
        Accept,
        Revert
    }

    function encode(bytes memory h, bytes memory sig, bytes memory q, bytes memory hints)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodeCall(IP384Verifier.verifyP384SignatureWithHints, (h, sig, q, hints));
    }

    function decode(bytes memory data) internal pure returns (bytes memory, bytes memory, bytes memory, bytes memory) {
        bytes memory args = new bytes(data.length - 4);
        assembly { mcopy(add(args, 32), add(data, 36), mload(args)) }
        return abi.decode(args, (bytes, bytes, bytes, bytes));
    }

    function expect(address target, bytes memory data, Outcome outcome) internal view {
        (bool ok, bytes memory result) = target.staticcall(data);
        if (outcome == Outcome.Revert) {
            require(!ok, "expected revert");
        } else {
            require(ok && result.length == 32, "expected bool");
            require(abi.decode(result, (bool)) == (outcome == Outcome.Accept), "wrong bool");
        }
    }

    function compare(bytes memory h, bytes memory sig, bytes memory q, bytes memory hints, Outcome result)
        internal
        view
    {
        bytes memory data = encode(h, sig, q, hints);
        expect(referenceImpl, data, result);
        expect(hinted, data, result);
        expect(jacobian, encode(h, sig, q, ""), result);
    }

    function testScalarBoundsAndCurve() public view {
        bytes memory g = bytes.concat(Curve.CURVE_GX, Curve.CURVE_GY);
        bytes memory x = Curve.CURVE_GX;
        bytes memory zero = new bytes(48);
        bytes memory sig = bytes.concat(x, x);
        compare("", bytes.concat(zero, x), g, "", Outcome.Reject);
        compare("", bytes.concat(Curve.CURVE_N, x), g, "", Outcome.Reject);
        compare("", bytes.concat(x, zero), g, "", Outcome.Reject);
        compare("", bytes.concat(x, Curve.CURVE_N), g, "", Outcome.Reject);
        compare("", sig, bytes.concat(Curve.CURVE_P, Curve.CURVE_GY), "", Outcome.Reject);
        compare("", sig, bytes.concat(x, Curve.CURVE_P), "", Outcome.Reject);
        compare("", sig, bytes.concat(zero, Curve.CURVE_GY), "", Outcome.Reject);
        compare("", sig, bytes.concat(x, zero), "", Outcome.Reject);
        g[95] ^= 0x01;
        compare("", sig, g, "", Outcome.Reject);
        expect(referenceImpl, encode("", sig, g, hex"00"), Outcome.Revert);
        expect(hinted, encode("", sig, g, hex"00"), Outcome.Revert);
        expect(jacobian, encode("", sig, g, hex"00"), Outcome.Reject);
    }

    function testInvalidScalarSkipsDigestAndHints() public view {
        bytes memory g = bytes.concat(Curve.CURVE_GX, Curve.CURVE_GY);
        bytes memory sig = bytes.concat(Curve.CURVE_N, Curve.CURVE_GX);
        bytes memory h = new bytes(49);
        compare(h, sig, g, "", Outcome.Reject);
        bytes memory data = encode(h, sig, g, hex"01");
        expectReason(referenceImpl, data, "unused inverse hints");
        expectReason(hinted, data, "unused inverse hints");
        expect(jacobian, data, Outcome.Reject);
    }

    function testLengths() public view {
        bytes memory g = bytes.concat(Curve.CURVE_GX, Curve.CURVE_GY);
        compare("", new bytes(95), g, "", Outcome.Revert);
        compare("", new bytes(97), g, "", Outcome.Revert);
        compare("", g, new bytes(95), "", Outcome.Revert);
        compare("", g, new bytes(97), "", Outcome.Revert);
        compare(new bytes(49), g, g, "", Outcome.Revert);
    }

    // r = s = Gx > n/2. With hash zero, uG + vQ = Q. With hash r,
    // the same table and hint stream give 2G or infinity instead.
    function testGeneratorAndHighS() public view {
        bytes memory x = Curve.CURVE_GX;
        bytes memory sig = bytes.concat(x, x);
        bytes memory g = bytes.concat(x, Curve.CURVE_GY);
        bytes memory hints = vm.readFileBinary("hinted/fixtures/edges/plus.bin");
        compare("", sig, g, hints, Outcome.Accept);
        compare(hex"00", sig, g, hints, Outcome.Accept);
        // The order reduces to zero, so the same inverse stream applies.
        compare(Curve.CURVE_N, sig, g, hints, Outcome.Accept);
        compare(x, sig, g, hints, Outcome.Reject);
    }

    function testNegativeGeneratorAndInfinity() public view {
        bytes memory x = Curve.CURVE_GX;
        bytes memory sig = bytes.concat(x, x);
        bytes memory neg = bytes.concat(
            x, hex"c9e821b569d9d390a26167406d6d23d6070be242d765eb831625ceec4a0f473ef59f4e30e2817e6285bce2846f15f1a0"
        );
        bytes memory hints = vm.readFileBinary("hinted/fixtures/edges/minus.bin");
        compare("", sig, neg, hints, Outcome.Accept);
        compare(x, sig, neg, hints, Outcome.Reject);
    }

    function testXAboveOrder() public view {
        // Qx = n+2, Qy = sqrt(Qx^3 - 3Qx + b), r = s = 2.
        bytes memory q = bytes.concat(
            hex"ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52975",
            hex"674db71d55d1948b3c7d4c562474ad137465f9605bc7c67cb9fab6bf9f3ca2ef87d56a8d920568aa26f7eaf13ee70a45"
        );
        bytes memory sig = new bytes(96);
        sig[47] = sig[95] = 0x02;
        compare("", sig, q, vm.readFileBinary("hinted/fixtures/edges/alt.bin"), Outcome.Accept);
    }

    // Q = R - G where Rx = n + 2. Left padding keeps u = v = 1.
    function testShortDigests() public view {
        bytes memory q =
            hex"225c5aabcbe31a79451e83f57904f299018e31a6cc62698885cb614bfd483a12e5c0f6c43556d42be0aa3d7d1e4498510367f6152e6fb04c76e91c13a498c3cad86eb91222f137b0840b61eae466167ff9576449b3182041c62cc3531582089e";
        bytes memory sig = new bytes(96);
        sig[47] = sig[95] = 0x02;
        bytes memory hints = vm.readFileBinary("hinted/fixtures/edges/short.bin");
        uint256[5] memory sizes = [uint256(1), 31, 32, 33, 48];
        for (uint256 i; i < sizes.length; ++i) {
            bytes memory h = new bytes(sizes[i]);
            h[h.length - 1] = 0x02;
            compare(h, sig, q, hints, Outcome.Accept);
        }
    }

    // u = 2, v = 1 forces a mixed add of 2G to itself or its negative.
    function testMixedTangentAndCancellation() public view {
        bytes memory x =
            hex"08d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61";
        bytes memory y =
            hex"8e80f1fa5b1b3cedb7bfe8dffd6dba74b275d875bc6cc43e904e505f256ab4255ffd43e94d39e22d61501e700a940e80";
        bytes memory negY =
            hex"717f0e05a4e4c312484017200292458b4d8a278a43933bc16fb1afa0da954bd9a002bc15b2c61dd29eafe190f56bf17f";
        bytes memory r =
            hex"138251cd52ac9298c1c8aad977321deb97e709bd0b4ca0aca55dc8ad51dcfc9d1589a1597e3a5120e1efd631c63e1835";
        bytes memory h =
            hex"2704a39aa5592531839155b2ee643bd72fce137a169941594abb915aa3b9f93a2b1342b2fc74a241c3dfac638c7c306a";
        bytes memory sig = bytes.concat(r, r);
        compare(h, sig, bytes.concat(x, y), vm.readFileBinary("hinted/fixtures/edges/tangent.bin"), Outcome.Accept);
        compare(h, sig, bytes.concat(x, negY), vm.readFileBinary("hinted/fixtures/edges/opposite.bin"), Outcome.Reject);
    }

    // For Q = G and u = 0, v = 1, only the two scalar inverses
    // change with r = s. Base checks congruence even for inv >= n.
    function testScalarEndpointsAndUnreducedInverse() public view {
        bytes memory g = bytes.concat(Curve.CURVE_GX, Curve.CURVE_GY);
        bytes memory hints = vm.readFileBinary("hinted/fixtures/edges/plus.bin");
        bytes memory one = new bytes(48);
        one[47] = 0x01;
        bytes memory inv =
            hex"ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52974";
        for (uint256 i; i < 48; ++i) {
            hints[i] = one[i];
            hints[i + 48] = inv[i];
        }
        compare("", bytes.concat(one, one), g, hints, Outcome.Reject);
        bytes memory nMinusOne = Curve.CURVE_LOW_S_MAX;
        for (uint256 i; i < 48; ++i) {
            hints[i] = hints[i + 48] = nMinusOne[i];
        }
        compare("", bytes.concat(nMinusOne, nMinusOne), g, hints, Outcome.Reject);
    }

    function expectReason(address target, bytes memory data, string memory reason) internal view {
        (bool ok, bytes memory result) = target.staticcall(data);
        require(!ok && keccak256(result) == keccak256(abi.encodeWithSignature("Error(string)", reason)), reason);
    }

    function badHints(bytes memory data, string memory reason) internal view {
        expectReason(referenceImpl, data, reason);
        expectReason(hinted, data, reason);
        expect(jacobian, data, Outcome.Accept);
    }

    function testHintFailures() public view {
        (bytes memory h, bytes memory sig, bytes memory q, bytes memory hints) =
            decode(vm.readFileBinary("hinted/fixtures/ca1.bin"));
        badHints(encode(h, sig, q, ""), "inverse hint underflow");
        badHints(encode(h, sig, q, bytes.concat(hints, new bytes(48))), "unused inverse hints");
        hints[0] ^= 0x01;
        badHints(encode(h, sig, q, hints), "bad inverse hint");
        hints[0] ^= 0x01;
        hints[48] ^= 0x01;
        badHints(encode(h, sig, q, hints), "bad inverse hint");
        hints[48] ^= 0x01;
        hints[96] ^= 0x01;
        badHints(encode(h, sig, q, hints), "bad inverse hint");
        hints[96] ^= 0x01;
        assembly { mstore(hints, sub(mload(hints), 1)) }
        badHints(encode(h, sig, q, hints), "inverse hint underflow");
    }

    function testModifiedDigestWithStaleHints() public view {
        (bytes memory h, bytes memory sig, bytes memory q, bytes memory hints) =
            decode(vm.readFileBinary("hinted/fixtures/ca1.bin"));
        h[0] ^= 0x01;
        bytes memory data = encode(h, sig, q, hints);
        expect(referenceImpl, data, Outcome.Revert);
        expect(hinted, data, Outcome.Revert);
        expect(jacobian, encode(h, sig, q, ""), Outcome.Reject);
    }
}
