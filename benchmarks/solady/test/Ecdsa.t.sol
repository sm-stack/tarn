// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract EcdsaTest is Beside {
    uint256 constant N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;

    string constant RECOVER = "recover(bytes32,bytes)";
    string constant RECOVER_CALLDATA = "recoverCalldata(bytes32,bytes)";
    string constant RECOVER_SHORT = "recover(bytes32,bytes32,bytes32)";
    string constant RECOVER_PARTS = "recover(bytes32,uint8,bytes32,bytes32)";
    string constant TRY = "tryRecover(bytes32,bytes)";
    string constant TRY_CALLDATA = "tryRecoverCalldata(bytes32,bytes)";
    string constant TRY_SHORT = "tryRecover(bytes32,bytes32,bytes32)";
    string constant TRY_PARTS = "tryRecover(bytes32,uint8,bytes32,bytes32)";
    string constant ETH = "toEthSignedMessageHash(bytes32)";
    string constant ETH_BYTES = "toEthSignedMessageHash(bytes)";
    string constant CANONICAL = "canonicalHash(bytes)";
    string constant CANONICAL_CALLDATA = "canonicalHashCalldata(bytes)";
    string constant CANONICAL_SHORT = "canonicalHash(bytes32,bytes32)";
    string constant CANONICAL_PARTS = "canonicalHash(uint8,bytes32,bytes32)";

    function setUp() public {
        install("ecdsa", "Signature");
    }

    /// The signer, or a revert with the error where there is none.
    function signer(string memory method, bytes memory args, address who) private view {
        if (who == address(0)) return fails(method, args, "InvalidSignature()");
        (bool ok, bytes memory out) = same(method, args);
        require(ok && abi.decode(out, (address)) == who, method);
    }

    function trySigner(string memory method, bytes memory args, address who) private view {
        (bool ok, bytes memory out) = same(method, args);
        require(ok && abi.decode(out, (address)) == who, method);
    }

    function short(uint8 v, bytes32 s) private pure returns (bytes32) {
        return bytes32(uint256(s) | uint256(v - 27) << 255);
    }

    /// All forms of one signature, and what the precompile itself says of it.
    function forms(bytes32 hash, uint8 v, bytes32 r, bytes32 s) private view returns (address who) {
        who = ecrecover(hash, v, r, s);
        bytes memory long = abi.encodePacked(r, s, v);
        signer(RECOVER_PARTS, abi.encode(hash, v, r, s), who);
        trySigner(TRY_PARTS, abi.encode(hash, v, r, s), who);
        signer(RECOVER, abi.encode(hash, long), who);
        signer(RECOVER_CALLDATA, abi.encode(hash, long), who);
        trySigner(TRY, abi.encode(hash, long), who);
        trySigner(TRY_CALLDATA, abi.encode(hash, long), who);
        if (uint256(s) >> 255 != 0 || v < 27 || v > 28) return who;
        bytes32 vs = short(v, s);
        signer(RECOVER_SHORT, abi.encode(hash, r, vs), who);
        trySigner(TRY_SHORT, abi.encode(hash, r, vs), who);
        signer(RECOVER, abi.encode(hash, abi.encodePacked(r, vs)), who);
        signer(RECOVER_CALLDATA, abi.encode(hash, abi.encodePacked(r, vs)), who);
        trySigner(TRY, abi.encode(hash, abi.encodePacked(r, vs)), who);
        trySigner(TRY_CALLDATA, abi.encode(hash, abi.encodePacked(r, vs)), who);
    }

    /// Signatures that hold, their other form with `N - s`, and changed ones.
    function testFuzz_recover(uint256 key, bytes32 hash, uint8 v2, uint256 flip) public view {
        key = 1 + key % (N - 1);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, hash);
        address who = vm.addr(key);
        require(forms(hash, v, r, s) == who, "signer");
        require(forms(hash, v ^ 7, r, bytes32(N - uint256(s))) == who, "the other half");
        forms(hash, v ^ 7, r, s);
        forms(hash, v2, r, s);
        forms(hash, v, r ^ bytes32(flip), s);
        forms(hash, v, r, s ^ bytes32(flip));
        forms(hash ^ bytes32(flip), v, r, s);
    }

    function testFuzz_words(bytes32 hash, uint8 v, bytes32 r, bytes32 s) public view {
        forms(hash, v, r, s);
        forms(hash, 27 + v % 2, r, s);
        same(RECOVER_SHORT, abi.encode(hash, r, s));
        same(TRY_SHORT, abi.encode(hash, r, s));
        same(CANONICAL_SHORT, abi.encode(r, s));
    }

    /// Words at the ends of the order and of the field.
    function test_edges() public view {
        uint256[9] memory xs = [0, 1, N / 2, N / 2 + 1, N - 1, N, N + 1, 2 ** 255, MAX];
        for (uint256 i = 0; i < 9; i++) {
            for (uint256 j = 0; j < 9; j++) {
                for (uint8 v = 26; v < 30; v++) {
                    forms(bytes32(uint256(7)), v, bytes32(xs[i]), bytes32(xs[j]));
                    canonical(v, bytes32(xs[i]), bytes32(xs[j]));
                }
            }
        }
    }

    function signature(uint256 seed, uint256 n) private pure returns (bytes memory out) {
        out = new bytes(n);
        for (uint256 i = 0; i < n; i++) {
            out[i] = bytes1(uint8(uint256(keccak256(abi.encode(seed, i / 32))) >> (i % 32 * 8)));
        }
    }

    /// Every length from none to 100: all but 64 and 65 are no signature.
    function test_lengths() public view {
        for (uint256 n = 0; n <= 100; n++) {
            bytes memory sig = signature(n, n);
            bytes memory args = abi.encode(keccak256(sig), sig);
            if (n != 64 && n != 65) {
                fails(RECOVER, args, "InvalidSignature()");
                fails(RECOVER_CALLDATA, args, "InvalidSignature()");
                trySigner(TRY, args, address(0));
                trySigner(TRY_CALLDATA, args, address(0));
            }
            same(CANONICAL, abi.encode(sig));
            same(CANONICAL_CALLDATA, abi.encode(sig));
        }
    }

    /// The hash of `r`, the lower `s` and its `v`, in each form.
    function canonical(uint8 v, bytes32 r, bytes32 s) private view returns (bytes32 wanted) {
        unchecked {
            wanted = uint256(s) <= N / 2
                ? keccak256(abi.encodePacked(r, s, v))
                : keccak256(abi.encodePacked(r, N - uint256(s), v ^ 7));
        }
        digest(CANONICAL_PARTS, abi.encode(v, r, s), wanted);
        digest(CANONICAL, abi.encode(abi.encodePacked(r, s, v)), wanted);
        digest(CANONICAL_CALLDATA, abi.encode(abi.encodePacked(r, s, v)), wanted);
    }

    function digest(string memory method, bytes memory args, bytes32 wanted) private view {
        (bool ok, bytes memory out) = same(method, args);
        require(ok && abi.decode(out, (bytes32)) == wanted, method);
    }

    /// Both signatures of one message, in all forms, have one hash.
    function testFuzz_canonical(uint256 key, bytes32 hash, uint8 v2, bytes32 r2, bytes32 s2, uint8 size) public view {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(1 + key % (N - 1), hash);
        bytes32 one = canonical(v, r, s);
        require(one == canonical(v ^ 7, r, bytes32(N - uint256(s))), "two hashes");
        digest(CANONICAL_SHORT, abi.encode(r, short(v, s)), one);
        digest(CANONICAL, abi.encode(abi.encodePacked(r, short(v, s))), one);
        digest(CANONICAL_CALLDATA, abi.encode(abi.encodePacked(r, short(v, s))), one);
        canonical(v2, r2, s2);
        bytes memory other = signature(key, size);
        same(CANONICAL, abi.encode(other));
        same(CANONICAL_CALLDATA, abi.encode(other));
    }

    function message(bytes memory text) private view {
        digest(
            ETH_BYTES, abi.encode(text),
            keccak256(bytes.concat("\x19Ethereum Signed Message:\n", bytes(vm.toString(text.length)), text))
        );
    }

    function testFuzz_message(bytes32 hash, bytes calldata text, uint256 seed, uint16 size) public view {
        digest(ETH, abi.encode(hash), keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", hash)));
        message(text);
        message(signature(seed, size % 300));
    }

    /// Both sides of each length that has one more digit.
    function test_digits() public view {
        for (uint256 ten = 1; ten <= 100000; ten *= 10) {
            this.sized_message(ten - 1);
            this.sized_message(ten);
            this.sized_message(ten + 1);
            this.sized_message(ten * 5 + ten / 3);
        }
        this.sized_message(999999);
    }

    function sized_message(uint256 n) external view {
        bytes memory text = new bytes(n);
        for (uint256 i = 31; i < n; i += 32) {
            text[i] = bytes1(uint8(1 + i % 255));
        }
        message(text);
    }

    /// A length of seven digits ends the call. The original spends all of its
    /// gas for that, so it is given a little here.
    function test_long() public view {
        bytes memory input = data(ETH_BYTES, abi.encode(new bytes(1000000)));
        (bool ok, bytes memory out) = TARN.staticcall{gas: 5000000}(input);
        require(!ok && out.length == 0, "Tarn takes a million bytes");
        for (uint256 i = 0; i < 4; i++) {
            (ok, out) = original(i).staticcall{gas: 5000000}(input);
            require(!ok && out.length == 0, "the original takes a million bytes");
        }
    }

    /// Where the bytes are no multiple of 32, Tarn asks for the zeros behind
    /// them and solc does not, as for an offset that is no multiple of 32.
    function testFuzz_encoding(uint256 offset, uint256 length, bytes32 a, bytes32 b, bytes32 c) public view {
        encoded(offset, length, a, b, c);
        encoded(offset % 256, length % 128, a, b, c);
        encoded(offset % 8 * 32, length % 128, a, b, c);
        encoded(64, length % 128, a, b, c);
        encoded(64, sized(length), a, b, c);
    }

    function encoded(uint256 offset, uint256 length, bytes32 a, bytes32 b, bytes32 c) private view {
        bytes memory args = abi.encode(keccak256("hash"), offset, length, a, b, c);
        string[4] memory methods = [RECOVER, RECOVER_CALLDATA, TRY, TRY_CALLDATA];
        for (uint256 i = 0; i < 4; i++) {
            (bool taken, bytes memory out) = TARN.staticcall(data(methods[i], args));
            (bool wanted, bytes memory answer) = original(2).staticcall(data(methods[i], args));
            if (taken) {
                require(wanted && keccak256(out) == keccak256(answer), "only Tarn takes it");
            } else if (out.length == 0) {
                // The decoder: a revert with no data, where solc may go on.
                require(offset % 32 != 0 || offset < 64 || length > 96 || !wanted, "only solc takes it");
            } else {
                require(!wanted && keccak256(out) == keccak256(answer), "another error");
            }
        }
    }

    function test_malformed() public {
        bytes32 word = keccak256("word");
        malformed(RECOVER_PARTS, abi.encode(word, uint8(27), word, word));
        malformed(TRY_SHORT, abi.encode(word, word, word));
        malformed(ETH, abi.encode(word));
        malformed(CANONICAL_PARTS, abi.encode(uint8(27), word, word));
        malformed(TRY_CALLDATA, abi.encode(word, signature(1, 64)));
        // A `v` that is no uint8.
        for (uint256 v = 255; v < 258; v++) {
            same(RECOVER_PARTS, abi.encode(word, v, word, word));
            same(TRY_PARTS, abi.encode(word, v, word, word));
            same(CANONICAL_PARTS, abi.encode(v, word, word));
        }
    }

    function test_gas() public {
        head();
        bytes32 hash = keccak256("hash");
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(1, hash);
        bytes32 vs = short(v, s);
        bytes memory long = abi.encodePacked(r, s, v);
        bytes memory brief = abi.encodePacked(r, vs);
        row("recover, 65 bytes", RECOVER, abi.encode(hash, long));
        row("recover, 64 bytes", RECOVER, abi.encode(hash, brief));
        row("recover, 63 bytes, reverts", RECOVER, abi.encode(hash, signature(1, 63)));
        row("recoverCalldata, 65 bytes", RECOVER_CALLDATA, abi.encode(hash, long));
        row("recoverCalldata, 64 bytes", RECOVER_CALLDATA, abi.encode(hash, brief));
        row("recover of r and vs", RECOVER_SHORT, abi.encode(hash, r, vs));
        row("recover of v, r and s", RECOVER_PARTS, abi.encode(hash, v, r, s));
        row("recover of v, r and s, no signer, reverts", RECOVER_PARTS, abi.encode(hash, 26, r, s));
        row("tryRecover, 65 bytes", TRY, abi.encode(hash, long));
        row("tryRecover, 64 bytes", TRY, abi.encode(hash, brief));
        row("tryRecover, 63 bytes", TRY, abi.encode(hash, signature(1, 63)));
        row("tryRecoverCalldata, 65 bytes", TRY_CALLDATA, abi.encode(hash, long));
        row("tryRecoverCalldata, 64 bytes", TRY_CALLDATA, abi.encode(hash, brief));
        row("tryRecover of r and vs", TRY_SHORT, abi.encode(hash, r, vs));
        row("tryRecover of v, r and s", TRY_PARTS, abi.encode(hash, v, r, s));
        row("tryRecover of v, r and s, no signer", TRY_PARTS, abi.encode(hash, 26, r, s));
        row("toEthSignedMessageHash of a word", ETH, abi.encode(hash));
        uint256[6] memory sizes = [uint256(5), 50, 500, 5000, 50000, 500000];
        for (uint256 i = 0; i < 6; i++) {
            row(
                string.concat("toEthSignedMessageHash, ", vm.toString(sizes[i]), " bytes"), ETH_BYTES,
                abi.encode(new bytes(sizes[i]))
            );
        }
        row("canonicalHash, 65 bytes", CANONICAL, abi.encode(long));
        row("canonicalHash, 65 bytes, the higher s", CANONICAL, abi.encode(abi.encodePacked(r, N - uint256(s), v ^ 7)));
        row("canonicalHash, 64 bytes", CANONICAL, abi.encode(brief));
        row("canonicalHash, 63 bytes", CANONICAL, abi.encode(signature(1, 63)));
        row("canonicalHashCalldata, 65 bytes", CANONICAL_CALLDATA, abi.encode(long));
        row("canonicalHashCalldata, 64 bytes", CANONICAL_CALLDATA, abi.encode(brief));
        row("canonicalHash of r and vs", CANONICAL_SHORT, abi.encode(r, vs));
        row("canonicalHash of v, r and s", CANONICAL_PARTS, abi.encode(v, r, s));
        row("canonicalHash of v, r and s, the higher s", CANONICAL_PARTS, abi.encode(v ^ 7, r, N - uint256(s)));
    }
}
