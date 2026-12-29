// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Seaport 1.6 as its authors build it, the same source with the methods of P1
// alone, and Tarn's code: one state, one call, the same answer, logs, storage
// and ether. Rows with a name go into out/gas.md.
import {AdditionalRecipient, BasicOrderParameters} from "seaport-types/src/lib/ConsiderationStructs.sol";
import {Actors, Seaport} from "./Actors.sol";

contract CompareTest is Actors {
    string[6] routes = ["ETH to ERC721", "ETH to ERC1155", "ERC20 to ERC721", "ERC20 to ERC1155", "ERC721 to ERC20", "ERC1155 to ERC20"];

    function setUp() public {
        prepare();
    }

    // ---- fills

    function test_routes() public {
        for (uint256 r; r < 6; r++) {
            filled(string.concat(routes[r], ", no recipient"), made(r, 0, 0, 0));
            filled(string.concat(routes[r], ", 1 recipient"), made(r, 0, 1, 0));
            filled(string.concat(routes[r], ", 3 recipients"), made(r, 0, 3, 0));
            filled("", made(r, 1, 0, 2));
            filled("", made(r, 0, 2, 3));
        }
        filled("ETH to ERC721, 1 recipient and 1 tip", made(0, 0, 1, 1));
    }

    function test_conduits() public {
        bytes32[4] memory keys = [bytes32(0), keyA, keyB, keyNone];
        for (uint256 r; r < 6; r++) {
            for (uint256 a; a < 4; a++) {
                for (uint256 b; b < 4; b++) {
                    BasicOrderParameters memory p = order(r, 0, (a + b) % 3, 0);
                    (p.offererConduitKey, p.fulfillerConduitKey) = (keys[a], keys[b]);
                    string memory name = "";
                    if (r == 0 && a == 1 && b == 0) name = "ETH to ERC721, conduit";
                    if (r == 2 && a == 1 && b == 0) name = "ERC20 to ERC721, conduit of the offerer";
                    if (r == 2 && a == 1 && b == 1) name = "ERC20 to ERC721, one conduit for both";
                    if (r == 2 && a == 1 && b == 2) name = "ERC20 to ERC721, two conduits";
                    bool ok = same(name, buyer, price(p), call_(sign(p)));
                    require(ok == (a != 3 && (b != 3 || r < 2)), "conduit");
                }
            }
        }
        // A conduit that has no channel for Seaport.
        controller.updateChannel(conduitOf(keyB), address(seaport), false);
        BasicOrderParameters memory q = order(4, 0, 2, 0);
        q.offererConduitKey = keyB;
        refused(sign(q));
        q.fulfillerConduitKey = keyB;
        refused(sign(q));
    }

    function conduitOf(bytes32 key) private view returns (address a) {
        (a,) = controller.getConduit(key);
    }

    function test_both_names() public {
        BasicOrderParameters memory p = made(0, 0, 1, 0);
        same("fulfillBasicOrder, ETH to ERC721, 1 recipient", buyer, price(p), abi.encodeCall(Seaport.fulfillBasicOrder, (p)));
        same("", buyer, 0, abi.encodeCall(Seaport.fulfillBasicOrder, (p)));
    }

    function test_native_amounts() public {
        for (uint256 n; n < 3; n++) {
            BasicOrderParameters memory p = made(n % 2, 0, n, 0);
            uint256 due = price(p);
            require(same(n == 1 ? "ETH to ERC1155, 1 recipient, change" : "", buyer, due + 5, call_(p)), "change");
            require(!same("", buyer, due - 1, call_(p)), "short");
            require(!same("", buyer, 1, call_(p)), "short");
            require(!same("", buyer, 0, call_(p)), "nothing");
        }
        for (uint256 r = 2; r < 6; r++) {
            require(!same("", buyer, 1, call_(made(r, 0, 1, 0))), "ether for tokens");
        }
    }

    // ---- signatures

    function test_signatures() public {
        BasicOrderParameters memory p = order(0, 0, 1, 0);
        bytes32 h = hashOf(p);
        bytes memory good = signed(sellerKey, h);
        p.signature = short(good);
        filled("ETH to ERC721, 1 recipient, EIP-2098", p);
        p.signature = signed(thiefKey, h);
        refused(p);
        p.signature = short(p.signature);
        refused(p);
        for (uint256 v; v < 4; v++) {
            p.signature = cut(good, 65);
            p.signature[64] = bytes1(uint8([0, 1, 29, 255][v]));
            refused(p);
        }
        for (uint256 n; n < 70; n++) {
            p.signature = cut(good, n);
            require(same("", buyer, price(p), call_(p)) == (n == 65 || n == 64 && good[64] == 0x1b), "length");
        }
        // The seller fills its own order, and no signature is asked for.
        p = order(0, 0, 1, 0);
        same("ETH to ERC721, 1 recipient, by the offerer", seller, price(p), call_(p));
        p.offerer = payable(address(0));
        refused(p);
    }

    function test_bulk_orders() public {
        BasicOrderParameters memory p = order(0, 0, 1, 0);
        bytes32 h = hashOf(p);
        for (uint256 height = 1; height < 25; height++) {
            uint24 key = uint24(uint256(keccak256(abi.encode(height))) & ((1 << height) - 1));
            p.signature = bulk(h, height, key, height % 2 == 0);
            filled(height == 1 ? "ETH to ERC721, 1 recipient, bulk of 2" : height == 10 ? "ETH to ERC721, 1 recipient, bulk of 1024" : "", p);
            p.signature[70] ^= 0x01;
            refused(p);
        }
        // A height of 25, and lengths around those that a tree has.
        p.signature = bulk(h, 25, 5, false);
        refused(p);
        bytes memory two = bulk(h, 2, 1, false);
        for (uint256 n = 95; n < 140; n++) {
            p.signature = cut(two, n);
            require(same("", buyer, price(p), call_(p)) == (n == 132), "length of a tree");
        }
    }

    function test_wallets() public {
        BasicOrderParameters memory p = order(1, 0, 1, 0);
        p.offerer = payable(address(wallet));
        for (uint256 n; n < 5; n++) {
            p.signature = new bytes([uint256(0), 3, 65, 100, 130][n]);
            wallet.set(0);
            // The digest is that of the order also where a tree was signed, and
            // the signature ends without padding.
            wallet.expect(keccak256(abi.encodePacked(bytes4(0x1626ba7e), digest(hashOf(p)), uint256(0x40), p.signature.length, p.signature)));
            filled(n == 2 ? "ETH to ERC1155, 1 recipient, ERC-1271" : "", p);
            for (uint256 m = 1; m < 7; m++) {
                wallet.set(m);
                require(same("", buyer, price(p), call_(p)) == (m == 3), "mode of a wallet");
            }
            wallet.set(0);
            wallet.expect(0);
            refused(p);
        }
    }

    // ---- the state of an order

    function test_status() public {
        BasicOrderParameters memory p = made(2, 0, 1, 0);
        bytes32 h = hashOf(p);
        bytes32 slot = keccak256(abi.encode(h, 1));
        // cancelled, both, half filled, filled, by one part of a large order
        uint256[5] memory bad = [uint256(0x100), 0x101, 1 << 16 | 2 << 136 | 1, 1 << 16 | 1 << 136 | 1, (2 ** 120 - 1) << 16 | (2 ** 120 - 1) << 136];
        for (uint256 i; i < 5; i++) {
            vm.store(address(seaport), slot, bytes32(bad[i]));
            refused(p);
            same("", buyer, 0, abi.encodeCall(Seaport.getOrderStatus, (h)));
        }
        // An order that was validated needs no signature.
        vm.store(address(seaport), slot, bytes32(uint256(1)));
        p.signature = "";
        filled("ERC20 to ERC721, 1 recipient, validated before", p);
        // No order is filled twice.
        vm.prank(buyer);
        seaport.fulfillBasicOrder(p);
        erc721.give(seller, 7);
        refused(sign(p));
        same("getOrderStatus", buyer, 0, abi.encodeCall(Seaport.getOrderStatus, (h)));
    }

    function test_counter() public {
        BasicOrderParameters memory p = made(0, 0, 0, 0);
        same("incrementCounter", seller, 0, abi.encodeCall(Seaport.incrementCounter, ()));
        same("", seller, 1, abi.encodeCall(Seaport.incrementCounter, ()));
        vm.prank(seller);
        seaport.incrementCounter();
        refused(p);
        filled("", sign(p));
        same("getCounter", buyer, 0, abi.encodeCall(Seaport.getCounter, (seller)));
        same("", buyer, 0, abi.encodeWithSelector(Seaport.getCounter.selector, type(uint256).max));
        same("", seller, 0, abi.encodeCall(Seaport.incrementCounter, ()));
    }

    function test_views() public {
        same("information", buyer, 0, abi.encodeCall(Seaport.information, ()));
        same("name", buyer, 0, abi.encodeCall(Seaport.name, ()));
        same("getContractOffererNonce", buyer, 0, abi.encodeCall(Seaport.getContractOffererNonce, (seller)));
        same("", buyer, 1, abi.encodeCall(Seaport.name, ()));
        same("", buyer, 0, "");
        same("", buyer, 1, "");
        same("", buyer, 0, hex"12345678");
        same("", buyer, 0, hex"0000");
        same("", buyer, 1, hex"000000");
        // After a fork of the chain the domain is another.
        vm.chainId(5);
        same("information, on another chain", buyer, 0, abi.encodeCall(Seaport.information, ()));
        filled("", made(0, 0, 1, 0));
    }

    // ---- zones

    function test_zones() public {
        for (uint256 r; r < 6; r++) {
            for (uint256 n; n < 3; n++) {
                BasicOrderParameters memory p = made(r, 2 + n % 2, n, r % 2);
                filled(r == 0 && n == 1 ? "ETH to ERC721, 1 recipient, zone" : "", p);
                for (uint256 m = 1; m < 7; m++) {
                    zone.set(m);
                    zone.wait(false);
                    require(same("", buyer, price(p), call_(p)) == (m == 3), "authorize");
                    zone.wait(true);
                    require(same("", buyer, price(p), call_(p)) == (m == 3), "validate");
                }
                zone.set(0);
                zone.wait(false);
            }
        }
        // The zone fills without being asked, and an open order asks no zone.
        BasicOrderParameters memory q = order(0, 2, 1, 0);
        q.zone = address(0xB0B);
        filled("", sign(q));
        q.zone = address(0xE0A);
        refused(sign(q));
        q = order(0, 0, 1, 0);
        q.zone = address(zone);
        filled("", sign(q));
    }

    // ---- tokens and recipients

    function test_tokens() public {
        for (uint256 r; r < 6; r++) {
            for (uint256 c; c < 3; c++) {
                BasicOrderParameters memory p = order(r, 0, 1, 0);
                if (c == 1) p.offererConduitKey = keyA;
                if (c > 0) p.fulfillerConduitKey = c == 1 ? keyB : keyA;
                sign(p);
                for (uint256 m; m < 7; m++) {
                    erc20.set(m);
                    same("", buyer, price(p), call_(p));
                    erc20.set(0);
                    erc721.set(m);
                    erc1155.set(m);
                    same("", buyer, price(p), call_(p));
                    erc721.set(0);
                    erc1155.set(0);
                }
                // Tokens that are not there, and more than there is.
                BasicOrderParameters memory q = order(r, 0, 1, 0);
                (q.offererConduitKey, q.fulfillerConduitKey) = (p.offererConduitKey, p.fulfillerConduitKey);
                q.offerToken = address(0xE0A);
                refused(sign(q));
                (q.offerToken, q.considerationToken) = (p.offerToken, address(0xE0A));
                refused(sign(q));
                q.considerationToken = p.considerationToken;
                (q.offerAmount, q.considerationAmount) = (2, 1e31);
                same("", buyer, price(q), call_(sign(q)));
                (q.offerAmount, q.considerationAmount) = (1e31, 2);
                same("", buyer, price(q), call_(sign(q)));
            }
        }
    }

    function test_odd_items() public {
        for (uint256 r; r < 6; r++) {
            for (uint256 c; c < 3; c++) {
                for (uint256 i; i < 9; i++) {
                    BasicOrderParameters memory p = order(r, 0, 2, 0);
                    if (c > 0) p.offererConduitKey = keyA;
                    if (c > 0) p.fulfillerConduitKey = c == 1 ? keyB : keyA;
                    if (i == 0) p.offerAmount = 0;
                    if (i == 1) p.considerationAmount = 0;
                    if (i == 2) p.additionalRecipients[0].amount = 0;
                    if (i == 3) p.additionalRecipients[1].amount = 0;
                    if (i == 4) p.offerIdentifier = 1;
                    if (i == 5) p.considerationIdentifier = 1;
                    if (i == 6) p.offerAmount = 25_000;
                    if (i == 7) p.offerAmount = 50_001;
                    if (i == 8 && r < 2) p.considerationToken = address(1);
                    same("", buyer, price(p) + (r < 2 ? 1 : 0), call_(sign(p)));
                }
            }
        }
    }

    function test_reentrancy() public {
        BasicOrderParameters memory inner = made(2, 0, 0, 0);
        bytes[4] memory calls = [call_(inner), abi.encodeCall(Seaport.incrementCounter, ()), abi.encodeCall(Seaport.getCounter, (seller)), bytes("")];
        for (uint256 i; i < 4; i++) {
            for (uint256 s; s < 2; s++) {
                reenter.set(calls[i], s == 1);
                BasicOrderParameters memory p = order(0, 0, 2, 0);
                p.additionalRecipients[1].recipient = payable(address(reenter));
                require(same("", buyer, price(p), call_(sign(p))) == (i == 2 || s == 0), "reentrant");
            }
        }
        BasicOrderParameters memory q = order(0, 0, 1, 0);
        q.additionalRecipients[0].recipient = payable(address(erc20));
        refused(sign(q));
    }

    // ---- the encoding

    function test_encoding() public {
        BasicOrderParameters memory p = made(0, 0, 2, 0);
        uint256 due = price(p);
        for (uint256 at = 4; at < 0x2a4; at += 32) {
            uint256[7] memory by = [uint256(1), 32, 1 << 160, 1 << 64, 1 << 255, type(uint256).max, 24];
            for (uint256 i; i < 7; i++) {
                bytes memory data = call_(p);
                same("", buyer, due, patched(data, at, uint256(word(data, at)) ^ by[i]));
                same("", buyer, due, patched(data, at, by[i]));
            }
        }
        // The last recipient has a bit too many.
        bytes memory all = call_(p);
        require(!same("", buyer, due, patched(all, 0x2e4, uint256(word(all, 0x2e4)) | 1 << 200)), "dirty");
        all = call_(p);
        for (uint256 n; n < all.length; n += n < 0x240 ? 17 : 5) {
            same("", buyer, due, cut(all, n));
        }
        require(same("", buyer, due, bytes.concat(all, hex"1234")), "more bytes");
        for (uint256 t = 6; t < 64; t++) {
            same("", buyer, t < 8 ? due : 0, patched(call_(p), 0x124, t));
        }
    }

    function test_time() public {
        for (uint256 i; i < 5; i++) {
            BasicOrderParameters memory p = order(0, 0, 0, 0);
            uint256 t = block.timestamp;
            (p.startTime, p.endTime) = pair(i, t);
            require(same("", buyer, price(p), call_(sign(p))) == (i == 0 || i == 4), "time");
        }
    }

    function pair(uint256 i, uint256 t) private pure returns (uint256, uint256) {
        if (i == 0) return (t, t + 1);
        if (i == 1) return (t + 1, t + 2);
        if (i == 2) return (t - 1, t);
        if (i == 3) return (t + 1, t - 1);
        return (0, type(uint256).max);
    }

    /// Any order, with one word of its calldata changed in half of the runs.
    function testFuzz_orders(uint256 seed, uint256 amount, uint256 at, uint256 value) public {
        BasicOrderParameters memory p = order(seed % 6, (seed >> 8) % 4, (seed >> 16) % 4, (seed >> 24) % 3);
        bytes32[3] memory keys = [bytes32(0), keyA, keyB];
        p.offererConduitKey = keys[(seed >> 32) % 3];
        p.fulfillerConduitKey = keys[(seed >> 40) % 3];
        for (uint256 i; i < p.additionalRecipients.length; i++) {
            p.additionalRecipients[i].amount = uint256(keccak256(abi.encode(amount, i))) % 40_000;
        }
        (p.salt, p.zoneHash) = (amount, bytes32(value));
        sign(p);
        if ((seed >> 48) & 1 == 1) p.signature = short(p.signature);
        bytes memory data = call_(p);
        if ((seed >> 56) & 1 == 1) data = patched(data, 4 + 32 * (at % ((data.length - 4) / 32)), value);
        same("", buyer, price(p), data);
    }
}
