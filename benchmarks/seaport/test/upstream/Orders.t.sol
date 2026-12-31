// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// `cancel`, `validate`, `getOrderHash` and `__activateTstore`, compared in the
// way of Compare.t.sol.
import {BasicOrderParameters, ConsiderationItem, OfferItem, Order, OrderComponents, OrderParameters} from "seaport-types/src/lib/ConsiderationStructs.sol";
import {ItemType, OrderType} from "seaport-types/src/lib/ConsiderationEnums.sol";
import {Actors, Seaport} from "./Actors.sol";

contract OrdersTest is Actors {
    event Starved(uint256 calls);

    function setUp() public {
        prepare();
    }

    /// An order with items of all kinds.
    function components(uint256 offered, uint256 asked, uint256 orderType) private view returns (OrderComponents memory o) {
        (o.offerer, o.zone, o.orderType) = (seller, address(zone), OrderType(orderType));
        o.offer = new OfferItem[](offered);
        for (uint256 i; i < offered; i++) {
            o.offer[i] = OfferItem(ItemType(i % 6), address(erc20), i, 1000 + i, 2000 + i);
        }
        o.consideration = new ConsiderationItem[](asked);
        for (uint256 i; i < asked; i++) {
            o.consideration[i] = ConsiderationItem(ItemType((i + 3) % 6), address(erc721), i, 3000 + i, 4000 + i, payable(tipTo(i)));
        }
        (o.startTime, o.endTime) = (block.timestamp - 100, block.timestamp + 1000);
        (o.zoneHash, o.salt, o.conduitKey) = (bytes32(uint256(0x2020)), 0x5a17 + offered, keyA);
    }

    function listed(OrderComponents memory o) private pure returns (OrderComponents[] memory l) {
        l = new OrderComponents[](1);
        l[0] = o;
    }

    /// Sign the full consideration with the current counter.
    function ordered(OrderComponents memory o) private view returns (Order memory r) {
        r.parameters = OrderParameters(
            o.offerer, o.zone, o.offer, o.consideration, o.orderType, o.startTime, o.endTime, o.zoneHash, o.salt, o.conduitKey, o.consideration.length
        );
        r.signature = signed(sellerKey, seaport.getOrderHash(o));
    }

    function validating(Order memory o) private pure returns (bytes memory) {
        Order[] memory l = new Order[](1);
        l[0] = o;
        return abi.encodeCall(Seaport.validate, (l));
    }

    function cancelling(OrderComponents memory o) private pure returns (bytes memory) {
        return abi.encodeCall(Seaport.cancel, (listed(o)));
    }

    function slotOf(bytes32 h) private pure returns (bytes32) {
        return keccak256(abi.encode(h, 1));
    }

    function test_order_hash() public {
        for (uint256 n; n < 5; n++) {
            for (uint256 m; m < 5; m++) {
                OrderComponents memory o = components(n, m, n);
                o.counter = m * 77;
                string memory name = n == 1 && m == 1 ? "getOrderHash, 1 item for 1" : n == 3 && m == 3 ? "getOrderHash, 3 items for 3" : "";
                require(same(name, buyer, 0, abi.encodeCall(Seaport.getOrderHash, (o))), "hash");
                same("", buyer, 1, abi.encodeCall(Seaport.getOrderHash, (o)));
            }
        }
    }

    function test_activate_tstore() public {
        require(!same("", buyer, 0, abi.encodeCall(Seaport.__activateTstore, ())), "activated");
        require(!same("", buyer, 1, abi.encodeCall(Seaport.__activateTstore, ())), "activated");
    }

    // ---- cancel

    function test_cancel() public {
        address[3] memory from = [seller, address(zone), buyer];
        for (uint256 t; t < 5; t++) {
            for (uint256 i; i < 3; i++) {
                OrderComponents memory o = components(1 + t % 3, 1 + i, t);
                string memory name = t == 0 && i == 0 ? "cancel, 1 order" : "";
                require(same(name, from[i], 0, cancelling(o)) == (t != 4 && i != 2), "cancel");
                same("", from[i], 1, cancelling(o));
            }
        }
    }

    function test_cancel_many() public {
        for (uint256 n; n < 5; n++) {
            OrderComponents[] memory l = new OrderComponents[](n);
            for (uint256 i; i < n; i++) {
                l[i] = components(1 + i, 1, 0);
            }
            require(same(n == 3 ? "cancel, 3 orders" : "", seller, 0, abi.encodeCall(Seaport.cancel, (l))), "cancel");
            if (n == 0) continue;
            // One of another offerer.
            (l[n - 1].offerer, l[n - 1].zone) = (buyer, address(0));
            require(!same("", seller, 0, abi.encodeCall(Seaport.cancel, (l))), "another");
            // The same order twice.
            l[n - 1] = l[0];
            same("", seller, 0, abi.encodeCall(Seaport.cancel, (l)));
        }
    }

    function test_cancel_status() public {
        OrderComponents memory o = components(1, 1, 1);
        bytes32 slot = slotOf(seaport.getOrderHash(o));
        uint256[6] memory was = [uint256(1), 0x100, 0x101, 1 << 16 | 2 << 136 | 1, 1 << 16 | 1 << 136, (type(uint256).max << 16) | 0x101];
        for (uint256 i; i < 6; i++) {
            vm.store(address(seaport), slot, bytes32(was[i]));
            require(same(i == 0 ? "cancel, 1 order validated before" : "", seller, 0, cancelling(o)), "cancel");
            same("", seller, 0, validating(ordered(o)));
        }
    }

    // ---- validate

    function test_validate() public {
        for (uint256 n; n < 5; n++) {
            for (uint256 m; m < 5; m++) {
                OrderComponents memory o = components(n, m, n);
                Order memory r = ordered(o);
                string memory name = n == 1 && m == 1 ? "validate, 1 order" : n == 3 && m == 3 ? "validate, 1 order of 3 items for 3" : "";
                require(same(name, buyer, 0, validating(r)), "validate");
                same("", buyer, 1, validating(r));
                r.signature = signed(thiefKey, seaport.getOrderHash(o));
                require(same("", buyer, 0, validating(r)) == (n == 4), "thief");
                require(same("", seller, 0, validating(r)), "the offerer");
            }
        }
    }

    function test_validate_total() public {
        for (uint256 m; m < 4; m++) {
            OrderComponents memory o = components(2, m, 0);
            for (uint256 total; total < 6; total++) {
                Order memory r = ordered(o);
                r.parameters.totalOriginalConsiderationItems = total;
                require(same("", seller, 0, validating(r)) == (total == m), "total");
            }
            Order memory q = ordered(o);
            // Keep the low bits equal to the actual length. The check must
            // reject the full word before hashing any consideration items.
            for (uint256 shift = 32; shift <= 64; shift += 32) {
                q.parameters.totalOriginalConsiderationItems = 1 << shift | m;
                require(!same("", seller, 0, validating(q)), "oversized total");
            }
            q.parameters.totalOriginalConsiderationItems = type(uint256).max;
            require(!same("", seller, 0, validating(q)), "maximum total");
        }
    }

    function test_validate_many() public {
        for (uint256 n; n < 5; n++) {
            Order[] memory l = new Order[](n);
            for (uint256 i; i < n; i++) {
                l[i] = ordered(components(1 + i, 1, i == 1 ? 4 : 0));
            }
            require(same(n == 3 ? "validate, 2 orders and a contract order" : "", buyer, 0, abi.encodeCall(Seaport.validate, (l))), "validate");
            if (n == 0) continue;
            l[n - 1] = l[0];
            require(same("", buyer, 0, abi.encodeCall(Seaport.validate, (l))), "twice");
            l[n - 1] = ordered(components(1, 2, 0));
            l[n - 1].signature = "";
            require(!same("", buyer, 0, abi.encodeCall(Seaport.validate, (l))), "no signature");
        }
    }

    function test_validate_status() public {
        OrderComponents memory o = components(1, 1, 1);
        bytes32 slot = slotOf(seaport.getOrderHash(o));
        uint256[7] memory was = [uint256(1), 0x100, 0x101, 1 << 16 | 2 << 136 | 1, 1 << 16 | 2 << 136, 1 << 16 | 1 << 136, 3 << 16 | 2 << 136 | 1];
        for (uint256 i; i < 7; i++) {
            vm.store(address(seaport), slot, bytes32(was[i]));
            Order memory r = ordered(o);
            require(same(i == 0 ? "validate, 1 order validated before" : "", buyer, 0, validating(r)) == (i == 0 || i == 3 || i == 4), "status");
            r.signature = "";
            require(same("", buyer, 0, validating(r)) == (i == 0 || i == 3), "status");
        }
    }

    function test_validate_signatures() public {
        OrderComponents memory o = components(1, 1, 0);
        Order memory r = ordered(o);
        bytes32 h = seaport.getOrderHash(o);
        bytes memory good = r.signature;
        r.signature = short(good);
        require(same("", buyer, 0, validating(r)), "EIP-2098");
        for (uint256 n; n < 70; n += 3) {
            r.signature = cut(good, n);
            same("", buyer, 0, validating(r));
        }
        for (uint256 height = 1; height < 25; height += 4) {
            r.signature = bulk(h, height, uint24(height - 1), height % 8 == 1);
            require(same("", buyer, 0, validating(r)), "bulk");
        }
        o.offerer = address(wallet);
        r = ordered(o);
        h = seaport.getOrderHash(o);
        for (uint256 n; n < 5; n++) {
            r.signature = new bytes([uint256(0), 3, 65, 100, 130][n]);
            wallet.expect(keccak256(abi.encodePacked(bytes4(0x1626ba7e), digest(h), uint256(0x40), r.signature.length, r.signature)));
            for (uint256 m; m < 7; m++) {
                wallet.set(m);
                require(same(n == 2 && m == 0 ? "validate, 1 order, ERC-1271" : "", buyer, 0, validating(r)) == (m == 0 || m == 3), "wallet");
            }
        }
    }

    function test_reentrancy() public {
        OrderComponents memory o = components(1, 1, 0);
        bytes[4] memory calls = [cancelling(o), validating(ordered(o)), abi.encodeCall(Seaport.getOrderHash, (o)), abi.encodeCall(Seaport.__activateTstore, ())];
        for (uint256 i; i < 4; i++) {
            for (uint256 s; s < 2; s++) {
                reenter.set(calls[i], s == 1);
                BasicOrderParameters memory p = order(0, 0, 2, 0);
                p.additionalRecipients[1].recipient = payable(address(reenter));
                require(same("", buyer, price(p), call_(sign(p))) == (i == 2 || s == 0), "reentrant");
            }
        }
    }

    // ---- the encoding

    /// Each word of the calldata changed, and the calldata cut short.
    function odd(address from, bytes memory data) private {
        bytes memory original = bytes.concat(data);
        for (uint256 at = 4; at < data.length; at += 32) {
            uint256[8] memory by = [uint256(1), 32, 6, 1 << 160, 1 << 32, 1 << 64, 1 << 255, type(uint256).max];
            uint256 was = uint256(word(data, at));
            for (uint256 i; i < 8; i++) {
                compare("", from, 0, patched(data, at, was ^ by[i]), original);
                compare("", from, 0, patched(data, at, by[i]), original);
            }
            patched(data, at, was);
        }
        for (uint256 n; n < data.length; n += 13) {
            compare("", from, 0, cut(data, n), original);
        }
        require(same("", from, 0, bytes.concat(data, hex"1234")), "more bytes");
    }

    function test_encoding_hash() public {
        odd(buyer, abi.encodeCall(Seaport.getOrderHash, (components(2, 1, 1))));
    }

    function test_encoding_cancel() public {
        odd(seller, cancelling(components(2, 1, 1)));
    }

    function test_encoding_validate() public {
        odd(buyer, validating(ordered(components(1, 2, 1))));
        odd(seller, validating(ordered(components(2, 1, 1))));
        emit Starved(starved);
    }

    /// Any orders, with one word of the calldata changed in half of the runs.
    function testFuzz_orders(uint256 seed, uint256 at, uint256 value) public {
        OrderComponents memory o = components(seed % 5, (seed >> 8) % 5, (seed >> 16) % 5);
        (o.salt, o.zoneHash) = (at, bytes32(value));
        bytes[3] memory calls = [cancelling(o), validating(ordered(o)), abi.encodeCall(Seaport.getOrderHash, (o))];
        for (uint256 i; i < 3; i++) {
            bytes memory data = calls[i];
            if ((seed >> 24) & 1 == 1) data = patched(bytes.concat(data), 4 + 32 * (at % ((data.length - 4) / 32)), value);
            compare("", (seed >> 32) & 1 == 1 ? seller : buyer, 0, data, calls[i]);
        }
    }
}
