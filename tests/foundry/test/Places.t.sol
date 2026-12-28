// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {IPlaces, PlacesDeploy} from "../out/src/PlacesDeploy.sol";

interface Vm {
    function expectRevert(bytes calldata data) external;
}

/// Structs with lists in them and lists of those, as solc encodes them for the
/// exported interface. No list here has the length of another that it is in.
contract PlacesTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant ALICE = address(0xA11CE);
    address constant BOB = address(0xB0B);
    address constant TOKEN = address(0x70CE);

    IPlaces places;

    function setUp() public {
        places = PlacesDeploy.deploy();
    }

    /// Every number tells of its order, its item and its member.
    function item(uint256 order, uint256 i) internal pure returns (IPlaces.Item memory) {
        uint256 x = 1000 * order + 10 * i;
        return IPlaces.Item(uint8(200 + i), address(uint160(uint256(uint160(TOKEN)) + x)), x + 1, x + 2, x + 3);
    }

    function components(uint256 order, uint256 items, uint256 payouts)
        internal
        pure
        returns (IPlaces.OrderComponents memory made)
    {
        made.offerer = ALICE;
        made.zone = BOB;
        made.offer = new IPlaces.Item[](items);
        for (uint256 i; i < items; i++) made.offer[i] = item(order, i);
        made.payouts = new uint256[](payouts);
        for (uint256 i; i < payouts; i++) made.payouts[i] = type(uint256).max - 100 * order - i;
        made.fee = item(order, 50);
        made.partly = order % 2 == 1;
        made.tick = -int24(int256(order)) - 1;
        made.salt = keccak256(abi.encode("salt", order));
    }

    /// Orders with 2, 0 and 5 items.
    function list() internal pure returns (IPlaces.OrderComponents[] memory made) {
        made = new IPlaces.OrderComponents[](3);
        (made[0], made[1], made[2]) = (components(0, 2, 1), components(1, 0, 4), components(2, 5, 0));
    }

    function test_validate_reads_the_signature_and_the_salt_of_each_order() public {
        IPlaces.OrderComponents[] memory parts = list();
        bytes[3] memory signatures = [bytes("sixty-five bytes, which end one byte into the third word of them."), "", "short"];
        require(signatures[0].length == 65);
        IPlaces.Order[] memory orders = new IPlaces.Order[](3);
        for (uint256 i; i < 3; i++) orders[i] = IPlaces.Order(parts[i], signatures[i]);

        require(places.validate(orders));

        for (uint256 i; i < 3; i++) {
            require(places.signatureOf(parts[i].salt) == uint256(keccak256(signatures[i])), "signature");
        }
        require(places.signatureOf("another") == 0);
        require(places.validate(new IPlaces.Order[](0)));
    }

    function test_offered_adds_the_items_of_all_orders() public {
        IPlaces.OrderComponents[] memory orders = list();
        uint256 sum;
        for (uint256 i; i < orders.length; i++) {
            for (uint256 j; j < orders[i].offer.length; j++) sum += orders[i].offer[j].endAmount;
        }

        require(sum > 0 && places.offered(orders) == sum);
        require(places.offered(new IPlaces.OrderComponents[](0)) == 0);
    }

    function test_itemAt_reads_each_item_between_two_other_arguments() public view {
        IPlaces.Order memory order = IPlaces.Order(components(7, 5, 2), "signature");

        for (uint256 i = 1; i < 5; i++) {
            (uint256 kind, address token, uint256 start) = places.itemAt(IPlaces.Range(1, 9), order, i);
            IPlaces.Item memory wanted = order.parameters.offer[i];
            require(kind == wanted.kind && token == wanted.token && start == wanted.startAmount, "item");
        }

        // Outside of the range, and in it but past the last item.
        for (uint256 i; i < 6; i += 5) {
            (bool ok, bytes memory data) =
                address(places).staticcall(abi.encodeCall(IPlaces.itemAt, (IPlaces.Range(1, 9), order, i)));
            require(!ok && data.length == 0, "an item that is not there");
        }
    }

    function test_terms_reads_what_lies_in_the_head_and_a_payout() public view {
        for (uint256 k; k < 3; k++) {
            IPlaces.OrderComponents memory order = components(k, k, 3);

            (address token, uint256 id, bool partly, int24 tick, uint256 payout) = places.terms(order, 2);

            require(token == order.fee.token && id == order.fee.id, "fee");
            require(partly == order.partly && tick == order.tick && payout == order.payouts[2], "words");
        }
    }

    function test_cancel_is_for_the_offerer_and_the_zone() public {
        IPlaces.OrderComponents[] memory orders = list();

        vm.expectRevert(abi.encodeWithSelector(IPlaces.NotYours.selector, ALICE));
        places.cancel(orders);
        orders[2].zone = address(this);
        orders[0].offerer = orders[1].offerer = address(this);
        require(places.cancel(orders));

        require(places.isCancelled(address(this), orders[0].salt) && places.isCancelled(address(this), orders[1].salt));
        require(places.isCancelled(ALICE, orders[2].salt) && !places.isCancelled(ALICE, orders[0].salt));
    }
}
