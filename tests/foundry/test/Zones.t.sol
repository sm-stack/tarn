// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {IZones, ZonesDeploy} from "../out/src/ZonesDeploy.sol";

interface Vm {
    function expectEmit(address emitter) external;
}

struct Kept {
    uint256 ref;
    uint256[] list;
    bytes data;
}

struct Pair {
    bytes data;
    uint256 length;
}

struct Wrapped {
    uint256 x;
    Pair pair;
    bytes[] both;
}

/// The contracts that are called, as solc decodes the arguments. `sent` is the
/// hash of the calldata, and `read` that of the arguments encoded again.
contract Receiver {
    bytes32 public sent;
    bytes32 public read;

    function authorizeOrder(IZones.ZoneParameters calldata order) external returns (bytes4) {
        (sent, read) = (keccak256(msg.data), keccak256(abi.encode(order)));
        return this.authorizeOrder.selector;
    }

    function execute(IZones.Transfer[] calldata transfers) external returns (bytes4) {
        (sent, read) = (keccak256(msg.data), keccak256(abi.encode(transfers)));
        return this.execute.selector;
    }

    function executeBatch1155(IZones.Batch[] calldata batches) external returns (bytes4) {
        (sent, read) = (keccak256(msg.data), keccak256(abi.encode(batches)));
        return this.executeBatch1155.selector;
    }

    function file(uint256 ref, IZones.Parcel calldata parcel, bytes calldata more) external {
        (sent, read) = (keccak256(msg.data), keccak256(abi.encode(ref, parcel, more)));
    }

    function take(Kept calldata kept, bytes calldata data) external {
        (sent, read) = (keccak256(msg.data), keccak256(abi.encode(kept, data)));
    }

    function count(uint256[] calldata xs, IZones.Note calldata note) external pure returns (uint256) {
        return uint256(keccak256(abi.encode(msg.data, xs, note)));
    }
}

/// Arguments with structs and lists in each other: solc encodes them for the
/// contract, and what the contract sends is what solc encodes for the same
/// call. No two lists of an argument have the same length.
contract ZonesTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    IZones zones;
    Receiver to;

    function setUp() public {
        zones = ZonesDeploy.deploy();
        to = new Receiver();
    }

    function who(uint256 seed) internal pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encode("who", seed)))));
    }

    function numbers(uint256 length, uint256 seed) internal pure returns (uint256[] memory made) {
        made = new uint256[](length);
        for (uint256 i; i < length; i++) made[i] = uint256(keccak256(abi.encode(seed, i)));
    }

    function some(uint256 length) internal pure returns (bytes memory made) {
        made = new bytes(length);
        for (uint256 i; i < length; i++) made[i] = bytes1(uint8(i + 1));
    }

    function spent(uint256 length) internal pure returns (IZones.SpentItem[] memory made) {
        made = new IZones.SpentItem[](length);
        for (uint256 i; i < length; i++) made[i] = IZones.SpentItem(uint8(255 - i), who(i), i, type(uint256).max - i);
    }

    function order(uint256 k) internal pure returns (IZones.ZoneParameters memory made) {
        made.orderHash = keccak256("order");
        (made.fulfiller, made.offerer) = (who(100), who(101));
        made.offer = spent(k);
        made.consideration = new IZones.ReceivedItem[](2 * k + 1);
        for (uint256 i; i < 2 * k + 1; i++) {
            made.consideration[i] = IZones.ReceivedItem(uint8(i), who(i + 7), i, i * i, who(i + 50));
        }
        made.extraData = some(31 * k);
        made.orderHashes = new bytes32[](3 * k);
        for (uint256 i; i < 3 * k; i++) made.orderHashes[i] = keccak256(abi.encode(i));
        (made.startTime, made.endTime, made.zoneHash) = (k, type(uint256).max, keccak256("zone"));
    }

    function parcel(uint256 length) internal pure returns (IZones.Parcel memory) {
        return IZones.Parcel(who(1), IZones.Note(some(length), -5), IZones.SpentItem(9, who(2), 3, 4), true);
    }

    function sends(bytes memory data, bytes memory arguments) internal view {
        require(to.sent() == keccak256(data), "calldata");
        require(to.read() == keccak256(arguments), "arguments");
    }

    function test_a_zone_reads_the_order() public {
        for (uint256 k; k < 4; k++) {
            IZones.ZoneParameters memory made = order(k);

            bytes32 answer = zones.authorize(address(to), made);

            require(answer == bytes32(Receiver.authorizeOrder.selector), "answer");
            sends(abi.encodeCall(Receiver.authorizeOrder, (made)), abi.encode(made));
        }
    }

    function test_a_conduit_reads_the_transfers() public {
        for (uint256 k; k < 4; k++) {
            IZones.Transfer[] memory made = new IZones.Transfer[](k);
            for (uint256 i; i < k; i++) made[i] = IZones.Transfer(uint8(i), who(i), who(i + 1), who(i + 2), i, k);

            zones.execute(address(to), made);

            sends(abi.encodeCall(Receiver.execute, (made)), abi.encode(made));
        }
    }

    function test_a_conduit_reads_batches_of_other_lengths() public {
        for (uint256 k; k < 4; k++) {
            IZones.Batch[] memory made = new IZones.Batch[](k);
            for (uint256 i; i < k; i++) {
                made[i] = IZones.Batch(who(i), who(i + 1), who(i + 2), numbers(i, 1), numbers(2 * k - i, 2));
            }

            zones.batch(address(to), made);

            sends(abi.encodeCall(Receiver.executeBatch1155, (made)), abi.encode(made));
        }
    }

    function test_a_struct_with_a_struct_in_it_and_bytes() public {
        for (uint256 k; k < 70; k += 23) {
            (IZones.Parcel memory made, bytes memory more) = (parcel(k), some(69 - k));

            zones.file(address(to), k, made, more);
            sends(abi.encodeCall(Receiver.file, (k, made, more)), abi.encode(k, made, more));

            uint256 answer = zones.count(address(to), numbers(k, 3), made.note);
            bytes memory data = abi.encodeCall(Receiver.count, (numbers(k, 3), made.note));
            require(answer == uint256(keccak256(abi.encode(data, numbers(k, 3), made.note))), "count");
        }
    }

    function test_an_event_with_a_struct_and_a_list_of_structs() public {
        for (uint256 k; k < 4; k++) {
            vm.expectEmit(address(zones));
            emit IZones.Filed(k, parcel(33 * k), spent(k));
            zones.note(k, parcel(33 * k), spent(k));
        }
    }

    function test_bytes_behind_the_list_of_a_loop() public {
        for (uint256 k; k < 4; k++) {
            uint256[] memory xs = numbers(5, 4);
            xs[k] = 0;
            Kept memory kept = Kept(8, new uint256[](k), some(20 * k));
            for (uint256 i; i < k; i++) kept.list[i] = xs[i];

            zones.screen(address(to), 8, xs, kept.data);

            sends(abi.encodeCall(Receiver.take, (kept, kept.data)), abi.encode(kept, kept.data));
        }
    }

    function test_a_struct_that_the_contract_makes() public {
        for (uint256 k; k < 70; k += 23) {
            (bytes memory a, bytes memory b) = (some(k), some(69 - k));
            Wrapped memory made = Wrapped(5, Pair(a, b.length), new bytes[](2));
            (made.both[0], made.both[1]) = (b, a);

            (bool ok, bytes memory data) = address(zones).call(abi.encodeCall(IZones.wrap, (5, a, b)));

            require(ok && keccak256(data) == keccak256(abi.encode(made, true)), "wrap");
        }
    }
}
