// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {IReplies, RepliesDeploy} from "../out/src/RepliesDeploy.sol";

interface Vm {
    function expectEmit(address emitter) external;
}

interface IOfferer {
    struct Quote {
        address maker;
        IReplies.SpentItem[] items;
        bytes note;
        IReplies.SpentItem fee;
        int24 tick;
        bool open;
    }

    function generateOrder(
        address fulfiller,
        IReplies.SpentItem[] calldata minimumReceived,
        IReplies.SpentItem[] calldata maximumSpent,
        bytes calldata context
    ) external returns (IReplies.SpentItem[] memory, IReplies.ReceivedItem[] memory);
    function quote(uint256 id) external view returns (Quote memory);
    function item(uint256 id) external view returns (IReplies.SpentItem memory);
    function prices(address[] calldata tokens) external view returns (uint256[] memory);
    function price(bytes32 id) external view returns (uint256);
    function reserves() external view returns (uint112, address, bool, bytes32);
}

/// Answers each call with the bytes it was given.
contract Answers {
    bytes public reply;
    bytes32 public sent;

    function set(bytes calldata data) external {
        reply = data;
    }

    fallback() external {
        if (msg.sig == IOfferer.generateOrder.selector) sent = keccak256(msg.data);
        bytes memory data = msg.sig == IOfferer.price.selector ? abi.encode(keccak256(msg.data)) : reply;
        assembly {
            return(add(data, 32), mload(data))
        }
    }
}

/// The methods of the contract that read all of an answer, as solc reads it.
contract Reader {
    event Generated(bytes32 orderHash, IReplies.SpentItem[] offer, IReplies.ReceivedItem[] consideration);

    function generate(
        address offerer,
        bytes32 hash,
        IReplies.SpentItem[] calldata least,
        IReplies.SpentItem[] calldata most,
        bytes calldata context
    ) external returns (uint256, uint256) {
        (IReplies.SpentItem[] memory offer, IReplies.ReceivedItem[] memory asked) =
            IOfferer(offerer).generateOrder(msg.sender, least, most, context);
        emit Generated(hash, offer, asked);
        return (offer.length, asked.length);
    }

    function quote(address desk, uint256 id) external view returns (address, uint256, uint256, bytes32, int24, bool) {
        IOfferer.Quote memory q = IOfferer(desk).quote(id);
        uint256 total;
        for (uint256 i; i < q.items.length; i++) total += q.items[i].amount;
        require(q.note.length >= 32);
        bytes memory note = q.note;
        bytes32 last;
        assembly {
            last := mload(add(note, mload(note)))
        }
        return (q.maker, total, q.fee.amount, last, q.tick, q.open);
    }

    function recipient(address desk, uint256 id) external view returns (address) {
        return IOfferer(desk).item(id).token;
    }

    function digest(address desk, address[] calldata tokens) external view returns (bytes32) {
        return keccak256(abi.encodePacked(IOfferer(desk).prices(tokens)));
    }

    function reserves(address desk) external view returns (uint256, address, bool, bytes32) {
        return IOfferer(desk).reserves();
    }

    function each(address desk, bytes32[] calldata ids) external view returns (bytes32) {
        uint256[] memory all = new uint256[](ids.length);
        for (uint256 i; i < ids.length; i++) all[i] = IOfferer(desk).price(ids[i]);
        return keccak256(abi.encodePacked(all));
    }
}

/// Answers with structs and lists: solc encodes them, and a reader that solc
/// compiles gives the same for them. For bytes that are no such answer both
/// revert.
contract RepliesTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event Generated(bytes32 orderHash, IReplies.SpentItem[] offer, IReplies.ReceivedItem[] consideration);

    IReplies replies;
    Reader reader;
    Answers to;

    function setUp() public {
        replies = RepliesDeploy.deploy();
        reader = new Reader();
        to = new Answers();
    }

    function who(uint256 seed) internal pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encode("who", seed)))));
    }

    function some(uint256 length) internal pure returns (bytes memory made) {
        made = new bytes(length);
        for (uint256 i; i < length; i++) made[i] = bytes1(uint8(i + 1));
    }

    function spent(uint256 length) internal pure returns (IReplies.SpentItem[] memory made) {
        made = new IReplies.SpentItem[](length);
        for (uint256 i; i < length; i++) made[i] = IReplies.SpentItem(uint8(255 - i), who(i), i, 1e30 + i);
    }

    function received(uint256 length) internal pure returns (IReplies.ReceivedItem[] memory made) {
        made = new IReplies.ReceivedItem[](length);
        for (uint256 i; i < length; i++) made[i] = IReplies.ReceivedItem(uint8(i), who(i + 7), i, i * i, who(i + 50));
    }

    function quoted(uint256 k) internal pure returns (IOfferer.Quote memory) {
        return IOfferer.Quote(who(1), spent(k), some(32 + 17 * k), IReplies.SpentItem(9, who(2), 3, 4), -5, k % 2 == 1);
    }

    function generating() internal view returns (bytes memory) {
        return abi.encodeCall(IReplies.generate, (address(to), keccak256("order"), spent(1), spent(2), some(33)));
    }

    /// The contract and the reader do the same with this reply. If the reader
    /// reverts, the contract does so with no data.
    function same(bytes memory reply, bytes memory data) internal returns (bool) {
        to.set(reply);
        (bool ok, bytes memory given) = address(replies).call(data);
        (bool read, bytes memory wanted) = address(reader).call(data);
        require(ok == read, "one of them reverts");
        require(ok ? keccak256(given) == keccak256(wanted) : given.length == 0, "answer");
        return ok;
    }

    function test_two_lists_of_structs() public {
        for (uint256 k; k < 4; k++) {
            (IReplies.SpentItem[] memory offer, IReplies.ReceivedItem[] memory asked) = (spent(k), received(2 * k + 1));
            to.set(abi.encode(offer, asked));

            vm.expectEmit(address(replies));
            emit Generated(keccak256("order"), offer, asked);
            (uint256 a, uint256 b) = replies.generate(address(to), keccak256("order"), spent(k), spent(3 - k), some(31 * k));

            require(a == k && b == 2 * k + 1, "lengths");
            bytes memory sent = abi.encodeCall(IOfferer.generateOrder, (address(this), spent(k), spent(3 - k), some(31 * k)));
            require(to.sent() == keccak256(sent), "calldata");
            require(same(abi.encode(offer, asked), generating()), "reads");
        }
    }

    function test_a_struct_with_a_list_and_bytes() public {
        for (uint256 k; k < 4; k++) {
            require(same(abi.encode(quoted(k)), abi.encodeCall(IReplies.quote, (address(to), k))), "quote");
            require(same(abi.encode(spent(k + 1)[k]), abi.encodeCall(IReplies.recipient, (address(to), k))), "item");
        }
    }

    function test_a_list_of_words_and_several_words() public {
        for (uint256 k; k < 4; k++) {
            uint256[] memory prices = new uint256[](k);
            for (uint256 i; i < k; i++) prices[i] = uint256(keccak256(abi.encode(i)));
            require(same(abi.encode(prices), abi.encodeCall(IReplies.digest, (address(to), new address[](k)))), "digest");
            bytes memory data = abi.encode(type(uint112).max - k, who(k), k == 2, keccak256("tag"));
            require(same(data, abi.encodeCall(IReplies.reserves, (address(to)))), "reserves");
            require(same(data, abi.encodeCall(IReplies.each, (address(to), new bytes32[](k)))), "each");
        }
    }

    /// Each word of an answer of two lists becomes each of these, and the answer
    /// ends at each word.
    function test_a_reply_that_solc_refuses() public {
        bytes memory reply = abi.encode(spent(2), received(1));
        uint256[8] memory values =
            [uint256(0), 1, 65, 256, 1 << 160, type(uint64).max, type(uint256).max, type(uint256).max - 31];
        (uint256 read, uint256 refused) = (0, 0);
        for (uint256 at = 32; at <= reply.length; at += 32) {
            for (uint256 i; i < values.length; i++) {
                (uint256 value, uint256 was) = (values[i], 0);
                assembly {
                    was := mload(add(reply, at))
                    mstore(add(reply, at), value)
                }
                if (same(reply, generating())) read++;
                else refused++;
                assembly {
                    mstore(add(reply, at), was)
                }
            }
        }
        require(read > 50 && refused > 50, "both happen");
        for (uint256 length; length < reply.length; length += 32) {
            bytes memory less = new bytes(length);
            for (uint256 i; i < length; i++) less[i] = reply[i];
            require(!same(less, generating()), "a word less");
        }
    }
}
