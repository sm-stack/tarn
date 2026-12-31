// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// The accounts that Seaport calls, orders and signatures, and the comparison
// itself. The conduits and their controller are the original ones.
import {ConduitController} from "seaport-core/src/conduit/ConduitController.sol";
import {AdditionalRecipient, BasicOrderParameters, Order, OrderComponents} from "seaport-types/src/lib/ConsiderationStructs.sol";
import {BasicOrderType} from "seaport-types/src/lib/ConsiderationEnums.sol";

struct Log {
    bytes32[] topics;
    bytes data;
    address emitter;
}

struct Gas {
    uint64 gasLimit;
    uint64 gasTotalUsed;
    uint64 gasMemoryUsed;
    int64 gasRefunded;
    uint64 gasRemaining;
}

interface Vm {
    function exists(string calldata) external view returns (bool);
    function readFile(string calldata) external view returns (string memory);
    function writeFile(string calldata, string calldata) external;
    function parseBytes(string calldata) external pure returns (bytes memory);
    function toString(uint256) external pure returns (string memory);
    function etch(address, bytes calldata) external;
    function deal(address, uint256) external;
    function warp(uint256) external;
    function roll(uint256) external;
    function chainId(uint256) external;
    function prank(address) external;
    function prank(address, address) external;
    function load(address, bytes32) external view returns (bytes32);
    function store(address, bytes32, bytes32) external;
    function record() external;
    function accesses(address) external returns (bytes32[] memory reads, bytes32[] memory writes);
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
    function lastCallGas() external view returns (Gas memory);
    function addr(uint256) external pure returns (address);
    function sign(uint256, bytes32) external pure returns (uint8, bytes32, bytes32);
}

interface Seaport {
    function fulfillBasicOrder(BasicOrderParameters calldata) external payable returns (bool);
    function fulfillBasicOrder_efficient_6GL6yc(BasicOrderParameters calldata) external payable returns (bool);
    function incrementCounter() external returns (uint256);
    function getOrderStatus(bytes32) external view returns (bool, bool, uint256, uint256);
    function getCounter(address) external view returns (uint256);
    function information() external view returns (string memory, bytes32, address);
    function getContractOffererNonce(address) external view returns (uint256);
    function name() external view returns (string memory);
    function getOrderHash(OrderComponents calldata) external view returns (bytes32);
    function cancel(OrderComponents[] calldata) external returns (bool);
    function validate(Order[] calldata) external returns (bool);
    function __activateTstore() external;
}

/// Answers in the way that `mode` says, to a token's caller, to one who asks a
/// signer and to one who asks a zone.
abstract contract Moody {
    uint256 public mode;

    function set(uint256 m) external {
        mode = m;
    }

    /// 0 is the right answer. Then nothing, a wrong word, two words, the right
    /// one with a bit more, failure with a reason and without one.
    function answer(uint256 right) internal view {
        uint256 m = mode;
        require(m != 5, "no");
        assembly ("memory-safe") {
            if eq(m, 6) { revert(0, 0) }
            if eq(m, 1) { return(0, 0) }
            mstore(0, right)
            mstore(32, 0)
            if eq(m, 2) { mstore(0, 0) }
            if eq(m, 4) { mstore(0, or(right, shl(100, 1))) }
            return(0, mul(32, add(1, eq(m, 3))))
        }
    }
}

contract Token20 is Moody {
    event Transfer(address indexed from, address indexed to, uint256 amount);

    mapping(address => uint256) public balanceOf;

    function give(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function transferFrom(address from, address to, uint256 amount) external {
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
        answer(1);
    }
}

contract Token721 is Moody {
    event Transfer(address indexed from, address indexed to, uint256 indexed id);

    mapping(uint256 => address) public ownerOf;

    function give(address to, uint256 id) external {
        ownerOf[id] = to;
    }

    function transferFrom(address from, address to, uint256 id) external {
        require(ownerOf[id] == from, "owner");
        ownerOf[id] = to;
        emit Transfer(from, to, id);
        answer(0);
    }
}

contract Token1155 is Moody {
    event TransferSingle(address operator, address from, address to, uint256 id, uint256 amount, bytes data);

    mapping(address => mapping(uint256 => uint256)) public balanceOf;

    function give(address to, uint256 id, uint256 amount) external {
        balanceOf[to][id] += amount;
    }

    function safeTransferFrom(address from, address to, uint256 id, uint256 amount, bytes calldata data) external {
        balanceOf[from][id] -= amount;
        balanceOf[to][id] += amount;
        emit TransferSingle(msg.sender, from, to, id, amount, data);
        answer(0);
    }
}

/// Logs what it is asked. `late` is for a zone that agrees to authorize only.
contract Zone is Moody {
    event Asked(bytes data);

    bool public late;

    function wait(bool l) external {
        late = l;
    }

    fallback() external {
        emit Asked(msg.data);
        if (late && msg.sig == 0x01e4d72a) {
            assembly ("memory-safe") {
                mstore(0, shl(224, 0x01e4d72a))
                return(0, 32)
            }
        }
        answer(uint256(bytes32(msg.sig)));
    }
}

/// A contract that signs what it is told to.
contract Wallet is Moody {
    bytes32 public expected;

    function expect(bytes32 h) external {
        expected = h;
    }

    fallback() external payable {
        answer(keccak256(msg.data) == expected ? uint256(0x1626ba7e) << 224 : 0);
    }

    receive() external payable {}
}

/// Calls Seaport back when it is paid.
contract Reenter {
    event Seen(bool ok, bytes answer);

    bytes data;
    bool strict;

    function set(bytes calldata d, bool s) external {
        (data, strict) = (d, s);
    }

    receive() external payable {
        (bool ok, bytes memory back) = msg.sender.call(data);
        emit Seen(ok, back);
        if (strict && !ok) {
            assembly ("memory-safe") {
                revert(add(back, 32), mload(back))
            }
        }
    }
}

/// Makes a call and says what it cost.
contract Relay {
    bytes data;

    constructor(bytes memory d) {
        data = d;
    }

    function go(address to) external returns (uint256 used) {
        bytes memory d = data;
        used = gasleft();
        (bool ok,) = to.call(d);
        used -= gasleft();
        require(ok, "relayed");
    }
}

contract Actors {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    uint256 constant BUILDS = 4;
    uint256 constant TARN = 3;
    bytes[BUILDS] codes;
    // Without a build of Tarn those of the original are compared alone.
    uint256 builds = BUILDS;
    string rows;
    // Calls that took all the gas of the original.
    uint256 starved;

    uint256 constant sellerKey = 0xA11CE;
    uint256 constant thiefKey = 0xBAD;
    address constant buyer = address(0xB0B);
    address constant feeTo = address(0xFEE);
    address seller;

    Seaport seaport;
    ConduitController controller;
    bytes32 keyA;
    bytes32 keyB;
    bytes32 constant keyNone = bytes32(uint256(0x404));
    Token20 erc20;
    Token721 erc721;
    Token1155 erc1155;
    Zone zone;
    Wallet wallet;
    Reenter reenter;

    function create(bytes memory code) internal returns (address a) {
        assembly ("memory-safe") {
            a := create(0, add(code, 32), mload(code))
        }
        require(a != address(0), "created");
    }

    function prepare() internal {
        vm.warp(1_700_000_000);
        vm.roll(20_000_000);
        controller = new ConduitController();
        (bytes32 creationHash,) = controller.getConduitCodeHashes();
        string memory dir = "reference/upstream/out/";
        string[BUILDS] memory files = [
            string.concat(dir, "full/Seaport.bin"),
            string.concat(dir, "authors/SeaportP1.bin"),
            string.concat(dir, "runs-200/SeaportP1.bin"),
            "out/Creation.hex"
        ];
        if (!vm.exists(files[TARN])) builds = TARN;
        // Each constructor runs at the same address, so that the domains agree.
        for (uint256 k; k < builds; k++) {
            bytes memory code = vm.parseBytes(vm.readFile(files[k]));
            code = bytes.concat(code, abi.encode(controller));
            if (k == TARN) code = bytes.concat(code, creationHash);
            uint256 snap = vm.snapshotState();
            code = create(code).code;
            vm.revertToState(snap);
            codes[k] = code;
        }
        seaport = Seaport(create(bytes.concat(vm.parseBytes(vm.readFile(files[0])), abi.encode(controller))));
        for (uint256 i = 1; i < 3; i++) {
            bytes32 key = bytes32(uint256(uint160(address(this))) << 96 | i);
            address conduit = controller.createConduit(key, address(this));
            controller.updateChannel(conduit, address(seaport), true);
            (keyA, keyB) = i == 1 ? (key, keyB) : (keyA, key);
        }
        (erc20, erc721, erc1155) = (new Token20(), new Token721(), new Token1155());
        (zone, wallet, reenter) = (new Zone(), new Wallet(), new Reenter());
        seller = vm.addr(sellerKey);
        address[3] memory all = [seller, buyer, address(wallet)];
        for (uint256 i; i < 3; i++) {
            erc20.give(all[i], 1e30);
            erc1155.give(all[i], 7, 1e30);
            vm.deal(all[i], 1 ether);
        }
        vm.deal(feeTo, 1);
        // The seller has a counter, and the recipient of fees and the buyer
        // have tokens, so that a row is of a market in use.
        erc20.give(feeTo, 1);
        for (uint256 i; i < 8; i++) {
            erc20.give(tipTo(i), 1);
            vm.deal(tipTo(i), 1);
        }
    }

    // ---- orders

    function tipTo(uint256 i) internal pure returns (address) {
        return i == 0 ? feeTo : address(uint160(0xFEE00 + i));
    }

    /// The order of a route from 0 to 5, with recipients that the seller signed
    /// and tips that nobody did. The NFT belongs to whoever has to give it.
    function order(uint256 route, uint256 orderType, uint256 recipients, uint256 tips) internal returns (BasicOrderParameters memory p) {
        bool nftOffered = route < 4;
        address nft = route % 2 == 0 ? address(erc721) : address(erc1155);
        uint256 id = 7;
        uint256 amount = route % 2 == 0 ? 1 : 5;
        if (route % 2 == 0) erc721.give(nftOffered ? seller : buyer, id);
        address money = route < 2 ? address(0) : address(erc20);
        p.offerer = payable(seller);
        (p.offerToken, p.offerIdentifier, p.offerAmount) = nftOffered ? (nft, id, amount) : (money, 0, 1_000_000);
        (p.considerationToken, p.considerationIdentifier, p.considerationAmount) = nftOffered ? (money, 0, 900_000) : (nft, id, amount);
        p.basicOrderType = BasicOrderType(route * 4 + orderType);
        if (orderType > 1) p.zone = address(zone);
        p.zoneHash = bytes32(uint256(0x2020));
        (p.startTime, p.endTime) = (block.timestamp - 100, block.timestamp + 1000);
        p.salt = 0x5a17;
        p.totalOriginalAdditionalRecipients = recipients;
        p.additionalRecipients = new AdditionalRecipient[](recipients + tips);
        for (uint256 i; i < recipients + tips; i++) {
            p.additionalRecipients[i] = AdditionalRecipient(25_000 + i, payable(tipTo(i)));
        }
    }

    function hashOf(BasicOrderParameters memory p) internal view returns (bytes32) {
        return hashOf(p, seaport.getCounter(p.offerer));
    }

    /// The hash of EIP-712, written out from the types.
    function hashOf(BasicOrderParameters memory p, uint256 counter) internal pure returns (bytes32) {
        uint256 t = uint256(p.basicOrderType);
        uint256 route = t / 4;
        bytes32 offerType = keccak256("OfferItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount)");
        bytes32 itemType = keccak256("ConsiderationItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount,address recipient)");
        uint256 nft = 2 + route % 2;
        uint256 offered = route < 4 ? nft : 1;
        uint256 received = route < 2 ? 0 : route < 4 ? 1 : nft;
        bytes memory items = bytes.concat(keccak256(abi.encode(itemType, received, p.considerationToken, p.considerationIdentifier, p.considerationAmount, p.considerationAmount, p.offerer)));
        for (uint256 i; i < p.totalOriginalAdditionalRecipients; i++) {
            AdditionalRecipient memory r = p.additionalRecipients[i];
            items = bytes.concat(items, keccak256(abi.encode(itemType, route < 2 ? 0 : 1, route < 4 ? p.considerationToken : p.offerToken, 0, r.amount, r.amount, r.recipient)));
        }
        bytes32 offer = keccak256(bytes.concat(keccak256(abi.encode(offerType, offered, p.offerToken, p.offerIdentifier, p.offerAmount, p.offerAmount))));
        bytes memory head = abi.encode(
            keccak256("OrderComponents(address offerer,address zone,OfferItem[] offer,ConsiderationItem[] consideration,uint8 orderType,uint256 startTime,uint256 endTime,bytes32 zoneHash,uint256 salt,bytes32 conduitKey,uint256 counter)ConsiderationItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount,address recipient)OfferItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount)"),
            p.offerer, p.zone, offer, keccak256(items), t % 4
        );
        return keccak256(bytes.concat(head, abi.encode(p.startTime, p.endTime, p.zoneHash, p.salt, p.offererConduitKey, counter)));
    }

    function domain() internal view returns (bytes32 d) {
        (, d,) = seaport.information();
    }

    function digest(bytes32 h) internal view returns (bytes32) {
        return keccak256(abi.encodePacked(hex"1901", domain(), h));
    }

    function signed(uint256 key, bytes32 h) internal view returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest(h));
        return bytes.concat(r, s, bytes1(v));
    }

    /// The form of EIP-2098, 64 bytes.
    function short(bytes memory sig) internal pure returns (bytes memory) {
        (bytes32 r, bytes32 s) = (word(sig, 0), word(sig, 32));
        return bytes.concat(r, bytes32(uint256(s) | (uint256(uint8(sig[64])) - 27) << 255));
    }

    function word(bytes memory b, uint256 at) internal pure returns (bytes32 w) {
        assembly ("memory-safe") {
            w := mload(add(add(b, 32), at))
        }
    }

    /// Signs a tree of 2^height orders, with this one at `key`.
    function bulk(bytes32 h, uint256 height, uint24 key, bool compact) internal view returns (bytes memory) {
        bytes memory proof;
        bytes32 node = h;
        for (uint256 i; i < height; i++) {
            bytes32 sibling = keccak256(abi.encode("sibling", i));
            proof = bytes.concat(proof, sibling);
            node = keccak256((key >> i) & 1 == 0 ? abi.encode(node, sibling) : abi.encode(sibling, node));
        }
        bytes memory brackets;
        for (uint256 i; i < height; i++) {
            brackets = bytes.concat(brackets, "[2]");
        }
        bytes32 t = keccak256(bytes.concat("BulkOrder(OrderComponents", brackets, " tree)ConsiderationItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount,address recipient)OfferItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount)OrderComponents(address offerer,address zone,OfferItem[] offer,ConsiderationItem[] consideration,uint8 orderType,uint256 startTime,uint256 endTime,bytes32 zoneHash,uint256 salt,bytes32 conduitKey,uint256 counter)"));
        bytes memory sig = signed(sellerKey, keccak256(abi.encode(t, node)));
        return bytes.concat(compact ? short(sig) : sig, bytes3(key), proof);
    }

    function sign(BasicOrderParameters memory p) internal view returns (BasicOrderParameters memory) {
        p.signature = signed(sellerKey, hashOf(p));
        return p;
    }

    function made(uint256 route, uint256 orderType, uint256 recipients, uint256 tips) internal returns (BasicOrderParameters memory) {
        return sign(order(route, orderType, recipients, tips));
    }

    /// What the buyer pays along, exactly.
    function price(BasicOrderParameters memory p) internal pure returns (uint256 sum) {
        if (uint256(p.basicOrderType) > 7) return 0;
        sum = p.considerationAmount;
        for (uint256 i; i < p.additionalRecipients.length; i++) {
            sum += p.additionalRecipients[i].amount;
        }
    }

    function call_(BasicOrderParameters memory p) internal pure returns (bytes memory) {
        return abi.encodeCall(Seaport.fulfillBasicOrder_efficient_6GL6yc, (p));
    }

    /// The word at a place of the calldata, replaced.
    function patched(bytes memory data, uint256 at, uint256 value) internal pure returns (bytes memory) {
        assembly ("memory-safe") {
            mstore(add(add(data, 32), at), value)
        }
        return data;
    }

    function cut(bytes memory b, uint256 n) internal pure returns (bytes memory r) {
        r = new bytes(n);
        for (uint256 i; i < n && i < b.length; i++) {
            r[i] = b[i];
        }
    }

    // ---- the comparison

    function filled(string memory name, BasicOrderParameters memory p) internal {
        require(same(name, buyer, price(p), call_(p)), string.concat("not filled: ", name));
    }

    function refused(BasicOrderParameters memory p) internal {
        require(!same("", buyer, price(p), call_(p)), "filled");
    }

    struct Result {
        bool ok;
        bool exhausted;
        bytes32 answer;
        bytes32 changes;
        bytes32 balances;
        uint256 gasUsed;
    }

    function observe(uint256 k, address from, uint256 value, bytes memory data) private returns (Result memory r) {
        uint256 snap = vm.snapshotState();
        vm.etch(address(seaport), codes[k]);
        vm.record();
        vm.recordLogs();
        vm.prank(from, from);
        uint256 left = gasleft();
        bytes memory ret;
        (r.ok, ret) = address(seaport).call{value: value, gas: 5_000_000}(data);
        r.exhausted = !r.ok && left - gasleft() >= 5_000_000 && ret.length == 0;
        r.gasUsed = vm.lastCallGas().gasTotalUsed;
        Log[] memory logs = vm.getRecordedLogs();
        (, bytes32[] memory writes) = vm.accesses(address(seaport));
        // Foundry records logs and writes even in frames that rolled back.
        if (!r.ok) (logs, writes) = (new Log[](0), new bytes32[](0));
        r.answer = keccak256(abi.encode(ret, logs));
        r.changes = stored(writes);
        r.balances = ether_(from);
        vm.revertToState(snap);
    }

    /// The same call to each build, from the same state. A name asks for a gas row.
    function same(string memory name, address from, uint256 value, bytes memory data) internal returns (bool) {
        return compare(name, from, value, data, "");
    }

    function compare(string memory name, address from, uint256 value, bytes memory data, bytes memory original)
        internal returns (bool)
    {
        vm.deal(from, from.balance + value);
        Result memory upstream = observe(0, from, value, data);
        uint256[BUILDS] memory used;
        used[0] = upstream.gasUsed;
        for (uint256 k = 1; k < builds; k++) {
            Result memory result = observe(k, from, value, data);
            used[k] = result.gasUsed;
            Result memory expected = upstream;
            // A corrupt length can exhaust the original while copying an order.
            // Tarn can reject earlier, or never need the affected data. In that
            // case a success must reproduce the original, unmutated order.
            bool exhausted = k == TARN && upstream.exhausted && original.length != 0
                && bytes4(data) == Seaport.validate.selector;
            if (exhausted) {
                starved++;
                if (result.ok) {
                    // The mutation tests encode a single order. Only a contract
                    // order or the offerer's own call can ignore a bad length.
                    uint256 heads = 4 + uint256(word(original, 4)) + 32;
                    uint256 order = heads + uint256(word(original, heads));
                    uint256 params = order + uint256(word(original, order));
                    bool skipped = uint256(word(original, params + 128)) == 4;
                    bool offerer = uint256(word(original, params)) == uint160(from);
                    require(skipped || offerer, "unexpected validation");
                    expected = observe(0, from, value, original);
                }
            }
            string memory where = string.concat(name, " of build ", vm.toString(k));
            require(result.ok == expected.ok, string.concat("outcome: ", where));
            if (!exhausted || result.ok) {
                require(result.answer == expected.answer, string.concat("answer or logs: ", where));
            }
            require(result.changes == expected.changes, string.concat("storage: ", where));
            require(result.balances == expected.balances, string.concat("ether: ", where));
        }
        if (bytes(name).length > 0) {
            execution(from, value, data, used);
            rows = string.concat(rows, "| ", name, " |", cells(used), "\n");
            vm.writeFile(string.concat("out/gas-", vm.toString(uint256(uint32(msg.sig))), ".md"), rows);
        }
        return upstream.ok;
    }

    /// From what the transactions cost to what the calls cost. A transaction pays
    /// 21,000 and 4 for each token of the calldata, or 10 for each if that is more
    /// than all it did (EIP-7623). Where it is, the calls are measured in a relay.
    function execution(address from, uint256 value, bytes memory data, uint256[BUILDS] memory used) private {
        uint256 tokens;
        for (uint256 i; i < data.length; i++) {
            tokens += data[i] == 0 ? 1 : 4;
        }
        bool least;
        for (uint256 k; k < builds; k++) {
            if (used[k] <= 21_000 + 10 * tokens) least = true;
        }
        if (!least) {
            for (uint256 k; k < builds; k++) {
                used[k] -= 21_000 + 4 * tokens;
            }
            return;
        }
        require(value == 0 && from == buyer, "a row for the relay");
        Relay relay = new Relay(data);
        uint256 snap = vm.snapshotState();
        vm.etch(address(seaport), hex"00");
        uint256 bare = relay.go(address(seaport));
        vm.revertToState(snap);
        for (uint256 k; k < builds; k++) {
            snap = vm.snapshotState();
            vm.etch(address(seaport), codes[k]);
            used[k] = relay.go(address(seaport)) - bare;
            vm.revertToState(snap);
        }
    }

    /// The lowest of a row is in bold.
    function cells(uint256[BUILDS] memory used) private view returns (string memory row) {
        uint256 low = type(uint256).max;
        for (uint256 k; k < builds; k++) {
            if (used[k] < low) low = used[k];
        }
        for (uint256 k; k < builds; k++) {
            string memory b = used[k] == low ? "**" : "";
            row = string.concat(row, " ", b, vm.toString(used[k]), b, " |");
        }
    }

    function ether_(address from) private view returns (bytes32 h) {
        address[7] memory all = [address(seaport), from, seller, address(wallet), address(reenter), address(zone), feeTo];
        for (uint256 i; i < all.length; i++) {
            h = keccak256(abi.encode(h, all[i].balance));
        }
        for (uint256 i = 1; i < 8; i++) {
            h = keccak256(abi.encode(h, tipTo(i).balance));
        }
    }

    /// What the slots hold that a build wrote, in the order of the first write to
    /// each. `cancel` of the original writes its two flags one after the other.
    function stored(bytes32[] memory writes) private view returns (bytes32 h) {
        for (uint256 i; i < writes.length; i++) {
            uint256 j;
            while (writes[j] != writes[i]) j++;
            if (j < i) continue;
            h = keccak256(abi.encode(h, writes[i], vm.load(address(seaport), writes[i])));
        }
    }
}
