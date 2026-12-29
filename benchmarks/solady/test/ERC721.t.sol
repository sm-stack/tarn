// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Stateful} from "./Stateful.sol";

/// Answers `onERC721Received` as its first word says: with the selector, with
/// another word, with too few bytes, or with a revert with data or without. It
/// may first do something with the token that it just got.
contract Receiver {
    uint256 public mode;
    bytes32 public seen;
    bytes private then_;

    function set(uint256 mode_, bytes calldata next) external {
        mode = mode_;
        then_ = next;
    }

    fallback() external payable {
        seen = keccak256(msg.data);
        if (then_.length != 0) {
            (bool ok, bytes memory out) = msg.sender.call(then_);
            if (!ok) {
                assembly {
                    revert(add(out, 32), mload(out))
                }
            }
        }
        uint256 m = mode;
        assembly {
            mstore(0, shl(224, 0x150b7a02))
            switch m
            case 0 { return(0, 32) }
            case 1 { return(0, 64) }
            case 2 { return(0, 31) }
            case 3 { return(0, 0) }
            case 4 { mstore(0, shl(224, 0x150b7a03)) return(0, 32) }
            case 5 { mstore(0, or(shl(224, 0x150b7a02), 1)) return(0, 32) }
            case 6 { revert(0, 0) }
            case 7 { revert(0, 4) }
            default { revert(0, 100) }
        }
    }
}

/// erc721/ beside ERC721 of Solady.
contract ERC721Test is Stateful {
    address constant ALICE = address(0xA11CE);
    address constant BOB = address(0xB0B);
    address constant CAROL = address(0xCA401);
    string constant FROM = "transferFrom(address,address,uint256)";
    string constant SAFE = "safeTransferFrom(address,address,uint256)";
    string constant SAFE_WITH = "safeTransferFrom(address,address,uint256,bytes)";
    string constant SAFE_MINT = "safeMint(address,uint256,bytes)";
    string constant APPROVE = "approve(address,uint256)";
    string constant EVERY = "setApprovalForAll(address,bool)";
    uint256 constant ID = 7;

    Receiver receiver;

    function setUp() public {
        install("erc721", "Nft");
        receiver = new Receiver();
        gives(CAROL, "mint(address,uint256)", abi.encode(ALICE, ID), "");
        gives(CAROL, "mint(address,uint256)", abi.encode(ALICE, MAX), "");
    }

    function word(string memory method, bytes memory args) private returns (uint256) {
        (bool ok, bytes memory out) = same(CAROL, method, args);
        return ok ? abi.decode(out, (uint256)) : 0;
    }

    function owner(uint256 id) private returns (address) {
        return address(uint160(word("ownerOf(uint256)", abi.encode(id))));
    }

    function count(address who) private returns (uint256) {
        return word("balanceOf(address)", abi.encode(who));
    }

    // The slots of the original, for the bits that no method reads.
    function tokenSlot(uint256 id) private pure returns (bytes32) {
        bytes32 hash = keccak256(abi.encodePacked(bytes28(bytes32(id)), bytes4(0x7d882553)));
        unchecked {
            return bytes32(id + id + uint256(hash));
        }
    }

    function countSlot(address who) private pure returns (bytes32) {
        return keccak256(abi.encodePacked(who, bytes8(0x0a5a2e7a00000000)));
    }

    function testMetadata() public {
        gives(BOB, "name()", "", abi.encode("Token"));
        gives(BOB, "symbol()", "", abi.encode("TKN"));
        gives(BOB, "tokenURI(uint256)", abi.encode(ID), abi.encode("ipfs://token"));
        fails(BOB, "tokenURI(uint256)", abi.encode(8), "TokenDoesNotExist()");
        string memory which = "supportsInterface(bytes4)";
        gives(BOB, which, abi.encode(bytes4(0x01ffc9a7)), abi.encode(true));
        gives(BOB, which, abi.encode(bytes4(0x80ac58cd)), abi.encode(true));
        gives(BOB, which, abi.encode(bytes4(0x5b5e139f)), abi.encode(true));
        gives(BOB, which, abi.encode(bytes4(0xffffffff)), abi.encode(false));
        // Not a `bytes4`: something is behind the four bytes.
        (bool ok,) = same(BOB, which, abi.encode(uint256(0x01ffc9a7) << 224 | 1));
        require(!ok, "dirty bytes");
    }

    function testTransfers() public {
        require(owner(ID) == ALICE && count(ALICE) == 2, "minted");
        gives(ALICE, FROM, abi.encode(ALICE, BOB, ID), "");
        require(owner(ID) == BOB && count(ALICE) == 1 && count(BOB) == 1, "moved");
        gives(BOB, FROM, abi.encode(BOB, BOB, ID), "");
        require(owner(ID) == BOB && count(BOB) == 1, "to itself");
        fails(ALICE, FROM, abi.encode(BOB, ALICE, ID), "NotOwnerNorApproved()");
        fails(BOB, FROM, abi.encode(ALICE, BOB, ID), "TransferFromIncorrectOwner()");
        fails(BOB, FROM, abi.encode(BOB, 0, ID), "TransferToZeroAddress()");
        fails(BOB, FROM, abi.encode(BOB, ALICE, 8), "TokenDoesNotExist()");
        fails(BOB, FROM, abi.encode(0, ALICE, 8), "TokenDoesNotExist()");
        fails(BOB, "ownerOf(uint256)", abi.encode(8), "TokenDoesNotExist()");
        fails(BOB, "getApproved(uint256)", abi.encode(8), "TokenDoesNotExist()");
        fails(BOB, "balanceOf(address)", abi.encode(0), "BalanceQueryForZeroAddress()");
        // The three that take ether.
        vm.deal(BOB, 9);
        (bool ok,) = sameCall(BOB, 2, FROM, data(FROM, abi.encode(BOB, ALICE, ID)));
        require(ok && HERE.balance == 2 && owner(ID) == ALICE, "paid");
        vm.deal(ALICE, 9);
        (ok,) = sameCall(ALICE, 2, APPROVE, data(APPROVE, abi.encode(BOB, ID)));
        require(ok && HERE.balance == 4, "paid");
        (ok,) = sameCall(ALICE, 2, EVERY, data(EVERY, abi.encode(BOB, true)));
        require(!ok, "takes no ether");
    }

    function testApprovals() public {
        fails(BOB, APPROVE, abi.encode(BOB, ID), "NotOwnerNorApproved()");
        fails(BOB, APPROVE, abi.encode(BOB, 8), "TokenDoesNotExist()");
        gives(ALICE, APPROVE, abi.encode(BOB, ID), "");
        require(word("getApproved(uint256)", abi.encode(ID)) == uint160(BOB), "approved");
        fails(BOB, APPROVE, abi.encode(CAROL, ID), "NotOwnerNorApproved()");
        fails(BOB, FROM, abi.encode(ALICE, BOB, MAX), "NotOwnerNorApproved()");
        gives(BOB, FROM, abi.encode(ALICE, CAROL, ID), "");
        require(owner(ID) == CAROL && word("getApproved(uint256)", abi.encode(ID)) == 0, "cleared");
        fails(BOB, FROM, abi.encode(CAROL, BOB, ID), "NotOwnerNorApproved()");
        gives(ALICE, EVERY, abi.encode(BOB, true), "");
        require(word("isApprovedForAll(address,address)", abi.encode(ALICE, BOB)) == 1, "every");
        require(word("isApprovedForAll(address,address)", abi.encode(BOB, ALICE)) == 0, "one way");
        gives(BOB, APPROVE, abi.encode(CAROL, MAX), "");
        gives(BOB, FROM, abi.encode(ALICE, BOB, MAX), "");
        gives(ALICE, EVERY, abi.encode(BOB, false), "");
        require(word("isApprovedForAll(address,address)", abi.encode(ALICE, BOB)) == 0, "no more");
        same(ALICE, EVERY, abi.encode(BOB, 2));
    }

    function testMintAndBurn() public {
        fails(BOB, "mint(address,uint256)", abi.encode(BOB, ID), "TokenAlreadyExists()");
        fails(BOB, "mint(address,uint256)", abi.encode(0, 8), "TransferToZeroAddress()");
        fails(BOB, "burn(uint256)", abi.encode(ID), "NotOwnerNorApproved()");
        fails(BOB, "burn(uint256)", abi.encode(8), "TokenDoesNotExist()");
        gives(ALICE, APPROVE, abi.encode(BOB, ID), "");
        gives(BOB, "burn(uint256)", abi.encode(ID), "");
        require(owner(ID) == address(0) && count(ALICE) == 1, "burned");
        gives(BOB, "mint(address,uint256)", abi.encode(BOB, ID), "");
        fails(ALICE, FROM, abi.encode(BOB, ALICE, ID), "NotOwnerNorApproved()");
        require(word("getApproved(uint256)", abi.encode(ID)) == 0, "approved for nobody");
    }

    /// Words with something in the bits that a contract may keep there. The
    /// methods leave it as it is. A balance has 32 bits.
    function testOtherBits() public {
        vm.store(HERE, tokenSlot(ID), vm.load(HERE, tokenSlot(ID)) | bytes32(uint256(0xE1772A) << 160));
        vm.store(HERE, countSlot(ALICE), vm.load(HERE, countSlot(ALICE)) | bytes32(uint256(0xAB) << 32));
        vm.store(HERE, countSlot(BOB), bytes32(uint256(MAX << 32)));
        require(owner(ID) == ALICE && count(ALICE) == 2 && count(BOB) == 0, "not read");
        gives(ALICE, FROM, abi.encode(ALICE, BOB, ID), "");
        require(uint256(vm.load(HERE, tokenSlot(ID))) >> 160 == 0xE1772A, "kept");
        require(uint256(vm.load(HERE, countSlot(ALICE))) == 0xAB << 32 | 1, "kept");
        gives(BOB, "burn(uint256)", abi.encode(ID), "");
        require(uint256(vm.load(HERE, tokenSlot(ID))) == 0xE1772A << 160, "kept by burn");
        gives(BOB, "mint(address,uint256)", abi.encode(BOB, ID), "");
        vm.store(HERE, countSlot(BOB), bytes32(uint256(type(uint32).max)));
        fails(ALICE, FROM, abi.encode(ALICE, BOB, MAX), "AccountBalanceOverflow()");
        fails(ALICE, "mint(address,uint256)", abi.encode(BOB, 8), "AccountBalanceOverflow()");
        // A word for the approved account that is no address, which only another
        // contract with this storage can write.
        vm.store(HERE, bytes32(uint256(tokenSlot(MAX)) + 1), bytes32(MAX));
        require(word("getApproved(uint256)", abi.encode(MAX)) == type(uint160).max, "cut");
        fails(address(type(uint160).max), FROM, abi.encode(ALICE, BOB, MAX), "NotOwnerNorApproved()");
    }

    function testReceivers() public {
        address to = address(receiver);
        // No code, no question.
        gives(ALICE, SAFE, abi.encode(ALICE, BOB, ID), "");
        gives(BOB, SAFE_WITH, abi.encode(BOB, ALICE, ID, bytes("abc")), "");
        for (uint256 mode = 0; mode < 9; mode++) {
            receiver.set(mode, "");
            uint256 state = vm.snapshotState();
            (bool a,) = same(ALICE, SAFE, abi.encode(ALICE, to, ID));
            vm.revertToState(state);
            (bool b,) = same(ALICE, SAFE_WITH, abi.encode(ALICE, to, ID, bytes("a word and some bytes more than that")));
            if (b) {
                bytes memory asked = abi.encodeWithSignature(
                    "onERC721Received(address,address,uint256,bytes)", ALICE, ALICE, ID,
                    bytes("a word and some bytes more than that")
                );
                // The original does not pad the bytes, and neither does this.
                assembly {
                    mstore(asked, sub(mload(asked), 28))
                }
                require(receiver.seen() == keccak256(asked), "asked");
            }
            vm.revertToState(state);
            (bool c,) = same(ALICE, SAFE_MINT, abi.encode(to, 9, bytes("")));
            vm.revertToState(state);
            require(a == (mode < 2) && b == a && c == a, "who takes it");
        }
    }

    /// A receiver that has the token already when it is asked, and moves it on.
    function testReentrancy() public {
        address to = address(receiver);
        receiver.set(0, data(FROM, abi.encode(to, CAROL, ID)));
        gives(ALICE, SAFE, abi.encode(ALICE, to, ID), "");
        require(owner(ID) == CAROL && count(to) == 0 && count(CAROL) == 1 && count(ALICE) == 1, "moved on");
        // It cannot take another one of ALICE.
        receiver.set(0, data(FROM, abi.encode(ALICE, to, MAX)));
        (bool ok,) = same(CAROL, SAFE, abi.encode(CAROL, to, ID));
        require(!ok && owner(MAX) == ALICE && owner(ID) == CAROL, "nothing happened");
        receiver.set(0, data("burn(uint256)", abi.encode(ID)));
        gives(CAROL, SAFE_WITH, abi.encode(CAROL, to, ID, bytes("x")), "");
        require(owner(ID) == address(0) && count(to) == 0, "burned");
        receiver.set(0, data(APPROVE, abi.encode(BOB, ID)));
        gives(CAROL, SAFE_MINT, abi.encode(to, ID, bytes("x")), "");
        gives(BOB, FROM, abi.encode(to, BOB, ID), "");
    }

    function testFuzz_Bytes(bytes calldata text, uint8 mode) public {
        receiver.set(mode % 9, "");
        uint256 state = vm.snapshotState();
        same(ALICE, SAFE_WITH, abi.encode(ALICE, receiver, ID, text));
        vm.revertToState(state);
        same(ALICE, SAFE_MINT, abi.encode(receiver, 9, text));
    }

    /// Eight calls in a row among four accounts, one of them the receiver, and
    /// six tokens, some with neighbouring slots.
    function testFuzz_Calls(uint256 seed) public {
        for (uint256 i = 0; i < 8; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            (address a, address b, address c) = (party(seed >> 8), party(seed >> 16), party(seed >> 24));
            uint256 id = token(seed >> 32);
            // Most calls are for the owner, or nothing would happen.
            if (seed >> 40 & 3 != 0) b = owner(id);
            if (seed >> 48 & 1 != 0) a = b;
            uint256 pick = (seed >> 56) % 11;
            if (pick < 2) same(a, FROM, abi.encode(b, c, id));
            else if (pick == 2) same(a, SAFE, abi.encode(b, c, id));
            else if (pick == 3) same(a, SAFE_WITH, abi.encode(b, c, id, abi.encodePacked(seed)));
            else if (pick == 4) same(a, APPROVE, abi.encode(c, id));
            else if (pick == 5) same(a, EVERY, abi.encode(c, seed >> 64 & 1));
            else if (pick < 8) same(a, "mint(address,uint256)", abi.encode(c, id));
            else if (pick == 8) same(a, SAFE_MINT, abi.encode(c, id, abi.encodePacked(seed)));
            else same(a, "burn(uint256)", abi.encode(id));
        }
        uint256[4] memory counted;
        for (uint256 i = 0; i < 6; i++) {
            address has = owner(token(i));
            for (uint256 j = 0; j < 4; j++) {
                if (has == party(j)) counted[j]++;
            }
        }
        for (uint256 j = 0; j < 4; j++) {
            require(count(party(j)) == counted[j], "a balance is the number of the tokens");
        }
    }

    function party(uint256 x) private view returns (address) {
        return [ALICE, BOB, CAROL, address(receiver)][x % 4];
    }

    function token(uint256 x) private pure returns (uint256) {
        return [ID, ID + 1, 0, 1 << 32, MAX, MAX - 1][x % 6];
    }

    function testMalformed() public {
        bytes memory three = abi.encode(ALICE, BOB, ID);
        malformed(ALICE, FROM, three);
        malformed(ALICE, SAFE, three);
        malformed(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, abi.encode(5)));
        malformed(ALICE, SAFE_MINT, abi.encode(BOB, 9, abi.encode(5)));
        malformed(ALICE, "mint(address,uint256)", abi.encode(BOB, 9));
        malformed(ALICE, "burn(uint256)", abi.encode(ID));
        malformed(ALICE, APPROVE, abi.encode(BOB, ID));
        malformed(ALICE, EVERY, abi.encode(BOB, true));
        malformed(ALICE, "name()", "");
        malformed(ALICE, "symbol()", "");
        malformed(ALICE, "tokenURI(uint256)", abi.encode(ID));
        malformed(ALICE, "ownerOf(uint256)", abi.encode(ID));
        malformed(ALICE, "balanceOf(address)", abi.encode(ALICE));
        malformed(ALICE, "getApproved(uint256)", abi.encode(ID));
        malformed(ALICE, "isApprovedForAll(address,address)", abi.encode(ALICE, BOB));
        malformed(ALICE, "supportsInterface(bytes4)", abi.encode(bytes4(0x80ac58cd)));
        uint256 high = 1 << 160;
        same(ALICE, FROM, abi.encode(high | uint160(ALICE), BOB, ID));
        same(ALICE, FROM, abi.encode(ALICE, high | uint160(BOB), ID));
        same(ALICE, APPROVE, abi.encode(high, ID));
        same(ALICE, EVERY, abi.encode(high, 1));
        same(ALICE, "mint(address,uint256)", abi.encode(high | 5, 9));
        same(ALICE, "balanceOf(address)", abi.encode(high | uint160(ALICE)));
        // Bytes that start or end behind the calldata, or have no length.
        same(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, 128, 1));
        same(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, 160));
        same(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, 1 << 64));
        same(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, MAX));
        same(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, 128, 1 << 64));
        same(ALICE, SAFE_WITH, abi.encode(ALICE, BOB, ID, 128, MAX));
        sameCall(ALICE, 0, "another selector", hex"deadbeef");
    }

    /// Tarn takes bytes with their padding alone, as every encoder writes them.
    /// Solidity asks for the bytes and not for what follows them.
    function testNoPadding() public {
        bytes memory all = data(SAFE_WITH, abi.encode(ALICE, BOB, ID, hex"616263"));
        bytes memory cut = new bytes(all.length - 1);
        for (uint256 i = 0; i < cut.length; i++) {
            cut[i] = all[i];
        }
        for (uint256 i = 0; i < CODES; i++) {
            uint256 before = vm.snapshotState();
            wear(i);
            vm.prank(ALICE);
            (bool ok, bytes memory out) = HERE.call(cut);
            require(ok == (i != 0) && out.length == 0, "no padding");
            vm.revertToState(before);
        }
    }

    function testGas() public {
        head();
        bytes memory toBob = abi.encode(ALICE, BOB, ID);
        address to = address(receiver);
        row("transferFrom", ALICE, 0, data(FROM, toBob));
        row("transferFrom of another, reverts", BOB, 0, data(FROM, toBob));
        row("safeTransferFrom, no code", ALICE, 0, data(SAFE, toBob));
        row("safeTransferFrom, a contract", ALICE, 0, data(SAFE, abi.encode(ALICE, to, ID)));
        row("safeTransferFrom with 100 bytes, a contract", ALICE, 0, data(SAFE_WITH, abi.encode(ALICE, to, ID, new bytes(100))));
        row("approve", ALICE, 0, data(APPROVE, abi.encode(CAROL, ID)));
        row("setApprovalForAll", ALICE, 0, data(EVERY, abi.encode(CAROL, true)));
        row("mint", ALICE, 0, data("mint(address,uint256)", abi.encode(BOB, 9)));
        row("mint of one that is there, reverts", ALICE, 0, data("mint(address,uint256)", abi.encode(BOB, ID)));
        row("safeMint, no code", ALICE, 0, data(SAFE_MINT, abi.encode(BOB, 9, bytes(""))));
        row("safeMint, a contract", ALICE, 0, data(SAFE_MINT, abi.encode(to, 9, bytes(""))));
        row("burn", ALICE, 0, data("burn(uint256)", abi.encode(ID)));
        same(ALICE, APPROVE, abi.encode(CAROL, ID));
        row("transferFrom, by the one approved", CAROL, 0, data(FROM, toBob));
        same(ALICE, EVERY, abi.encode(CAROL, true));
        row("transferFrom, by an operator", CAROL, 0, data(FROM, abi.encode(ALICE, BOB, MAX)));
        row("approve, by an operator", CAROL, 0, data(APPROVE, abi.encode(BOB, MAX)));
        row("ownerOf", BOB, 0, data("ownerOf(uint256)", abi.encode(ID)));
        row("ownerOf nobody's, reverts", BOB, 0, data("ownerOf(uint256)", abi.encode(8)));
        row("balanceOf", BOB, 0, data("balanceOf(address)", abi.encode(ALICE)));
        row("getApproved", BOB, 0, data("getApproved(uint256)", abi.encode(ID)));
        row("isApprovedForAll", BOB, 0, data("isApprovedForAll(address,address)", abi.encode(ALICE, CAROL)));
        row("tokenURI", BOB, 0, data("tokenURI(uint256)", abi.encode(ID)));
        row("supportsInterface", BOB, 0, data("supportsInterface(bytes4)", abi.encode(bytes4(0x80ac58cd))));
        row("name", BOB, 0, data("name()", ""));
        row("symbol", BOB, 0, data("symbol()", ""));
    }
}
