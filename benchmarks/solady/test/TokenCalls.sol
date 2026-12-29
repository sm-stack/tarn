// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Stateful} from "./Stateful.sol";

/// What erc20/ and weth/ have in common, beside the original. Each test starts
/// with 1,000 tokens of ALICE, which `fund` gives by the contract's own way.
abstract contract TokenCalls is Stateful {
    uint256 constant KEY = 0xA11CE;
    address immutable ALICE = vm.addr(KEY);
    address constant BOB = address(0xB0B);
    address constant CAROL = address(0xCA401);
    address constant PERMIT2 = 0x000000000022D473030F116dDEE9F6B43aC78BA3;
    bytes32 constant PERMIT =
        keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)");
    string constant PERMIT_CALL = "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)";

    function fund(address who, uint256 amount) internal virtual;
    function metadata() internal pure virtual returns (string memory name, string memory symbol);

    function allowance(address owner, address spender) internal returns (uint256) {
        (, bytes memory out) = same(owner, "allowance(address,address)", abi.encode(owner, spender));
        return abi.decode(out, (uint256));
    }

    function word(string memory method, bytes memory args) internal returns (uint256) {
        (, bytes memory out) = same(BOB, method, args);
        return abi.decode(out, (uint256));
    }

    function testMetadata() public {
        (string memory name, string memory symbol) = metadata();
        gives(BOB, "name()", "", abi.encode(name));
        gives(BOB, "symbol()", "", abi.encode(symbol));
        gives(BOB, "decimals()", "", abi.encode(18));
        gives(BOB, "DOMAIN_SEPARATOR()", "", abi.encode(separator()));
        vm.chainId(10);
        gives(BOB, "DOMAIN_SEPARATOR()", "", abi.encode(separator()));
    }

    function separator() internal view returns (bytes32) {
        (string memory name,) = metadata();
        return keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256(bytes(name)), keccak256("1"), block.chainid, HERE
            )
        );
    }

    function testTransfers() public {
        gives(ALICE, "transfer(address,uint256)", abi.encode(BOB, 400), abi.encode(true));
        require(word("balanceOf(address)", abi.encode(ALICE)) == 600, "sender");
        require(word("balanceOf(address)", abi.encode(BOB)) == 400, "receiver");
        gives(ALICE, "transfer(address,uint256)", abi.encode(ALICE, 600), abi.encode(true));
        require(word("balanceOf(address)", abi.encode(ALICE)) == 600, "to itself");
        gives(ALICE, "transfer(address,uint256)", abi.encode(0, 1), abi.encode(true));
        fails(ALICE, "transfer(address,uint256)", abi.encode(BOB, 600), "InsufficientBalance()");
        fails(CAROL, "transferFrom(address,address,uint256)", abi.encode(ALICE, BOB, 1), "InsufficientAllowance()");
        gives(ALICE, "approve(address,uint256)", abi.encode(CAROL, 700), abi.encode(true));
        fails(CAROL, "transferFrom(address,address,uint256)", abi.encode(ALICE, BOB, 600), "InsufficientBalance()");
        gives(CAROL, "transferFrom(address,address,uint256)", abi.encode(ALICE, BOB, 500), abi.encode(true));
        require(allowance(ALICE, CAROL) == 200, "spent");
        gives(ALICE, "approve(address,uint256)", abi.encode(CAROL, MAX), abi.encode(true));
        gives(CAROL, "transferFrom(address,address,uint256)", abi.encode(ALICE, BOB, 9), abi.encode(true));
        require(allowance(ALICE, CAROL) == MAX, "infinite");
    }

    function testPermit2() public {
        require(allowance(ALICE, PERMIT2) == MAX, "infinite from the start");
        gives(PERMIT2, "transferFrom(address,address,uint256)", abi.encode(ALICE, BOB, 9), abi.encode(true));
        fails(ALICE, "approve(address,uint256)", abi.encode(PERMIT2, 1), "Permit2AllowanceIsFixedAtInfinity()");
        gives(ALICE, "approve(address,uint256)", abi.encode(PERMIT2, MAX), abi.encode(true));
        fails(
            BOB, PERMIT_CALL, abi.encode(ALICE, PERMIT2, 1, 0, 27, 0, 0), "Permit2AllowanceIsFixedAtInfinity()"
        );
        require(allowance(ALICE, PERMIT2) == MAX, "as before");
    }

    function signed(uint256 key, address owner, address spender, uint256 value, uint256 nonce, uint256 deadline)
        internal
        view
        returns (bytes memory)
    {
        bytes32 digest = keccak256(
            abi.encodePacked(
                hex"1901", separator(), keccak256(abi.encode(PERMIT, owner, spender, value, nonce, deadline))
            )
        );
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        return abi.encode(owner, spender, value, deadline, v, r, s);
    }

    function testPermit() public {
        uint256 deadline = block.timestamp;
        bytes memory good = signed(KEY, ALICE, BOB, 77, 0, deadline);
        gives(CAROL, PERMIT_CALL, good, "");
        require(allowance(ALICE, BOB) == 77 && word("nonces(address)", abi.encode(ALICE)) == 1, "allowed");
        fails(CAROL, PERMIT_CALL, good, "InvalidPermit()");
        fails(CAROL, PERMIT_CALL, signed(KEY, ALICE, BOB, 78, 1, deadline - 1), "PermitExpired()");
        fails(CAROL, PERMIT_CALL, signed(0xB0B, ALICE, BOB, 78, 1, deadline), "InvalidPermit()");
        // The other root is taken, as by the original.
        (,,,, uint8 v, bytes32 r, bytes32 s) = abi.decode(
            signed(KEY, ALICE, BOB, 78, 1, MAX), (address, address, uint256, uint256, uint8, bytes32, bytes32)
        );
        s = bytes32(0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 - uint256(s));
        gives(CAROL, PERMIT_CALL, abi.encode(ALICE, BOB, 78, MAX, 55 - v, r, s), "");
        // Signatures of nobody, for an owner of zero too.
        fails(CAROL, PERMIT_CALL, abi.encode(ALICE, BOB, 78, MAX, 0, r, s), "InvalidPermit()");
        fails(CAROL, PERMIT_CALL, abi.encode(0, BOB, 78, MAX, 0, r, s), "InvalidPermit()");
        fails(CAROL, PERMIT_CALL, abi.encode(0, BOB, 78, MAX, 27, 0, 0), "InvalidPermit()");
        same(CAROL, PERMIT_CALL, abi.encode(ALICE, BOB, 78, MAX, 256 + 27, r, s));
    }

    function testFuzz_Permit(uint256 key, address spender, uint256 value, uint256 deadline, uint8 fault) public {
        key = 1 + key % 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364140;
        address owner = vm.addr(key);
        bytes memory args = signed(key, owner, spender, value, 0, deadline);
        // One of the seven words is another one, half of the time.
        if (fault < 128) {
            uint256 at = 32 * (1 + fault % 7);
            assembly {
                let w := add(args, at)
                mstore(w, xor(mload(w), 1))
            }
        }
        (bool ok,) = same(CAROL, PERMIT_CALL, args);
        require(!(ok && fault < 128), "another word was signed");
        // A second time the nonce is used up.
        (ok,) = same(CAROL, PERMIT_CALL, args);
        require(!ok, "twice");
    }

    /// Eight calls in a row among four accounts, of amounts near what they hold.
    function testFuzz_Calls(uint256 seed) public {
        for (uint256 i = 0; i < 8; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            (address a, address b, address c) = (party(seed >> 8), party(seed >> 16), party(seed >> 24));
            uint256 amount = seed >> 32;
            amount = amount % 8 == 0 ? sized(uint256(keccak256(abi.encode(amount)))) : (amount >> 3) % 700;
            if ((seed >> 128) % 16 == 0) amount = MAX;
            uint256 pick = seed % 8;
            if (pick < 2) same(a, "transfer(address,uint256)", abi.encode(b, amount));
            else if (pick < 4) same(a, "approve(address,uint256)", abi.encode(b, amount));
            else if (pick < 6) same(a, "transferFrom(address,address,uint256)", abi.encode(b, c, amount));
            else change(a, b, amount, pick == 6);
        }
        uint256 sum = word("balanceOf(address)", abi.encode(ALICE)) + word("balanceOf(address)", abi.encode(BOB))
            + word("balanceOf(address)", abi.encode(CAROL)) + word("balanceOf(address)", abi.encode(PERMIT2));
        require(sum == word("totalSupply()", ""), "the balances are the supply");
    }

    /// A mint or a burn, or what the contract has for it.
    function change(address who, address to, uint256 amount, bool up) internal virtual;

    function party(uint256 x) internal view returns (address) {
        return [ALICE, BOB, CAROL, PERMIT2][x % 4];
    }

    function common() internal pure returns (string[12] memory) {
        return [
            "transfer(address,uint256)", "transferFrom(address,address,uint256)", "approve(address,uint256)",
            "balanceOf(address)", "allowance(address,address)", "totalSupply()", "nonces(address)", PERMIT_CALL,
            "name()", "symbol()", "decimals()", "DOMAIN_SEPARATOR()"
        ];
    }

    function testMalformed() public {
        bytes memory permit = signed(KEY, ALICE, BOB, 5, 0, MAX);
        for (uint256 i = 0; i < 12; i++) {
            string memory method = common()[i];
            malformed(ALICE, method, i == 7 ? permit : i == 1 || i == 4 ? abi.encode(ALICE, BOB, 5) : abi.encode(BOB, 5));
            same(ALICE, method, abi.encode(uint256(1) << 160, 0, 0));
            same(ALICE, method, abi.encode(BOB, uint256(1) << 160, 0));
        }
        sameCall(ALICE, 0, "another selector", hex"deadbeef");
    }

    function tokenGas() internal {
        bytes memory toBob = abi.encode(BOB, 100);
        head();
        row("transfer, to a new holder", ALICE, 0, data("transfer(address,uint256)", toBob));
        same(ALICE, "transfer(address,uint256)", toBob);
        row("transfer", ALICE, 0, data("transfer(address,uint256)", toBob));
        row("transfer, too much, reverts", CAROL, 0, data("transfer(address,uint256)", toBob));
        row("approve", ALICE, 0, data("approve(address,uint256)", abi.encode(CAROL, 500)));
        row("approve of Permit2, reverts", ALICE, 0, data("approve(address,uint256)", abi.encode(PERMIT2, 500)));
        bytes memory from = data("transferFrom(address,address,uint256)", abi.encode(ALICE, BOB, 100));
        row("transferFrom, no allowance, reverts", CAROL, 0, from);
        row("transferFrom by Permit2", PERMIT2, 0, from);
        same(ALICE, "approve(address,uint256)", abi.encode(CAROL, 500));
        row("transferFrom", CAROL, 0, from);
        same(ALICE, "approve(address,uint256)", abi.encode(CAROL, MAX));
        row("transferFrom, infinite allowance", CAROL, 0, from);
        row("permit", CAROL, 0, data(PERMIT_CALL, signed(KEY, ALICE, BOB, 5, 0, MAX)));
        row("permit, expired, reverts", CAROL, 0, data(PERMIT_CALL, signed(KEY, ALICE, BOB, 5, 0, 1)));
        row("permit, not signed, reverts", CAROL, 0, data(PERMIT_CALL, signed(1, ALICE, BOB, 5, 0, MAX)));
        row("balanceOf", BOB, 0, data("balanceOf(address)", abi.encode(ALICE)));
        row("allowance", BOB, 0, data("allowance(address,address)", abi.encode(ALICE, CAROL)));
        row("allowance of Permit2", BOB, 0, data("allowance(address,address)", abi.encode(ALICE, PERMIT2)));
        row("totalSupply", BOB, 0, data("totalSupply()", ""));
        row("nonces", BOB, 0, data("nonces(address)", abi.encode(ALICE)));
        row("DOMAIN_SEPARATOR", BOB, 0, data("DOMAIN_SEPARATOR()", ""));
        row("name", BOB, 0, data("name()", ""));
        row("symbol", BOB, 0, data("symbol()", ""));
        row("decimals", BOB, 0, data("decimals()", ""));
    }
}
