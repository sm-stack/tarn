// SPDX-License-Identifier: LGPL-3.0-only
pragma solidity ^0.8.20;

// The proved bytes behind the original SafeProxy, beside the singleton that is
// deployed and builds of the same source by solc 0.8.34. Each call runs on the
// same proxy at the same address with the code of the singleton changed, so
// answers, logs and storage can be compared as they are. `make compare` runs
// this after `make reference`. It writes out/gas.md.
import {Actors, Tx, Safe} from "./Actors.sol";

contract CompareTest is Actors {
    function setUp() public {
        prepare();
    }

    // ---- setup

    function test_setup() public {
        address p = fresh();
        same("setup, 1 owner", p, eoa, 0, setupData(few(1), 1, address(0), "", address(0), address(0), 0, address(0)));
        same("setup, 3 owners, threshold 2", p, eoa, 0, setupData(few(3), 2, address(0), "", address(0), address(0), 0, address(0)));
        same("setup, 3 owners and a fallback handler", p, eoa, 0, setupData(few(3), 2, address(0), "", address(handler), address(0), 0, address(0)));
        same("setup, 10 owners", p, eoa, 0, setupData(few(10), 6, address(0), "", address(handler), address(0), 0, address(0)));
        same("setup, with a delegatecall", p, eoa, 0, setupData(few(3), 2, address(init), abi.encodeWithSignature("start(uint256)", 7), address(handler), address(0), 0, address(0)));
        vm.deal(p, 1 ether);
        token.give(p, 1000);
        same("setup, pays ether", p, eoa, 0, setupData(few(3), 2, address(0), "", address(handler), address(0), 5, payee), PAYS);
        same("setup, pays a token", p, eoa, 0, setupData(few(3), 2, address(0), "", address(handler), address(token), 5, payee), PAYS);
        // What it refuses.
        same("setup, a second time, reverts", address(safe), eoa, 0, setupData(few(3), 2, address(0), "", address(0), address(0), 0, address(0)));
        same("setup, threshold over the owners, reverts", p, eoa, 0, setupData(few(3), 4, address(0), "", address(0), address(0), 0, address(0)));
        same("setup, threshold 0, reverts", p, eoa, 0, setupData(few(3), 0, address(0), "", address(0), address(0), 0, address(0)));
        address[] memory os = few(3);
        os[1] = os[0];
        same("setup, an owner twice in a row, reverts", p, eoa, 0, setupData(os, 2, address(0), "", address(0), address(0), 0, address(0)));
        os = few(3);
        os[2] = os[0];
        same("setup, an owner twice, reverts", p, eoa, 0, setupData(os, 2, address(0), "", address(0), address(0), 0, address(0)));
        for (uint256 i; i < 3; i++) {
            os = few(3);
            os[2] = [address(0), address(1), p][i];
            same("", p, eoa, 0, setupData(os, 2, address(0), "", address(0), address(0), 0, address(0)));
        }
        same("setup, delegatecall to no code, reverts", p, eoa, 0, setupData(few(3), 2, payee, "", address(0), address(0), 0, address(0)));
        same("setup, delegatecall that fails, reverts", p, eoa, 0, setupData(few(3), 2, address(init), hex"deadbeef", address(0), address(0), 0, address(0)));
        same("", p, eoa, 0, setupData(few(3), 2, address(0), "", p, address(0), 0, address(0)));
        same("", p, eoa, 0, setupData(few(3), 2, address(0), "", address(0), address(0), 5 ether, payee));
        same("", p, eoa, 0, setupData(few(3), 2, address(0), "", address(0), address(token), 5 ether, payee));
        same("", p, eoa, 1, setupData(few(3), 2, address(0), "", address(0), address(0), 0, address(0)));
        same("", p, eoa, 0, setupData(new address[](0), 0, address(0), "", address(0), address(0), 0, address(0)));
        same("", p, eoa, 0, setupData(new address[](0), 1, address(0), "", address(0), address(0), 0, address(0)));
    }

    // ---- execTransaction

    function test_exec_signers() public {
        Tx memory t = pay(1);
        for (uint256 n = 1; n <= 5; n++) {
            Safe s = made(few(5), n);
            same(string.concat("execTransaction, ether, ", vm.toString(n), n == 1 ? " signature" : " signatures"), address(s), eoa, 0, exec(s, t, ecdsa(s, t, n)));
        }
        same("execTransaction, 2 by eth_sign", address(safe), eoa, 0, exec(safe, t, ethSign(safe, t, 2)));
        same("execTransaction, the sender signs", address(one), owner(0), 0, exec(one, t, approved(owner(0))));
        bytes32 h = hashOf(safe, t);
        vm.prank(owner(0));
        safe.approveHash(h);
        vm.prank(owner(1));
        safe.approveHash(h);
        same("execTransaction, 2 hashes approved before", address(safe), eoa, 0, exec(safe, t, bytes.concat(approved(owner(0)), approved(owner(1)))));
        same("", address(safe), eoa, 0, exec(safe, t, bytes.concat(approved(owner(1)), approved(owner(0)))));
        same("execTransaction, a hash not approved, reverts", address(safe), eoa, 0, exec(safe, t, bytes.concat(approved(owner(0)), approved(owner(2)))));
    }

    function test_exec_calls() public {
        Tx memory t = pay(1);
        t = tx_(address(token), 0, abi.encodeWithSignature("transfer(address,uint256)", payee, 5));
        token.give(address(safe), 1000);
        same("execTransaction, a token transfer", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t = tx_(address(target), 0, abi.encodeWithSignature("put(bytes)", new bytes(1000)));
        same("execTransaction, 1,000 bytes of data", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t = tx_(address(init), 0, abi.encodeWithSignature("start(uint256)", 9));
        t.operation = 1;
        same("execTransaction, a delegatecall", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t.operation = 2;
        same("", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, pay(1), 2)), DECODE);
        t = tx_(address(safe), 0, abi.encodeWithSignature("changeThreshold(uint256)", 1));
        same("execTransaction, changeThreshold", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t = tx_(address(target), 0, abi.encodeWithSignature("fail(bytes)", hex"1234"));
        same("execTransaction, the call fails, reverts", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t.safeTxGas = 50000;
        same("execTransaction, the call fails, with safeTxGas", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t.safeTxGas = 1 << 200;
        same("execTransaction, too little gas, reverts", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        for (uint256 i; i < 4; i++) {
            t.safeTxGas = [type(uint256).max, type(uint256).max - 2500, 1 << 250, (1 << 250) + 1000][i];
            same("", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), WRAPS);
        }
        t = pay(1);
        same("execTransaction, with value", address(safe), eoa, 3, exec(safe, t, ecdsa(safe, t, 2)));
    }

    function test_exec_refunds() public {
        vm.txGasPrice(2);
        vm.deal(address(this), 100 ether);
        Tx memory t = pay(1);
        t.gasPrice = 1;
        t.baseGas = 30000;
        t.refundReceiver = payee;
        same("execTransaction, refund in ether", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), PAYS);
        t.gasPrice = 5;
        same("execTransaction, refund at the price of the block", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), PAYS);
        t.refundReceiver = address(0);
        same("execTransaction, refund to the origin", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), PAYS);
        t.refundReceiver = address(target);
        same("execTransaction, a refund that fails, reverts", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t.refundReceiver = payee;
        token.give(address(safe), 1 ether);
        t.gasToken = address(token);
        same("execTransaction, refund in a token", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), PAYS);
        for (uint256 mode = 1; mode < 6; mode++) {
            token.set(mode);
            same(mode == 1 ? "execTransaction, refund in a token without answer" : "", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), PAYS);
        }
        token.set(0);
        t.gasPrice = type(uint256).max;
        same("", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), WRAPS);
        t.baseGas = type(uint256).max;
        same("", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)), WRAPS);
    }

    function test_exec_guard() public {
        vm.prank(address(safe));
        safe.setGuard(address(guard));
        Tx memory t = tx_(address(token), 0, abi.encodeWithSignature("transfer(address,uint256)", payee, 5));
        token.give(address(safe), 1000);
        same("execTransaction, with a guard", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        t.data = bytes.concat(t.data, hex"010203");
        same("", address(safe), eoa, 0, exec(safe, t, bytes.concat(ecdsa(safe, t, 2), hex"0102")));
        guard.refuse(1);
        same("execTransaction, the guard refuses, reverts", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        guard.refuse(2);
        same("", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
        vm.store(address(safe), 0x4a204f620c8c5ccdca3fd54d003badd85ba500436a431f0cbda4f558c93c34c8, bytes32(uint256(uint160(payee))));
        same("", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 2)));
    }

    // ---- signatures

    function test_contract_signature() public {
        Tx memory t = pay(1);
        address[] memory os = new address[](1);
        os[0] = address(wallet);
        Safe s = made(os, 1);
        bytes memory said = "a signature of some length, longer than a word";
        bytes memory sig = bytes.concat(word(address(wallet)), bytes32(uint256(65)), hex"00", bytes32(said.length), said);
        wallet.expect(keccak256(abi.encodeWithSignature("isValidSignature(bytes,bytes)", dataOf(s, t), said)));
        same("execTransaction, a contract signs", address(s), eoa, 0, exec(s, t, sig));
        same("checkSignatures, a contract signs", address(s), eoa, 0, abi.encodeCall(Safe.checkSignatures, (hashOf(s, t), dataOf(s, t), sig)));
        same("checkSignatures, other data, reverts", address(s), eoa, 0, abi.encodeCall(Safe.checkSignatures, (hashOf(s, t), "other", sig)));
        wallet.expect(bytes32(uint256(1)));
        same("execTransaction, a contract refuses, reverts", address(s), eoa, 0, exec(s, t, sig));
        // The pointer of the signature and its length.
        uint256[8] memory at = [uint256(64), 66, 80, 200, sig.length - 32, sig.length - 31, type(uint256).max, type(uint256).max - 31];
        for (uint256 i; i < at.length; i++) {
            bytes memory bad = bytes.concat(word(address(wallet)), bytes32(at[i]), hex"00", bytes32(said.length), said);
            same("", address(s), eoa, 0, exec(s, t, bad), i > 5 ? WRAPS : EXACT);
        }
        uint256[4] memory lens = [said.length + 1, 1 << 64, type(uint256).max, type(uint256).max - 96];
        for (uint256 i; i < lens.length; i++) {
            bytes memory bad = bytes.concat(word(address(wallet)), bytes32(uint256(65)), hex"00", bytes32(lens[i]), said);
            same("", address(s), eoa, 0, exec(s, t, bad), i > 1 ? WRAPS : EXACT);
        }
        // A signer that is no contract, and an owner that is none of the list.
        same("", address(s), eoa, 0, exec(s, t, bytes.concat(word(payee), bytes32(uint256(65)), hex"00", bytes32(0))));
        same("", address(s), eoa, 0, exec(s, t, bytes.concat(word(address(handler)), bytes32(uint256(65)), hex"00", bytes32(0))), DECODE);
    }

    function test_signatures_refused() public {
        Tx memory t = pay(1);
        bytes memory sig = ecdsa(safe, t, 2);
        same("execTransaction, one signature short, reverts", address(safe), eoa, 0, exec(safe, t, ecdsa(safe, t, 1)));
        same("execTransaction, signatures out of order, reverts", address(safe), eoa, 0, exec(safe, t, bytes.concat(part(sig, 65, 65), part(sig, 0, 65))));
        same("execTransaction, a stranger signs, reverts", address(safe), eoa, 0, exec(safe, t, bytes.concat(part(sig, 0, 65), signedBy(strangerKey, hashOf(safe, t)))));
        same("", address(safe), eoa, 0, exec(safe, t, bytes.concat(part(sig, 0, 65), part(sig, 0, 65))));
        Safe empty = Safe(fresh());
        same("execTransaction, before setup, reverts", address(empty), eoa, 0, exec(empty, t, ""));
        same("checkSignatures, 2", address(safe), eoa, 0, abi.encodeCall(Safe.checkSignatures, (hashOf(safe, t), dataOf(safe, t), sig)));
        same("checkNSignatures, 1", address(safe), eoa, 0, abi.encodeCall(Safe.checkNSignatures, (hashOf(safe, t), dataOf(safe, t), sig, 1)));
        same("", address(safe), eoa, 0, abi.encodeCall(Safe.checkNSignatures, (hashOf(safe, t), dataOf(safe, t), sig, 0)));
        same("", address(safe), eoa, 0, abi.encodeCall(Safe.checkNSignatures, (hashOf(safe, t), dataOf(safe, t), sig, 3)));
        same("", address(safe), eoa, 0, abi.encodeCall(Safe.checkNSignatures, (hashOf(safe, t), dataOf(safe, t), sig, type(uint256).max)), WRAPS);
    }

    /// Signatures with random bytes changed: the same verdict from each.
    function testFuzz_signatures(uint256 seed, uint8 count) public {
        Tx memory t = pay(1);
        bytes memory sig = bytes.concat(ecdsa(safe, t, 2), new bytes(count % 100));
        for (uint256 i; i < 1 + seed % 3; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            // Every other time the byte that says of which kind it is.
            uint256 at = seed & 1 == 0 ? 64 + 65 * ((seed >> 8) & 1) : (seed >> 16) % sig.length;
            sig[at] = bytes1(uint8(seed & 2 == 0 ? (seed >> 80) % 34 : seed >> 80));
        }
        same("", address(safe), owner(seed % 3), 0, exec(safe, t, sig));
    }

    /// Random words for the two methods that a module or anyone can call.
    function testFuzz_words(Tx calldata t, bool op, uint256 n) public {
        same("", address(safe), eoa, 0, abi.encodeCall(Safe.encodeTransactionData, (t.to, t.value, t.data, op ? 1 : 0, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, n)));
        same("", address(safe), eoa, 0, abi.encodeCall(Safe.getTransactionHash, (t.to, t.value, t.data, op ? 1 : 0, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, n)));
        same("", address(safe), eoa, 0, t.data.length < 4 ? bytes("") : bytes(t.data));
    }

    // ---- owners

    function test_owners() public {
        address a = address(safe);
        address nobody = address(0xBEEF);
        same("addOwnerWithThreshold", a, a, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (nobody, 2)));
        same("addOwnerWithThreshold, a new threshold", a, a, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (nobody, 3)));
        same("addOwnerWithThreshold, by a stranger, reverts", a, eoa, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (nobody, 2)));
        same("addOwnerWithThreshold, an owner, reverts", a, a, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (owner(1), 2)));
        address[3] memory bad = [address(0), address(1), a];
        for (uint256 i; i < 3; i++) {
            same("", a, a, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (bad[i], 2)));
            same("", a, a, 0, abi.encodeCall(Safe.swapOwner, (address(1), owner(0), bad[i])));
            same("", a, a, 0, abi.encodeCall(Safe.swapOwner, (address(1), bad[i], nobody)));
            same("", a, a, 0, abi.encodeCall(Safe.removeOwner, (address(1), bad[i], 1)));
        }
        same("", a, a, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (nobody, 5)));
        same("", a, a, 0, abi.encodeCall(Safe.addOwnerWithThreshold, (nobody, 0)));
        same("removeOwner", a, a, 0, abi.encodeCall(Safe.removeOwner, (owner(0), owner(1), 2)));
        same("removeOwner, a new threshold", a, a, 0, abi.encodeCall(Safe.removeOwner, (address(1), owner(0), 1)));
        same("removeOwner, threshold over the owners, reverts", a, a, 0, abi.encodeCall(Safe.removeOwner, (address(1), owner(0), 3)));
        same("removeOwner, wrong place in the list, reverts", a, a, 0, abi.encodeCall(Safe.removeOwner, (owner(2), owner(1), 2)));
        same("swapOwner", a, a, 0, abi.encodeCall(Safe.swapOwner, (address(1), owner(0), nobody)));
        same("", a, a, 0, abi.encodeCall(Safe.swapOwner, (address(1), owner(0), owner(1))));
        same("", a, a, 0, abi.encodeCall(Safe.swapOwner, (address(1), owner(1), nobody)));
        same("changeThreshold", a, a, 0, abi.encodeCall(Safe.changeThreshold, (3)));
        same("changeThreshold, over the owners, reverts", a, a, 0, abi.encodeCall(Safe.changeThreshold, (4)));
        same("", a, a, 0, abi.encodeCall(Safe.changeThreshold, (0)));
        same("", a, eoa, 0, abi.encodeCall(Safe.changeThreshold, (1)));
        same("approveHash", a, owner(0), 0, abi.encodeCall(Safe.approveHash, (bytes32(uint256(77)))));
        same("approveHash, by a stranger, reverts", a, eoa, 0, abi.encodeCall(Safe.approveHash, (bytes32(uint256(77)))));
        same("getOwners, 3", a, eoa, 0, abi.encodeCall(Safe.getOwners, ()));
        same("getOwners, 10", address(made(few(10), 1)), eoa, 0, abi.encodeCall(Safe.getOwners, ()));
        same("isOwner", a, eoa, 0, abi.encodeCall(Safe.isOwner, (owner(1))));
        same("", a, eoa, 0, abi.encodeCall(Safe.isOwner, (address(1))));
        same("", a, eoa, 0, abi.encodeCall(Safe.isOwner, (eoa)));
        same("getThreshold", a, eoa, 0, abi.encodeCall(Safe.getThreshold, ()));
    }

    /// A list that is shorter or longer than its count, which no call leaves.
    function test_owners_broken() public {
        address a = address(safe);
        for (uint256 n; n < 6; n++) {
            vm.store(a, bytes32(uint256(3)), bytes32(n));
            same("", a, eoa, 0, abi.encodeCall(Safe.getOwners, ()), n < 3 ? PANIC : EXACT);
        }
    }

    // ---- modules, handler and guard

    function test_modules() public {
        address a = address(safe);
        same("enableModule", a, a, 0, abi.encodeCall(Safe.enableModule, (eoa)));
        same("", a, a, 0, abi.encodeCall(Safe.enableModule, (address(0))));
        same("", a, a, 0, abi.encodeCall(Safe.enableModule, (address(1))));
        same("", a, eoa, 0, abi.encodeCall(Safe.enableModule, (eoa)));
        same("getModulesPaginated, none", a, eoa, 0, abi.encodeCall(Safe.getModulesPaginated, (address(1), 10)));
        for (uint256 i = 1; i <= 5; i++) {
            vm.prank(a);
            safe.enableModule(address(uint160(0x1000 + i)));
        }
        vm.prank(a);
        safe.enableModule(eoa);
        same("enableModule, a second time, reverts", a, a, 0, abi.encodeCall(Safe.enableModule, (eoa)));
        same("disableModule", a, a, 0, abi.encodeCall(Safe.disableModule, (address(1), eoa)));
        same("disableModule, wrong place in the list, reverts", a, a, 0, abi.encodeCall(Safe.disableModule, (address(0x1001), eoa)));
        same("", a, a, 0, abi.encodeCall(Safe.disableModule, (address(1), address(1))));
        same("isModuleEnabled", a, eoa, 0, abi.encodeCall(Safe.isModuleEnabled, (eoa)));
        same("", a, eoa, 0, abi.encodeCall(Safe.isModuleEnabled, (address(1))));
        same("", a, eoa, 0, abi.encodeCall(Safe.isModuleEnabled, (payee)));
        same("getModulesPaginated, all 6", a, eoa, 0, abi.encodeCall(Safe.getModulesPaginated, (address(1), 10)));
        for (uint256 n; n < 8; n++) {
            same(n == 3 ? "getModulesPaginated, 3 of 6" : "", a, eoa, 0, abi.encodeCall(Safe.getModulesPaginated, (address(1), n)));
            same("", a, eoa, 0, abi.encodeCall(Safe.getModulesPaginated, (address(0x1003), n)));
        }
        same("getModulesPaginated, from no module, reverts", a, eoa, 0, abi.encodeCall(Safe.getModulesPaginated, (payee, 3)));
        same("", fresh(), eoa, 0, abi.encodeCall(Safe.getModulesPaginated, (address(1), 3)), PANIC);
        bytes memory put = abi.encodeWithSignature("put(bytes)", new bytes(100));
        same("execTransactionFromModule", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModule, (address(target), 1, put, 0)));
        same("execTransactionFromModule, a delegatecall", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModule, (address(init), 0, abi.encodeWithSignature("start(uint256)", 3), 1)));
        same("execTransactionFromModule, the call fails", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModule, (address(target), 0, abi.encodeWithSignature("fail(bytes)", hex"1234"), 0)));
        same("execTransactionFromModule, no module, reverts", a, payee, 0, abi.encodeCall(Safe.execTransactionFromModule, (address(target), 1, put, 0)));
        same("", a, address(1), 0, abi.encodeCall(Safe.execTransactionFromModule, (address(target), 1, put, 0)));
        same("", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModule, (address(target), 1, put, 2)), DECODE);
        same("execTransactionFromModuleReturnData", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModuleReturnData, (address(target), 1, put, 0)));
        same("", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModuleReturnData, (address(target), 0, abi.encodeWithSignature("fail(bytes)", hex"123456"), 0)));
        same("", a, eoa, 0, abi.encodeCall(Safe.execTransactionFromModuleReturnData, (payee, 0, "", 0)));
    }

    function test_handler_and_guard() public {
        address a = address(safe);
        bytes memory other = abi.encodeWithSignature("other(uint256,bytes)", 5, hex"010203");
        same("fallback, without a handler", a, eoa, 0, other);
        same("", a, eoa, 1, other);
        same("", a, eoa, 0, hex"010203");
        same("setFallbackHandler", a, a, 0, abi.encodeCall(Safe.setFallbackHandler, (address(handler))));
        same("", a, a, 0, abi.encodeCall(Safe.setFallbackHandler, (a)));
        same("", a, eoa, 0, abi.encodeCall(Safe.setFallbackHandler, (address(handler))));
        vm.prank(a);
        safe.setFallbackHandler(address(handler));
        same("fallback, to a handler", a, eoa, 0, other);
        same("", a, eoa, 0, hex"010203");
        same("", a, eoa, 1, other);
        same("fallback, the handler fails, reverts", a, eoa, 0, abi.encodeWithSignature("fail(bytes)", hex"123456"));
        same("receive", a, eoa, 5, "");
        same("", a, eoa, 0, "");
        same("setGuard", a, a, 0, abi.encodeCall(Safe.setGuard, (address(guard))));
        same("setGuard, none", a, a, 0, abi.encodeCall(Safe.setGuard, (address(0))));
        same("setGuard, no guard, reverts", a, a, 0, abi.encodeCall(Safe.setGuard, (address(wallet))));
        same("", a, a, 0, abi.encodeCall(Safe.setGuard, (payee)));
        same("", a, a, 0, abi.encodeCall(Safe.setGuard, (address(token))));
        same("", a, eoa, 0, abi.encodeCall(Safe.setGuard, (address(guard))));
    }

    // ---- what only reads

    function test_reads() public {
        address a = address(safe);
        Tx memory t = tx_(address(token), 3, abi.encodeWithSignature("transfer(address,uint256)", payee, 5));
        same("getTransactionHash", a, eoa, 0, abi.encodeCall(Safe.getTransactionHash, (t.to, t.value, t.data, t.operation, 1, 2, 3, payee, eoa, 4)));
        same("encodeTransactionData", a, eoa, 0, abi.encodeCall(Safe.encodeTransactionData, (t.to, t.value, t.data, t.operation, 1, 2, 3, payee, eoa, 4)));
        same("domainSeparator", a, eoa, 0, abi.encodeCall(Safe.domainSeparator, ()));
        same("getChainId", a, eoa, 0, abi.encodeCall(Safe.getChainId, ()));
        same("nonce", a, eoa, 0, abi.encodeCall(Safe.nonce, ()));
        same("VERSION", a, eoa, 0, abi.encodeCall(Safe.VERSION, ()));
        same("signedMessages", a, eoa, 0, abi.encodeCall(Safe.signedMessages, (bytes32(uint256(1)))));
        same("approvedHashes", a, eoa, 0, abi.encodeCall(Safe.approvedHashes, (owner(0), bytes32(uint256(1)))));
        same("", a, eoa, 1, abi.encodeCall(Safe.nonce, ()));
        for (uint256 n; n < 6; n++) {
            same(n == 5 ? "getStorageAt, 5 words" : "", a, eoa, 0, abi.encodeCall(Safe.getStorageAt, (n, n)));
        }
        same("simulateAndRevert, reverts", a, eoa, 0, abi.encodeCall(Safe.simulateAndRevert, (address(init), abi.encodeWithSignature("start(uint256)", 3))));
        same("", a, eoa, 0, abi.encodeCall(Safe.simulateAndRevert, (address(target), abi.encodeWithSignature("fail(bytes)", hex"123456"))));
    }

    /// The proved constructor leaves the singleton as the original does.
    function test_creation() public {
        address made_ = create(creation());
        address theirs = create(vm.parseBytes(vm.readFile("reference/upstream/out/original.creation.hex")));
        require(keccak256(made_.code) == keccak256(codes[TARN]), "the code that the constructor leaves");
        require(vm.load(made_, bytes32(uint256(4))) == bytes32(uint256(1)), "threshold 1");
        require(vm.load(theirs, bytes32(uint256(4))) == bytes32(uint256(1)), "threshold 1 of the original");
        (bool ok, bytes memory why) = made_.call(setupData(few(1), 1, address(0), "", address(0), address(0), 0, address(0)));
        require(!ok && keccak256(why) == keccak256(abi.encodeWithSignature("Error(string)", "GS200")), "nobody sets the singleton up");
    }
}
