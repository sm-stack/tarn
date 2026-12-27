// SPDX-License-Identifier: LGPL-3.0-only
pragma solidity ^0.8.20;

// The Safe's interface, the accounts that it calls, and the comparison itself.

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

struct Tx {
    address to;
    uint256 value;
    bytes data;
    uint8 operation;
    uint256 safeTxGas;
    uint256 baseGas;
    uint256 gasPrice;
    address gasToken;
    address refundReceiver;
}

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function writeFile(string calldata, string calldata) external;
    function exists(string calldata) external view returns (bool);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function toString(uint256) external pure returns (string memory);
    function toString(bytes calldata) external pure returns (string memory);
    function etch(address, bytes calldata) external;
    function deal(address, uint256) external;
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
    function txGasPrice(uint256) external;
}

interface Safe {
    function setup(address[] calldata, uint256, address, bytes calldata, address, address, uint256, address) external;
    function execTransaction(address, uint256, bytes calldata, uint8, uint256, uint256, uint256, address, address, bytes calldata) external payable returns (bool);
    function checkSignatures(bytes32, bytes calldata, bytes calldata) external view;
    function checkNSignatures(bytes32, bytes calldata, bytes calldata, uint256) external view;
    function approveHash(bytes32) external;
    function getChainId() external view returns (uint256);
    function domainSeparator() external view returns (bytes32);
    function encodeTransactionData(address, uint256, bytes calldata, uint8, uint256, uint256, uint256, address, address, uint256) external view returns (bytes memory);
    function getTransactionHash(address, uint256, bytes calldata, uint8, uint256, uint256, uint256, address, address, uint256) external view returns (bytes32);
    function nonce() external view returns (uint256);
    function signedMessages(bytes32) external view returns (uint256);
    function approvedHashes(address, bytes32) external view returns (uint256);
    function VERSION() external view returns (string memory);
    function addOwnerWithThreshold(address, uint256) external;
    function removeOwner(address, address, uint256) external;
    function swapOwner(address, address, address) external;
    function changeThreshold(uint256) external;
    function getThreshold() external view returns (uint256);
    function isOwner(address) external view returns (bool);
    function getOwners() external view returns (address[] memory);
    function enableModule(address) external;
    function disableModule(address, address) external;
    function execTransactionFromModule(address, uint256, bytes calldata, uint8) external returns (bool);
    function execTransactionFromModuleReturnData(address, uint256, bytes calldata, uint8) external returns (bool, bytes memory);
    function isModuleEnabled(address) external view returns (bool);
    function getModulesPaginated(address, uint256) external view returns (address[] memory, address);
    function setFallbackHandler(address) external;
    function setGuard(address) external;
    function getStorageAt(uint256, uint256) external view returns (bytes memory);
    function simulateAndRevert(address, bytes calldata) external;
}

/// Keeps what it is sent, or fails with it.
contract Target {
    bytes public kept;
    uint256 public value;

    function put(bytes calldata data) external payable returns (bytes memory) {
        kept = data[:data.length > 40 ? 40 : data.length];
        value = msg.value;
        return data;
    }

    function fail(bytes calldata data) external payable {
        revert(string(data));
    }
}

/// What a Safe runs as its own code.
contract Init {
    event Started(address self, uint256 x);

    function start(uint256 x) external returns (uint256) {
        assembly ("memory-safe") {
            sstore(0x5afe, x)
        }
        emit Started(address(this), x);
        return x + 1;
    }
}

/// Answers with what it was sent, or fails with that.
contract Handler {
    fallback() external {
        bytes memory all = abi.encodePacked("seen", msg.data);
        bool bad = bytes4(msg.data) == bytes4(keccak256("fail(bytes)"));
        assembly ("memory-safe") {
            if bad { revert(add(all, 32), mload(all)) }
            return(add(all, 32), mload(all))
        }
    }
}

/// Logs what a guard is asked, and refuses before or after.
contract GuardMock {
    event Asked(bytes data);

    uint256 public mode;

    function refuse(uint256 m) external {
        mode = m;
    }

    function supportsInterface(bytes4 id) external pure returns (bool) {
        return id == 0xe6d7a83a;
    }

    fallback() external {
        emit Asked(msg.data);
        bool before = bytes4(msg.data) == bytes4(keccak256("checkTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes,address)"));
        require(mode != 1 || !before, "refused before");
        require(mode != 2 || before, "refused after");
    }
}

/// A contract that signs what has the hash that it expects.
contract Wallet {
    bytes32 public expected;

    function expect(bytes32 h) external {
        expected = h;
    }

    function supportsInterface(bytes4) external pure returns (bool) {
        return false;
    }

    fallback() external {
        bytes4 answer = keccak256(msg.data) == expected ? bytes4(0x20c13b0b) : bytes4(0xffffffff);
        assembly ("memory-safe") {
            mstore(0, answer)
            return(0, 32)
        }
    }
}

/// A token that answers true, nothing, false, two words, 1 in a longer form or
/// fails, by `mode`.
contract Token {
    event Transfer(address indexed from, address indexed to, uint256 amount);

    mapping(address => uint256) public balanceOf;
    uint256 public mode;

    function give(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function set(uint256 m) external {
        mode = m;
    }

    function transfer(address to, uint256 amount) external {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        emit Transfer(msg.sender, to, amount);
        uint256 m = mode;
        require(m != 5, "no");
        assembly ("memory-safe") {
            mstore(0, iszero(eq(m, 2)))
            mstore(32, 0)
            if eq(m, 4) { mstore(0, shl(200, 1)) }
            return(0, mul(32, add(iszero(eq(m, 1)), eq(m, 3))))
        }
    }
}

contract Actors {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    // How the answers of a call are compared. The two compilers differ in three
    // things, and there only one of them can be followed to the byte.
    // EXACT: the answer, the logs, and afterwards the storage and the ether of the
    // Safe and the ether of the payee.
    // PAYS: the payment is of the gas that the call took, so its sum and that
    // ether are left out.
    // WRAPS: 0.7.6 wraps where 0.8 panics. As the original to the byte, which
    // goes on in one case.
    // PANIC: 0.7.6 has an invalid opcode where 0.8 panics. As 0.8.
    // DECODE: 0.7.6 takes an enum or a bytes4 that is none. As 0.8, which refuses.
    uint256 constant EXACT = 0;
    uint256 constant PAYS = 1;
    uint256 constant WRAPS = 2;
    uint256 constant PANIC = 3;
    uint256 constant DECODE = 4;

    uint256 constant BUILDS = 6;
    uint256 constant TARN = 5;
    bytes[BUILDS] codes;
    string rows;

    address constant singleton = 0x41675C099F32341bf84BFc5382aF534df5C7461a;
    address constant payee = address(0xCAFE);
    address constant eoa = address(0xE0A);
    uint256 constant strangerKey = 0x57;
    uint256[10] keys;
    bytes proxyCode;

    Safe safe;
    Safe one;
    Token token;
    Target target;
    Init init;
    Handler handler;
    GuardMock guard;
    Wallet wallet;

    function creation() internal view returns (bytes memory) {
        return vm.parseBytes(vm.readFile("out/Creation.hex"));
    }

    function create(bytes memory code) internal returns (address a) {
        assembly ("memory-safe") {
            a := create(0, add(code, 32), mload(code))
        }
        require(a != address(0), "created");
    }

    function prepare() internal {
        string memory dir = "reference/upstream/out/";
        codes[0] = vm.parseBytes(vm.readFile(string.concat(dir, "original.hex")));
        codes[1] = vm.parseBytes(vm.readFile(string.concat(dir, "ir-200/Safe.bin-runtime")));
        codes[2] = vm.parseBytes(vm.readFile(string.concat(dir, "ir-999999/Safe.bin-runtime")));
        codes[3] = vm.parseBytes(vm.readFile(string.concat(dir, "legacy-200/Safe.bin-runtime")));
        codes[4] = vm.parseBytes(vm.readFile(string.concat(dir, "legacy-999999/Safe.bin-runtime")));
        codes[TARN] = vm.parseBytes(vm.readFile("out/Witness.hex"));
        proxyCode = vm.parseBytes(vm.readFile(string.concat(dir, "proxy.creation.hex")));
        vm.etch(singleton, codes[0]);
        token = new Token();
        target = new Target();
        init = new Init();
        handler = new Handler();
        guard = new GuardMock();
        wallet = new Wallet();
        // The keys in the order of their addresses, as signatures go.
        for (uint256 i; i < 10; i++) {
            uint256 k = 0xA11CE + i;
            uint256 j = i;
            for (; j > 0 && vm.addr(keys[j - 1]) > vm.addr(k); j--) {
                keys[j] = keys[j - 1];
            }
            keys[j] = k;
        }
        vm.deal(eoa, 100 ether);
        vm.deal(payee, 1 ether);
        for (uint256 i; i < 3; i++) {
            vm.deal(owner(i), 1 ether);
        }
        safe = made(few(3), 2);
        one = made(few(1), 1);
    }

    // ---- Safes, transactions and signatures

    function owner(uint256 i) internal view returns (address) {
        return vm.addr(keys[i]);
    }

    function few(uint256 n) internal view returns (address[] memory os) {
        os = new address[](n);
        for (uint256 i; i < n; i++) {
            os[i] = owner(i);
        }
    }

    /// A proxy that nobody has set up.
    function fresh() internal returns (address) {
        return create(bytes.concat(proxyCode, word(singleton)));
    }

    /// A Safe with a nonce that is not zero, as after its first transaction.
    function made(address[] memory os, uint256 n) internal returns (Safe s) {
        s = Safe(fresh());
        s.setup(os, n, address(0), "", address(0), address(0), 0, address(0));
        vm.deal(address(s), 10 ether);
        vm.store(address(s), bytes32(uint256(5)), bytes32(uint256(1)));
    }

    function setupData(address[] memory os, uint256 n, address to, bytes memory data, address h, address t, uint256 amount, address receiver) internal pure returns (bytes memory) {
        return abi.encodeCall(Safe.setup, (os, n, to, data, h, t, amount, receiver));
    }

    function tx_(address to, uint256 value, bytes memory data) internal pure returns (Tx memory t) {
        (t.to, t.value, t.data) = (to, value, data);
    }

    function pay(uint256 amount) internal pure returns (Tx memory) {
        return tx_(payee, amount, "");
    }

    function hashOf(Safe s, Tx memory t) internal view returns (bytes32) {
        return s.getTransactionHash(t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, s.nonce());
    }

    function dataOf(Safe s, Tx memory t) internal view returns (bytes memory) {
        return s.encodeTransactionData(t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, s.nonce());
    }

    function exec(Safe, Tx memory t, bytes memory sig) internal pure returns (bytes memory) {
        return abi.encodeCall(Safe.execTransaction, (t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, sig));
    }

    function word(address a) internal pure returns (bytes32) {
        return bytes32(uint256(uint160(a)));
    }

    function signedBy(uint256 key, bytes32 h) internal pure returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, h);
        return bytes.concat(r, s, bytes1(v));
    }

    function ecdsa(Safe s, Tx memory t, uint256 n) internal view returns (bytes memory sig) {
        for (uint256 i; i < n; i++) {
            sig = bytes.concat(sig, signedBy(keys[i], hashOf(s, t)));
        }
    }

    function ethSign(Safe s, Tx memory t, uint256 n) internal view returns (bytes memory sig) {
        bytes32 h = keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", hashOf(s, t)));
        for (uint256 i; i < n; i++) {
            (uint8 v, bytes32 r, bytes32 ss) = vm.sign(keys[i], h);
            sig = bytes.concat(sig, r, ss, bytes1(v + 4));
        }
    }

    function approved(address who) internal pure returns (bytes memory) {
        return bytes.concat(word(who), bytes32(0), hex"01");
    }

    function part(bytes memory b, uint256 at, uint256 n) internal pure returns (bytes memory r) {
        r = new bytes(n);
        for (uint256 i; i < n; i++) {
            r[i] = b[at + i];
        }
    }

    // ---- the comparison

    function same(string memory name, address to, address from, uint256 value, bytes memory data) internal {
        same(name, to, from, value, data, EXACT);
    }

    /// The same call to each build, from the same state. A name asks for a row
    /// of gas.
    function same(string memory name, address to, address from, uint256 value, bytes memory data, uint256 how) internal {
        vm.deal(from, from.balance + value);
        bytes32[3][BUILDS] memory seen;
        bool[BUILDS] memory went;
        uint256[BUILDS] memory used;
        uint256 bare = toStop(to, from, value, data);
        for (uint256 k; k < BUILDS; k++) {
            uint256 snap = vm.snapshotState();
            vm.etch(singleton, codes[k]);
            vm.record();
            vm.recordLogs();
            vm.prank(from, from);
            (bool ok, bytes memory ret) = to.call{value: value, gas: 5_000_000}(data);
            went[k] = ok;
            used[k] = vm.lastCallGas().gasTotalUsed - bare;
            Log[] memory logs = vm.getRecordedLogs();
            (, bytes32[] memory writes) = vm.accesses(to);
            seen[k] = [outcome(ok, ret, logs, how), stored(to, writes, how), ether_(to, how)];
            vm.revertToState(snap);
        }
        for (uint256 k; k < TARN; k++) {
            if (how == WRAPS && k > 0) {
                continue;
            }
            require(went[k] == went[TARN], string.concat("outcome: ", name, " beside build ", vm.toString(k)));
            if (k == 0 && how >= PANIC) {
                continue;
            }
            require(seen[k][0] == seen[TARN][0], string.concat("answer or logs: ", name, " beside build ", vm.toString(k)));
            require(seen[k][1] == seen[TARN][1], string.concat("storage: ", name, " beside build ", vm.toString(k)));
            require(seen[k][2] == seen[TARN][2], string.concat("ether: ", name, " beside build ", vm.toString(k)));
        }
        if (bytes(name).length > 0) {
            rows = string.concat(rows, "| ", name, " |", cells(used), "\n");
            vm.writeFile(string.concat("out/gas-", vm.toString(uint256(uint32(msg.sig))), ".md"), rows);
        }
    }

    /// The gas of the same transaction where the singleton is only STOP: what
    /// the transaction and the proxy cost with any build.
    function toStop(address to, address from, uint256 value, bytes memory data) private returns (uint256 used) {
        uint256 snap = vm.snapshotState();
        vm.etch(singleton, hex"00");
        vm.prank(from, from);
        (bool ok,) = to.call{value: value, gas: 5_000_000}(data);
        require(ok, "STOP");
        used = vm.lastCallGas().gasTotalUsed;
        vm.revertToState(snap);
    }

    /// The lowest of a row is in bold.
    function cells(uint256[BUILDS] memory used) private pure returns (string memory row) {
        uint256 low = type(uint256).max;
        for (uint256 k; k < BUILDS; k++) {
            if (used[k] < low) low = used[k];
        }
        for (uint256 k; k < BUILDS; k++) {
            string memory b = used[k] == low ? "**" : "";
            row = string.concat(row, " ", b, vm.toString(used[k]), b, " |");
        }
    }

    function outcome(bool ok, bytes memory ret, Log[] memory logs, uint256 how) private pure returns (bytes32) {
        if (how == PAYS) {
            bytes32 kinds;
            for (uint256 i; i < logs.length; i++) {
                kinds = keccak256(abi.encode(kinds, logs[i].topics, logs[i].emitter));
            }
            return keccak256(abi.encode(ok, ret, kinds));
        }
        return keccak256(abi.encode(ok, ret, logs));
    }

    /// The ether of the Safe and of the payee.
    function ether_(address a, uint256 how) private view returns (bytes32) {
        return how == PAYS ? bytes32(0) : keccak256(abi.encode(a.balance, payee.balance));
    }

    /// What the slots hold that any build wrote, whichever wrote them how often.
    function stored(address a, bytes32[] memory writes, uint256) private view returns (bytes32) {
        uint256 sum;
        for (uint256 i; i < writes.length; i++) {
            bool again;
            for (uint256 j; j < i; j++) {
                again = again || writes[j] == writes[i];
            }
            if (!again) {
                unchecked {
                    sum += uint256(keccak256(abi.encode(writes[i], vm.load(a, writes[i]))));
                }
            }
        }
        return bytes32(sum);
    }
}
