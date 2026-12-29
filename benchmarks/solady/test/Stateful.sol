// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

struct Log {
    bytes32[] topics;
    bytes data;
    address emitter;
}

interface StateVm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function toString(uint256 value) external pure returns (string memory);
    function etch(address target, bytes calldata code) external;
    function deal(address target, uint256 balance) external;
    function prank(address sender) external;
    function warp(uint256 time) external;
    function chainId(uint256 id) external;
    function assume(bool) external pure;
    function cool(address target) external;
    function load(address target, bytes32 slot) external view returns (bytes32);
    function store(address target, bytes32 slot, bytes32 value) external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256 id) external returns (bool);
    function record() external;
    function accesses(address target) external returns (bytes32[] memory reads, bytes32[] memory writes);
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function sign(uint256 key, bytes32 digest) external pure returns (uint8 v, bytes32 r, bytes32 s);
    function addr(uint256 key) external pure returns (address);
}

/// The proved bytes of one contract beside three builds of the original, as one
/// account: each call starts from the same state for each code and has to end
/// the same way, with the same bytes, logs, storage and balances. The slots are
/// those of the original, so each code also reads what another one wrote.
/// `make compare` runs these after `make reference`.
abstract contract Stateful {
    StateVm constant vm = StateVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The account that has each code in turn.
    address constant HERE = address(0x7A);
    address constant NOTHING = address(0x01618);
    uint256 constant MAX = type(uint256).max;
    uint256 constant CODES = 4;

    /// What one call did.
    struct End {
        bool ok;
        bytes out;
        bytes32 logs;
        uint256 here;
        uint256 sender;
        bytes32 beside;
        bytes32[] slots;
        bytes32[] values;
    }

    bytes[4] private codes;
    uint256 private turn;

    event log(string line);

    function install(string memory project, string memory wrapper) internal {
        codes[0] = code(string.concat(project, "/out/Witness.hex"));
        codes[1] = code(string.concat("reference/upstream/out/upstream/", wrapper, ".bin-runtime"));
        codes[2] = code(string.concat("reference/upstream/out/osaka/", wrapper, ".bin-runtime"));
        codes[3] = code(string.concat("reference/upstream/out/ir/", wrapper, ".bin-runtime"));
        vm.etch(HERE, codes[0]);
        vm.etch(NOTHING, hex"00");
    }

    /// The same where the constructor writes into the code: each account code is what
    /// the creation code of its build leaves for these arguments.
    function installCreated(string memory project, string memory wrapper, bytes memory args) internal {
        string[4] memory files = creations(project, wrapper);
        for (uint256 i = 0; i < CODES; i++) {
            codes[i] = make(files[i], args).code;
        }
        vm.etch(HERE, codes[0]);
        vm.etch(NOTHING, hex"00");
    }

    function creations(string memory project, string memory wrapper) private pure returns (string[4] memory) {
        return [
            string.concat(project, "/out/Creation.hex"),
            string.concat("reference/upstream/out/upstream/", wrapper, ".bin"),
            string.concat("reference/upstream/out/osaka/", wrapper, ".bin"),
            string.concat("reference/upstream/out/ir/", wrapper, ".bin")
        ];
    }

    function make(string memory file, bytes memory args) private returns (address at) {
        bytes memory creation = bytes.concat(code(file), args);
        assembly {
            at := create(0, add(creation, 32), mload(creation))
        }
        require(at != address(0), string.concat(file, ": no contract"));
    }

    /// What else a call may change, for a test of a contract that calls others.
    function beside() internal view virtual returns (bytes32) {}

    function code(string memory file) internal view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(file)));
    }

    /// The four codes of a constructor, each with these arguments, leave the same
    /// storage and the runtime that `install` has.
    function creates(string memory project, string memory wrapper, bytes memory args, bytes32[] memory slots) internal {
        string[4] memory files = creations(project, wrapper);
        bytes32[4] memory logs;
        address[4] memory made;
        for (uint256 i = 0; i < CODES; i++) {
            vm.recordLogs();
            address at = make(files[i], args);
            Log[] memory seen = vm.getRecordedLogs();
            for (uint256 j = 0; j < seen.length; j++) {
                seen[j].emitter = address(0);
            }
            (made[i], logs[i]) = (at, keccak256(abi.encode(seen)));
            require(keccak256(at.code) == keccak256(codes[i]), string.concat(files[i], ": another runtime"));
            require(logs[i] == logs[0], string.concat(files[i], ": other logs"));
            for (uint256 j = 0; j < slots.length; j++) {
                require(vm.load(at, slots[j]) == vm.load(made[0], slots[j]), string.concat(files[i], ": other storage"));
            }
        }
    }

    function data(string memory method, bytes memory args) internal pure returns (bytes memory) {
        return bytes.concat(bytes4(keccak256(bytes(method))), args);
    }

    /// One call of every code from the state at hand. The state goes on with what
    /// one of them did, each in its turn.
    function same(address sender, string memory method, bytes memory args) internal returns (bool, bytes memory) {
        return sameCall(sender, 0, method, data(method, args));
    }

    function sameCall(address sender, uint256 value, string memory name, bytes memory input)
        internal
        returns (bool ok, bytes memory out)
    {
        End memory ours;
        for (uint256 i = 0; i < CODES; i++) {
            uint256 before = vm.snapshotState();
            End memory end = run(codes[i], sender, value, input);
            if (i == 0) {
                ours = end;
            } else {
                require(end.ok == ours.ok, string.concat(name, ": one of them reverts"));
                require(keccak256(end.out) == keccak256(ours.out), string.concat(name, ": another answer"));
                require(end.logs == ours.logs, string.concat(name, ": other logs"));
                require(end.here == ours.here && end.sender == ours.sender, string.concat(name, ": other balances"));
                require(end.beside == ours.beside, string.concat(name, ": another contract differs"));
                for (uint256 j = 0; j < ours.slots.length; j++) {
                    require(
                        vm.load(HERE, ours.slots[j]) == ours.values[j], string.concat(name, ": a slot has another word")
                    );
                }
            }
            vm.revertToState(before);
            if (i != 0) {
                // What only the original wrote is as it was before the call.
                for (uint256 j = 0; j < end.slots.length; j++) {
                    require(
                        has(ours.slots, end.slots[j]) || vm.load(HERE, end.slots[j]) == end.values[j],
                        string.concat(name, ": the original writes another slot")
                    );
                }
            }
        }
        turn = (turn + 1) % CODES;
        run(codes[turn], sender, value, input);
        return (ours.ok, ours.out);
    }

    function run(bytes memory which, address sender, uint256 value, bytes memory input)
        private
        returns (End memory end)
    {
        vm.etch(HERE, which);
        vm.recordLogs();
        vm.record();
        vm.prank(sender);
        (end.ok, end.out) = HERE.call{value: value}(input);
        (, end.slots) = vm.accesses(HERE);
        end.logs = keccak256(abi.encode(vm.getRecordedLogs()));
        end.here = HERE.balance;
        end.sender = sender.balance;
        end.beside = beside();
        end.values = new bytes32[](end.slots.length);
        for (uint256 i = 0; i < end.slots.length; i++) {
            end.values[i] = vm.load(HERE, end.slots[i]);
        }
    }

    function has(bytes32[] memory slots, bytes32 slot) private pure returns (bool) {
        for (uint256 i = 0; i < slots.length; i++) {
            if (slots[i] == slot) return true;
        }
        return false;
    }

    /// Calldata that is too short, one byte at a time, with bytes behind it, with
    /// value, and from a static frame.
    function malformed(address sender, string memory method, bytes memory args) internal {
        bytes memory all = data(method, args);
        for (uint256 n = 0; n <= all.length; n++) {
            bytes memory part = new bytes(n);
            for (uint256 i = 0; i < n; i++) {
                part[i] = all[i];
            }
            this.tried(sender, 0, method, part);
        }
        this.tried(sender, 0, method, bytes.concat(all, hex"c0ffee"));
        this.tried(sender, 1, method, all);
        (bool ok, bytes memory out) = fixedCall(0, sender, all);
        for (uint256 i = 1; i < CODES; i++) {
            (bool other, bytes memory wanted) = fixedCall(i, sender, all);
            require(ok == other && keccak256(out) == keccak256(wanted), string.concat(method, ": another static end"));
        }
    }

    /// One call that is taken back. External, since its memory is free after it.
    function tried(address sender, uint256 value, string memory method, bytes memory input) external {
        uint256 before = vm.snapshotState();
        if (value != 0) vm.deal(sender, value);
        sameCall(sender, value, method, input);
        vm.revertToState(before);
    }

    function fixedCall(uint256 which, address sender, bytes memory input) private returns (bool, bytes memory) {
        vm.etch(HERE, codes[which]);
        vm.prank(sender);
        // A write takes all the gas of a static frame.
        return HERE.staticcall{gas: 200_000}(input);
    }

    /// Only one of the codes, for what they do differently.
    function wear(uint256 which) internal {
        vm.etch(HERE, codes[which]);
    }

    /// It reverts with the selector of this error and nothing else.
    function fails(address sender, string memory method, bytes memory args, string memory err) internal {
        (bool ok, bytes memory out) = same(sender, method, args);
        require(!ok && keccak256(out) == keccak256(abi.encodePacked(bytes4(keccak256(bytes(err))))), err);
    }

    /// It returns this word, or nothing for a method without a result.
    function gives(address sender, string memory method, bytes memory args, bytes memory wanted) internal {
        (bool ok, bytes memory out) = same(sender, method, args);
        require(ok && keccak256(out) == keccak256(wanted), method);
    }

    /// A word of any size: random words alone are nearly all of 250 bits.
    function sized(uint256 x) internal pure returns (uint256) {
        return (x << 8) >> (8 + (x >> 248) % 249);
    }

    function head() internal {
        emit log("| Call | Tarn | upstream | osaka | ir | Gas less than the cheapest | Against the cheapest |");
        emit log("| --- | ---: | ---: | ---: | ---: | ---: | ---: |");
    }

    /// Gas of one call with every slot cold, less that of the same call to a code
    /// that is only STOP. The state is as before after each.
    function row(string memory name, address sender, uint256 value, bytes memory input) internal {
        sameQuiet(sender, value, name, input);
        spent(NOTHING, sender, value, input);
        uint256 none = spent(NOTHING, sender, value, input);
        uint256[4] memory gas_;
        uint256 least = MAX;
        string memory line = string.concat("| ", name);
        for (uint256 i = 0; i < CODES; i++) {
            vm.etch(HERE, codes[i]);
            gas_[i] = spent(HERE, sender, value, input) - none;
            if (i != 0 && gas_[i] < least) least = gas_[i];
            line = string.concat(line, " | ", vm.toString(gas_[i]));
        }
        bool less = gas_[0] <= least;
        uint256 by = less ? least - gas_[0] : gas_[0] - least;
        uint256 part = by * 1000 / least;
        emit log(
            string.concat(
                line, less ? " | " : " | -", vm.toString(by), less ? " | -" : " | +",
                vm.toString(part / 10), ".", vm.toString(part % 10), "% |"
            )
        );
    }

    function sameQuiet(address sender, uint256 value, string memory name, bytes memory input) private {
        uint256 before = vm.snapshotState();
        sameCall(sender, value, name, input);
        vm.revertToState(before);
    }

    function spent(address to, address sender, uint256 value, bytes memory input) private returns (uint256 used) {
        uint256 before = vm.snapshotState();
        vm.cool(to);
        // The account is warm and its slots are not.
        uint256 size;
        assembly {
            size := extcodesize(to)
        }
        vm.prank(sender);
        assembly {
            used := gas()
            pop(call(gas(), to, value, add(input, 32), mload(input), 0, 0))
            used := sub(used, gas())
        }
        require(size != 0);
        vm.revertToState(before);
    }
}
