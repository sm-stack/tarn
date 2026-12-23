// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// The proved bytes beside the original from solc: the same calls give the
// same answers, events and storage. `make compare` runs this after `make
// reference`, and `make check` does not, as it needs the original.
import {MorphoDeploy} from "../../out/MorphoDeploy.sol";

struct Log {
    bytes32[] topics;
    bytes data;
    address emitter;
}

struct Market {
    uint128 totalSupplyAssets;
    uint128 totalSupplyShares;
    uint128 totalBorrowAssets;
    uint128 totalBorrowShares;
    uint128 lastUpdate;
    uint128 fee;
}

struct MarketParams {
    address loanToken;
    address collateralToken;
    address oracle;
    address irm;
    uint256 lltv;
}

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function record() external;
    function accesses(address) external returns (bytes32[] memory reads, bytes32[] memory writes);
    function load(address, bytes32) external view returns (bytes32);
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function warp(uint256) external;
}

/// Pays anyone, and answers true.
contract Token {
    fallback() external {
        assembly {
            mstore(0, 1)
            return(0, 32)
        }
    }
}

/// A rate model that answers 1 and remembers what it was sent.
contract Rate {
    bytes32 public sent;

    function borrowRate(MarketParams calldata, Market calldata) external returns (uint256) {
        sent = keccak256(msg.data);
        return 1;
    }
}

contract StorageTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address tarn;
    address solc;
    Rate rate = new Rate();
    address token = address(new Token());

    function setUp() public {
        tarn = address(MorphoDeploy.deploy(address(this)));
        bytes memory code = bytes.concat(
            vm.parseBytes(string.concat("0x", vm.readFile("reference/upstream/out/b1-200/Morpho.bin"))),
            abi.encode(address(this))
        );
        address made;
        assembly {
            made := create(0, add(code, 32), mload(code))
        }
        require(made != address(0), "the original was not created");
        solc = made;
    }

    struct Seen {
        bool ok;
        bytes32 answer;
        bytes32 logs;
        bytes32 sent;
        bytes32[] writes;
    }

    function run(address target, bytes memory data) internal returns (Seen memory s) {
        vm.record();
        vm.recordLogs();
        bytes memory answer;
        (s.ok, answer) = target.call(data);
        s.answer = keccak256(answer);
        (, s.writes) = vm.accesses(target);
        Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i; i < logs.length; i++) {
            require(logs[i].emitter == target, "emitter");
            s.logs = keccak256(abi.encode(s.logs, logs[i].topics, logs[i].data));
        }
        s.sent = rate.sent();
    }

    function same(bytes memory data) internal returns (bool ok) {
        // Act
        Seen memory a = run(tarn, data);
        Seen memory b = run(solc, data);

        // Assert
        require(a.ok == b.ok && a.answer == b.answer, "answer");
        require(a.logs == b.logs, "events");
        require(a.sent == b.sent, "calldata of the rate model");
        for (uint256 i; i < a.writes.length; i++) agree(a.writes[i]);
        for (uint256 i; i < b.writes.length; i++) agree(b.writes[i]);
        return a.ok;
    }

    function agree(bytes32 slot) internal view {
        require(vm.load(tarn, slot) == vm.load(solc, slot), "storage");
    }

    // What both call back.
    function onMorphoFlashLoan(uint256, bytes calldata) external {}
    function onMorphoSupplyCollateral(uint256, bytes calldata) external {}

    function testFuzzSameStorage(uint256 lltv, uint128 assets, address someone, uint64 time, bool rated) public {
        // Arrange: about one limit in eleven is too high.
        lltv %= 1.1e18;
        vm.warp(time);
        MarketParams memory p = MarketParams(token, token, address(7), rated ? address(rate) : address(0), lltv);
        bytes32 id = keccak256(abi.encode(p));
        bytes memory made = abi.encodeWithSignature("createMarket((address,address,address,address,uint256))", p);
        bytes memory given = abi.encodeWithSignature(
            "supplyCollateral((address,address,address,address,uint256),uint256,address,bytes)", p, assets, someone, ""
        );

        // Act and Assert: each call before and after what it needs, and twice.
        same(made);
        same(given);
        bool irm = same(abi.encodeWithSignature("enableIrm(address)", p.irm));
        bool max = same(abi.encodeWithSignature("enableLltv(uint256)", p.lltv));
        require(irm && max == (lltv < 1e18), "enable");
        same(abi.encodeWithSignature("enableIrm(address)", p.irm));
        require(same(made) == max, "createMarket");
        same(made);
        require(same(given) == (max && time != 0 && assets != 0 && someone != address(0)), "supplyCollateral");
        same(given);
        same(
            abi.encodeWithSignature(
                "supplyCollateral((address,address,address,address,uint256),uint256,address,bytes)", p, assets, someone, "data"
            )
        );
        same(abi.encodeWithSignature("setAuthorization(address,bool)", someone, true));
        same(abi.encodeWithSignature("setAuthorization(address,bool)", someone, true));
        same(abi.encodeWithSignature("setAuthorization(address,bool)", someone, false));
        same(abi.encodeWithSignature("setFeeRecipient(address)", someone));
        same(abi.encodeWithSignature("market(bytes32)", id));
        same(abi.encodeWithSignature("position(bytes32,address)", id, someone));
        same(abi.encodeWithSignature("idToMarketParams(bytes32)", id));
        same(abi.encodeWithSignature("nonce(address)", someone));
        same(abi.encodeWithSignature("flashLoan(address,uint256,bytes)", token, assets, ""));
        same(abi.encodeWithSignature("setOwner(address)", someone));
        same(abi.encodeWithSignature("setOwner(address)", address(9)));
        for (uint256 slot; slot < 9; slot++) agree(bytes32(slot));
    }
}
