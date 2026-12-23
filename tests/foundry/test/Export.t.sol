// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {IErc20, Erc20Deploy} from "../out/src/Erc20Deploy.sol";
import {IErrors, ErrorsDeploy} from "../out/src/ErrorsDeploy.sol";
import {ICalls, CallsDeploy} from "../out/src/CallsDeploy.sol";
import {IVault, VaultDeploy} from "../out/src/VaultDeploy.sol";
import {IDeployer, DeployerDeploy} from "../out/src/DeployerDeploy.sol";
import {IFactory, FactoryDeploy} from "../out/src/FactoryDeploy.sol";
import {IFlash, FlashDeploy} from "../out/src/FlashDeploy.sol";
import {IMarket, MarketDeploy} from "../out/src/MarketDeploy.sol";

interface Vm {
    function prank(address sender) external;
    function deal(address who, uint256 value) external;
    function expectEmit(address emitter) external;
    function expectEmit(bool topic1, bool topic2, bool topic3, bool data, address emitter) external;
    function expectRevert(bytes calldata data) external;
}

/// The wallet of tests/factory/wallet, which only the factory exports here.
interface IWallet {
    function owner() external view returns (address);
    function pay(address, uint256) external;
}

contract Answer {
    function value() external pure returns (uint256) {
        return 7;
    }
}

/// Supplies to a market with bytes, and keeps the calldata of the callback.
contract Supplier {
    bytes public received;

    function supply(IMarket market, bytes calldata data) external returns (bool, bytes memory) {
        return address(market).call(data);
    }

    function onMorphoSupply(uint256 assets, bytes calldata data) external {
        require(assets == 5, "assets");
        require(data.length != 3, string(data));
        received = msg.data;
    }
}

/// Borrows from the lender, and is the token too.
contract Borrower {
    bytes32 public seen;

    function transfer(address, uint256) external pure returns (bool) {
        return true;
    }

    function transferFrom(address from, address, uint256 amount) external view returns (bool) {
        return from == address(this) && amount == 10009;
    }

    function onFlashLoan(address initiator, address token, uint256 amount, uint256 fee, bytes calldata data)
        external
        returns (bytes32)
    {
        require(token == address(this) && amount == 10000 && fee == 9);
        seen = keccak256(abi.encode(initiator, data));
        return keccak256("ERC3156FlashBorrower.onFlashLoan");
    }
}

/// Uses the exported files as a project would, and nothing else of Tarn.
contract ExportTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant ALICE = address(0xA11CE);
    address constant BOB = address(0xB0B);

    receive() external payable {}

    // The constructor mints, so its event comes from the creation itself.
    function testConstructorEventsAndViews() external {
        address next = address(uint160(uint256(keccak256(abi.encodePacked(hex"d694", address(this), hex"01")))));
        vm.expectEmit(next);
        emit IErc20.Transfer(address(0), ALICE, 1000);
        IErc20 token = Erc20Deploy.deploy(ALICE, 1000);

        require(address(token) == next);
        require(token.totalSupply() == 1000 && token.balanceOf(ALICE) == 1000);
        require(keccak256(bytes(token.name())) == keccak256("Reference") && token.decimals() == 18);
    }

    function testNonpayableChangesStateAndEmits() external {
        IErc20 token = Erc20Deploy.deploy(ALICE, 1000);

        vm.expectEmit(address(token));
        emit IErc20.Transfer(ALICE, BOB, 400);
        vm.prank(ALICE);
        require(token.transfer(BOB, 400));
        vm.expectEmit(address(token));
        emit IErc20.Approval(BOB, address(this), 150);
        vm.prank(BOB);
        require(token.approve(address(this), 150));
        require(token.transferFrom(BOB, ALICE, 100));

        require(token.balanceOf(ALICE) == 700 && token.balanceOf(BOB) == 300);
        require(token.allowance(BOB, address(this)) == 50);
        (bool ok,) = address(token).call{value: 1}(abi.encodeCall(IErc20.approve, (BOB, 1)));
        require(!ok, "a nonpayable method took value");
    }

    // Four arguments of three types, two of which become immutable words.
    function testConstructorWithImmutables() external {
        IVault vault = VaultDeploy.deploy(ALICE, BOB, 500, true);

        require(vault.admin() == ALICE && vault.cap() == 500);
        (address owner, bool paused,,,,,) = vault.fields();
        require(owner == BOB && paused);
        vm.expectEmit(address(vault));
        emit IVault.FeeSet(ALICE, 30);
        vm.prank(ALICE);
        require(vault.setFee(30));
        (,, uint16 fee,,,,) = vault.fields();
        require(fee == 30);
    }

    function testPayableAndCustomErrors() external {
        IErrors safe = ErrorsDeploy.deploy();

        require(safe.deposit{value: 3 ether}() == 3 ether);
        require(address(safe).balance == 3 ether);
        vm.expectRevert(abi.encodeWithSelector(IErrors.Short.selector, 3 ether, 5 ether));
        safe.withdraw(5 ether);
        vm.expectRevert(abi.encodeWithSelector(IErrors.NotOwner.selector, address(this), true));
        safe.close(true);

        uint256 before = address(this).balance;
        require(safe.withdraw(1 ether) == 2 ether);
        require(address(this).balance == before + 1 ether);
        uint256[] memory xs = new uint256[](3);
        (xs[0], xs[1], xs[2]) = (2, 3, 9);
        require(safe.sum(xs, 9) == 14);
        vm.expectRevert(abi.encodeWithSelector(IErrors.Over.selector, 9, 8));
        safe.sum(xs, 8);
    }

    // The factory copies the wallet's initcode from the end of its own code.
    function testEmbeddedInitcode() external {
        IFactory factory = FactoryDeploy.deploy();

        // The wallet's address and the gas are not known here, the owner is.
        vm.expectEmit(false, true, false, false, address(factory));
        emit IFactory.Deployed(address(0), address(this), 0, 0, 0);
        address wallet = factory.deploy(7, address(this));

        require(IWallet(wallet).owner() == address(this));
        (uint256 balance, uint256 hash,, address owner) = factory.inspect(wallet);
        require(balance == 0 && bytes32(hash) == wallet.codehash && owner == address(this));
        (bool ok,) = wallet.call{value: 2 ether}("");
        require(ok);
        IWallet(wallet).pay(BOB, 2 ether);
        require(BOB.balance == 2 ether && wallet.balance == 0);
        vm.prank(ALICE);
        (ok,) = wallet.call(abi.encodeCall(IWallet.pay, (ALICE, 0)));
        require(!ok, "a stranger paid from the wallet");
        require(factory.spawn(BOB) != wallet);
    }

    // Prologue, runtime, embedded initcode, then the constructor's words.
    function testConstructorWithEmbeddedInitcode() external {
        IDeployer deployer = DeployerDeploy.deploy(ALICE, 41);

        require(deployer.operator() == ALICE);
        vm.prank(ALICE);
        (address child, uint256 count) = deployer.make(1, 99);
        require(count == 42);
        (bool ok, bytes memory word) = child.call("");
        require(ok && abi.decode(word, (uint256)) == 99);
        (ok,) = address(deployer).call(abi.encodeCall(IDeployer.make, (2, 99)));
        require(!ok, "a stranger made a child");
    }

    // The market is named by the hash that Solidity gives for the struct.
    function testStructs() external {
        IMarket market = MarketDeploy.deploy();
        IMarket.MarketParams memory params = IMarket.MarketParams(ALICE, BOB, address(3), address(4), 0.86 ether);
        bytes32 id = keccak256(abi.encode(params));

        vm.expectRevert(abi.encodeWithSelector(IMarket.NotCreated.selector, id));
        market.supply(params, 5, BOB, "");
        vm.expectEmit(address(market));
        emit IMarket.CreateMarket(id, params);
        market.createMarket(params);
        require(market.latest() == id);
        vm.expectRevert(abi.encodeWithSelector(IMarket.AlreadyCreated.selector, params));
        market.createMarket(params);

        vm.expectEmit(address(market));
        emit IMarket.Supply(id, address(this), BOB, 5);
        require(market.supply(params, 5, BOB, "") == 5 && market.supplied(id, BOB) == 5);
        params.lltv += 1;
        vm.expectRevert(abi.encodeWithSelector(IMarket.NotCreated.selector, keccak256(abi.encode(params))));
        market.supply(params, 5, BOB, "");
    }

    // A struct, words and bytes, as Morpho Blue's `supply` takes them.
    function testBytesGoOnInACallback() external {
        IMarket market = MarketDeploy.deploy();
        IMarket.MarketParams memory params = IMarket.MarketParams(ALICE, BOB, address(3), address(4), 0.86 ether);
        market.createMarket(params);
        Supplier supplier = new Supplier();
        bytes memory data = "forty bytes, more than a word can hold..";
        bytes memory call = abi.encodeCall(IMarket.supply, (params, 5, BOB, data));
        // The last byte of the padding is not zero.
        call[call.length - 1] = 0xff;

        (bool ok, bytes memory reply) = supplier.supply(market, call);

        require(ok && abi.decode(reply, (uint256)) == 5);
        require(keccak256(supplier.received()) == keccak256(abi.encodeCall(Supplier.onMorphoSupply, (5, data))));

        // The callback's own revert comes back through the market.
        (ok, reply) = supplier.supply(market, abi.encodeCall(IMarket.supply, (params, 5, BOB, "bad")));
        require(!ok && keccak256(reply) == keccak256(abi.encodeWithSignature("Error(string)", "bad")));
        require(market.supplied(keccak256(abi.encode(params)), BOB) == 5);
    }

    function testFlashLoan() external {
        IFlash lender = FlashDeploy.deploy();
        Borrower borrower = new Borrower();

        require(lender.flashLoan(address(borrower), address(borrower), 10000, "swap"));

        require(borrower.seen() == keccak256(abi.encode(address(this), "swap")));
    }

    function testReceiveFallbackAndQuery() external {
        ICalls calls = CallsDeploy.deploy();
        address answer = address(new Answer());

        (bool ok,) = address(calls).call{value: 2 ether}("");
        require(ok && address(calls).balance == 2 ether);
        require(calls.pay(BOB, 1 ether) == 1 && BOB.balance == 1 ether);
        require(calls.sum(answer, 0) == 7);
        // The fallback runs the target's code on calldata of no method here.
        calls.setTarget(answer);
        require(Answer(payable(address(calls))).value() == 7);
    }
}
