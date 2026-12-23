// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;

import {IErc20, Erc20Deploy} from "../out/src/Erc20Deploy.sol";
import {IErrors, ErrorsDeploy} from "../out/src/ErrorsDeploy.sol";
import {ICalls, CallsDeploy} from "../out/src/CallsDeploy.sol";
import {IVault, VaultDeploy} from "../out/src/VaultDeploy.sol";

interface Vm {
    function prank(address sender) external;
    function deal(address who, uint256 value) external;
    function expectEmit(address emitter) external;
    function expectRevert(bytes calldata data) external;
}

contract Answer {
    function value() external pure returns (uint256) {
        return 7;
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
