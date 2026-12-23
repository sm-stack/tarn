// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// `tarn export --sol` writes this file, with the bytes that were proved.
import {IVault, VaultDeploy} from "../out/VaultDeploy.sol";
import {Token, MuteToken, RefusingToken, CallingToken} from "./Tokens.sol";

interface Vm {
    function prank(address) external;
    function expectEmit(address) external;
    function expectRevert(bytes calldata) external;
    function assume(bool) external pure;
}

contract VaultTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address constant ALICE = address(0xa11ce);
    address constant BOB = address(0xb0b);
    uint256 constant CAP = 1e24;

    Token token;
    IVault vault;

    function setUp() external {
        token = new Token();
        // The arguments of `construct` in Main.lean: asset, owner and cap.
        vault = open(address(token));
    }

    function open(address asset) internal returns (IVault v) {
        v = VaultDeploy.deploy(asset, address(this), CAP);
        fund(Token(asset), address(this), v);
        fund(Token(asset), ALICE, v);
        fund(Token(asset), BOB, v);
    }

    function fund(Token asset, address who, IVault v) internal {
        asset.mint(who, 1e30);
        vm.prank(who);
        asset.approve(address(v), type(uint256).max);
    }

    function deposit(address who, uint256 assets) internal returns (uint256) {
        vm.prank(who);
        return vault.deposit(assets, who);
    }

    function redeem(address who, uint256 shares) internal returns (uint256) {
        vm.prank(who);
        return vault.redeem(shares, who);
    }

    function testDeployment() external view {
        require(vault.asset() == address(token), "asset");
        require(vault.owner() == address(this), "owner");
        require(vault.cap() == CAP, "cap");
        require(!vault.paused(), "deposits are open");
    }

    function testDeposit() external {
        vm.expectEmit(address(vault));
        emit IVault.Deposit(ALICE, BOB, 100, 100_000);

        vm.prank(ALICE);
        uint256 shares = vault.deposit(100, BOB);

        require(shares == 100_000, "a thousand shares for each unit at first");
        require(vault.sharesOf(BOB) == shares, "the receiver has them");
        require(vault.totalShares() == shares, "and nobody else has any");
        require(vault.totalAssets() == 100, "the vault counts the assets");
        require(token.balanceOf(address(vault)) == 100, "and has them");
    }

    function testRewardGoesToThoseInside() external {
        deposit(ALICE, 3000);
        deposit(BOB, 1000);

        vault.distribute(400);

        uint256 alice = redeem(ALICE, vault.sharesOf(ALICE));
        uint256 bob = redeem(BOB, vault.sharesOf(BOB));
        require(alice == 3299 && bob == 1100, "three parts and one, rounded down");
        require(vault.totalAssets() == 1, "what rounding left stays in the vault");
    }

    /// The first depositor cannot make a share so dear that the next deposit
    /// rounds to nothing: tokens sent to the vault do not count.
    function testDonationDoesNotMoveThePrice() external {
        deposit(ALICE, 1);

        vm.prank(ALICE);
        token.transfer(address(vault), 1e24);

        uint256 shares = deposit(BOB, 1e18);
        require(redeem(BOB, shares) == 1e18, "all of it comes back");
    }

    function testHolderLeavesWhilePaused() external {
        uint256 shares = deposit(ALICE, 500);
        vault.setPaused(true);
        vault.setCap(0);

        require(redeem(ALICE, shares) == 500, "neither setting holds them back");

        vm.expectRevert(abi.encodeWithSelector(IVault.DepositsPaused.selector));
        deposit(ALICE, 500);
    }

    function testErrors() external {
        deposit(ALICE, 500);

        vm.expectRevert(abi.encodeWithSelector(IVault.NotEnoughShares.selector, 500_000, 500_001));
        redeem(ALICE, 500_001);

        vm.expectRevert(abi.encodeWithSelector(IVault.OverCap.selector, CAP + 1, CAP));
        deposit(ALICE, CAP - 499);

        vm.expectRevert(abi.encodeWithSelector(IVault.ZeroAmount.selector));
        deposit(ALICE, 0);

        vm.expectRevert(abi.encodeWithSelector(IVault.NotOwner.selector, ALICE));
        vm.prank(ALICE);
        vault.setPaused(true);
    }

    /// A token without return values, as USDT is.
    function testTokenWithoutReplies() external {
        vault = open(address(new MuteToken()));

        uint256 shares = deposit(ALICE, 700);

        require(redeem(ALICE, shares) == 700, "no reply is taken as a yes");
    }

    function testRefusalUndoesTheDeposit() external {
        RefusingToken refusing = new RefusingToken();
        vault = open(address(refusing));

        vm.expectRevert(abi.encodeWithSelector(IVault.TransferFailed.selector, address(refusing)));
        deposit(ALICE, 700);

        require(vault.totalShares() == 0, "no shares without payment");
    }

    /// The token calls `redeem` of the vault in the middle of a redemption.
    function testReentrancy() external {
        CallingToken calling = new CallingToken();
        vault = open(address(calling));
        vm.prank(ALICE);
        uint256 shares = vault.deposit(700, address(calling));
        calling.arm(vault, shares / 2);

        vm.prank(address(calling));
        uint256 assets = vault.redeem(shares / 2, BOB);

        require(calling.refused(), "the inner call reverts with ReentrantCall");
        require(assets == 350 && vault.sharesOf(address(calling)) == shares / 2, "only the outer one counts");
    }

    /// Fuzzed: nobody gains by going in and out, and the others do not lose.
    function testFuzz_RoundTrip(uint96 first, uint96 reward, uint96 second) external {
        vm.assume(first > 0 && uint256(first) + reward + second <= CAP);
        deposit(ALICE, first);
        vault.distribute(reward);
        uint256 before = vault.totalAssets();
        vm.assume(uint256(second) * (vault.totalShares() + 1000) >= vault.totalAssets() + 1);

        uint256 shares = deposit(BOB, second);
        // A share can be worth less than one unit, which cannot be paid out.
        vm.assume(shares * (vault.totalAssets() + 1) >= vault.totalShares() + 1000);
        uint256 back = redeem(BOB, shares);

        require(back <= second, "no gain");
        require(vault.totalAssets() >= before, "no loss for those inside");
        require(token.balanceOf(address(vault)) == vault.totalAssets(), "every unit is there");
    }
}
