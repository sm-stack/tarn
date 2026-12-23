// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// `tarn export --sol` writes this file, with the bytes that were proved.
import {IToken, TokenDeploy} from "../out/TokenDeploy.sol";

interface Vm {
    function prank(address) external;
    function expectEmit(address) external;
    function expectRevert(bytes calldata) external;
    function assume(bool) external pure;
}

contract TokenTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address constant ALICE = address(0xa11ce);
    address constant BOB = address(0xb0b);
    uint256 constant SUPPLY = 1_000_000e18;

    IToken token;

    function setUp() external {
        // The arguments of `construct` in Main.lean: owner and first supply.
        token = TokenDeploy.deploy(address(this), SUPPLY);
    }

    function testMetadataAndFirstSupply() external view {
        require(keccak256(bytes(token.name())) == keccak256("Benchmark Token"), "name");
        require(keccak256(bytes(token.symbol())) == keccak256("BENCH"), "symbol");
        require(token.decimals() == 18, "decimals");
        require(token.owner() == address(this), "owner");
        require(token.totalSupply() == SUPPLY && token.balanceOf(address(this)) == SUPPLY, "supply");
    }

    function testTransfer() external {
        vm.expectEmit(address(token));
        emit IToken.Transfer(address(this), ALICE, 100);

        require(token.transfer(ALICE, 100), "returns true");

        require(token.balanceOf(ALICE) == 100, "the receiver has it");
        require(token.balanceOf(address(this)) == SUPPLY - 100, "the sender does not");
    }

    function testApproveAndTransferFrom() external {
        vm.expectEmit(address(token));
        emit IToken.Approval(address(this), ALICE, 300);
        require(token.approve(ALICE, 300), "returns true");

        vm.prank(ALICE);
        require(token.transferFrom(address(this), BOB, 120), "returns true");

        require(token.allowance(address(this), ALICE) == 180, "used up in part");
        require(token.balanceOf(BOB) == 120, "the receiver has it");
    }

    function testInfiniteAllowanceStays() external {
        token.approve(ALICE, type(uint256).max);

        vm.prank(ALICE);
        token.transferFrom(address(this), BOB, 120);

        require(token.allowance(address(this), ALICE) == type(uint256).max, "infinite");
    }

    function testMint() external {
        vm.expectEmit(address(token));
        emit IToken.Transfer(address(0), BOB, 5);

        token.mint(BOB, 5);

        require(token.totalSupply() == SUPPLY + 5 && token.balanceOf(BOB) == 5, "new tokens");
    }

    /// The errors of ERC-6093, as OpenZeppelin gives them.
    function testErrors() external {
        vm.expectRevert(abi.encodeWithSelector(IToken.ERC20InsufficientBalance.selector, ALICE, 0, 1));
        vm.prank(ALICE);
        token.transfer(BOB, 1);

        vm.expectRevert(abi.encodeWithSelector(IToken.ERC20InvalidReceiver.selector, address(0)));
        token.transfer(address(0), 1);

        vm.expectRevert(abi.encodeWithSelector(IToken.ERC20InsufficientAllowance.selector, ALICE, 0, 1));
        vm.prank(ALICE);
        token.transferFrom(address(this), BOB, 1);

        vm.expectRevert(abi.encodeWithSelector(IToken.ERC20InvalidSpender.selector, address(0)));
        token.approve(address(0), 1);

        vm.expectRevert(abi.encodeWithSelector(IToken.OwnableUnauthorizedAccount.selector, ALICE));
        vm.prank(ALICE);
        token.mint(ALICE, 1);

        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x11));
        token.mint(ALICE, type(uint256).max);
    }

    function testFuzz_TransferKeepsTheSum(address to, uint256 amount) external {
        vm.assume(to != address(0) && amount <= SUPPLY);

        token.transfer(to, amount);

        uint256 mine = token.balanceOf(address(this));
        require(to == address(this) ? mine == SUPPLY : mine + token.balanceOf(to) == SUPPLY, "nothing made or lost");
        require(token.totalSupply() == SUPPLY, "nor in the supply");
    }

    function testFuzz_TransferFrom(uint256 limit, uint256 amount) external {
        token.approve(ALICE, limit);
        bool enough = amount <= limit && amount <= SUPPLY;

        vm.prank(ALICE);
        (bool ok,) = address(token).call(abi.encodeCall(token.transferFrom, (address(this), BOB, amount)));

        require(ok == enough, "exactly when both cover it");
        require(token.balanceOf(BOB) == (ok ? amount : 0), "the whole amount or nothing");
        uint256 left = ok && limit != type(uint256).max ? limit - amount : limit;
        require(token.allowance(address(this), ALICE) == left, "the allowance goes with it");
    }
}
