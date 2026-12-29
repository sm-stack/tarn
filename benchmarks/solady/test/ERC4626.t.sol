// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {TokenCalls} from "./TokenCalls.sol";

/// A token to put into the vault. It answers `transfer` and `transferFrom` as its
/// mode says, may call the vault back in the middle of one, and may say another
/// balance than it has.
contract Asset {
    mapping(address => uint256) public balances;
    uint256 public mode;
    uint256 public lie;
    address private again;
    bytes private then_;

    event Moved(address from, address to, uint256 amount, address by);

    function give(address to, uint256 amount) external {
        balances[to] += amount;
    }

    function set(uint256 mode_, uint256 lie_) external {
        (mode, lie) = (mode_, lie_);
    }

    function callBack(address to, bytes calldata next) external {
        (again, then_) = (to, next);
    }

    function balanceOf(address who) external view returns (uint256) {
        if (mode == 9) revert("no answer");
        if (mode == 10) {
            assembly {
                mstore(0, 5)
                return(0, 31)
            }
        }
        if (mode == 11) {
            assembly {
                mstore(0, 5)
                return(0, 96)
            }
        }
        return lie != 0 ? lie : balances[who];
    }

    function transfer(address to, uint256 amount) external {
        move(msg.sender, to, amount);
    }

    function transferFrom(address from, address to, uint256 amount) external {
        move(from, to, amount);
    }

    function move(address from, address to, uint256 amount) private {
        if (then_.length != 0) {
            bytes memory next = then_;
            delete then_;
            Caller(again).go(msg.sender, next);
        }
        require(balances[from] >= amount, "too much");
        balances[from] -= amount;
        balances[to] += amount;
        emit Moved(from, to, amount, msg.sender);
        uint256 m = mode;
        assembly {
            mstore(0, 1)
            switch m
            case 1 { return(0, 0) }
            case 2 { mstore(0, 0) return(0, 32) }
            case 3 { mstore(0, 2) return(0, 32) }
            case 4 { return(0, 31) }
            case 5 { return(0, 64) }
            case 6 { revert(0, 0) }
            case 7 { revert(0, 32) }
            default { return(0, 32) }
        }
    }
}

/// Calls the vault for itself, where the asset asks it to.
contract Caller {
    function go(address vault, bytes calldata input) external {
        (bool ok, bytes memory out) = vault.call(input);
        if (!ok) {
            assembly {
                revert(add(out, 32), mload(out))
            }
        }
    }
}

/// erc4626/ beside ERC4626 of Solady.
contract ERC4626Test is TokenCalls {
    string constant DEPOSIT = "deposit(uint256,address)";
    string constant MINT = "mint(uint256,address)";
    string constant WITHDRAW = "withdraw(uint256,address,address)";
    string constant REDEEM = "redeem(uint256,address,address)";

    Asset asset;
    Caller caller;

    /// 1,000 shares of ALICE for as many assets.
    function setUp() public {
        asset = new Asset();
        caller = new Caller();
        installCreated("erc4626", "Vaulted", abi.encode(asset));
        vm.warp(1_800_000_000);
        address[5] memory all = [ALICE, BOB, CAROL, PERMIT2, address(caller)];
        for (uint256 i = 0; i < 5; i++) {
            asset.give(all[i], 1e6);
        }
        fund(ALICE, 1000);
    }

    function fund(address who, uint256 amount) internal override {
        (bool ok,) = same(who, MINT, abi.encode(amount, who));
        require(ok, "mint");
    }

    function metadata() internal pure override returns (string memory, string memory) {
        return ("Vault Token", "vTKN");
    }

    function beside() internal view override returns (bytes32) {
        if (address(asset).code.length == 0) return 0;
        return keccak256(
            abi.encode(
                asset.balances(HERE), asset.balances(ALICE), asset.balances(BOB), asset.balances(CAROL),
                asset.balances(PERMIT2), asset.balances(address(caller))
            )
        );
    }

    function change(address who, address to, uint256 amount, bool up) internal override {
        // The price is not one: somebody gives the vault assets now and then.
        if (amount % 5 == 0) asset.give(HERE, amount % 97);
        if (up) same(who, amount % 2 == 0 ? DEPOSIT : MINT, abi.encode(amount, to));
        else same(who, amount % 2 == 0 ? WITHDRAW : REDEEM, abi.encode(amount, to, amount % 3 == 0 ? to : who));
        requireBacked();
    }

    function requireBacked() private {
        // What all shares are worth is there.
        uint256 supply = word("totalSupply()", "");
        require(word("convertToAssets(uint256)", abi.encode(supply)) <= asset.balances(HERE), "backed");
    }

    function testVault() public {
        require(word("asset()", "") == uint160(address(asset)), "asset");
        require(word("totalAssets()", "") == 1000 && word("totalSupply()", "") == 1000, "funded");
        gives(BOB, DEPOSIT, abi.encode(100, CAROL), abi.encode(100));
        asset.give(HERE, 1101);
        // Each share is worth two assets now, but for the virtual one.
        gives(BOB, "convertToShares(uint256)", abi.encode(10), abi.encode(5));
        gives(BOB, "previewDeposit(uint256)", abi.encode(11), abi.encode(5));
        gives(BOB, "previewWithdraw(uint256)", abi.encode(11), abi.encode(6));
        gives(BOB, "convertToAssets(uint256)", abi.encode(5), abi.encode(10));
        gives(BOB, "previewMint(uint256)", abi.encode(5), abi.encode(10));
        gives(BOB, "previewRedeem(uint256)", abi.encode(5), abi.encode(10));
        gives(BOB, MINT, abi.encode(5, BOB), abi.encode(10));
        gives(BOB, WITHDRAW, abi.encode(9, BOB, BOB), abi.encode(5));
        fails(BOB, WITHDRAW, abi.encode(1, BOB, BOB), "WithdrawMoreThanMax()");
        fails(BOB, REDEEM, abi.encode(1, BOB, BOB), "RedeemMoreThanMax()");
        gives(CAROL, REDEEM, abi.encode(100, BOB, CAROL), abi.encode(200));
        require(word("maxWithdraw(address)", abi.encode(ALICE)) == 2000, "but for the virtual share");
        require(word("maxRedeem(address)", abi.encode(ALICE)) == 1000, "shares");
        require(word("maxDeposit(address)", abi.encode(ALICE)) == MAX, "no limit");
        require(word("maxMint(address)", abi.encode(ALICE)) == MAX, "no limit");
        requireBacked();
    }

    function testAllowances() public {
        fails(BOB, REDEEM, abi.encode(5, BOB, ALICE), "InsufficientAllowance()");
        fails(BOB, WITHDRAW, abi.encode(5, BOB, ALICE), "InsufficientAllowance()");
        gives(ALICE, "approve(address,uint256)", abi.encode(BOB, 7), abi.encode(true));
        gives(BOB, REDEEM, abi.encode(5, BOB, ALICE), abi.encode(5));
        require(allowance(ALICE, BOB) == 2, "spent");
        fails(BOB, WITHDRAW, abi.encode(3, BOB, ALICE), "InsufficientAllowance()");
        gives(ALICE, "approve(address,uint256)", abi.encode(BOB, MAX), abi.encode(true));
        gives(BOB, WITHDRAW, abi.encode(3, BOB, ALICE), abi.encode(3));
        require(allowance(ALICE, BOB) == MAX, "infinite");
        gives(PERMIT2, REDEEM, abi.encode(5, BOB, ALICE), abi.encode(5));
        gives(ALICE, REDEEM, abi.encode(5, BOB, ALICE), abi.encode(5));
    }

    /// The first depositor cannot take the next one's assets by a gift to the
    /// vault: the virtual share and asset leave the attacker with a loss.
    function testInflation() public {
        gives(ALICE, REDEEM, abi.encode(1000, ALICE, ALICE), abi.encode(1000));
        gives(BOB, DEPOSIT, abi.encode(1, BOB), abi.encode(1));
        asset.give(HERE, 10_000);
        gives(CAROL, DEPOSIT, abi.encode(10_000, CAROL), abi.encode(1));
        (, bytes memory out) = same(BOB, REDEEM, abi.encode(1, BOB, BOB));
        require(abi.decode(out, (uint256)) < 10_001, "a loss");
    }

    function testOddAssets() public {
        string[4] memory methods = [DEPOSIT, MINT, WITHDRAW, REDEEM];
        for (uint256 mode = 0; mode < 12; mode++) {
            asset.set(mode, 0);
            for (uint256 i = 0; i < 4; i++) {
                bytes memory args = i < 2 ? abi.encode(5, BOB) : abi.encode(5, BOB, ALICE);
                bool takes = mode < 2 || mode == 5 || mode == 8;
                if (mode < 9) {
                    if (takes) require(ended(ALICE, methods[i], args), "takes it");
                    else fails(ALICE, methods[i], args, i < 2 ? "TransferFromFailed()" : "TransferFailed()");
                } else {
                    same(ALICE, methods[i], args);
                }
            }
            same(ALICE, "totalAssets()", "");
            same(ALICE, "convertToShares(uint256)", abi.encode(1e20));
            same(ALICE, "convertToAssets(uint256)", abi.encode(1e20));
        }
        // More than anybody has.
        asset.set(0, 0);
        fails(ALICE, DEPOSIT, abi.encode(1e7, BOB), "TransferFromFailed()");
        // No code where the asset was.
        vm.etch(address(asset), "");
        fails(ALICE, DEPOSIT, abi.encode(5, BOB), "TransferFromFailed()");
        require(word("totalAssets()", "") == 0, "no answer");
    }

    function ended(address who, string memory method, bytes memory args) private returns (bool ok) {
        (ok,) = same(who, method, args);
    }

    /// The asset calls back before it moves anything.
    function testReentrancy() public {
        string[4] memory methods = [DEPOSIT, MINT, WITHDRAW, REDEEM];
        address c = address(caller);
        fund(c, 100);
        for (uint256 i = 0; i < 4; i++) {
            for (uint256 j = 0; j < 5; j++) {
                asset.callBack(
                    c,
                    j == 4
                        ? data("transfer(address,uint256)", abi.encode(BOB, 3))
                        : data(methods[j], j < 2 ? abi.encode(7, BOB) : abi.encode(7, BOB, c))
                );
                require(
                    ended(ALICE, methods[i], i < 2 ? abi.encode(9, BOB) : abi.encode(9, BOB, ALICE)), "goes through"
                );
                requireBacked();
            }
        }
        // Not the shares of another one.
        asset.callBack(c, data(REDEEM, abi.encode(7, c, ALICE)));
        fails(ALICE, DEPOSIT, abi.encode(9, BOB), "TransferFromFailed()");
    }

    /// Any supply and any assets, so also products of more than 256 bits.
    function testFuzz_Prices(uint256 supply, uint256 held, uint256 amount) public {
        (supply, held, amount) = (sized(supply), sized(held), sized(amount));
        vm.store(HERE, bytes32(uint256(0x05345cdf77eb68f44c)), bytes32(supply));
        vm.store(HERE, keccak256(abi.encodePacked(ALICE, uint64(0), uint32(0x87a211a2))), bytes32(supply));
        asset.set(0, held);
        string[6] memory views = [
            "convertToShares(uint256)", "convertToAssets(uint256)", "previewDeposit(uint256)", "previewMint(uint256)",
            "previewWithdraw(uint256)", "previewRedeem(uint256)"
        ];
        for (uint256 i = 0; i < 6; i++) {
            same(BOB, views[i], abi.encode(amount));
        }
        same(BOB, "maxWithdraw(address)", abi.encode(ALICE));
        same(BOB, "maxRedeem(address)", abi.encode(ALICE));
        asset.give(HERE, 1e30);
        asset.give(BOB, amount % 1e30);
        same(BOB, amount % 2 == 0 ? DEPOSIT : MINT, abi.encode(amount, CAROL));
        same(ALICE, amount % 2 == 0 ? WITHDRAW : REDEEM, abi.encode(amount, CAROL, ALICE));
        same(ALICE, WITHDRAW, abi.encode(amount % 1e30, CAROL, ALICE));
    }

    /// Out of the vault never comes more than went in.
    function testFuzz_RoundTrip(uint96 supply, uint96 gift, uint96 amount, bool exact) public {
        asset.give(ALICE, supply);
        same(ALICE, DEPOSIT, abi.encode(supply, ALICE));
        asset.give(HERE, gift);
        asset.give(BOB, type(uint128).max);
        uint256 before = asset.balances(BOB);
        (bool ok, bytes memory out) = same(BOB, exact ? MINT : DEPOSIT, abi.encode(amount, BOB));
        if (!ok) return;
        uint256 shares = exact ? amount : abi.decode(out, (uint256));
        (ok,) = same(BOB, REDEEM, abi.encode(shares, BOB, BOB));
        require(ok && asset.balances(BOB) <= before, "no gain");
        requireBacked();
    }

    function testMalformedVault() public {
        malformed(ALICE, DEPOSIT, abi.encode(5, BOB));
        malformed(ALICE, MINT, abi.encode(5, BOB));
        malformed(ALICE, WITHDRAW, abi.encode(5, BOB, ALICE));
        malformed(ALICE, REDEEM, abi.encode(5, BOB, ALICE));
        string[6] memory views = [
            "convertToShares(uint256)", "convertToAssets(uint256)", "previewDeposit(uint256)", "previewMint(uint256)",
            "previewWithdraw(uint256)", "previewRedeem(uint256)"
        ];
        for (uint256 i = 0; i < 6; i++) {
            malformed(ALICE, views[i], abi.encode(5));
        }
        malformed(ALICE, "asset()", "");
        malformed(ALICE, "totalAssets()", "");
        malformed(ALICE, "maxDeposit(address)", abi.encode(ALICE));
        malformed(ALICE, "maxMint(address)", abi.encode(ALICE));
        malformed(ALICE, "maxWithdraw(address)", abi.encode(ALICE));
        malformed(ALICE, "maxRedeem(address)", abi.encode(ALICE));
        uint256 high = 1 << 160;
        same(ALICE, DEPOSIT, abi.encode(5, high));
        same(ALICE, REDEEM, abi.encode(5, high, ALICE));
        same(ALICE, REDEEM, abi.encode(5, BOB, high | uint160(ALICE)));
        same(ALICE, "maxDeposit(address)", abi.encode(high));
        same(ALICE, "maxRedeem(address)", abi.encode(high));
        sameCall(ALICE, 0, "no calldata", "");
    }

    function testGas() public {
        tokenGas();
        asset.give(HERE, 333);
        row("deposit", BOB, 0, data(DEPOSIT, abi.encode(500, CAROL)));
        row("mint", BOB, 0, data(MINT, abi.encode(500, CAROL)));
        row("withdraw", ALICE, 0, data(WITHDRAW, abi.encode(50, BOB, ALICE)));
        row("redeem", ALICE, 0, data(REDEEM, abi.encode(50, BOB, ALICE)));
        row("redeem, too much, reverts", ALICE, 0, data(REDEEM, abi.encode(5000, BOB, ALICE)));
        same(ALICE, "approve(address,uint256)", abi.encode(CAROL, 500));
        row("withdraw for another", CAROL, 0, data(WITHDRAW, abi.encode(50, BOB, ALICE)));
        row("redeem for another", CAROL, 0, data(REDEEM, abi.encode(50, BOB, ALICE)));
        row("redeem for another, no allowance, reverts", BOB, 0, data(REDEEM, abi.encode(50, BOB, ALICE)));
        row("asset", BOB, 0, data("asset()", ""));
        row("totalAssets", BOB, 0, data("totalAssets()", ""));
        row("convertToShares", BOB, 0, data("convertToShares(uint256)", abi.encode(500)));
        row("convertToAssets", BOB, 0, data("convertToAssets(uint256)", abi.encode(500)));
        row("previewDeposit", BOB, 0, data("previewDeposit(uint256)", abi.encode(500)));
        row("previewMint", BOB, 0, data("previewMint(uint256)", abi.encode(500)));
        row("previewWithdraw", BOB, 0, data("previewWithdraw(uint256)", abi.encode(500)));
        row("previewRedeem", BOB, 0, data("previewRedeem(uint256)", abi.encode(500)));
        row("maxDeposit", BOB, 0, data("maxDeposit(address)", abi.encode(ALICE)));
        row("maxMint", BOB, 0, data("maxMint(address)", abi.encode(ALICE)));
        row("maxWithdraw", BOB, 0, data("maxWithdraw(address)", abi.encode(ALICE)));
        row("maxRedeem", BOB, 0, data("maxRedeem(address)", abi.encode(ALICE)));
        // A product of more than 256 bits.
        asset.set(0, 1 << 200);
        row("convertToAssets, 512 bits", BOB, 0, data("convertToAssets(uint256)", abi.encode(uint256(1) << 60)));
    }
}
