# ERC-20 beside OpenZeppelin, Solmate and Solady

A token with an owner who can mint, written in Lean as
[one file of source](formal/Main.lean). It answers every call as OpenZeppelin's
ERC20 v5 does: the same return values, events, custom errors (ERC-6093) and
order of checks. The compiler proves that the bytecode computes that source,
and [Spec.lean](formal/Spec.lean) proves what the source does to balances,
allowances and the supply.

## Results

Gas of one call, before refunds, less that of the same transaction to a code
that is only STOP. A creation is the whole transaction. All four tokens have
the same constructor, owner and `mint`. The references come from solc 0.8.34
via IR. **Bold** is the lowest of a row.

### 200 optimizer runs

| Osaka | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **381,519** | 559,335 | 770,582 | 553,674 |
| transfer, new holder | **29,211** | 29,652 | 29,579 | 29,509 |
| transfer, old holder | **12,111** | 12,552 | 12,479 | 12,409 |
| approve, new | **24,195** | 24,325 | 24,305 | 24,206 |
| approve, again | **7,095** | 7,225 | 7,205 | 7,106 |
| transferFrom, new holder | **34,475** | 35,023 | 34,884 | 34,589 |
| transferFrom, old holder | **17,375** | 17,923 | 17,784 | 17,489 |
| transferFrom, infinite allowance | **14,410** | 14,792 | 14,675 | 14,537 |
| mint, new holder | **29,245** | 29,410 | 29,405 | 29,365 |
| mint, old holder | **12,145** | 12,310 | 12,305 | 12,265 |
| transfer over the balance, reverts | **2,365** | 2,736 | 2,693 | 2,644 |
| transferFrom over the allowance, reverts | **2,461** | 2,716 | 2,722 | 2,589 |
| mint by another, reverts | **225** | 389 | 403 | 403 |
| balanceOf | **2,351** | 2,537 | 2,552 | 2,529 |
| allowance | **2,453** | 2,790 | 2,848 | 2,743 |
| totalSupply | 2,314 | 2,300 | **2,292** | **2,292** |
| name | **266** | 2,675 | 2,765 | 401 |
| symbol | **288** | 2,859 | 2,986 | 611 |
| decimals | 280 | 241 | 239 | **233** |

| Glamsterdam | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **2,430,765** | 3,520,213 | 5,001,790 | 3,659,090 |
| transfer, new holder | **124,431** | 124,872 | 124,799 | 124,729 |
| transfer, old holder | **26,511** | 26,952 | 26,879 | 26,809 |
| approve, new | **112,115** | 112,245 | 112,225 | 112,126 |
| approve, again | **14,195** | 14,325 | 14,305 | 14,206 |
| transferFrom, new holder | **136,895** | 137,443 | 137,304 | 137,009 |
| transferFrom, old holder | **38,975** | 39,523 | 39,384 | 39,089 |
| transferFrom, infinite allowance | **28,810** | 29,192 | 29,075 | 28,937 |
| mint, new holder | **124,465** | 124,630 | 124,625 | 124,585 |
| mint, old holder | **26,545** | 26,710 | 26,705 | 26,665 |

Under Glamsterdam the reverts and the views cost what they do under Osaka.

### 2,000 optimizer runs

| Osaka | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **389,207** | 608,443 | 793,654 | 602,860 |
| transfer, new holder | **29,211** | 29,652 | 29,579 | 29,497 |
| transfer, old holder | **12,111** | 12,552 | 12,479 | 12,397 |
| approve, new | 24,195 | 24,325 | 24,286 | **24,194** |
| approve, again | 7,095 | 7,225 | 7,186 | **7,094** |
| transferFrom, new holder | **34,475** | 35,020 | 34,852 | 34,553 |
| transferFrom, old holder | **17,375** | 17,920 | 17,752 | 17,453 |
| transferFrom, infinite allowance | **14,410** | 14,789 | 14,643 | 14,501 |
| mint, new holder | **29,245** | 29,410 | 29,402 | 29,341 |
| mint, old holder | **12,145** | 12,310 | 12,302 | 12,241 |
| transfer over the balance, reverts | **2,365** | 2,730 | 2,708 | 2,632 |
| transferFrom over the allowance, reverts | **2,461** | 2,707 | 2,712 | 2,565 |
| mint by another, reverts | **225** | 383 | 397 | 373 |
| balanceOf | **2,351** | 2,537 | 2,552 | 2,517 |
| allowance | **2,453** | 2,778 | 2,836 | 2,719 |
| totalSupply | 2,314 | 2,300 | **2,292** | **2,292** |
| name | **260** | 2,696 | 2,765 | 392 |
| symbol | **282** | 2,880 | 2,986 | 602 |
| decimals | 280 | 241 | 239 | **233** |

| Glamsterdam | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **2,488,999** | 3,885,909 | 5,176,506 | 4,022,198 |
| transfer, new holder | **124,431** | 124,872 | 124,799 | 124,717 |
| transfer, old holder | **26,511** | 26,952 | 26,879 | 26,797 |
| approve, new | 112,115 | 112,245 | 112,206 | **112,114** |
| approve, again | 14,195 | 14,325 | 14,286 | **14,194** |
| transferFrom, new holder | **136,895** | 137,440 | 137,272 | 136,973 |
| transferFrom, old holder | **38,975** | 39,520 | 39,352 | 39,053 |
| transferFrom, infinite allowance | **28,810** | 29,189 | 29,043 | 28,901 |
| mint, new holder | **124,465** | 124,630 | 124,622 | 124,561 |
| mint, old holder | **26,545** | 26,710 | 26,702 | 26,641 |

### Bytes of the runtime

| Runs | Tarn | OpenZeppelin | Solmate | Solady |
| ---: | ---: | ---: | ---: | ---: |
| 200 | **1,292** | 1,845 | 2,800 | 2,086 |
| 2,000 | **1,330** | 2,083 | 2,914 | 2,322 |

Tarn's figure has the 32 bytes of the owner, which the constructor puts after
the code. `Tarn.toml` builds with 200 runs, and that is the runtime whose
SHA-256 digest is
`91418fa873f157b0f18bb730902c2f5bc9507668d0ac7dfcc41e0e0da4b1db67`.

### How to read them

- Storage and the log are most of a transfer, whatever compiles it. To an old
  holder under Osaka they are 11,756 gas by calculation, which leaves 355 for
  the code of Tarn, 796 for OpenZeppelin, 723 for Solmate and 653 for Solady.
- `totalSupply` and `decimals` lose, by up to 22 and 47 gas. The runtime
  compares selectors one after the other, in the order that `tx_dispatch` lists
  them, and these two are the seventh and the tenth. With 2,000 runs `approve`
  is one gas behind Solady.
- Solmate and Solady do more in their bytes: both have EIP-2612 `permit`, and
  so nonces. They also check less. Neither refuses the zero address, and
  Solmate reverts with a plain `Panic(0x11)` where the balance is too low.
- OpenZeppelin and Solmate keep the name and the symbol in storage, which
  explains `name`, `symbol` and a part of their creation.
- Solady's infinite allowance for Permit2 is switched off here, as the others
  have none and it makes `transferFrom` dearer.

## What is checked by running

- `make compare` also sends 5,000 random calls to Tarn and OpenZeppelin for
  each fork and number of runs. Status, returned bytes, logs and storage agree
  after every call. The slots where OpenZeppelin has its name and symbol are
  left out.
- `make test` runs the [Foundry tests](test/Token.t.sol) of the exported
  Solidity interface and deployment library, two of them fuzzed.

## What is proved

`tarn verify` checks these with axioms `[propext, Quot.sound]` alone:

- `Verified.bytecode`: the runtime computes `dispatch` of Main.lean, for every
  call and every state of the account.
- `Verified.encodedCall`: calldata as Solidity encodes it reaches the method
  with those arguments.
- `Created.bytecode`: the same of the constructor.

[Spec.lean](formal/Spec.lean) adds what the source means, with the same two
axioms:

| Theorem | Says |
| --- | --- |
| `transfer_result`, `transferFrom_result`, `approve_result`, `mint_result` | The exact balances, allowance, supply and event after a call that returns, that every other slot is as it was, and which error each revert carries and when |
| `moved_backed`, `spent_backed`, `approved_backed`, `minted_backed` | The supply stays the sum of the balances of all 2^160 accounts |
| `no_overflow` | Where that holds, no credit of a transfer can overflow |
| `runtime_transfer`, `runtime_transferFrom`, `runtime_approve`, `runtime_create` | The same of the deployed bytes |

What this does not cover:

- That slots of the mappings are distinct is a hypothesis, `Apart`. The
  hash is a parameter of the model and no theorem speaks of Keccak-256 itself.
- Gas, the memory limit and the depth of the stack are outside the model.
- That the token equals OpenZeppelin's is tested, as above, and not proved.
- The exported Solidity files are outside the theorems.

Two things differ from OpenZeppelin on purpose. The owner is fixed at
deployment, where `Ownable` can hand over. And each credit is a checked sum,
where OpenZeppelin argues that none can overflow.

## Reproduce

From the root run `make build lean` once, then here:

```sh
make check      # Build, theorems and Spec.lean
make test       # And the Foundry tests of the export
make compare    # The tables. Fetches the references once and needs solc 0.8.34
make audit      # And `tarn audit`: 79 pins and a fresh replay of the proofs
```

`make compare` builds the 2,000 runs first and leaves the runtime of 200 runs
in `out/`. The figures come from revm in
[token_bench.rs](../../evmrun/examples/token_bench.rs).

## License and attribution

The files of this directory have the repository's licence, MIT or Apache-2.0,
but for the one named below. The reference implementations are used only for
the comparison. No byte of them is in the Tarn token, and their sources are not
in this repository: `make fetch` downloads them at the commits below and
compares each file with [upstream.sha256](reference/upstream.sha256).

| Reference | Revision | Licence |
| --- | --- | --- |
| [OpenZeppelin Contracts](https://github.com/OpenZeppelin/openzeppelin-contracts/tree/cab19933c33c2ad1d4c7a84864a3601dddfd16f3) | v5.7.0, `cab19933` | MIT, Copyright (c) 2016-2026 Zeppelin Group Ltd |
| [Solmate](https://github.com/transmissions11/solmate/tree/89365b880c4f3c786bdd453d4b8e8fe410344a69) | `89365b88` | AGPL-3.0-only, by the SPDX line of its `ERC20.sol` |
| [Solady](https://github.com/Vectorized/solady/tree/ca783f241435e5c4662b0175a1fae58f8cf7e3c5) | v0.1.27, `ca783f24` | MIT, Copyright (c) 2022-2026 Solady |

The wrappers under [reference/src](reference/src) give all three the same
constructor and `mint`. `Solmate.sol` extends Solmate's contract and so is
AGPL-3.0-only itself. The order of checks, the errors and the storage layout of
the Tarn token follow OpenZeppelin's `ERC20.sol`. [LICENSE](LICENSE) has the
notices.
