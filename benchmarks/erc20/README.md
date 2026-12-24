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
the same constructor, owner and `mint`. **Bold** is the lowest of a row. Under
Glamsterdam the reverts and the views cost what they do under Osaka, and its
tables leave them out.

The references come from solc 0.8.34 via IR, with the same number of optimizer
runs and without metadata: `cbor_metadata = false` and `bytecode_hash = "none"`
in [reference/foundry.toml](reference/foundry.toml). By default solc puts 54
bytes of it after the code, which Tarn has nothing like, so the sizes and the
creations here compare code with code.

### 200 optimizer runs

| Osaka | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **381,519** | 547,678 | 758,925 | 542,017 |
| transfer, new holder | **29,211** | 29,652 | 29,579 | 29,509 |
| transfer, old holder | **12,111** | 12,552 | 12,479 | 12,409 |
| transfer, whole balance | **12,111** | 12,552 | 12,479 | 12,409 |
| approve, new | **24,195** | 24,325 | 24,305 | 24,206 |
| approve, again | **7,095** | 7,225 | 7,205 | 7,106 |
| transferFrom, new holder | **34,475** | 35,023 | 34,884 | 34,589 |
| transferFrom, old holder | **17,375** | 17,923 | 17,784 | 17,489 |
| transferFrom, over the allowance, reverts | **2,461** | 2,716 | 2,722 | 2,589 |
| approve, infinite | **7,095** | 7,225 | 7,205 | 7,106 |
| transferFrom, infinite | **14,410** | 14,792 | 14,675 | 14,537 |
| transfer, over the balance, reverts | **2,365** | 2,736 | 2,693 | 2,644 |
| mint, new holder | **29,245** | 29,410 | 29,405 | 29,365 |
| mint, old holder | **12,145** | 12,310 | 12,305 | 12,265 |
| mint, not the owner, reverts | **225** | 389 | 403 | 403 |
| balanceOf | **2,351** | 2,537 | 2,552 | 2,529 |
| allowance | **2,453** | 2,790 | 2,848 | 2,743 |
| totalSupply | 2,314 | 2,300 | **2,292** | **2,292** |
| name | **266** | 2,675 | 2,765 | 401 |
| symbol | **288** | 2,859 | 2,986 | 611 |
| decimals | 280 | 241 | 239 | **233** |

| Glamsterdam | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **2,430,765** | 3,436,724 | 4,918,301 | 3,575,601 |
| transfer, new holder | **124,431** | 124,872 | 124,799 | 124,729 |
| transfer, old holder | **26,511** | 26,952 | 26,879 | 26,809 |
| transfer, whole balance | **26,511** | 26,952 | 26,879 | 26,809 |
| approve, new | **112,115** | 112,245 | 112,225 | 112,126 |
| approve, again | **14,195** | 14,325 | 14,305 | 14,206 |
| transferFrom, new holder | **136,895** | 137,443 | 137,304 | 137,009 |
| transferFrom, old holder | **38,975** | 39,523 | 39,384 | 39,089 |
| approve, infinite | **14,195** | 14,325 | 14,305 | 14,206 |
| transferFrom, infinite | **28,810** | 29,192 | 29,075 | 28,937 |
| mint, new holder | **124,465** | 124,630 | 124,625 | 124,585 |
| mint, old holder | **26,545** | 26,710 | 26,705 | 26,665 |

### 2000 optimizer runs

| Osaka | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **389,207** | 596,786 | 781,999 | 591,203 |
| transfer, new holder | **29,211** | 29,652 | 29,579 | 29,497 |
| transfer, old holder | **12,111** | 12,552 | 12,479 | 12,397 |
| transfer, whole balance | **12,111** | 12,552 | 12,479 | 12,397 |
| approve, new | 24,195 | 24,325 | 24,286 | **24,194** |
| approve, again | 7,095 | 7,225 | 7,186 | **7,094** |
| transferFrom, new holder | **34,475** | 35,020 | 34,852 | 34,553 |
| transferFrom, old holder | **17,375** | 17,920 | 17,752 | 17,453 |
| transferFrom, over the allowance, reverts | **2,461** | 2,707 | 2,712 | 2,565 |
| approve, infinite | 7,095 | 7,225 | 7,186 | **7,094** |
| transferFrom, infinite | **14,410** | 14,789 | 14,643 | 14,501 |
| transfer, over the balance, reverts | **2,365** | 2,730 | 2,708 | 2,632 |
| mint, new holder | **29,245** | 29,410 | 29,402 | 29,341 |
| mint, old holder | **12,145** | 12,310 | 12,302 | 12,241 |
| mint, not the owner, reverts | **225** | 383 | 397 | 373 |
| balanceOf | **2,351** | 2,537 | 2,552 | 2,517 |
| allowance | **2,453** | 2,778 | 2,836 | 2,719 |
| totalSupply | 2,314 | 2,300 | **2,292** | **2,292** |
| name | **260** | 2,696 | 2,765 | 392 |
| symbol | **282** | 2,880 | 2,986 | 602 |
| decimals | 280 | 241 | 239 | **233** |

| Glamsterdam | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| creation transaction | **2,488,999** | 3,802,420 | 5,093,019 | 3,938,709 |
| transfer, new holder | **124,431** | 124,872 | 124,799 | 124,717 |
| transfer, old holder | **26,511** | 26,952 | 26,879 | 26,797 |
| transfer, whole balance | **26,511** | 26,952 | 26,879 | 26,797 |
| approve, new | 112,115 | 112,245 | 112,206 | **112,114** |
| approve, again | 14,195 | 14,325 | 14,286 | **14,194** |
| transferFrom, new holder | **136,895** | 137,440 | 137,272 | 136,973 |
| transferFrom, old holder | **38,975** | 39,520 | 39,352 | 39,053 |
| approve, infinite | 14,195 | 14,325 | 14,286 | **14,194** |
| transferFrom, infinite | **28,810** | 29,189 | 29,043 | 28,901 |
| mint, new holder | **124,465** | 124,630 | 124,622 | 124,561 |
| mint, old holder | **26,545** | 26,710 | 26,702 | 26,641 |

### Bytes of the runtime

| Runs | Tarn | OpenZeppelin | Solmate | Solady |
| --- | ---: | ---: | ---: | ---: |
| 200 | **1,292** | 1,791 | 2,746 | 2,032 |
| 2000 | **1,330** | 2,029 | 2,860 | 2,268 |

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
- `make check` runs the [Foundry tests](test/Token.t.sol) of the exported
  Solidity interface and deployment library, two of them fuzzed. The
  repository's `make check` includes it.

## What is proved

`tarn build` checks these with axioms `[propext, Quot.sound]` alone:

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
| `moved_backed`, `spent_backed`, `approved_backed`, `minted_backed` | One for each method that writes: if the supply is the sum of the balances of a list of accounts before a call of it that returns, it is so after. The list is any finite one with distinct slots that holds everyone the call names |
| `no_overflow` | Where that holds of a list with both accounts of a transfer, its credit cannot overflow |
| `runtime_transfer`, `runtime_transferFrom`, `runtime_approve`, `runtime_create` | The same of the deployed bytes |

What this does not cover:

- Conservation of the supply is proved method by method, as above. No single
  theorem says it of every call of `dispatch`, or of a sequence of calls.
- That slots of the mappings are distinct is a hypothesis, about the accounts
  of the list (`ApartOn`) and the one allowance that a call uses (`Off`). It is
  not made of all 2^160 addresses, for which it is almost surely false. An
  example in Spec.lean meets all of it with a small hash. The hash is a
  parameter of the model and no theorem speaks of Keccak-256 itself.
- Of a balance outside the list, the theorems say that its slot is as it was if
  it is none of those written, and not that the supply counts it.
- Gas, the memory limit and the depth of the stack are outside the model.
- That the token equals OpenZeppelin's is tested, as above, and not proved.
- The exported Solidity files are outside the theorems.

Two things differ from OpenZeppelin on purpose. The owner is fixed at
deployment, where `Ownable` can hand over. And each credit is a checked sum,
where OpenZeppelin argues that none can overflow.

## Reproduce

From the root run `make build lean` once, then here:

```sh
make check      # Build, theorems, Spec.lean and the Foundry tests of the export
make compare    # The tables, compared with this page. Fetches the references once
make audit      # And `tarn audit`: 80 pins and a fresh replay of the proofs
```

`make compare` builds the 2,000 runs first and leaves the runtime of 200 runs
in `out/`. The figures come from revm in
[token_bench.rs](../../evmrun/examples/token_bench.rs).

## License and attribution

All tracked files of this directory have the repository's licence, MIT or
Apache-2.0. The reference implementations are used only for
the comparison. No byte of them is in the Tarn token, and their sources are not
in this repository: `make fetch` downloads them at the commits below and
compares each file with [upstream.sha256](reference/upstream.sha256).

| Reference | Revision | Licence |
| --- | --- | --- |
| [OpenZeppelin Contracts](https://github.com/OpenZeppelin/openzeppelin-contracts/tree/cab19933c33c2ad1d4c7a84864a3601dddfd16f3) | v5.7.0, `cab19933` | MIT, Copyright (c) 2016-2026 Zeppelin Group Ltd |
| [Solmate](https://github.com/transmissions11/solmate/tree/89365b880c4f3c786bdd453d4b8e8fe410344a69) | `89365b88` | AGPL-3.0-only, by the SPDX line of its `ERC20.sol` |
| [Solady](https://github.com/Vectorized/solady/tree/ca783f241435e5c4662b0175a1fae58f8cf7e3c5) | v0.1.27, `ca783f24` | MIT, Copyright (c) 2022-2026 Solady |

The wrappers under [reference/src](reference/src) give all three the same
constructor and `mint`. The one for Solmate, `reference/src/Solmate.sol`, extends
its contract and so is AGPL-3.0-only. It is not tracked: `make fetch` writes it
beside the downloads, for the comparison of gas alone. The order of checks, the errors and the storage layout of
the Tarn token follow OpenZeppelin's `ERC20.sol`. [LICENSE](LICENSE) has the
notices.
