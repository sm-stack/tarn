# Packed fields and immutable words

[Main.lean](formal/Main.lean) is a contract whose first slot holds four
fields and whose third holds two, with two immutable words that its
constructor writes after the runtime. Nothing of value moves. The fixture
exists for the masks, the code suffix and the rules that check them.

| Slot | Fields, from the low end |
| ---: | --- |
| 0 | `owner` address, `paused` bool, `fee` uint16, `nonce` uint64, one byte unused |
| 1 | `total` uint256 |
| 2 | `low` uint128, `high` uint128 |

Deploy `out/Creation.hex` followed by four ABI words, `admin`, `owner`, `cap`
and `paused`. The account then holds the 776-byte runtime and the words
`admin` and `cap`. The manifest says `immutables = 2`.

## What is proved

`Verified.bytecode` in [Statements](formal/Statements.lean) states for any 64
bytes `data` that the runtime followed by `data` behaves as `dispatch`, **if
the account's code is exactly that**. `Created.bytecode` covers the creation
frame for any argument bytes. [Spec](formal/Spec.lean) derives

- for each setter, its own field is replaced, the neighbours in the slot and
  every other slot are unchanged,
- `deposit_result`, the state after a deposit, which writes both shared words,
- `runtime_create`, the creation frame returns the runtime and the two words,
- `runtime_setFee` and `runtime_refused`, a runtime deployed from those bytes
  lets the admin of the constructor change the fee and refuses anybody else.

The chain installing what the creation frame returned, gas, DELEGATECALL to
the runtime and sequences of calls are not covered. `deposit_result` is about
the source method. The dispatcher in front of it is in `Verified.bytecode`.

## Checks

```sh
make -C tests/vault check audit   # offline
make -C tests/vault osaka         # needs forge and an installed solc 0.8.34
```

[Negative](formal/Negative.lean) replaces one instruction at a time and
requires the checker to refuse. The [runner](../../evmrun/examples/vault.rs)
creates three accounts in revm Osaka, compares each installed code with the
runtime and its words, and sends 5,001 calls. After each it compares the
output, the logs and the whole storage with a model that writes bytes of a
slot. Most calls start from slots preloaded with all bits set, so a lost
neighbour or a cleared unused byte shows. It also runs twelve changed codes
and requires each to differ from the model.

`osaka` sends the same calls to [Reference.sol](Reference.sol) and requires
the same outputs, logs and storage. It compares every field of the
[lock](storage.lock.json) with solc's `storageLayout`. The flag is only ever
0 or 1 there: for any other byte solc reads true and Tarn false.

Mean receipt gas of the successful calls, both at 2,000 runs. A shared word
that is read again with no write between is loaded once. `deposit` writes both
halves of slot 2 with one SSTORE, though a check of the 128-bit width stands
between them in the source. `setOwner` still costs 3 gas more than solc's.

| Method | Calls | Tarn | solc | Difference |
| --- | ---: | ---: | ---: | ---: |
| `admin` | 24 | 21,185 | 21,360 | −175 |
| `cap` | 24 | 21,195 | 21,291 | −96 |
| `deposit` | 275 | 37,603 | 37,731 | −128 |
| `fields` | 96 | 27,658 | 27,742 | −84 |
| `setFee` | 853 | 27,889 | 27,938 | −49 |
| `setOwner` | 845 | 26,670 | 26,667 | +3 |
| `setPaused` | 902 | 24,751 | 24,759 | −8 |
