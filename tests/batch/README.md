# Batch transfer: two arrays and a loop that carries a sum

[Main.lean](formal/Main.lean) pays `amounts[i]` to `to[i]` for every `i` and
takes the sum from the caller at the end. The fixture exists for the decoder
of dynamic arrays and for the rule of a loop whose turns pass a word on.
Deploy `out/Creation.hex` followed by two ABI words, `owner` and `amount`.

## What is proved

`Verified.bytecode` in [Statements](formal/Statements.lean) states that the
685-byte runtime behaves as `dispatch` for every call and storage, whatever
the arrays hold and however long they are. `Created.bytecode` covers the
creation frame. [Spec](formal/Spec.lean) derives `batch_result`: a batch that
returned had two arrays of one length, returned the sum of the amounts
without a wrap, and wrote the caller's balance less that sum last.

A batch that fails in a later turn leaves nothing, since a revert has no
state in the model. Conservation of the sum of balances is **not** proved. Gas is not
in the model either: a long enough batch runs out of it.

## Differences from solc

- An array must lie past the head at a multiple of 32. solc's decoder takes
  any offset inside the calldata.
- `to.item i` past the end reverts with empty data, Solidity with
  `Panic(0x32)`. Here the equal lengths make that side unreachable.

## Checks

```sh
make -C tests/batch check audit   # offline
make -C tests/batch osaka         # needs forge and an installed solc 0.8.34
```

[Negative](formal/Negative.lean) sends the back edge elsewhere, keeps a word
of the last turn, changes the step, the bound and the start, and gives the
checker a wrong state at the head. Each is refused. The
[runner](../../evmrun/examples/tokens.rs) sends 1,561 calls to revm Osaka
with 0, 1, 2, 5, 20 and 100 items by hand and 0 to 6 at random. Failures in
the last turn and at the debit follow turns that stored. After each call it
compares the output, the logs and the whole storage with a model.

Mean receipt gas of the successful calls, both at 2,000 runs. The runtime is
larger than solc's.

| Case | Calls | Tarn | solc | Difference |
| --- | ---: | ---: | ---: | ---: |
| 0 items | 210 | 24,489 | 24,516 | −27 |
| 1 item | 191 | 32,656 | 32,724 | −68 |
| 4 items | 118 | 48,402 | 48,593 | −191 |
| 20 items | 1 | 99,193 | 100,040 | −847 |
| 100 items | 1 | 329,029 | 333,156 | −4,127 |
| `balanceOf` | 5 | 23,687 | 23,761 | −74 |
| `totalSupply` | 2 | 23,250 | 23,319 | −69 |
| Runtime bytes | | 685 | 667 | +18 |
| Init code bytes | | 814 | 848 | −34 |
