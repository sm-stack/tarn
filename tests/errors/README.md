# Custom errors

| Method | Error | Where it stands |
| --- | --- | --- |
| `close` | `NotOwner(address,bool)` | the `else` of an `if` |
| `deposit` | `Closed()` | a condition, with no argument |
| `withdraw` | `Closed()`, `Short(uint256,uint256)`, `Refused(address,uint256)` | two conditions in turn, and after a call that failed |
| `sum` | `Over(uint256,uint256)` | inside a turn of a loop |
| `range` | `Short(uint256,uint256)`, twice | between guards that revert with no data |
| `withdrawPlain` | none | `withdraw` with no data in any revert, to compare |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does, so a call that fails reverts with exactly
the bytes of the first error in source order. That the four bytes are the
selector of the name is not in the theorem: Lean computes it in `error!`, and
`tarn audit` computes it again from the signature.

What an error costs, in gas of the whole transaction, measured by
`evmrun/tests/errors.rs` on Osaka. The table finds each of the two methods by
its third test, so none of the difference is the dispatcher's:

| Call | With errors | With no data |
| --- | ---: | ---: |
| `withdraw` that succeeds | 35,401 | 35,402 |
| `withdraw` of too much | 25,678 | 25,649 |

[Negative.lean](formal/Negative.lean) has the changed codes and the changed
sources that the checker refuses.
