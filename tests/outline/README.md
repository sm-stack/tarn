# Code that is shared for size

Every method that moves savings begins with `accrue`, and two of them send
ether with `pay`. Inlined, the code has them once for each use. With
`opt = "size"` in [Tarn.toml](Tarn.toml) it has a subroutine in their place,
which goes back to the address that its caller pushed.
[The design](../../formal/Tarn/Tx/DESIGN.md#code-that-is-shared) says how the
checker follows it.

`make check` builds the project twice, with `--opt gas` and as Tarn.toml says,
and proves the second. [The test in revm](../../evmrun/tests/outline.rs) runs
both on the same calls and compares results, logs and storage. A method may
cost 33 gas more for each call of shared code, and 35 once for its layout.
[Negative.lean](formal/Negative.lean) changes the address a body goes back to,
a JUMPDEST, what the layout says of a body and the words that it leaves.
[meet](meet/README.md) has shared code in which two ways meet.

## What it costs

Measured with `evmrun` under Osaka, 200 optimizer runs. The runtime has 890 B,
and 1,229 B with `opt = "gas"`.

| Method | More gas | Calls of shared code | Helpers in the source |
| --- | --- | --- | --- |
| `sync` | 40 | 2 | `accrue` |
| `setRate` | 40 | 2 | `accrue` |
| `save` | 67 | 3 | `accrue`, and an end that `take` has too |
| `take` | 74 | 3 | `accrue`, and the same end |
| `split` | 41 | 2 | `accrue`, in part, and the same end |

**Limits.** One helper can become two subroutines: the event of `accrue` is a
body of its own, since `split` shares only that. So a call of `accrue` costs 40
gas and not 24. In `split` the rest of `accrue` was laid out in another order,
and stays in place. `pay` is too short to be shared but for its revert.
