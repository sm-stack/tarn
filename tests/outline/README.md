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
cost 33 gas more for each call of shared code, and 35 once for its layout. A
mask such as 2^128 - 1 is computed in 6 bytes, and the PUSH takes 17: 11 gas
more each time, which the test counts with the rest.
[Negative.lean](formal/Negative.lean) changes the address a body goes back to,
a JUMPDEST, what the layout says of a body and the words that it leaves.
[meet](meet/README.md) has shared code in which two ways meet.

## What it costs

Measured with `evmrun` under Osaka, 200 optimizer runs. The runtime has 868 B,
and 1,229 B with `opt = "gas"`.

| Method | More gas | Calls of shared code | Masks computed | Helpers in the source |
| --- | --- | --- | --- | --- |
| `sync` | 51 | 2 | 1 | `accrue` |
| `setRate` | 51 | 2 | 1 | `accrue` |
| `save` | 78 | 3 | 1 | `accrue`, and an end that `take` has too |
| `take` | 85 | 3 | 1 | `accrue`, and the same end |
| `split` | 63 | 2 | 2 | `accrue`, in part, and the same end |

**Limits.** One helper can become two subroutines: the event of `accrue` is a
body of its own, since `split` shares only that. So a call of `accrue` costs 40
gas and not 24, and 11 for the mask in it. In `split` the rest of `accrue` was
laid out in another order, and stays in place. `pay` is too short to be shared
but for its revert.
