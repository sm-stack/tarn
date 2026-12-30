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
[meet](meet/README.md) has shared code in which two ways meet, and
[depths](depths/README.md) one body for copies that differ in their DUPs and
SWAPs. In [turns](turns/README.md) the head of a loop stands right before a jump
into shared code.

## What it costs

Measured with `evmrun` under Osaka, 200 optimizer runs. The runtime has 842 B,
and 1,226 B with `opt = "gas"`.

| Method | More gas | Calls of shared code | Masks computed | Helpers in the source |
| --- | --- | --- | --- | --- |
| `sync` | 44 | 1 | 1 | `accrue` |
| `setRate` | 44 | 1 | 1 | `accrue` |
| `save` | 50 | 1 | 1 | `accrue` |
| `take` | 46 | 1 | 1 | `accrue`, and the end of a revert |
| `split` | 22 | 0 | 2 | The ends of reverts |

**Limits.** The body has `accrue` up to its event. With the topic on the stack
from the start the event is too short to be shared, and each method has it in
place. In `split` all of `accrue` was laid out in another order, and stays in
place. `pay` is too short to be shared but for its revert.
