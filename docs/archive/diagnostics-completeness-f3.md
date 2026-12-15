# Stage f-3 reader diagnostics and array choices

## Checking an edit

Run `adder check` beside `Adder.toml`. It elaborates the same project entry
and ABI wrapper as a build. It runs `plain_kernel` through reification and
`Prog.checked` or `Ap.checked`, including the reader's array scheduling.
The reader stops before the final source equation and compiled kernel.
There is no second implementation of the subset in Rust.

Lake caches an independent `.adder/DryRun.lean` module and its source map.
A check leaves existing build outputs alone and emits no graph, bytecode,
layout search or artifact proofs. A cold library build, user-written Lean
commands and the reader's counted-loop rewrites can still take time.
A successful check makes no guarantee about source equation proofs,
memory layout, stack depth, gas or verification. Run `adder build`,
`adder verify` and `adder audit` to check the deployed bytes.

These are single wall-clock samples in milliseconds with the formal
library built, using Lean 4.33.0 and two Lean threads. The first run
rebuilt the consumer module. The next used its Lake cache. The timer
includes opening the project.

| Consumer | First | Unchanged repeat |
| --- | ---: | ---: |
| starter | 808.53 | 159.44 |
| mix | 926.42 | 159.23 |
| routes | 925.70 | 159.07 |
| modified arrays | 920.12 | 161.13 |

Checks for all five f-2 consumers took 0.97–1.07 s each.

## Where a refusal points

The reader tracks source declarations through unfolding, keeps the
origin of a returned head and saves the call path with deferred Nat
bindings. It uses the innermost available declaration selection range
and attaches a syntax reference in the current file. Imported helpers
use their module path under `src/`. The driver maps the embedded entry
back to `src/Main.lean`. Lines start at 1 and Lean columns start at 0.

For example, the integration test calls a helper through an intermediate
definition. The diagnostic begins with the following two lines (abridged).

```text
adder: While reading contract → middle → broken at src/Field.lean:3:4
src/Field.lean:4:4 in broken (`x + 1`): the reader cannot read `x + 1` in contract …
```

`PreludeSpans` records syntax for diagnostics independently of acceptance.
For `+`, `-` and `*` the driver requires a unique matching operator in
scope. It matches rejected allocations and loops by occurrence in the
entry or retained helper, following inlined calls. The allocation example
points at `src/Main.lean:6:11` and suggests `require! n < 4096` before
`zeros n`. Occurrence matching can be imprecise after macro expansion
or rewriting. Erased syntax and ambiguous arithmetic can leave only a
declaration location. Errors from Lean itself, generated proof tactics
or other commands can retain Lean's own locations.

## Choosing arrays

```lean
import Adder.Prelude
open Adder.Prelude

def contract (cd : Call) : May (List Word) := do
  let a := (zeros 3).set! 2 (argWord cd 2)
  let b := (zeros 2).set! 0 (arg1 cd)
  let c := if arg0 cd != 0 then a else b
  let d := c.set! 1 55
  return [d.size, d[0]!, d[1]!, d[2]!]
```

The reader uses its existing array join for a pure conditional binding.
The source equation distributes the continuation over the choice.
The backend keeps the in-place conditional store and snapshot paths.
For a general choice it selects the word count, reserves a fresh header
and payload, then selects the source with the same test and copies
exactly `32 * count` bytes with `MCOPY`. Both inputs can be computed.
The reserved payload is zeroed before the copy, an extra cost.

The lowered graph appends a zero, the join length and an allocation as
witnesses, preserving source node numbers. `GenArr` schedules that
allocation at the join. `ArrayJoin.lean` checks the instruction trace,
test and both source regions, the length bound and the destination
capacity and ordering. Its copy rule uses the existing bulk memory
lemmas to prove the resulting contents and preservation outside the
destination. The selected address is internal to the copy. The trusted
`Lang`, `Plain`, `Evm` and `Check` modules are unchanged.

Both sources must be live and have a supported memory representation.
The existing region bound of fewer than 2³² words still applies.
Read-only ROM tables, aliasing and loops remain subject to their
existing layout and scheduling constraints.

## Osaka measurements

Execution gas excludes transaction overhead. The selector is
`00000000`. The two columns use arguments `[0,33,44]` and `[1,33,44]`.
For the example above the results are `[2,33,55,0]` and `[3,0,55,44]`.
The short read at index 2 returns zero.

| Consumer and layout | Runtime bytes | Flag 0 | Flag 1 |
| --- | ---: | ---: | ---: |
| Example above, optimized (200 runs) | 175 | 518 | 527 |
| Example above, fast | 198 | 588 | 597 |
| Both updates inline, optimized | 176 | 519 | 528 |
| Fresh zeros of lengths 3 and 2, fast | 180 | 540 | 549 |
| Fresh zeros of lengths 3 and 0, fast | 178 | 508 | 535 |
| Both updates inline at length 3, fast | 199 | 606 | 606 |
| Both updates from one length-3 base, fast | 195 | 594 | 594 |
| Dynamic counts masked with 7, fast, extra arguments 3 and 2 | 228 | 679 | 688 |

`reader_check_and_array_join` executes the optimized runtime directly
in Osaka revm and checks both outputs, gas and size. Its SHA-256 was
`7916bd730e2be9e4788dc2ca91de8a3ea14c3e73c65bc0c8044e6ebdd059dc04`.
`adder test --fuzz 64` compares the fast layout to Lean. Seed
`0xadd3202612345678` gave 64 successes at 588 / 596 / 597 gas
(minimum / mean / maximum). The optimized artifact passed both tamper
checks and kernel replay. Supplying `0xfe` to audit failed the byte
comparison. The artifact and the three exported array rules depend
only on `[propext, Quot.sound]`. The source distribution lemma has
no dependencies on axioms.

## Regression checks

All 231 gas records from `make check` matched the pre-change logs.
Replaying the optimizer commands on the existing fixture graphs in a
scratch directory reproduced all 86 checked-in `.hex` files and all
86 `.gas` files byte for byte.
The checked-in optimization project retained its runtime hash, 333 bytes
and 8,834 gas across two calls. The five f-2 projects retained their
optimized hashes and per-case gas. Their revm totals were 2,219 (turns),
255 (branch), 1,032 (views), 265 (packed) and 265 (manual).

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make test
make check
cargo test --release --test project reader_check_and_array_join -- --ignored --nocapture
cargo test --release --test project frontend_control_cursor -- --ignored --nocapture
(cd formal && for m in ArrayJoin GenArr Read PreludeSpans ReadTest; do lake env leanchecker Adder.$m || exit 1; done)
```
