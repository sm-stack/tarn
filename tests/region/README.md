# A region for size

Every method that moves a pool brings it up to date first: `accrue` reads the
time, and where it has gone on it adds the interest, writes three slots and
logs. With `opt = "size"` in [Tarn.toml](Tarn.toml) and nothing else said, the
build finds that the four methods share those steps and lays them out once.
Each method pushes its own return address, and enters them with 1, 2 or 5 words
of its own below on the stack.
[The design](../../formal/Tarn/Tx/DESIGN.md#regions-in-a-project) says how the
checker follows it: the region is checked once for each of the three depths.

`make check` builds the project twice, with `--opt gas` and as Tarn.toml says,
and proves the second. [The test in revm](../../evmrun/tests/region.rs) runs
both on the same calls under Osaka and Glamsterdam, compares results, logs and
storage, and finds one TIMESTAMP in the small code, from which one JUMP goes on
to four places. [Negative.lean](formal/Negative.lean) changes the code, the
arguments and the depth of a call, a step of the region, the nodes that two
entries have in common, and has a method read a word of the region afterwards.
[Mutants.lean](Mutants.lean) changes what the generator says of the region, one
field at a time, and names the reason for which each is refused. [pay](pay) has
four methods that call an address after the region, which is masked again there.
One sends bytes on, whose length was tested before the region. Its
[Mutants.lean](pay/Mutants.lean) changes what the witness says of both.
[many](many) has 15 methods, so the build finds each by halves of the selectors.
Four of them, which are not beside each other in that order, enter a region that
itself calls a contract. The build also checks that `zeros` fills its buffer
with one `CODECOPY` in the caller.
[bytes](bytes) has two methods more, which write bytes of any length. No region
goes into their buffers, and the one that the other methods share is kept. With a
weight on `extSloads` the build asks for it first, and
[Mutants.lean](bytes/Mutants.lean) changes what a method writes in that entry.

[loop](loop) has a method that sums words in a loop and then enters the region
with the sum. An entry with a loop has a region only over its limit of bytes, so
the Makefile builds this one under 500 B, where no other build of it fits, and
[Mutants.lean](loop/Mutants.lean) changes the loop of the entry. [Parts.lean](loop/Parts.lean)
has the entry with the region checked in parts, as a large one is, and another state
at each cut refused.
The test in revm runs that code beside the build for gas, 496 B and 638 B, with no
element, one, two and seven. Every method pays for the region: `spread` 26 to 30
gas however many turns it takes, `take` 40 to 46, and `sync` and `save` 45 to 49.

The test in revm also builds for gas over limits made up there. Under 700 B
only the build with the region fits, and is taken. With a million runs under
1,100 B the one without fits too and costs less, and the region is left out.

## What it costs

Measured with `evmrun`, 200 optimizer runs. The runtime has 544 B, 1,034 B with
`opt = "gas"`, and 877 B with the shared code of
[tests/outline](../outline/README.md) alone.

| Method | Osaka, time has gone on | More | Osaka, it has not | More | Glamsterdam, gone on | More |
| --- | --- | --- | --- | --- | --- | --- |
| `sync` | 71,627 | 38 | 23,528 | 40 | 241,567 | 38 |
| `save` | 80,064 | 96 | 33,965 | 51 | 264,404 | 96 |
| `take` | 80,102 | 104 | 34,003 | 52 | 264,442 | 104 |
| `setCap` | 79,721 | 48 | 26,022 | 46 | 264,061 | 48 |

Every path pays more: the call itself, words that a method computes again after
the region, and masks computed in place of a PUSH.
