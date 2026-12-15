# Stage c-5 — smaller EVM layouts with a return-path gas check

The inline four-loop `leaf4` loses 133 bytes. The `pow` example loses
351 bytes and saves 516 gas on `(7,11,13)`. The two returning arms of
`scaled` each execute one hash. An early failure can now cost a little
more. In the release project for `sumChecked`, sending value costs 42 gas
instead of 27, while every successful length saves 17 gas.

## Selection and scope

`emit_unit` first keeps the ordinary layout, including its variant and
loop shapes. It replays those choices for the main unit, trying a live
decrement operand where eligible and a compact layout without it where
applicable. The search counters are restored after each trial so later
candidates retain their work budget. An unsuccessful trial leaves the
current winner available.

The replay must pass `Structured::improves`, including the stack, memory,
code size, expected gas and path checks. It also requires the same turn
costs. The model charges one turn in the fixed comparison. Equal turn
costs let that comparison cover **zero turns** as well as arbitrarily
many. These checks apply to the replay of a candidate. Project portfolio
selection can compare different candidates, so the final runtime is
measured separately.

### 1. Keep the decrement operand across loops

A body priced for unlimited runs favors a three-gas `PUSH32` of all ones.
For straight main code with counted word loops, try `PUSH0 NOT` once in
the prologue. Keep that word below the loop state. A reachable copy
costs three gas with `DUPn` and the existing `ADD` consumes the copy.
A single-use calldata load that only initializes a loop can move to its
entry. The resulting reduction in stack shuffling can cover the five
gas of setup even on an empty loop. The normal stack search can reject
the trial. Functions, array counters and mains containing choices keep
their usual countdown lowering. This leaves the called form of `leaf4`
unchanged.

### 2. Jump directly to the join on a negated empty arm

A single-use `ISZERO` must be the last emitted instruction and witness
before the fork. Check the *emitted* fall-through, including cleanup,
for exactly `PUSH2 join, JUMP` and its fixup. A nominally empty region
that still pops or moves a word fails this test. Rewind the suffix and
branch on the original word to the join. The active arm falls through
without a landing pad. The plan uses a zero-step segment for the empty
arm. The path trace stays in source order and the physical jump mark
swaps sides.

| Path | Removed instructions | Gas saved |
| --- | --- | ---: |
| Empty | `ISZERO PUSH2 JUMP` | 14 |
| Active | `ISZERO JUMPDEST` | 4 |

The six bytes removed at each of 57 sites in `pow` account for 342
bytes. The paired entry check removes another nine. The older
[empty-side experiment](../design/layout.md#a-side-of-a-branch-that-holds-no-code)
needed to insert an inversion. Here the inversion is already available.

### 3. Delay an exclusive memory hash

`settled` can leave a `HashMem` in the one arm that consumes it.
The pass checks intervening operations up to the owner of **each**
enclosing arm. Other `MLoad` and `HashMem` reads may intervene. Stores,
copies, allocations, other array operations, scratch hashes, call and
loop projections block the move. The ordinary restriction on general
late ordering remains in place. The trial uses the unshared region
layout and the existing array proof rules.

The Rust test checks a read and a conflicting store. The `scoped` target
in `tests/array` also builds fresh code, traces lengths 0 and 2, requires
one `KECCAK256` and a `RETURN` on each, and compares 1,000 calls with
Solidity. The full release portfolio still emits both `PUSH1 0x20 DUP2
MUL` for the calldata offset and `PUSH1 5 SHL` for the store offset in
the loop. Sharing that intermediate would change the live stack and the
array address witnesses. No scale elimination is claimed.

### 4. Share empty reverts and combine adjacent checks

For a final, single-use zero test guarding an empty failure on the main
word path, branch on the operand to one out-of-line
`JUMPDEST PUSH0 PUSH0 REVERT`. A successful call falls through.
A short pure prefix can combine consecutive empty requirements of the
form `iszero(callvalue)` and `iszero(lt(...))`. Test the bitwise OR of
the two failure words once. The prefix admits only size, literal,
less-than and zero-test operations between the checks. Payload-bearing
failures keep their original tests. The `starter` and `routes` decoders
already contain combined predicates, so they expose no such pair.

`no_way_dearer` keeps a **zero allowance for returning paths**. It
compares matching test outcomes, counting independent leaf choices by
their worst difference. An incomplete walk rejects the alternative.
For a matching failed requirement, the allowance is 16 gas per layout
comparison only when code size or the maximum modeled return gas
strictly falls. This covers evaluating a short second test and landing
at the stub. Both source requirement identities are retained in the
trace. In the gas file, `fail` means failure on the taken edge and
`revert` means failure on fall-through. The runner checks the actual
edge and its tail cost.

## Certification

All new semantic rules live in `formal/Adder/Refine.lean`.
`negatedTest_chosen` reads a preceding operand from the checked graph
and proves the zero test reverses its choice for any word.
`reversedFork_sound` applies `forkVal_sound` to that operand with the
two continuations exchanged. It covers both empty arms and individual
jumps to the shared stub.

For a `BOTH` line, `Gen` proves the prefix with `seg_sound`.
`bothZero_sound` checks both exact operand tags, the decoded OR, push,
conditional jump and a valid destination. It uses `Nat.or_eq_zero_iff`
to supply two success facts or the first applicable failure in source
order. Both failure continuations prove the actual stub with
`revert_sound`. The generator also tests corrupted jumps, reverts and
an AND in place of OR. Array plans reject `BOTH`. Existing loop and
memory rules check the hoist and the selected hash. The resulting
`Runs` theorem concerns the outcome on every call. Gas is checked by
layout comparison and execution, separately from the semantic theorem.

Standalone scalar projects may split a proof into modules even without
external frame links. The splitter makes `den` locally irreducible.
For a compiled kernel without requirements the generator now invokes
`outcomeOf_nil` explicitly. This lets `bit-pairs` use its default split
and keeps the same `Returns` statement. The three new soundness lemmas
report exactly `[propext, Quot.sound]` under `#print axioms`. The four
trusted files (`Lang`, `Plain`, `Evm`, `Check`) are unchanged.

## Measurements against db524e5

All sizes are deployed runtime bytes. Gas is execution gas from revm
(`evmrun call` or `diff`), excluding the transaction intrinsic charge.
Columns read baseline → c-5. An unchanged pair in the project table
has identical runtime bytes. The release portfolio and the repository
fixtures have different inputs to layout selection. In particular,
the fixture for `leaf4` offers an inline alternative, and the checked
sum fixture offers a four-way unroll.

### Release projects

| Entry and probe | Bytes | Gas |
| --- | ---: | ---: |
| `Hashes.leaf4` called, (1,255,2,3,4,5) | 181 → 181 | 1,556 → 1,556 |
| `Exp64.powChecked` (7,11,13) | 4,770 → 4,419 | 6,621 → 6,105 |
| `scaled` (2,4,5) | 145 → 144 | 451 → 398 |
| `scaled` (0) | 145 → 144 | 231 → 182 |
| `sum-checked` with 13 words | 162 → 118 | 862 → 845 |
| `Math.mulDivPlain` (7,11,13) | 147 → 147 | 156 → 156 |
| `Control.bitPairs` (7) | 421 → 421 | 662 → 662 |
| Array optimization `mix` (7,11) and (0,0) | 334 → 334 | 4,420 → 4,420 |
| `starter.add` (2,3) | 42 → 42 | 84 → 84 |
| `routes.add` (2,3) | 66 → 66 | 109 → 109 |
| `routes.mul` (2,3) | 66 → 66 | 121 → 121 |
| ML-DSA v15, seed | 10,749 → 10,749 | 1,674,408 → 1,674,408 |
| ML-DSA v15, bad challenge | 10,749 → 10,749 | 1,674,731 → 1,674,731 |
| ML-DSA v32, seed | 17,680 → 17,680 | 1,138,211 → 1,138,211 |
| ML-DSA v32, bad challenge | 17,680 → 17,680 | 1,138,536 → 1,138,536 |

The two ML-DSA projects used bounded layout, 200 runs and 16 segments
per proof split. Both returned 1 on the seed and 0 on the bad challenge.
Each runtime also ran on all 3,163 corpus inputs. The per-case logs
matched byte for byte. Total gas stayed at 4,617,632,311 for v15 and
3,118,081,560 for v32.

| Ziren fixed candidate, raw project vector | Bytes | Gas |
| --- | ---: | ---: |
| `verifyRounds` | 2,213 → 2,213 | 1,591,943 → 1,591,943 |
| `verifyBinding` | 5,209 → 5,209 | 412,246 → 412,246 |

Ziren used the same exported graphs and release `__candidate` settings
on both revisions to bound memory. Both outputs matched their expected
words and both runtimes were byte-identical. These figures cover those
layouts only. Common flags were `--runs 200 --turns 8 --shapes 0 --beam 3
--moves 3 --swap 6 --again 0 --expand 0`. Rounds used `--hot 0` with
`--hot-body` 1, 5 and 7. Binding used `--hot 1 --pin 1 --simplify 0` with
`--hot-body` 0, 1 and 5.

### Coverage of returning and reverting calls

- `leaf4` and `leaf4-walk` each ran all 256 packed counts with the
  other inputs fixed to 1, 2, 3, 4 and 5. At zero the gas was 466 → 450.
  At 255 it was 1,390 → 1,374. Every count saved 16. All four turns
  still cost 77 gas apiece.
- Each of the three `pow` builds ran 1,014 inputs. The sweep used the
  Cartesian cube of 0, 1, 2, 2^64, 2^127, 2^128−1, 2^128 and 2^256−1,
  500 random 128-bit triples (Python seed 15), the table probe and
  a selector-only call. All 676 returns saved 18 to 816 gas. The
  338 failures agreed in outcome. The minimum saving comes from
  the entry checks alone, and every reversed branch saves gas either way.
- `scaled` ran lengths 0 through 9 with eight nonzero samples and
  with a zero substituted at each position, plus the table probe.
  Each build had 46 returns and 45 reverts. Skipping a hash also
  removes its per-word charge. The loop and the writes leading up to
  the choice are unchanged.
- Checked sums ran lengths 0 through 129 and malformed inputs.
  Savings on every return were 17 for the project and 22 for both
  four-way fixtures. Checked Horner saved 22 over lengths 0 through
  64. At every depth 0 through 128 the `do` Merkle fold saved one
  gas and the checked Merkle example saved 22.
- Nonzero call value exercises the first failure of the combined pair.
  With three calldata words and value 1, the project sum reverted at
  27 → 42 gas and project power at 40 → 52. Short calls to `starter`
  and `routes.add` still reverted at 59 and 105 respectively.

A separate `evmrun diff … each` comparison used 63,536 calls across
the changed fixtures, the corresponding release projects and `climb`.
It checked 5,000 random 128-bit triples plus 512 edges per power build,
the Makefile vectors for sums, Horner, Merkle paths, `scaled` and
`climb`, and 5,000 random calls per inline leaf form. All 62,244
returns and 1,292 reverts matched. None of those zero-value calls
cost more. The nonzero-value failures above were measured separately.

### Why the comparison extends beyond the samples

For the three powers I decoded both runtimes and matched each old
`ISZERO PUSH2 active JUMPI PUSH2 join JUMP JUMPDEST` against the new
`PUSH2 join JUMPI`. Each old active destination was the instruction
immediately after the unconditional jump. After accounting for the
paired entry check and its stub, all other opcodes and literals matched.
Every remaining jump mapped to the corresponding destination, including
the direct jumps to joins (196 edges in the example, 194 in `tests/do`
and 194 in the project). Thus any return gets the entry saving plus
the saving for each rewritten site it visits.

The checked calldata and Merkle fixtures change the successful decoder
prefix and retain the same loop code up to relocation. The single-loop
project sum also hoists the decrement. Its turn still costs 48 gas.
In the unchecked Merkle fold and the inline leaves, only the fixed
setup and stack moves change in price. The same memory ranges and
fixed-length hashes are used on every turn. The only remaining changed
kernel, `scaled`, has a bound of eight and checks for zero elements.
Every valid length was exercised. For each length, element values on
returning paths affect neither control flow nor memory and hash lengths.
All other measured runtimes are byte-identical.

### Changed fixture runtimes

The baseline is the versioned hex at `db524e5`. Each new fixture uses
its directory’s release `adder lean` recipe. The two tables cover all
86 runtime files. `tests/meaning` has Lean checks only. Each row is a
returning revm call with matching output. Use the listed selector and
ABI words, written here in decimal. `ones` and `zeros` are sixteen
copies of the indicated word. `0…12` is the inclusive sequence.

| Directory | Kernel | Selector | Words | Bytes | Gas |
| --- | --- | --- | --- | ---: | ---: |
| examples/calldata | `horner-checked` | `e9aa1ef4` | 7,64,13,0…12 | 321 → 307 | 1,033 → 1,011 |
|  | `sum-checked` | `0194db8e` | 32,13,0…12 | 246 → 232 | 624 → 602 |
| examples/exp64 | `pow` | `fc58222a` | 7,11,13 | 6,505 → 6,154 | 5,877 → 5,361 |
| examples/merkle | `verify-checked` | `5a9a49c7` | 96,1,1,3,2,3,4 | 333 → 319 | 673 → 651 |
| tests/array | `scaled` | `f8db3cf2` | 2,4,5 | 145 | 451 → 398 |
| tests/do | `pow` | `fc58222a` | 7,11,13 | 6,493 → 6,142 | 5,844 → 5,328 |
|  | `sum-checked` | `0194db8e` | 32,13,0…12 | 246 → 232 | 624 → 602 |
|  | `verify` | `5a9a49c7` | 96,1,1,3,2,3,4 | 96 → 64 | 455 → 454 |
| tests/hash | `leaf4-walk` | `6184460f` | 1,255,2,3,4,5 | 328 → 195 | 1,390 → 1,374 |
|  | `leaf4` | `6184460f` | 1,255,2,3,4,5 | 328 → 195 | 1,390 → 1,374 |

### Byte-identical fixture runtimes

One number in a column applies to both revisions. Byte equality covers
every path, including calls outside the measured probes. The `climb`
comparison caught a local size win that switched to a copy costing one
more gas. The selector now checks a hoisted challenger against the
current winning copy. `climb` retains its original runtime and turn price.

| Directory | Kernel | Selector | Words | Bytes | Gas |
| --- | --- | --- | --- | ---: | ---: |
| examples/calldata | `horner` | `e9aa1ef4` | 7,64,13,0…12 | 236 | 883 |
|  | `peek` | `7861d269` | ones | 25 | 61 |
|  | `sum-build` | `0194db8e` | 32,13,0…12 | 73 | 694 |
|  | `sum` | `0194db8e` | 32,13,0…12 | 159 | 460 |
| examples/math | `checked` | `1239168b` | ones | 120 | 148 |
|  | `gf128-bits` | `0d05fdbe` | ones | 2,010 | 4,531 |
|  | `gf128` | `0d05fdbe` | ones | 608 | 1,291 |
|  | `ints` | `678ef03f` | ones | 60 | 227 |
|  | `log2` | `5456bf13` | ones | 109 | 196 |
|  | `muldiv-plain` | `aa9a0912` | 7,11,13 | 147 | 148 |
|  | `muldiv` | `aa9a0912` | 7,11,13 | 147 | 148 |
|  | `words` | `72b1d380` | ones | 96 | 233 |
| examples/merkle | `pair` | `ed528d1b` | ones | 30 | 110 |
|  | `step-at` | `812a40ec` | ones | 33 | 113 |
|  | `verify-at` | `68b03208` | 128,1,1,0,3,2,3,4 | 274 | 553 |
|  | `verify` | `5a9a49c7` | 96,1,1,3,2,3,4 | 247 | 512 |
| tests/array | `batch-inv` | `b9e82f1c` | 32,3,2,3,4 | 492 | 27,356 |
|  | `buckets` | `ae307777` | 2,4,5 | 142 | 1,825 |
|  | `compact` | `4d1bade2` | ones | 237 | 631 |
|  | `digest` | `2d17d96c` | ones | 22 | 88 |
|  | `distribute` | `7625391a` | ones | 192 | 268 |
|  | `filter-pair` | `072310f6` | ones | 503 | 19,630 |
|  | `forkBuffer` | `e2756227` | ones | 237 | 555 |
|  | `layer` | `5be0e822` | 32,3,2,3,4 | 158 | 391 |
|  | `odd-totals` | `3e09a0d0` | ones | 331 | 2,981 |
|  | `pack-runs` | `f9032d85` | 32,3,2,3,4 | 192 | 1,015 |
|  | `power` | `38caf90b` | ones | 95 | 835 |
|  | `run-max` | `001b1f1c` | 32,3,2,3,4 | 172 | 763 |
|  | `scan-rows` | `006f1b78` | ones | 223 | 645 |
|  | `score` | `b445e7a1` | ones | 140 | 236 |
|  | `sha` | `2d17d96c` | ones | 55 | 302 |
|  | `shrink` | `efab6938` | ones | 85 | 272 |
|  | `snapshot` | `e9edd5ed` | ones | 127 | 348 |
|  | `sort-unique` | `54ab6f1c` | 32,3,2,3,4 | 433 | 2,007 |
|  | `tagged` | `35896b06` | ones | 69 | 264 |
|  | `tariff` | `16b51928` | ones | 52 | 93 |
|  | `two-pass` | `7268c261` | zeros | 339 | 1,343 |
|  | `window` | `d37837b6` | ones | 64 | 224 |
| tests/control | `ask-twice` | `98c4cac9` | ones | 39 | 86 |
|  | `bit-pairs` | `e801e229` | 7 | 421 | 662 |
|  | `blend-twice` | `672c1030` | ones | 113 | 196 |
|  | `gold-rounds` | `826a171b` | ones | 409 | 316 |
|  | `hash-rounds` | `49f411fd` | ones | 664 | 440 |
|  | `land-in` | `825d1b37` | ones | 97 | 577 |
|  | `land-then` | `66387b6d` | ones | 68 | 263 |
|  | `land-ways` | `53cd6516` | ones | 312 | 513 |
|  | `late-sum-called` | `60ae2e0e` | ones | 200 | 707 |
|  | `late-sum` | `60ae2e0e` | ones | 149 | 368 |
|  | `pick-apart` | `ec9ae42d` | ones | 108 | 266 |
|  | `pick-pair` | `d3e0b781` | ones | 108 | 145 |
|  | `pick-word` | `ded45d10` | ones | 28 | 48 |
|  | `rounds-plain` | `e6da9213` | ones | 688 | 412 |
|  | `side-ask` | `9d9467ce` | ones | 65 | 88 |
|  | `skip-way-plain` | `f27a368c` | ones | 73 | 61 |
|  | `tower` | `1162b845` | ones | 235 | 425 |
|  | `two-hashes` | `a590b2c6` | ones | 44 | 180 |
|  | `two-picks` | `5ed0a53f` | ones | 130 | 202 |
|  | `two-powers-plain` | `3f04c901` | ones | 172 | 244 |
|  | `two-ways-plain` | `31da2af8` | ones | 110 | 172 |
| tests/do | `first-over` | `14f9e59b` | 64,1,13,0…12 | 94 | 268 |
|  | `largest` | `e4cf3e51` | 64,1,13,0…12 | 84 | 1,026 |
|  | `mix-until` | `f95d0e98` | 64,1,13,0…12 | 122 | 129 |
|  | `rounds` | `e6da9213` | ones | 688 | 412 |
|  | `sum-odd` | `9f192c29` | 64,1,13,0…12 | 131 | 124 |
|  | `sum-until` | `98817720` | 64,1,13,0…12 | 116 | 124 |
|  | `verify-at` | `68b03208` | 128,1,1,0,3,2,3,4 | 103 | 485 |
| tests/hash | `chain3` | `e0ec66a8` | ones | 52 | 224 |
|  | `climb` | `fa08470a` | ones | 172 | 348 |
|  | `climb8` | `92d3d58d` | ones | 530 | 1,432 |
|  | `hops` | `72e8c175` | ones | 263 | 643 |
|  | `leaf4-called` | `6184460f` | 1,255,2,3,4,5 | 181 | 1,556 |
| tests/straight | `mix` | `9cba0885` | ones | 797 | 915 |
|  | `sixteen-build` | `667999ac` | ones | 773 | 974 |
|  | `sixteen-loop` | `667999ac` | ones | 611 | 1,708 |
|  | `sixteen` | `667999ac` | ones | 773 | 974 |
|  | `wide` | `0c992426` | ones | 781 | 2,064 |

## Verification

`make test` passed 229 Rust tests. `make check` also passed opcode
parity, the Lean build, all six test directories and all four examples.
The new `scaled` trace assertions ran against freshly built bytecode.
All ten changed fixture proof modules passed `leanchecker`.

`adder verify` and `adder audit` passed for the nine small release
projects in the table, both ML-DSA versions and both fixed Ziren
candidates. Each audit reported `[propext, Quot.sound]`, successful
tamper checks and successful kernel replay. For Ziren the exported
graph was also compared byte for byte with the one used for measurement.

The three opt-in Rust integration tests ran separately with
`cargo test --release --test project` and `--ignored`, one at a time.
`cold_boundaries`, `projects` and `large_project` all passed. The
34-stage case split a 73,457-byte monolith into Main and three
satellites, verified and audited the bundle, and passed the Forge
deployment test.
