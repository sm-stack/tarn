# Baseline of the stateless benchmarks

What the eleven stateless projects under [benchmarks](../../benchmarks/README.md)
cost, which settings and source forms their authors had to choose by hand, and
what each choice changes. An optimizer change that removes one of them is compared
with these figures.

Measured on an M-series Mac with `LEAN_NUM_THREADS=1`, `CHECK_JOBS=1` and
`--opt-jobs 1`, one project at a time, while another build used the machine.
Every process tree was stopped at 4,096 MB. Gas is Osaka execution gas from
revm or Forge. The times are single runs.

The figures were taken at `78d51996`, those of Airbender at `db612046` with the
literal arrays of [below](#literal-arrays-below-a-branch) and `--opt-jobs 2`. At
`d8b8af5a` with that change every project of the table was built again and gave
the same bytes. Its proofs and audits were not repeated there.

## Figures

Runtimes marked "same" have the SHA-256 that
[the overview](../../benchmarks/README.md) lists.

| Project | Runtime | Digest | Gas | Reference | Build / proof / audit | Peak of the three |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Curve, 13 calls | 2,272 B | same | 35,626 | 74,150 ¹ | 13 / 22 / 91 s | 3,843 MB |
| Broadcaster, slot 2 | 3,638 B | **changed** | 191,850 | 796,502 | 119 / 56 / 108 s | 2,304 MB |
| Broadcaster, slot 5 | | | 191,431 | 777,481 | | |
| Falcon-512, KAT 16 | 4,675 B | same | 827,495 | 1,335,452 ¹ | 84 / 30 / 97 s | 2,598 MB |
| Nitro hinted, five calls | 4,017 B | same | 13,866,000 | 24,749,459 ¹ | 36 / 88 / 127 s | 3,834 MB |
| Nitro Jacobian, five calls | 4,894 B | same | **27,172,430** | 24,749,459 ¹ | 126 / 100 / 147 s | 3,721 MB |
| Lighter, GitHub key | 10,281 B | same | 354,160 | 357,074 | 40 / 174 / 205 s | 3,817 MB |
| leanXMSS-160, `key0_0` | 8,653 B | same | 14,785 | 19,635 ¹ | 23 / 1,085 / 868 s | 3,369 MB |
| ML-DSA-44, seed with adapter | 19,831 B | same | 1,122,535 | 1,217,945 | 70 / 126 / 176 s | 3,244 MB |
| leanSPHINCS-160, `key0_0` | 24,558 B | same | 79,193 | 89,958 | 75 / 981 / 832 s | 3,814 MB |
| leanSPHINCS-160, wrong checksum | | | **79,147 to 79,276** | 25,049 to 67,257 | | |
| Ziren, raw | 48,233 B in 3 | same | 9,542,016 | 10,580,055 ¹ | 578 / 612 / 439 s | 3,422 MB |
| Ziren, Mode 3 | | | 9,845,147 | 10,790,610 ¹ | | |
| Airbender v3, raw | 43,734 B in 2 | **Main changed** | 3,057,651 | 3,656,477 ² | 483 / 396 / 306 s | 3,001 MB |
| Airbender v3, wrapped | 44,324 B in 3 | | 3,219,912 | 3,656,477 | | |
| leanSPHINCS-144 | not measured | | | | [stopped](#leansphincs-144) after 28 to 32 s | over 4,096 MB |

¹ Taken from the project's README, not run again.
² The published verifier with its registry, which the raw call leaves out.

Creation code is ten bytes longer than the runtime, except for Ziren's Main
(21,806 for 21,667 bytes), which also checks its satellites.

Where Tarn costs more than its reference (bold above):

- Nitro Jacobian uses 9.8% more execution gas than Base's Solidity. It takes 516
  bytes of calldata for a call where the hinted form takes about 28,000.
- leanSPHINCS-160 does not leave early on a wrong checksum. Six such inputs cost
  11,890 to 54,227 gas more than in Solidity.
- Lighter's code is 2,208 bytes larger than solc's 8,073.

The Forge suite of Lighter could not run, because the source of the Ethereum key
could not be downloaded (HTTP 403). A test of the GitHub key alone, made for
this table, gave the figures above. Airbender passes 54 of 54 tests with its
regenerated pins, where the wrapped call costs 3,219,912 gas. The suite of Nitro
reads the output of both forms: run after the hinted build alone, its `setUp`
failed for want of `jacobian.creation.hex` (0 passed, 2 failed), and with both
built 18 of 18 pass. leanSPHINCS-144 has no output to test. All other suites
passed.

### What a helper with a name changed

`8f5273ac` changed the bytes of two projects. Built at its parent `03f7c8de` and
at the commit, for Airbender with the change
[below](#literal-arrays-below-a-branch) and nothing else:

| Project | Parent | Since | Gas |
| --- | --- | --- | ---: |
| Broadcaster, slot 2 | 3,629 B, `97030fb1` | 3,638 B, `1a182475` | 191,844 → 191,850 |
| Airbender, raw | 43,734 B, Main `99135a2a` | 43,734 B, Main `6e5763a5` | 3,056,007 → 3,057,651 |

The commit keeps a helper with parameters by its name, so that each argument is
bound once (`lowerEntry` in `Surface/Read/Transform.lean`). Before, the call was
rewritten with the helper's body and the argument copied to each use. In
Broadcaster's graph the sum `header.off + header.len` of `rootAt` stood four
times and now stands once. The meaning is the same and the new graph is what the
source says, so it is no fault of the reader. The layout that the search finds for
it is 9 bytes and 6 gas dearer. The search can compute a cheap word again
(`remat` in `src/codegen/schedule.rs`), and why that does not win the 6 gas back
was not looked into. In Airbender the graphs were not compared, so there the
mechanism is an inference.


### Literal arrays below a branch

`openQuery` of Airbender (`src/Whir.lean`) binds a literal array, `roots`, before
an `if` and reads it after. From `8f5273ac` on that did not build. The reader
put a literal where it is read only if its one use was in the same straight line
(`inlineArray` in `Surface/CoreRead.lean`). Otherwise the array became a part of
the state of the loop of zero or one turn that holds the code after the `if`, and
`arrays::flatten` refuses a literal array there.

An array of literals alone, of `Nat` or of words of 256 bits, is a table in the
code. It reserves no memory and reading it again costs nothing more, so it now
goes to each use whatever the control flow. One with a computed element is still
written once and shared. The fixture `tests/fixtures/control-arrays/numerals` and
the guards in `formal/Test/StdDoTest.lean` hold both.

One shape is still refused: a table read after a first `if` and again inside a
second one. A later step of the reader (`Surface/Read/Reify.lean`) shares the two
reads again. No benchmark has it.

### leanSPHINCS-144

One process passes the limit: `lean .tarn/Export.lean`, which `tarn build` starts
through `lake build +Export`. It reads the source into the graph, before any layout
search or proof. Logged once a second, it held 1.4 GB after 2 s, 2.0 GB after 13 s,
3.0 GB after 27 s and 4,427 MB at 32 s, when it was stopped. Lake and `tarn`
together held less than 200 MB beside it. Four earlier runs were stopped after 28
to 29 s, at 4,172 to 4,249 MB. The build, the profile, the proof and the audit all
stop at this step. Its full peak is not known here. `tarn check` runs the same
reader in `DryRun.lean`, whose peak a pull request logs, and the nightly job logs
that of the build and of the audit.

## Settings chosen by hand

| Project | Split | Frames | Cases |
| --- | --- | --- | --- |
| Curve | | | 13 bench |
| Broadcaster | | 3 | 1 bench |
| Falcon-512 | | | 1 bench |
| Nitro hinted | 16 | 16 | 5 test |
| Nitro Jacobian | 16 | 16 | 5 test |
| Lighter | | | 2 bench |
| leanXMSS-160 | | 2 | 2 bench, 33 test |
| ML-DSA-44 | 16 | `[]` | 2 bench |
| leanSPHINCS-160 | | 7 | 2 bench |
| leanSPHINCS-144 | | 5 | 2 bench |
| Ziren | 32 | 88, `split`, `max_contracts` 5 | 1 bench |
| Airbender | 32 | 47, `split`, `max_contracts` 5 | 1 bench |

"Split" is `proof_split_segments`. At the time of the figures every project but ML-DSA
also set `kernel_seconds`, from 8 to 300, and five set `max_heartbeats`. Both keys
are [gone](#the-limit-of-the-kernel). All but leanXMSS and the two leanSPHINCS had
`bounded_layout` too, which is [gone](#the-two-searches) as well. `optimizer_runs`
is 10,000 in most, 1,000 in Lighter, 1,000,000 in leanXMSS and the default 200 in
Broadcaster and Falcon. It says what a user wants, as solc's option does, and stays.

No project uses `opt`, `@[impl]`, `max_module_bytes`, `max_proof_weight` or
`refine`. Falcon's external ROM is a Make target beside its default build.

### What each one changes

Built from copies without the setting. Gas is the total of the project's own cases.
The split was not removed from Airbender. Only the copies under [Proofs of the changed builds](#proofs-of-the-changed-builds) were proved.

| Setting removed | Project | Runtime | Gas | Build |
| --- | --- | ---: | ---: | ---: |
| Split, and the limits of that time | Curve, Nitro (both), Falcon, Broadcaster, Lighter, leanXMSS, leanSPHINCS-160, ML-DSA, Ziren | same bytes | same | similar |
| The bounded search | Curve | 2,272 → 2,280 | 35,626 → 35,704 | 13 → 31 s |
| | Falcon-512 | 4,675 → 4,758 | 827,495 → 836,563 | 84 → 158 s |
| | Broadcaster | 3,638 → 3,640 | 191,850 → 191,858 | 119 → 321 s |
| | Lighter | 10,281 → 10,909 | 708,320 → 711,626 | 40 → 36 s |
| | Nitro hinted | same bytes | same | 36 → 296 s |
| | **Nitro Jacobian** | 4,894 → **4,813** | 27,172,430 → **26,954,281** | 126 → 318 s |
| | ML-DSA-44 | 19,831 → 19,442 | 2,775,135 → 2,776,927 | 70 → 203 s |
| | Ziren | no result: stopped after 77 minutes | | over 77 min |
| `inline = "never"` | Lighter, Broadcaster | same bytes | same | similar |
| | **Nitro hinted** | 4,017 → 4,796 | 13,866,000 → **12,859,968** | 36 → 75 s |
| `inline` and `frames` | **Nitro hinted** | 4,017 → 5,008 | 13,866,000 → **12,578,477** | 36 → 328 s |
| | Nitro Jacobian | fails: an equation takes over 8 s, the `kernel_seconds` of that time | | |
| | Broadcaster | fails: no layout | | |
| `frames` | ML-DSA-44 (`[]`) | same bytes | same | similar |
| | leanXMSS-160 | fails: no layout | | |
| | leanSPHINCS-160 | over 4,096 MB | | |
| `[[bench]]`, now `[[profile]]` | leanXMSS-160, which has tests | same bytes | same | similar |
| | Lighter | same bytes | same | similar |
| | Broadcaster | 3,638 → 3,638 | 191,850 → 191,862 | similar |
| | Curve | 2,272 → 2,277 | 35,626 → 35,695 | similar |
| | Falcon-512 | 4,675 → 3,534 | 827,495 → 844,741 | 84 → 61 s |
| | ML-DSA-44 | 19,831 → 19,491 | 2,775,135 → 2,820,082 | 70 → 59 s |
| | leanSPHINCS-160 | 24,558 → 24,474 | 158,469 → 159,369 | similar |

With `frames = "auto"` and no `inline`, every build costs more gas or fails:

| Project | Runtime | Gas |
| --- | ---: | ---: |
| leanXMSS-160 (`frames` alone) | 8,653 → 9,009 | 29,477 → 43,687 |
| Nitro hinted | 4,017 → 4,133 | 13,866,000 → 20,081,358 |
| Nitro Jacobian | 4,894 → 4,865 | 27,172,430 → 33,946,780 |
| Broadcaster | fails: type mismatch in the exported frame of `rootAt` | |
| Ziren | fails: the partition runs out of gas on its case | |
| leanSPHINCS-160 (`frames` alone) | over 4,096 MB | |

### Proofs of the changed builds

`tarn build --proof-only` on the copies above:

| Copy | Proof | Peak | Runtime and gas |
| --- | --- | ---: | --- |
| Nitro hinted without `inline` | proved in 82 s | 2,136 MB | 4,796 bytes, 12,859,968 |
| Nitro hinted without `inline` and `frames` | **refused**: a loop of `contract.entry` has an MSTORE that `GenArr` does not prove | | 5,008 bytes, 12,578,477 |
| Nitro Jacobian with the full search | proved in 88 s | 2,137 MB | 4,813 bytes, 26,954,281 |
| Airbender, no `store` or `stageQuery` ³ | proved in 390 s | 2,316 MB | 43,443 bytes, 3,054,527 |
| Ziren with `if` | proved in 529 s | 2,409 MB | 48,388 bytes, 9,542,444 |

³ With `roots` bound below the `if`, which gives the bytes of today's source.

None of these copies was audited or ran its Forge suite.

### Builds without `inline = "never"`

The five benchmarks that had the key do not have it any more. The optimizer then
also tries to expand a frame at some of its calls. No call was dearer without the
key, so it is gone from the manifest too: one that has it is refused, and `--fast`
alone expands no frame. Measured with the search of that time, `--opt-jobs 2` and
no cache, and compared by the
[gate over every case](testing.md#what-a-setting-is-worth):

| Project | Runtime | Gas | Deployment | Build | Peak of the build |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lighter, GitHub key | same bytes | same | same | 40 → 39 s | 1,872 → 1,872 MB |
| Broadcaster | same bytes | same | same | 89 → 82 s | 1,942 → 2,140 MB |
| Nitro hinted, five calls | 4,017 → 4,796 | 13,866,000 → **12,859,968** | 838,079 → 994,398 | 89 → 157 s | 1,909 → 2,041 MB |
| Nitro Jacobian, five calls | 4,813 → 7,562 | 26,954,281 → **23,692,207** | 997,805 → 1,549,455 | 207 → 341 s | 1,943 → 2,094 MB |
| Ziren, raw | 48,233 → 48,690 | 9,542,016 → **9,482,853** | 10,536,722 → 10,633,690 | 179 → 530 s | 2,821 → 3,750 MB |

Reading the source with its frames expanded can take more memory than a machine
has. In Nitro hinted with `frames = []` one `lean` was at 4,026 MB when a limit of
4,096 on the whole build ended it. Each such trial is now ended at 3,500 MB
([capacity.rs](../../src/project/capacity.rs)) and the build goes on without it: that
one ends with the 5,008 bytes and 12,578,477 gas of the frames as they are. The
largest that stays is one of Ziren, at 3,031 MB, and no trial of the projects above
is lost.

No call is dearer. What is lost is the time of the build and deployment gas,
which the first call of either Nitro form and the second of Ziren pay back at
the 200 gas a byte of Osaka. At the 1,530 of Glamsterdam the added bytes cost
1,191,870 gas in Nitro hinted, 4,205,970 in Jacobian and 699,210 in Ziren, which
the 6th, the 7th and the 12th call pay back. The figures for Glamsterdam are
computed from the bytes and the execution gas of Osaka, not measured. The
Forge suite of Nitro shows the same for the paths that no case covers: of its 18
tests one costs more, that of the deployment. Nitro Jacobian now uses 4.3% less
execution gas than Base's Solidity, where it used 8.9% more.

The nightly command, with `--strict-trials -j 2 --opt-jobs 2`, passes from scratch
on both projects that it builds here: Broadcaster in 150 s with a peak of 2,275 MB,
and Ziren three times, in 1,109 to 1,187 s with peaks of 3,611, 3,348 and 3,803 MB.
The highest is 197 MB below 4,000. One `lean` makes most of it, 3,023 to 3,128 MB.

| Changed project | Proof | Audit | Forge |
| --- | --- | --- | --- |
| Nitro hinted | 92 s, 1,996 MB | 141 s, 3,389 MB | 18 of 18, both forms together |
| Nitro Jacobian | 95 s, 2,002 MB | 142 s, 3,452 MB | |
| Ziren | 680 s, 2,157 MB | 429 s, 3,455 MB | 5 of 5, and the 24 calls to reject |

The Ethereum key of Lighter was not built, because its source could not be
downloaded. Both keys have one source but for the constants, so the same is
expected there and not measured.

### Other sets of frames, measured again

The same search, without `inline`, with the frames of the source's own
`@[internal]` alone (`frames = []`) or with those that `frames = "auto"` finds:

| Project | Hand-written list | `[]` | `"auto"` |
| --- | ---: | --- | --- |
| Curve | 35,626 | no list | over 4,096 MB |
| Lighter | 708,320 | no list | over 4,096 MB |
| Falcon-512 | 827,495 | no list | same bytes, it finds no frame |
| ML-DSA-44 | 2,775,135 | its list is `[]` | over 4,096 MB |
| Broadcaster | 191,850 | fails: no deployable layout | fails: `rootAt` returns a `Bytes32`, which the equation of its frame does not take |
| Nitro hinted | 12,859,968 | 12,578,477, but none of its 12 layouts has a proof ⁴ | 20,081,358 |
| Nitro Jacobian | 23,692,207 | over 4,096 MB | 33,946,780 |
| leanXMSS-160 | 29,477 | fails: a jump past PUSH2 | 43,687 |
| leanSPHINCS-160 | 158,469 | fails: `simp` runs out of steps in the reader | over 4,096 MB |
| Ziren | 9,482,853 | over 4,096 MB | fails: every layout passes the limit on its work |
| Airbender | 3,057,651 | over 4,096 MB | 3,147,708 |

⁴ Built with `inline = "never"`: expanding calls beside no list passed 4,096 MB.
[That trial is dropped now](#builds-without-inline--never). Each layout was
refused at an MSTORE of the loop of 62 turns in `precompute` (`GenArr/runF`).

Where a list exists and both sides build, `"auto"` costs more in every case: 3% on
Airbender, 56% on Nitro hinted, 43% on Nitro Jacobian and 48% on leanXMSS, where
the 23 calls with a wrong signature cost 73 gas more each. It marks the small
helpers under the loops too: 38 frames against 16 by hand in Nitro Jacobian, 6
against 2 in leanXMSS.

The memory is that of one `lean`, which reads the source into the graph, so
`--opt-jobs` does not change it. In Curve the kernel uses it up while it checks
what the reader made of the frames that were found. Which frame it is was not
looked for. leanSPHINCS-144 was not built.

So a set of frames can fail as a whole, in the reader, in the search or in every
proof, and one that competes has to be dropped as a whole then.

### The two searches

`bounded_layout` ran the bounded search in place of the full one. The table above
has what each project loses or gains without it: neither search is better
everywhere. Every build now runs [both](layout.md#the-two-searches-of-a-stateless-build)
and takes the cheapest, so no project has to choose. Of the projects above only
Nitro Jacobian has other bytes since, those of the full search: 4,813 for 26,954,281
gas, 8.9% over Base's Solidity. It [changed again](#builds-without-inline--never) without
`inline = "never"`. leanSPHINCS-144 was not built for this.

Without a cache a build takes longer. In seconds, with `--opt-jobs 2` and beside
other work:

| Project | One search | Both |
| --- | ---: | ---: |
| Curve | 3 | 11 |
| Lighter | 3 | 5 |
| ML-DSA-44 | 33 | 130 |
| Falcon-512 | 61 | 159 |
| Nitro hinted | 12 | 75 |
| Nitro Jacobian | 52 | 204 |
| Broadcaster | 92 | 262 |
| leanXMSS-160 | 16 | 24 |
| leanSPHINCS-160 | 62 | 66 |
| Ziren | 234 | 246 |
| Airbender | 463 | 442 |

Ziren and Airbender start as a bundle by their number of frames, as they did with
the key, and other searches run only where no bundle is found.

## Source written for the compiler

Found by searching the sources for attributes and for comments that give the
compiler as the reason, so one without a comment can be missing. Code that merely implements a packed algorithm (lanes, bit slicing, Horner steps)
is not listed: a Solidity author would choose it too. The numbers in the last
column are the steps [below](#what-follows-for-the-optimizer).

| Where | What was written | Why | Without it | What becomes of it |
| --- | --- | --- | --- | --- |
| Airbender `Params.lean`, `store` | A framed function for one array update, called in three places | "Mark a completed update at the boundary of a counted loop" | builds, 28 bytes and 2,809 gas less | [Gone](#airbender-without-its-two-helpers) |
| Airbender `Whir.lean`, `stageQuery` | A framed function for one update that reads the same array | the same order of a read and a write | builds, 261 bytes and 249 gas less | [Gone](#airbender-without-its-two-helpers) |
| Ziren `Whir.lean`, `rounds` | `for _ in [0:(wlt r 4)]` for `if r < 4` | "so the query header is read before the in-place updates" | builds, 83 bytes and 8,282 gas **more** | `U9e`, open: [part of the cost](#an-if-that-holds-a-loop) is gone |
| Airbender `Whir.lean`, `climb` | A masked node bound before the loop | "Materialize the masked node before the loop bound" | not tried | `U9c`: the order of bindings decides what a loop captures, so it needs a candidate for each order |
| Ziren `Air.lean`, `dot` | `count &&& 511` as a loop bound | the rewrite of `count-1-j` needs a bound | not tried | keep: it states a bound that the proof needs |
| Ziren `Extension.lean`, `Whir.lean` | `Fold.*` and `mono*`, second copies of `E4.*` | a frame of its own in each contract of the partition | not tried | `U9d`: the partition copies a leaf by itself |
| Ziren `Whir.lean`, `mono` | A loop of zero or one turn for the odd factor | shares the code after it | builds, 99 bytes and 13,144 gas **more** | `U9e`, open: [another cause](#an-if-that-holds-a-loop) |
| leanSPHINCS-160 `Main.lean`, `endpoint` | Sixteen nested continuations and an `if` chain | a switch whose cases share their tails | not tried | keep: a computed entry into an unrolled chain is the algorithm, and no step adds one |
| leanSPHINCS-160 `Main.lean`, `wotsLeaf` | Twenty `pair` bindings by hand, two chains to a frame | one frame call for two chains | not tried | `U9d`: what goes into one frame |
| ML-DSA `Keccak.lean` | Two rounds to a turn | three permutations share one loop | not tried | `U9c`: unrolling is a candidate of the search already |
| Nitro `Field384.lean` | Flat argument lists and nested pairs | what a closed frame accepts | not tried | `U9d`: frames that take structures |

"Not tried" means that no build without it was made. What becomes of those seven is
read from the source and the design, not measured.

### Airbender without its two helpers

`store` and `stageQuery` are deleted. Each update stands where it is made:

| Airbender | With both | Without |
| --- | ---: | ---: |
| Raw call | 3,057,651 | 3,054,527 |
| Wrapped call | 3,219,912 | 3,216,788 |
| Runtime, raw | 43,734 B | 43,443 B |

Built and proved in 627 s with a peak of 2,613 MB, audited in 318 s with 3,855 MB.
Of the 54 Forge tests 40 cost less, 14 the same and none more. The bridge to ArkLib
is built against the new bytes, with no change to its sources.

### An `if` that holds a loop

The reader makes an `if` that changes an array a loop of one turn at most
(`guardArms` in `Surface/ApPass.lean`). What the branch changes is the state of
that loop. The words it reads were handed over beside the state, those that
start in it too. So `dst`, `claim` and `digest` of `rounds` went in twice, and
each loop inside held both. No order of a read and a write was the cause. Now
such a word is read in the state, as an array was already.

Raw call of Ziren with the search of today, built without a proof:

| `rounds` | Gas | Runtime |
| --- | ---: | ---: |
| `for _ in [0:(wlt r 4)]`, as in the source | 9,482,853 | 48,690 B |
| `if r < 4`, before | 9,518,523 | 48,613 B |
| `if r < 4`, now | 9,491,135 | 48,773 B |

The `if` still costs 8,282 gas more, so the source keeps its loop. In
`tests/fixtures/control-arrays/carried`, a kernel of this shape, the call costs
5,202 → 5,013 gas, and 4,999 with the loop.

`mono` with an `if` costs 9,495,997 gas in 48,789 bytes. No word goes in twice
there, and why it costs more was not looked into.

## What follows for the optimizer

The nightly job builds, proves and audits Airbender, Ziren and leanSPHINCS-144
as well, and a pull request logs the peak of `tarn check` for each benchmark.

1. **Limits (`U9a`).** Done, [below](#the-limit-of-the-kernel). What is left of them is
   `proof_split_segments`, which can follow from the size of the code.
2. **Cases (`U9b`).** Done. Calls that represent the use of a contract are information that
   no analysis replaces: Falcon loses 2.1% and ML-DSA 1.6% without them. The table
   is called `[[profile]]` now. A build says so where it ranks by the tests that return
   and warns where it has neither. The ranking is the same as before.
3. **Search (`U9c`).** Done, [above](#the-two-searches). Every build ranks the full search
   and the bounded one together, each trial within a limit on its work, and the number
   of frames starts the partition of a large project. Bounded alone would keep Nitro
   Jacobian 0.8% dearer. The full search alone loses gas in five of the seven that
   finish and did not finish in Ziren. What is left is the 6 gas that a shared sum
   costs Broadcaster.
4. **Array order (`U9e`).** Done for Airbender, which lost its two workarounds and
   3,124 gas. Open for Ziren, which keeps its two loops, though it builds without
   them: an `if` costs 0.09% more in `rounds`, where it cost 0.38%, and 0.14% in
   `mono`. What is left of the first was not looked into, nor the cause of the second.
5. **Frames (`U9d`).** The hand-written lists are needed: automatic frames cost up to 56%
   more gas or fail. This is the largest gap and comes last. `inline = "never"`
   is [gone](#builds-without-inline--never) from the five benchmarks that had it.

One defect belongs to no step. Where a loop of three turns hands an array from
turn to turn and is laid out as three calls, the proof of the cheapest layout is
refused where the entry reads the array's first word (`GenArr/runF`, MLOAD). In
`tests/fixtures/control-arrays/handed` the build then takes the next one, for 922
gas and 263 bytes in place of 770 and 233. A length that the checker does not
know there is the likely reason, not a confirmed one. The same bytes are refused
without the change of literal arrays. No benchmark has this shape.

Four faults of what writes the proof are gone, three of `GenArr` and the last of the
kernel of words. None of it is trusted, the bytes were right in each, and no rule of
a checker changed:

- A guard before an array, in a bundle. The JUMPDEST where the guard lands was
  taken for the one that marks the read of a word on the stack (`invalid forwarded
  read`). `tests/fixtures/control-arrays/guarded` now gets its cheapest bundle, for
  7,156 gas over its two calls that return in place of 8,224.
- Arrays of one length in the arms of a turn. A region was given to the first array
  with none, also where that one is of another arm, or had a region that a join
  dropped since. Each array has one place in the code that reserves it, and one
  that another place reserves is now passed over.
- An array in an arm of a turn while another region is open. The join drops the
  region of that arm, and the proof still held the state with it. So the end of the
  turn closed one region too few. Lean refused the proof as an internal error
  (`E016`), or took over 4,096 MB to find that two layouts differ. The region is now
  closed at the join. `tests/fixtures/control-arrays/arms` has this fault and the one
  before it.
- A word that a turn of a counted loop leaves and no turn reads. The kernel of
  words had lost its node, so the word after the loop had no name.

With the second and the last, Nitro hinted without `inline` and `frames` has a proof:
5,008 bytes, 12,578,477 gas, 2.2% less than without `inline` alone. It was built with
`inline = "never"`, for the size and the gas of the build without: expanding calls
beside no list passed 4,096 MB. Without the key it has the same size and gas, since
[that trial is dropped](#builds-without-inline--never). It was not audited, and its
Forge suite did not run.

One shape is still out of reach, two arrays of one length in one turn. In
`tests/fixtures/control-arrays/pair` the read after the loop is refused
(`GenArr/runF`, ADD) in the two cheapest layouts, and the build takes the third:

| `pair(2, 5)` | Gas | Runtime | Proof |
| --- | ---: | ---: | --- |
| Cheapest layout | 476 | 169 B | refused |
| Second | 481 | 171 B | refused |
| Taken | **1,076** | 196 B | proved |

So the call costs 600 gas more than it has to. A test of `src/regression.rs` holds
these figures until the generator proves a cheaper one.

Each step keeps the candidate of today's settings in its search, so that no case
above gets dearer. leanSPHINCS-160 has 18 bytes left under EIP-170. A changed byte in
Airbender or Ziren also changes satellite addresses, and one in leanXMSS,
leanSPHINCS-160 or Airbender calls for their bridges to be proved again.

## The limit of the kernel

A build drops a layout when Lean's kernel does not finish one of its equations.
That was a time, so a slower machine could keep another layout. It is now a count
of the kernel's work: 200 million heartbeats for each equation (`addWithin` in
`Surface/Read/Link.lean`). No key of the manifest sets it. A source can, with
`set_option tarn.kernelHeartbeats`, and none here does.

Called directly, the kernel counts on from one check to the next in a thread, and an
equation passes or not by what was checked before it. `Lean.addDecl` starts the count
again, which was found by trial and is promised nowhere. Each equation therefore has a
thread of its own. `formal/Test/KernelLimit.lean` finds the least limit of one equation,
lets the kernel check another and finds the same limit again.

With the limit off, every project above but leanSPHINCS-144 was built and the 43
stateful ones went through `tarn check`. The least limit that an equation passes was
searched for in the projects with the largest ones:

| | Equations | Largest least limit | Time of that equation |
| --- | ---: | ---: | ---: |
| Stateless, ten projects | 2,084 | 4.75 million, Broadcaster | 2.0 to 2.3 s |
| Stateful, 43 projects | 1,924 | 10.25 million, Morpho Blue | 3.0 to 3.1 s |

None of them passed the old limits either, so the bytes did not depend on them.
200 million is about 20 times the largest. An equation made never to finish is refused
there after 39 s, with the process at 2.9 GB. A stateless build had 30 seconds by
default and a stateful source 120.

`IO.getNumHeartbeats` around the check is no measure of this count. It gave 2.7 to
5.3 times as much.

The count is the same on every machine by construction, and was not compared on a
second one. What one operation on large numbers costs is not in it, so an equation of
a few huge numbers could take long without reaching the limit. No project has one.
