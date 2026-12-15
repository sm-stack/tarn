# Stage e-1 — Osaka instructions and loop exits

A scan of 256 words costs 148 gas when the first word stops the scan,
159 when it rejects, and 26,959 when all words pass. Relocating the
15-word `compact` buffer costs 5,224 gas, down from 12,109.

## Core changes

Line counts use `git diff --numstat 4732c99` against the c-5 and z-1
merge. The four files hashed by the audit and the soundness proof are
listed separately from supporting proofs and generators.

| File under formal/Adder | Added | Removed | Change |
| --- | ---: | ---: | --- |
| Lang.lean | 8 | 2 | Leading-zero operation, arity and evaluation |
| Plain.lean | 3 | 0 | Source word function |
| Evm.lean | 31 | 0 | Five decodings and steps, byte snapshot |
| Check.lean | 13 | 3 | Word and array operand order, CLZ, explicit unsupported cases in the fallback |
| Sound.lean | 21 | 2 | Word bound, reversed comparisons, external copy step and exhaustive cases |

The EVM model proves functional results under its existing assumptions.
Gas, memory expansion and out-of-gas behavior are measured separately in
Osaka revm. `formal/Opcodes.lean` already enumerates all 256 bytes
through `decode`. The parity test compares that output with the Rust
packer, including instruction lengths.

* **GT (0x11) and SGT (0x13)** take the top word first. They compute
  unsigned `b < a` and `sltW b a` respectively. The scheduler can
  replace a terminal `SWAP1 LT` or `SWAP1 SLT` with the dual operation.
  It walks instruction boundaries to exclude PUSH data. The result and
  surviving stack stay the same, saving one byte and three gas. For
  several scalar loops, the search defers comparison savings until
  emission and replays straight turns with the chosen loop orders.
  The replay must preserve or reduce both the fixed cost at zero turns
  and the cost of each turn. This matters for short Merkle proofs.
  `cword_next` requires the two exact operands in reversed order.
  The array rule checks the index and length tags in that order on
  the corresponding side of the comparison, with its proof in Region.
* **CLZ (0x1e)** evaluates `w := x % 2^256` and returns 256 for zero
  or `255 - Nat.log2 w` otherwise. `wclz` is available from
  `Adder.Prelude`. The reader, graph, lowering, word evaluator and
  proof generator carry the unary operation. `execI_op` supplies the
  machine step and `Op.eval_lt` proves the word bound. It costs five gas.
* **EXTCODECOPY (0x3c)** consumes address, destination, offset and
  length. `extcodecopy_step` reduces the step to `copyCode` on
  `cd.chain.codeAt (addr % 2^160)`, including zero padding. The existing
  STATICCALL model uses the supplied address directly for its supported
  precompiles and pinned calls. It has no general high-bit mask and
  remains unchanged. Automatic ROM placement is outside this stage.
* **MCOPY (0x5e)** consumes destination, source and byte length. Every
  byte inside the destination interval reads from the original memory
  at the corresponding source offset. All other bytes are unchanged.
  `WordCopy.bulk_copied` and `bulk_outside` prove these properties for
  word transfers without alignment, direction or disjointness premises.

## Array and satellite proofs

Array lowering already uses `MemCopy` for snapshots and relocations.
The emitted `SWAP1 DUP3 MCOPY` leaves the destination for the next
operation. The fixed nine gas include the two stack operations.
The runner charges another three gas per started word at the copy PC.
A fill that propagates a seed from one iteration to the next still
needs its forward loop, since an atomic snapshot would read the old bytes.

`Snapshot.bulkCheck` checks the actual three instructions.
`bulk_to` composes their steps with the continuation. The buffer,
reserve and heap proofs use this transfer and preserve their ownership
and capacity checks. The array satellite stub packs its two header
words, moves the payload once and reuses the byte count for STATICCALL.
`Dense.packArray` and `Dense.stubArray` connect the payload and return
buffer to the pinned child. The generator checks the new instruction
offsets against the actual runtime.

## Loop exits

The merged reader and backend already support immediate exits for
the measured source loops. The change shortens the branch that reaches
the exit. The source still determines which state survives a break and
which bytes a failed guard reverts with. No source transformation
guesses that setting an accumulator flag means the loop can stop.

A single-use trailing `ISZERO` or equality with zero can be dropped
by exchanging the two physical successors of a leave. Two such tests
cancel for a leave or an internal requirement. The plan retains the
logical outcome. Only the continuation arm can reach the next turn.
`zeroOf_chosen` relates the shortened test to the source predicate.
`turnJump_to` applies `forkVal_to` and the appropriate continuation
through `Back`. The array generator uses the corresponding
`shortJump` proof through `branchProof`. The scalar generator also
follows these branches when constructing tamper checks.

The source in `src/project/smoke.rs` reads a count below 257, adds
words in order, breaks on zero and throws byte 0x42 on a word at
least 128. A second version uses `require! x < 128` with empty
revert data. The trace test checks the number of CALLDATALOADs and
equal gas when extending an unreachable suffix from 16 to 64 total
words. The repository has no imt fixture. The scan serves as the
rejection-sampling benchmark.

## Measurements

Tables use execution gas from Osaka revm and deployed runtime bytes.
The baseline for repository fixtures and the scan is `4732c99`.
For the scan, call selector `00000000` followed by the count and
that many 32-byte words. The full input consists of ones with a single
replacement at the one-based position shown. The runtime fell from
125 to 122 bytes. Both builds already skip the unused suffix.

| Scan input | Before | After |
| --- | ---: | ---: |
| Empty | 79 | 79 |
| All 256 pass | 29,007 | 26,959 |
| Break at 1 | 152 | 148 |
| Break at 128 | 14,503 | 13,483 |
| Break at 256 | 28,967 | 26,923 |
| Reject at 1 | 167 | 159 |
| Reject at 128 | 14,518 | 13,494 |
| Reject at 256 | 28,982 | 26,934 |

Replacing the throw with `require! x < 128` gives an empty revert
payload. This runtime shrank from 115 to 114 bytes. An empty scan
still costs 79 gas.

| Guard input | Before | After |
| --- | ---: | ---: |
| All 256 pass | 27,471 | 26,959 |
| Break at 1 | 152 | 148 |
| Break at 128 | 13,741 | 13,483 |
| Break at 256 | 27,437 | 26,923 |
| Reject at 1 | 143 | 141 |
| Reject at 128 | 13,732 | 13,476 |
| Reject at 256 | 27,428 | 26,916 |

For each row below the gas columns follow the listed lengths in order.
`compact` takes the length alone and `forkBuffer` takes
`[n, 37, 1]`. The echo test uses the harness in
`array_stub_round_trips_payload`, with scratch at byte 2,048 and a
child that returns the input after the header. The harness adds 22
bytes to each stub. The split project fills a buffer with `2 + i`
and calls a pinned child that sets word zero to five times word one.
Its proof weight limit is 100. The child remains 91 bytes.

| Runtime | Bytes before → after | Lengths | Gas before | Gas after |
| --- | ---: | --- | --- | --- |
| compact | 237 → 199 | 0 / 1 / 8 / 15 | 203 / 631 / 5,072 / 12,109 | 203 / 501 / 2,716 / 5,224 |
| forkBuffer | 237 → 199 | 0 / 1 / 8 / 31 | 323 / 555 / 2,088 / 7,133 | 300 / 472 / 1,676 / 5,640 |
| Array stub | 100 → 66 | 0 / 1 / 8 / 64 | 2,981 / 3,084 / 3,520 / 7,023 | 2,979 / 2,994 / 3,101 / 3,972 |
| Split project parent | 254 → 219 | 0 / 7 | 3,161 / 4,059 | 3,156 / 3,684 |

## Repository fixtures

All 86 checked-in runtimes were laid out again from the fixture graphs
with their regeneration flags. Of these, 67 matched byte for byte. For
the remaining 19, `evmrun diff` with `each` compared both revisions on
the fixture cost inputs. All 70,148 calls agreed, including 5,969
reverts. Gas fell for 66,694 calls and tied for 3,454. No measured
call cost more. The table uses the runner's integer mean gas. Byte
counts across all 86 runtimes fell from 33,223 to 33,111.

| Fixture | Calls | Bytes before → after | Mean gas before → after | Cheaper | Tied |
| --- | ---: | ---: | ---: | ---: | ---: |
| `examples/calldata/horner-checked` | 5,000 | 307 → 306 | 946 → 943 | 5,000 | 0 |
| `examples/calldata/sum-checked` | 5,000 | 232 → 231 | 581 → 578 | 5,000 | 0 |
| `examples/exp64/pow` | 5,512 | 6,154 → 6,148 | 4,878 → 4,861 | 5,512 | 0 |
| `examples/merkle/verify` | 5,000 | 247 → 242 | 2,194 → 2,134 | 4,889 | 111 |
| `examples/merkle/verify-checked` | 5,000 | 319 → 313 | 2,333 → 2,270 | 5,000 | 0 |
| `tests/array/compact` | 1,000 | 237 → 199 | 5,122 → 2,559 | 931 | 69 |
| `tests/array/forkBuffer` | 1,000 | 237 → 199 | 3,660 → 2,912 | 1,000 | 0 |
| `tests/array/scan-rows` | 3,123 | 223 → 222 | 463 → 458 | 1,566 | 1,557 |
| `tests/array/sort-unique` | 5,001 | 433 → 432 | 11,280 → 11,157 | 4,628 | 373 |
| `tests/control/gold-rounds` | 1,000 | 409 → 408 | 646 → 643 | 1,000 | 0 |
| `tests/control/hash-rounds` | 1,000 | 664 → 663 | 1,483 → 1,480 | 1,000 | 0 |
| `tests/control/rounds-plain` | 1,000 | 688 → 687 | 1,193 → 1,190 | 1,000 | 0 |
| `tests/do/mix-until` | 5,000 | 122 → 121 | 707 → 698 | 4,589 | 411 |
| `tests/do/pow` | 5,512 | 6,142 → 6,136 | 4,850 → 4,833 | 5,512 | 0 |
| `tests/do/rounds` | 1,000 | 688 → 687 | 1,193 → 1,190 | 1,000 | 0 |
| `tests/do/sum-checked` | 5,000 | 232 → 231 | 581 → 578 | 5,000 | 0 |
| `tests/do/sum-odd` | 5,000 | 131 → 130 | 411 → 404 | 4,589 | 411 |
| `tests/do/sum-until` | 5,000 | 116 → 115 | 314 → 308 | 4,589 | 411 |
| `tests/do/verify` | 5,000 | 64 → 63 | 2,495 → 2,435 | 4,889 | 111 |

## ML-DSA

The external v15 and v32 projects use bounded layout at 200 runs.
Replaying the winning c-5 layouts with the merge binary reproduced
both baseline runtimes byte for byte. These are execution gas figures
for the two direct manifest tests.

| Project | Bytes before → after | Seed before → after | Bad challenge before → after |
| --- | ---: | ---: | ---: |
| v15 | 10,749 → 10,744 | 1,674,408 → 1,674,393 | 1,674,731 → 1,674,716 |
| v32 | 17,680 → 17,671 | 1,138,211 → 1,138,190 | 1,138,536 → 1,138,515 |

The separate 3,163-case corpus run includes the same 579-byte bridge
on each side. Rows sum gas across the indicated cases. Each project
had 2,963 cheaper calls, 200 ties and zero increases. These results
compare Adder revisions. They do not establish how many cases beat
another verifier. In particular, a signature rejected with a false
result need not take the same path as a reverting input.

| Project | Result | Cases | Before | After | Cheaper | Tied |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| v15 | Accept | 1,123 | 2,209,605,024 | 2,209,588,179 | 1,123 | 0 |
| v15 | Reject | 2,040 | 2,408,027,287 | 2,408,003,818 | 1,840 | 200 |
| v15 | All | 3,163 | 4,617,632,311 | 4,617,591,997 | 2,963 | 200 |
| v32 | Accept | 1,123 | 1,492,563,160 | 1,492,524,754 | 1,123 | 0 |
| v32 | Reject | 2,040 | 1,625,518,400 | 1,625,464,157 | 1,840 | 200 |
| v32 | All | 3,163 | 3,118,081,560 | 3,117,988,911 | 2,963 | 200 |

## Verification

Run `make test` and `make check` for the Rust suite, Lean build,
opcode parity, checked-in proofs, tamper checks and differential tests.
The source-to-bytecode scan also runs independently with
`cargo test --release --test project rejection_scan -- --ignored`.
It builds, verifies and audits both source variants.

* The Osaka revm tests compare the signed and unsigned orders and
  leading-zero counts for zero, all ones, every single-bit word and
  256 deterministic pseudorandom words. They also check unaligned
  overlap in both directions, equal pointers, disjoint ranges, a
  zero-length move and a masked external address with short code.
* A second run on Anvil 1.7.1 with `--hardfork osaka` covered 260
  cases per comparison and CLZ, five copy cases, EXTCODECOPY and the
  scan's three outcomes. The compiled word program and scan were
  also compared to independent expected values in 260 and 256 calls
  respectively.
* The new proof dependencies are contained in `[propext, Quot.sound]`.
  The external copy step uses only `propext`. Kernel replay covered
  all 26 modified Adder modules. The scan, guard, word and pinned
  satellite projects passed `adder verify` and `adder audit`.
* Both ML-DSA builds passed verification and audit with two tamper
  checks each. Kernel replay checked 74 proof modules for v15 and
  45 for v32. The audited runtimes matched the measured bytes.
* The final release test run passed 240 Rust tests. All ten test and
  example directories passed `make check`, including opcode parity
  and the updated relocation tamper cases.
