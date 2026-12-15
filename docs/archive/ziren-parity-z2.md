# Stage z-2 · Ziren arithmetic and WHIR folding

**The two changes together cost 45,966 more gas than c-7** on both
transports. Raw execution rose 0.40%. The raw bundle grew by 708 bytes
and cost 154,759 more gas to deploy. Keep c-7 as the lower-cost baseline
for this fixture.

The experiment used the shipping compiler on `2729dee`, the same manifest
and the same CompactShrink proof. Only the verifier's extension arithmetic
and WHIR source changed. Automatic placement ran again, so the result
includes the new layout and does not isolate either algorithm.

## Fresh Osaka measurements

| Build | Raw execution | Raw transaction | Mode 3 execution | Mode 3 transaction | Raw / mode 3 deploy |
|---|---:|---:|---:|---:|---:|
| z-1 | 13,304,747 | 16,499,971 | 13,648,337 | 16,504,557 | 9,744,896 / 10,031,769 |
| c-6 | 12,279,635 | 15,474,859 | 12,623,225 | 15,479,445 | 10,241,192 / 10,528,065 |
| c-7 | 11,598,892 | 14,794,116 | 11,942,482 | 14,798,702 | 11,175,925 / 11,462,798 |
| **z-2** | **11,644,858** | **14,840,082** | **11,988,448** | **14,844,668** | **11,330,684 / 11,617,557** |
| OPSuccinct | 10,580,055 | 13,775,279 | 10,790,610 | 13,646,830 | 144,547,894 / 144,547,894 |
| f-2c | 10,042,314 | 13,237,538 | 10,260,778 | 13,116,998 | 23,569,414 / 23,569,414 |

| Execution gas | Compute | Copies | Control | Memory | Calls | Hash |
|---|---:|---:|---:|---:|---:|---:|
| Raw | 4,040,173 | 6,380,069 | 673,649 | 325,347 | 5,900 | 219,720 |
| Mode 3 | 4,092,228 | 6,619,901 | 718,607 | 329,492 | 8,500 | 219,720 |
| Change from c-7, either mode | −31,414 | +51,626 | +6,362 | +19,392 | 0 | 0 |

Each build ran on a separate Anvil 1.7.1 node. The [JSON record](../../benchmarks/ziren/baselines/osaka-z2.json)
uses the top level for z-2, `zero` for mode 3, `stock` for OPSuccinct and
`manual` for f-2c. Osaka revm reproduced all twelve execution totals after
subtracting 21,000 and calldata from receipt gas. All five comparison
builds matched the [c-7 record](../../benchmarks/ziren/baselines/osaka-c7.json). Rebuilding
c-7 from `42242e0` reproduced all three published runtime hashes.

The planner inlined 24 caller/callee pairs and rescheduled 16 hot frames.
A simplified trial ran in 11,588,524 gas but failed Lean's layout check
at rewrite 161/18. The compiler selected the 11,644,858-gas layout.
The 50,428-byte object became Main (23,956 B) and two satellites
(9,087 and 18,848 B). Main retains 620 bytes of EIP-170 headroom.
Mode 3 adds a 1,072-byte decoder, one call and 286,873 deployment gas.

In the profiles, exclusive gas for `query` and the new `matrix`, `unpackPair`
and `foldRow` helpers totaled 634,633, down 149,393 from c-7's `query`.
Across the same 6,864 out-of-line `E4.mul` and `Fold.mul` calls, each
entry rose from 314 to 327 gas, adding 89,232. Inlining and scheduling
also changed other functions. The opcode totals show why the compute
saving did not reduce the overall cost.

## Why the arithmetic agrees

[Extension.lean (`src/Extension.lean`)](ziren-sources.md#monolith) shares the three-`MULMOD`
product across the verifier. Write each packed operand as two coefficients
in base `B = 2^128`. Even after adding the even and odd parts, each
coefficient is below `2p < 2^32` for `p = 0x7f000001`. The full product
can reach **320 bits**. For operands `u₀ + B u₁` and `v₀ + B v₁`,
`MULMOD` modulo `B² − 3` gives

```text
(u₀v₀ + 3u₁v₁) + B (u₀v₁ + u₁v₀)
```

The low coefficient is below 2⁶⁶ and the high one below 2⁶⁵, so this
representative is already in range. Subtracting the folded products
`ac` and `bd` leaves the old `ad + bc` in each lane without a borrow.

[Whir.lean (`src/Whir.lean`)](ziren-sources.md#monolith) expands each weight once per
round into four words. For a weight `(a,b,c,d)` the rows, low lane first,
are `(a,3d,3c,3b)`, `(b,a,3d,3c)`, `(c,b,a,3d)` and `(d,c,b,a)`,
with tripled terms reduced modulo p. Each 32-byte load supplies two
elements. Swaps by 8 and 16 bits reverse the bytes within each field.
Spreading the fields in reverse order puts each dot product in bits
192–255 of the word product. Every retained lane sums at most four
products, and `4(p−1)² < 2^64`. Each accumulator stays below 2⁶⁸ over
16 elements. Four reductions finish the row. Round zero keeps `initialRow`.

The matrices expand backwards in slots 456–519 of the same 554-word
array. Earlier rounds consume query values before overwriting them with
combination coefficients. The last round packs 14 point/value pairs into
442–455. `finishQueries` checks them and computes the four monomial sums
after the matrices expire. Grouping all 126 Horner evaluations lets the
automatic planner place this pass independently. The direct in-loop
version had no passing initial partition.

## Differential checks

[Parity.lean](ziren-sources.md#monolith) compares the exact cross term
and packed product with the four-`MULMOD` formula on 49 edge pairs and
10,000 random pairs. It checks all 29, 21, 17 and 14 real rows at widths
8, 16, 16 and 16 using the fixture's folding challenges, then 81 rows at
the maximum field value and 2,592 random rows (seed 2729). Each of 14
separate corruptions of a terminal value cleared the validity flag.
The value-only pass substitutes a constant hash after checking the real
transcript and paths. Full native replay uses Keccak throughout.

Both valid transports returned `[1]`. The decoder forwarded the exact raw
ABI. Each of the four monoliths reverted on 16 raw and eight mode 3
mutations. The two references ran the valid cases only. For z-2, native
Lean rejected all 16 raw mutations and the four mutated calls forwarded
by the decoder (digest, header, profile and last root). The wrapper
rejected the selector, mode, malformed run and truncation before calling
Main. Comparing the real proof with c-7 also matched all 479 state words
outside the reused scratch, including the final transcript and claim.

## Proof and replay

`adder verify` and `adder audit` passed. The compositional theorem relates
Main to the new Lean entry for any call with both satellite code pins.
It depends only on `[propext, Quot.sound]`. The Solidity decoder is outside
the theorem. Equivalence to the earlier source rests on the arithmetic
bounds and differential tests.

The audit ran `leanchecker` on `Planned`, 219 generated modules (16 for
sat_0, 33 for sat_1 and 170 for Main) and `Statements`. Separate replays
passed for `Extension`, `Whir` and `Export`. All three runtime literals
matched the deployed bytes. Both built-in and all 12 external tamper
checks passed. `make test` passed 253 active tests with 17 ignored.

| SHA-256 input | Digest |
|---|---|
| Main | `2955da9affe0176802055de0de51af10ccb20b9abfd29763e2a2982d2ce77b05` |
| sat_0 | `e9913acac55bf4310f6c29f3ea24b7b514b253e86f8345c82158f558f598a4bc` |
| sat_1 | `a4aae8ac2df4e24f4a1d3e8c19dfa0ef39a24d877a65e00b01167fc26203e7f1` |
| Theorem statement | `84e46af013bcd36042c0ef3dd81cc6f9d3ea5def6012d193417d118d5d531b60` |

Follow the [replay instructions](ziren-monolith.md#replay) with the
pinned fixture, solc 0.8.30 and the three archived outputs. The selected
build, verification and audit took 1,049, 1,209 and 810 seconds respectively.
The highest sampled process RSS was 4,717 MiB during verification.
