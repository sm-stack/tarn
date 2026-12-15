# Stage c-9 backend experiments

## Measurement protocol

The baseline is unified trunk `1fed009`. The comparison uses the same project sources and inputs. For z-2 I redeployed the verified trunk artifacts and built c-9 with `adder build -j 4` and the manifest's 200 runs. The other comparisons used both compiler binaries. The [Ziren harness (`measure.py`)](ziren-sources.md#monolith) runs Anvil v1.7.1 with Osaka. Execution excludes intrinsic and calldata gas. Transaction and deployment columns are gas used on chain. Bytes include data and all deployed dependencies, including the 1,072-byte ZeroRuns decoder for mode 3.

| Input | Execution | Transaction | Bytes | Deployment |
|---|---:|---:|---:|---:|
| Ziren z-2 raw | 11,420,977 → 11,378,567 | 14,616,201 → 14,573,791 | 57,489 → 49,544 | 12,532,344 → 10,824,993 |
| Ziren z-2 mode 3 | 11,764,567 → 11,722,157 | 14,620,787 → 14,578,377 | 58,561 → 50,616 | 12,819,217 → 11,111,866 |
| Falcon-512 KAT 16 fast | 949,720 | 1,006,356 | 3,728 | 856,957 |
| Falcon-512 KAT 16 release | 862,806 | 919,442 | 4,889 | 1,108,362 |
| ML-DSA v32 seed | 1,113,140 | 1,440,376 | 18,306 | 3,964,977 |
| ML-DSA v32 bad challenge | 1,113,457 | 1,440,693 | 18,306 | 3,964,977 |
| leanSPHINCS key0_0 | 70,609 | 250,300 | 22,640 | 4,864,055 |
| leanSPHINCS kat | 70,596 | 250,330 | 22,640 | 4,864,055 |

An arrow gives trunk → c-9. A single number means both values were identical. Falcon uses the CREATE2 proxy. ML-DSA returned one for the seed and zero for the changed challenge. Falcon and ML-DSA each produced byte-identical code across compilers.

### leanSPHINCS

The valid calls below all returned one. Direct gas comes from revm. Warm gas includes the Foundry call wrapper. The EIP-7623 calldata floor sets both transaction totals above, so subtracting intrinsic gas from the receipt would overstate direct execution. Deployment uses CREATE with the ten-byte init prefix.

| Runtime | key0_0 direct / warm | kat direct / warm | Bytes | Deployment |
|---|---:|---:|---:|---:|
| up.hex | 81,822 / 82,507 | 81,770 / 82,455 | 11,582 | 2,478,217 |
| hr.hex | 70,681 / 71,366 | 70,668 / 71,353 | 23,198 | 4,984,024 |
| Adder, both | 70,609 / 71,294 | 70,596 / 71,281 | 22,640 | 4,864,055 |

Each Adder build and hr.hex agreed with up.hex on 696 inputs, including 12 reverts. Across that corpus mean direct gas was 59,409 for up.hex, 33,176 for hr.hex and 72,080 for both Adder builds. The two valid-call wins do not extend to the corpus average. This is an execution comparison only.

## Changes and attribution

### Scalar calls

Array flattening decides whether to add a frontier word to a call. Trunk already omitted it for local hot word leaves. In particular the original z-2 multiply frame already had two inputs and one output. Counting every scalar invocation as an opportunity would overstate the savings.

In the extra profiled layout, a bottom-up pass over topologically ordered bodies also recognizes scalar callers whose descendants qualify. It excludes array state, hashing and ROM operations from the new shortcut. Heap, scratch operations and cursor requirements of children still propagate. A cursor-free frame stays local so a satellite stub cannot use an absent payload pointer. Both sides of each call use the same arity decision.

The existing GenArr and Frame proofs cover these layouts. The generator must reconstruct the exact argument and preserved stack tags checked by `aenterOk` and justified by `aenter_transfer`. The frame clobber conditions are unchanged. The mixed integration test allocates and updates an array, reads it and passes the word through two local functions. Input 3 returned 10 in both layouts. With hot frame 0 the coupled trial took 147 → 128 gas and 59 → 51 bytes. The test generates and replays a proof, then changes the declared frame arity and checks rejection.

### Joint partitioning and inlining

The original size budgets already allowed growth in satellites. The new trial also estimates recoverable space in Main when another contract is allowed and measured caller rates are available. It reserves wrapper and body bytes for cold movable functions, subtracts local stub costs and spends the net space on hot caller/callee pairs. Cold candidates have fewer than one eighth of the peak call rate, with a minimum threshold of one. The expansion trial uses a sixteenth of peak as a cutoff and a 384-node cap per caller. The actual linker searches again under the contract and module limits. Estimated moves are proposals and need not survive linking.

Both the compact rollback winner and the new placement get their own hot frame IDs and the same three scheduling trials. Each measured challenger must avoid an execution increase and improve the ordered score, with ties broken by execution, satellite count and bytes. The score is total case gas times runs plus case count times (200 gas per deployed byte plus 32,000 per satellite). This deployment proxy omits init execution and transaction calldata. The table uses actual receipts.

### Stack scheduling and array facts

For selected loop-free bodies up to 256 bytes the extra trial raises beam width from 128 to 192 and move depth from six to seven, with SWAP through depth 12 and lookahead six. Focused loop segments up to 48 operations can use a 32-state beam and six moves within the existing work allowance. Ranking checks whether the next operands are in a legal order and whether a needed copy survives. It charges two for a zero immediate or three for a typical move and avoids charging an already priced dead top twice. Existing commutativity rules keep the modulus fixed. These are search heuristics. The checker still replays the emitted instructions.

The new `mulRight` fact bounds a word product with a literal right operand by the mathematical product. `Nat.mod_le` makes this valid even across wraparound. The checker reads the literal and verifies both references precede the product. The Rust test checks the final lane of a scaled access, including an insufficient-length case. Lean tests reject a changed operand order and a self-reference. Other tests cover SWAP11, MULMOD order, scalar entry tags and a missing preserved word.

### Ziren ablation

I separated the two uses of `--deep-hot` in a temporary compiler build, independently switching `Copies.specialize` and `Options.deep_hot`. The runs reused each placement's exported graph, its own 16 hot IDs, the bounded pilot's call counts, simplification and lane rewrites. Each cell includes re-linking and Osaka revm execution on the raw case. These intermediate trials measure gas. Only the selected c-9 bundle goes through the full project proof and audit.

| Inlining plan | Neither | Cursor only | Scheduler only | Both |
|---|---:|---:|---:|---:|
| Compact, 42 pairs | 11,420,977 | 11,414,627 | 11,406,772 | 11,400,422 |
| Joint, 32 pairs | 11,400,150 | 11,393,742 | 11,384,975 | 11,378,567 |

Changing placement first saved 20,827 gas. On that placement the cursor change saved 6,408 and scheduling saved 15,175. The combined reduction was 42,410 gas (0.37%). Changing placement last would attribute 21,855 to it. The Copies category fell from 6,250,316 to 6,219,209 gas. The pre-hot trials measured 11,872,712 and 11,848,025 respectively.

The winner still uses three contracts. Main went from 24,096 to 23,081 bytes, sat_0 from 24,169 to 16,127 and sat_1 from 9,224 to 10,336. The raw trace increased from eight to nine STATICCALLs. The deployment saving is 1,707,351 gas. Four-contract cuts competed and lost. Additional satellites are useful in the synthetic pinned-caller test, where the two-contract limit cannot accommodate the expansion.

There is no measured guard saving here. The selected facts contain no `mulRight` step. Both profiles list Main lines 116, 150, 174, 176, 178, 184, 199, 202, 217, 219 and 221. The new profile also lists Jagged line 112. These include loop limits with a masked size increment, table-derived offsets and lengths across calls. For example, the upper bound 824 for the loop at line 115 cannot alone justify a write into 821 cells. The new product rule does not establish those relationships. Both Falcon builds and ML-DSA reported no guarded sites.

## Examples

All 16 project manifests produced identical hex files, including creation code. Rows sum the revm execution and Osaka transaction gas over each manifest's cases. Deployment is counted once. ROM includes 144 bytes of code and 513 bytes of data in a separate contract.

| Project under examples | Execution, both | Transaction, both | Bytes, both | Deployment, both |
|---|---:|---:|---:|---:|
| clz | 90 | 65,070 | 14 | 56,184 |
| highlevel | 704 | 44,390 | 246 | 106,292 |
| highlevel/baby | 51,197 | 72,513 | 955 | 259,375 |
| highlevel/combinators | 6,962 | 49,274 | 470 | 154,720 |
| tests/fixtures/f5/fast | 280 | 43,450 | 44 | 62,636 |
| tests/fixtures/f5/guarded | 74 | 42,780 | 21 | 57,696 |
| tests/fixtures/f5/merkle | 2,522 | 94,550 | 343 | 127,306 |
| tests/fixtures/f5/missing | 54 | 42,780 | 12 | 55,764 |
| tests/fixtures/f5/pair | 257 | 43,720 | 72 | 68,704 |
| tests/fixtures/f5/rlp | 4,783 | 222,250 | 321 | 122,456 |
| tests/fixtures/f5/standalone | 132 | 42,780 | 35 | 60,716 |
| tests/fixtures/f5/sum | 704 | 44,390 | 246 | 106,292 |
| tests/fixtures/f5/typed | 1,711 | 131,040 | 260 | 109,240 |
| highlevel/merklePath | 2,522 | 94,550 | 343 | 127,306 |
| highlevel/refinement | 169 | 23,840 | 71 | 68,524 |
| rom | 2,968 | 46,881 | 657 | 248,882 |

For the standard examples, I reran each directory's layout commands with both binaries on the same graphs. All 20 runtime files matched byte for byte, so a single deployment and call per identical pair suffices. Arguments below are the calldata words after the selector from each Makefile, in decimal. The gas columns use revm for direct calls and Osaka Anvil for CREATE and transaction receipts. These sample calls complement the differential and cost suites in `make check`.

| Kernel and argument words | Execution, both | Transaction, both | Bytes, both | Deployment, both |
|---|---:|---:|---:|---:|
| checked [2, 3, 5, 7] | 148 | 22,560 | 120 | 79,082 |
| gf128-bits [2, 3] | 4,531 | 25,875 | 2,010 | 487,465 |
| gf128 [2, 3] | 1,291 | 22,635 | 608 | 184,562 |
| ints [2, 3] | 227 | 21,860 | 60 | 66,142 |
| log2 [5] | 196 | 21,510 | 109 | 76,740 |
| muldiv-plain [2, 3, 5] | 148 | 22,210 | 147 | 84,920 |
| muldiv [2, 3, 5] | 148 | 22,210 | 147 | 84,920 |
| words [2, 3, 5] | 233 | 22,210 | 96 | 73,926 |
| horner-checked [2, 64, 2, 2, 3] | 450 | 22,910 | 306 | 119,160 |
| horner [2, 64, 2, 2, 3] | 316 | 22,910 | 236 | 104,132 |
| peek [1] | 61 | 21,510 | 25 | 58,574 |
| sum-build [32, 2, 2, 3] | 166 | 22,560 | 73 | 68,932 |
| sum-checked [32, 2, 2, 3] | 368 | 22,560 | 231 | 102,920 |
| sum [32, 2, 2, 3] | 229 | 22,560 | 159 | 87,502 |
| pow [2, 3, 5] | 4,797 | 26,281 | 6,148 | 1,351,548 |
| pair [2, 3] | 110 | 21,860 | 30 | 59,654 |
| step-at [2, 3, 5] | 113 | 22,210 | 33 | 60,308 |
| verify-at [128, 7, 7, 0, 0] | 151 | 22,850 | 274 | 112,396 |
| verify-checked [96, 7, 7, 0] | 282 | 22,530 | 313 | 120,698 |
| verify [96, 7, 7, 0] | 146 | 22,530 | 242 | 105,452 |

## Verification

- `make test` passed 281 tests with 22 ignored. I ran the new integration test separately with `cargo test --release --test project scalar_chain_kernel_replay -- --ignored`. The full `make check` passed all six test and seven example directories with CHECK_JOBS=1.
- In formal, `lake build` passed and `lake env leanchecker` replayed Adder.Facts, Adder.FactsTest, Adder.GenArr and Adder.RegionTest individually. Both `derive_sound` and `aenter_transfer` report only `[propext, Quot.sound]`. The forbidden-word scan in formal found zero matches. The diff against `318f68c` for Lang, Plain, Evm and Check is empty.
- Falcon-512 `make check-fast` and `make check-release` passed verification, kernel audit, 100 KATs and 5,000 differential cases each (1,250 accepted and 3,750 rejected). Both rejected truncated and bit-flipped runtimes. ML-DSA verification and audit passed for 17 proof modules with two tamper checks and deployed-byte equality.
- Ziren `adder verify -j 4` checked 62 proof modules and two tamper cases. The compositional theorem assumes the two specified satellite addresses contain their proved code. The raw and mode 3 calls returned one and rejected 16 and eight malformed inputs respectively. The [separate tamper suite (`tamper.py`)](ziren-sources.md#monolith) rejected all 12 changes to the manifest, runtime bytes or supplied Main. The mode 3 adapter is measured separately and lies outside the Main theorem.
- The final Ziren `adder audit -j 4` log records `12:27:55 zaudit passed`. All 62 proof modules passed replay. Main matched all 23,081 bytes of `Verified.code` (SHA-256 `ea137c052011f6bc59b8a57f06e4eeb3c37cbc290e0e9a6d28bdcf1a436d931f`). Both tamper checks passed, with only `[propext, Quot.sound]` reported.
