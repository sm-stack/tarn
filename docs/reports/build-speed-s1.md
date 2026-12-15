# Stage s-1 build, verification and audit measurements

With four workers the full Falcon-512 sequence was **1.62× faster cold and 14.44× faster with no edits**. The three-contract sequence improved 1.42× cold and 3.03× with no edits. The largest gain came on an unchanged Falcon-512 build. It took 28 ms with one worker and 43 ms with four. Full verification still checked the statement, and each audit ran the kernel checker again. On cold Falcon runs, four workers sped up build by 1.78×, verify by 1.10× and audit by 1.60×. These fell short of the cold targets.

## Method

Release binaries from `da4e4d6` and s-1 ran on a shared 12-CPU, 24 GiB Mac with Lean 4.33.0. Each run started in a fresh project with the corresponding Adder library already built. Cold means the first **build → verify → audit** sequence. The first audit therefore sees the verified proof. Warm repeats that sequence without edits. Times include process startup. Speedup divides the mean total of baseline runs A and B by the measured total. The baseline had no job flag and already paired some searches. Both baseline runs used its original scheduling.

The environment set `LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2`. The s-1 commands passed `-j 1` or `-j 4`. Peak RSS is the largest sum of process-group RSS sampled about every 100 ms with `ps`. Shared mappings can count more than once and brief peaks can be missed. Other builds and checks overlapped these runs, so the timings are observations under load. The single-worker Falcon run was slower on cold build and verification. Parallel replay exceeded the single-worker aggregate RSS. Use `-j 1` when memory is tight.

Inputs were [Falcon-512](../../benchmarks/falcon512/) with its ETHFALCON KAT 16 and the three-contract `nested_array_satellites` fixture from [the project tests](../../src/project/smoke.rs) with a 640-byte module limit and inlining disabled. The Ziren proof inputs and a prebuilt bundle were unavailable in this workspace.

## Falcon-512

| Run | Build (s) | Verify (s) | Audit (s) | Total (s) | Speedup | Peak RSS in KiB (build / verify / audit) |
|---|---:|---:|---:|---:|---:|---:|
| Before A, cold | 303.007 | 61.889 | 56.783 | 421.679 | — | 1,591,456 / 2,174,896 / 1,902,656 |
| Before B, cold | 283.273 | 53.884 | 41.870 | 379.027 | — | 1,599,120 / 2,226,512 / 1,906,256 |
| s-1 `-j 1`, cold | 314.032 | 90.399 | 41.626 | 446.057 | 0.90× | 1,598,576 / 2,100,240 / 1,883,472 |
| s-1 `-j 4`, cold | 164.373 | 52.398 | 30.894 | 247.665 | 1.62× | 1,636,032 / 3,883,552 / 5,827,200 |
| Before A, warm | 323.486 | 3.414 | 50.195 | 377.095 | — | 64,704 / 1,502,832 / 1,865,904 |
| Before B, warm | 310.946 | 2.977 | 41.153 | 355.076 | — | 64,960 / 1,501,920 / 1,902,000 |
| s-1 `-j 1`, warm | 0.028 | 0.572 | 38.118 | 38.718 | 9.46× | 10,144 / 105,184 / 1,889,680 |
| s-1 `-j 4`, warm | 0.043 | 0.711 | 24.601 | 25.355 | 14.44× | 10,672 / 105,712 / 5,865,712 |

## Three contracts

| Run | Build (s) | Verify (s) | Audit (s) | Total (s) | Speedup | Peak RSS in KiB (build / verify / audit) |
|---|---:|---:|---:|---:|---:|---:|
| Before A, cold | 4.100 | 8.704 | 11.294 | 24.098 | — | 1,487,232 / 1,614,048 / 1,484,000 |
| Before B, cold | 3.833 | 7.698 | 10.502 | 22.033 | — | 1,468,336 / 1,596,592 / 1,480,560 |
| s-1 `-j 1`, cold | 3.841 | 9.508 | 9.298 | 22.647 | 1.02× | 1,474,480 / 1,591,600 / 1,381,632 |
| s-1 `-j 4`, cold | 3.834 | 7.831 | 4.600 | 16.265 | 1.42× | 1,494,864 / 1,577,488 / 4,646,144 |
| Before A, warm | 3.060 | 1.626 | 11.587 | 16.273 | — | 65,344 / 1,485,264 / 1,483,840 |
| Before B, warm | 2.711 | 1.538 | 10.515 | 14.764 | — | 65,504 / 1,483,568 / 1,484,672 |
| s-1 `-j 1`, warm | 0.028 | 0.497 | 9.263 | 9.788 | 1.59× | 10,032 / 73,856 / 1,393,488 |
| s-1 `-j 4`, warm | 0.029 | 0.510 | 4.578 | 5.117 | 3.03× | 10,032 / 74,352 / 4,678,912 |

## Generated proofs

Totals cover all `Artifact*.c` and `Artifact*.olean` files in the project Lake build. Sizes were identical across job counts and remained stable on warm runs. One decimal MB is 1,000,000 bytes.

| Project | Modules before → after | C (MB) | Reduction | Lean objects (MB) | Reduction |
|---|---:|---:|---:|---:|---:|
| Falcon-512 | 11 → 7 | 12.446144 → 0.013275 | 99.89% | 39.684768 → 3.152392 | 92.06% |
| Three contracts | 3 → 3 | 1.742315 → 0.010009 | 99.43% | 4.623768 → 0.698088 | 84.90% |

The generators explicitly mark proof data noncomputable. Data chunks target 768 KiB. Independent kernel checks use smaller shards with extra weight for expensive reductions. Falcon emitted one data module, five siblings and a final join. Small bundle members stay intact. Array satellites and Main share lowered bodies and tries through the last satellite. The size changes above include all of these changes together.

## Scheduling and reuse

- Build trials keep selection order. The initial layout supplies the profile, the seed search precedes edits 1–6, and edit 7 waits for their scores. Falcon still tried 14 passing candidates. Its four-worker first layout and final combined edit took 57.58 and 36.22 seconds respectively, accounting for 57% of cold build time.
- `-j N` overrides `CHECK_JOBS`, with a cap of four and a CPU-based default. At most two speculative Lean exports run together. Each plan uses a separate directory and emits side files without C or Lean object output. The chosen plan is compiled when required.
- `.adder/cache/` stores SHA-256 stamps and candidate layouts. The build fingerprint covers the binary, Lean inputs, manifest, toolchain, Lake lock and build options. A whole-build hit also checks the outputs. Layout reuse requires identical graph bytes, compiler and arguments. Editing one function without changing its graph reused all 17 layouts in an inline fixture. A changed graph requires new layouts. Damaging all 17 digests and the runtime triggered a successful rebuild.
- Generation checks the build outputs, generator and export inputs, generated specification, artifact sources and import manifest before reuse. Identical parts retain their timestamps and obsolete numbered sources are pruned. `--no-cache` bypasses Adder reuse for build, verify or audit. Lake keeps its own compilation cache.
- Audit re-elaborates `Statements.lean`, resolves the pinned checker and `LEAN_PATH` with Lake once, and starts a separate checker for the export, every artifact in the manifest and Statements. Objects over 2 MiB run alone. Smaller processes can still map large shared dependencies.

## Correctness

Runtime and creation bytes, complete gas profiles and `Statements.lean` matched across runs. Every successful audit reported only `[propext, Quot.sound]`, both kernel tamper checks and independent replay. Truncations and byte changes were rejected for Main and the satellites. As at baseline, audit covers deployed runtimes. A change confined to a standalone satellite creation file did not fail runtime audit.

| Project | Runtime bytes | revm gas before → after | Main runtime SHA-256 |
|---|---:|---:|---|
| Falcon-512 | 4,800 | 915,209 → 915,209 | `4d56a69cadf1542d30a2754804963aa692654daa0737b641be1beaf44b71ba15` |
| Three contracts | 484 + 456 + 378 | 6,183 → 6,183 | `9e272c49bb534210168a48d5920059ed4aa4151f020f9d7307043549bdd6a0e3` |

## Gates

- `make test` passed 260 Rust tests. Ten additional Lake integration tests passed, covering cache invalidation, sibling imports, replay, frame placement, refinement and satellite variants.
- `lake build` completed 85 jobs in `formal`. The pinned `leanchecker` replayed `Adder.Gen`, `Adder.GenArr` and `Adder.GenBundle` individually.
- `make check` passed all six test suites and seven example directories, including verification and audit of 14 high-level projects. `make -C examples/highlevel bench` passed all 209 gas comparisons against the repository’s expected deltas.
- The diff against `318f68c` was empty for `Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean`.

## Post-merge Ziren verification

Merge `d6c9039` reused the [c-8 z-2 bundle](../archive/compiler-opt-c8.md#measured-runtime-sha-256)
and existing Lake directory. Verify regenerated proofs. Audit reused
generation and passed independent kernel replay, both tamper checks and
the dependency check for `[propext, Quot.sound]`.

| Command | Wall time (s) | Peak process-group RSS (KiB) | Earlier z-2 time (s) |
|---|---:|---:|---:|
| `adder verify -j 4` | 990.050 | 5,142,224 | 1,209 |
| `adder audit -j 4` | 310.140 | 6,462,928 | 810 |

The [earlier z-2 run](../archive/ziren-parity-z2.md) used different runtimes.
Sequential c-8 verification stopped early, so there is no paired timing.
The manifest shrank from 257 c-8 modules to 66 (earlier z-2 had 219).
Their C files totaled 112,468 bytes and Lean objects 93,662,480 bytes,
excluding 12 stale pairs. The 26-import join peaked at 5,084,064 KiB
in one-second samples of its Lean process. Neither command needed a retry.
