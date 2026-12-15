# Stage s-2 verification measurements

## Method

The baseline is `831665f5d504dfc0f2d8a43db19e1d779bebc91d`, archived separately before changing the checker. Both versions use the release CLI and Lean 4.33.0 on the same 24 GB Mac. All commands used `LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2`. Timings are elapsed seconds from `/usr/bin/time -p`, one run per cell. Other builds and the two benchmark trees shared the machine. Contention and paging affect these numbers.

Each cold project started with the original optimizer output, a built Adder library, and no project Lean build or proof cache. From its project directory we ran `adder verify -j 2`, then `adder audit -j 2` on the resulting proof. Audit includes statement elaboration, compiled type and byte comparisons, and a fresh transitive kernel replay. Its imports were already compiled by verify. The test measurements used `make test` after `cargo test --release --workspace --no-run`.

## Results

| Workload | Trunk (s) | s-2 (s) |
| --- | ---: | ---: |
| Falcon-512 verify | 54.13 | 70.66 |
| Falcon-512 audit | 141.18 | 193.98 |
| SPHINCS verify, elapsed | 3,425.18 | 2,879.69 |
| SPHINCS verify, excluding manual pause | 3,205.18 | 2,879.69 |
| SPHINCS audit | 1,178.66 | 935.55 |
| SPHINCS verify + audit, excluding pause | 4,383.84 | 3,815.24 |
| make test | 2,116.44 | 620.96 |

**SPHINCS verify and audit together took 13.0% less time** after subtracting the manual pause. Verify fell 10.2% and audit fell 20.6%. The combined user CPU time fell from 3,984.46 to 3,456.62 seconds. The 23,667-byte runtime and 27 proof modules still took over an hour end to end.

Two details matter when interpreting this sample. The two largest continuation modules reached about 12 GB per Lean process. Paging briefly reduced each process to about 5% CPU. I suspended the trunk continuation for 220 seconds to let s-2 finish that module, then resumed it. The adjusted row subtracts just that interval. Also, the s-2 run started before the Rust scheduling and diagnostics work was complete. A source metadata change while the run was in progress caused a second build of Export. The time includes both builds. The generated proofs used the updated Lean checker and generator. Rechecking the warm project with the final CLI took 19.20 seconds for verify and 789.80 seconds for a second full fresh audit.

**Test time fell by 71% (3.41×)**, from 35m 16s to 10m 21s. This missed the 1–3 minute target. The measured s-2 run had 309 passes versus 303 on trunk, with 25 ignored on each. Regression tests accounted for 570.84 seconds of the new total. They still build isolated projects, check generated proofs and replay project modules. A repeat with only the last SPHINCS audit still running from this benchmark took 468.06 seconds (7m 48s, 309 passes), including 420.18 seconds in the regression suite. An earlier run before the last decoder test took 610.16 seconds (308 passes). The five h-2 cases passed, including independent mutations of Evm and Check. Seven additional opt-in tests passed separately, covering nested projects, siblings and recovery from cache damage.

Falcon-512 regressed in this sample. Its combined time went from 195.31 to 264.64 seconds. Its measured user CPU time also rose from 172.00 to 215.94 seconds. Shared load complicates attribution. The checker still scans live ranges on each literal store, and the new frame check can examine more ranges than the old length-based check.

## Project checks

| Project | Runtime bytes | Verify (s) | Fresh audit (s) | Runtime SHA-256 |
| --- | ---: | ---: | ---: | --- |
| f7 | 1,834 | 28.22 | 121.87 | `68426b8eb3fc4efdb0d3cc00d057d780259eed4e7d3fd6117c8a316103e30022` |
| p2/bls | 179 | 6.23 | 106.20 | `68bc009950b5f5daea4361d83051394491b244af74643fd68efddddf9c861169` |
| Broadcaster | 4,024 | 121.34 | 187.17 | `b4054304eca2032207f305ead51140e098f70df6d0f0cdbeff73f6ca8cea3fd9` |
| Falcon-512 | 4,899 | 70.66 | 193.98 | `777952eab9056c68bb680a6b59b10bb9af5d48011555cb654951d7ada273a2e2` |
| lean-sphincs | 23,667 | 2,879.69 | 935.55 | `0283227c32aa22cd62b1cd5b15270be0d66a76cebc960c97e508f942ccc59fd1` |

Each verify reported `[propext, Quot.sound]` and two successful tamper checks. Each default audit checked the compiled theorem type, compared supplied and proved bytes, scanned the source and four core files, and passed fresh transitive replay. In separate directories I also ran `adder build -j 2` with the original manifests. All five runtime and five creation byte strings matched the pre-change files exactly. SPHINCS reused the matching Lean export after an initial rebuild was interrupted to relieve memory pressure. It had no saved optimizer layout or output in the rebuild directory.

`lake build` completed all 91 jobs. A separate `lake env leanchecker --fresh Adder` passed in 104.46 seconds. Targeted replay also passed for Check, Sound, Frame, Region, Loop, ArrLoop, MemoryCall and WideBlock. The 17 checked lemmas depended only on subsets of `[propext, Quot.sound]`. Lang, Plain and Evm have zero lines of diff against `55f6ba9`. The new Check pin is `5bd2edb456c345efc7ccb22ab5448c5419d486237da76d6f51a9e50c1482b109`. The build script compares all four hashes to explicit constants before embedding them.

## What changed

A hash cut now looks up one contiguous run at a time. A newer possible write clips the run at its first possible byte. Ambiguity at the cursor fails the check. Each accepted run checks the node once, and even a sequence of single-byte writes fits the original byte count as fuel.

After a write the checker removes fully covered literal segments. It retains partial overlaps and conditional or unknown locations. The proof preserves byte, word and region lookups. Pruning invalidates the old subtraction of list lengths used to count new writes. The frame rule checks surviving ranges and propagates containment backwards to erased writes. This is conservative when an incoming state already contains unrelated ranges. The list still costs linear time in the live segments per literal write.

The generator references an existing memory list when adjacent states agree. For SPHINCS, generated `Artifact*.lean` text fell from 13,048,338 bytes in 35 modules to 6,534,235 bytes in 27 modules.

### Isolated checker cost

This small synthetic check overwrites the word at 32, then checks the untouched word at zero, 128 times. It exercises both pruning and contiguous lookup. Lean's `#time` measures the example command with asynchronous elaboration off. The three alternating runs of `lake env lean` from each version's `formal` directory took 1,623 / 1,619 / 1,565 ms on trunk and 135 / 129 / 124 ms on s-2. The median improved **12.6×**. This deliberately stresses the old list growth. Full verification also builds source bodies, tries and continuation proofs, and fresh audit replays the library.

```lean
import Adder.Check
import Lean

open Adder Adder.Kernel
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def ctx : Ctx :=
  ⟨.node (some (.num 7)) .nil .nil, 1,
   .node (some (.mstore, 1)) .nil .nil, 1, [82], []⟩

def probe : Nat → List Seg → Bool
  | 0, _ => true
  | n+1, mem =>
    match cstep 17 ctx ⟨0, [.lit 32, .lit 7], mem⟩ [] with
    | .next t _ => checkBytes 17 ctx none t.mem 0 0 0 32 && probe n t.mem
    | _ => false

#time
example : probe 128 [Seg.word 0 (.lit 7)] = true := by decide +kernel
```

### Incremental verification

Satellite endpoints depend on their own runtime, modulus, required body prefix and reachable downstream pins. Main still links to the actual entry. Literal data and independent decisions can omit the project source import. A changed body prefix or a changed shared definition can still invalidate dependent modules.

The driver fingerprints each generated module with its imports for scheduling. Lake validates the complete `+Statements` dependency graph even on a cache hit. No cache entry certifies a proof. The regression changes the main loop in the c10 bundle and compares all satellite object bytes and modification times. It then edits the satellite helper and requires a rebuild and changed proof bytes.

The internal `audit --test-reuse-lib` option names all project modules to leanchecker, including unused source modules. It retains the source scan, core pins, byte and compiled type checks, statement elaboration, dependency checks and both tamper checks. The CLI labels this replay mode. Ordinary audits, including the adversarial suite, use the default fresh path. Negative tests can reject invalid input before reaching replay.

### Diagnostic reference

The CLI assigns codes from known error messages and preserves reader call paths and locations. Changes to upstream wording may require new matches. When an exact source position is unavailable it identifies the relevant file or directory. Unclassified errors retain their original text.

| Code | Meaning | First check |
|---|---|---|
| E001 | Unsupported expression or layout | Isolate the expression with `adder check` |
| E002 | Missing entry or ABI route | Check `@[abi]` and the manifest entry |
| E003 | ABI mismatch | Compare types, arity and selectors |
| E004 | Precompile failure arm | Revert on `none` |
| E005 | Aliased memory | Read the old value before the update |
| E006 | Allocation restriction | Bound the length and check initialization |
| E007 | Index bound | Guard the access |
| E008 | Stack or spill budget | Reduce simultaneous live values |
| E009 | Contract size | Favor smaller code or split the contract |
| E010 | Unsupported loop | Extract a nested loop into a helper |
| E011 | Word arithmetic | Check the operation and literal range |
| E012 | Project or case configuration | Check the manifest and required files |
| E013 | Dependency or toolchain | Check the Adder path or revision and Lean pin |
| E014 | Source scan | Inspect the flagged token or declaration |
| E015 | Integrity mismatch | Compare against trusted inputs before rebuilding |
| E016 | Missing or failed proof | Rebuild, verify and audit before deployment |

`adder test` uses the current export's ABI and source metadata. For a revert it profiles a second local execution from the same initial world to recover the instruction PC. It displays the selected entry, decoded error and possible source sites on both expected and unexpected reverts. A site is a candidate because several guards can share a revert block. Unknown, ambiguous and malformed payloads retain their raw bytes. The decoder supports the three word types accepted by `error!`, plus standard panic and string payloads. No tracing instruction or metadata enters deployed code. The f7 test checks that both expected and unexpected cases retain the same runtime bytes and report 1,685 gas for the invalid header.
