# Stage f-8 · Readable hash chains and checked butterfly indices

The baseline is `df6ec75`. Line counts include imports, comments, blank lines and both Falcon tables. The [Wave 2b report](../archive/wave2b-readability.md) supplies the historical comparison.

| Source | Before | After | Change |
| --- | ---: | ---: | ---: |
| [Falcon-512](../../benchmarks/falcon512/src/Main.lean) | 228 | 223 | −5 |
| [Broadcaster](../../benchmarks/broadcaster/src/Main.lean) | 164 | 163 | −1 |
| [leanSPHINCS](../../benchmarks/lean-sphincs/src/Main.lean) | 201 | 112 | −89 (44.3%) |

## Changes in the contracts

Falcon checks the packed public key in the loop that reads it. A failed check exits immediately.

```lean
for i in [0:32] do
  require! inRange16 Falcon (loadWord (key + 32*i)) != 0
```

Both paired transforms now compute the four indices directly. The forward twiddle is `pairs[(128 + j) >>> shift]!`, and the reverse twiddle is `pairs[(255 - j) >>> shift]!`.

```lean
let i := j + 3*(g <<< shift)
let b := i + d
let c := b + d
let e := c + d
```

leanSPHINCS replaces the numbered parent hashes with a single path fold. The 16 FORS roots and 36 WOTS+ endpoints use the same packing operation. The two prefix fields occupy 40 bytes, then each endpoint contributes its first 18 bytes.

```lean
let ends := Id.run do
  let mut a : Array Nat := #[]
  for i in [0:36] do
    a := a.push (endpoint base pos d i)
  return a
let leaf := keccakPrefixArray [(leafAddr,0,32), (0,0,8)] ends 0 18
```

The WOTS+ step is the loop index itself. Digit 15 executes zero hashes.

```lean
for step in [digit:15] do
  value := keccakPacked [(base,0,32), (addr,0,7), (step,31,1), (value,0,18)]
```

## Compiler and proof changes

- **Packing.** `pushRange` proves the order of an independent push per turn. Lowering reduces the spine of a fixed buffer of up to 64 words, leaving each digest as a scalar expression. The existing hash reader checks the static big-endian cuts. `keccakPrefixRange` also accepts a start index and fixed count for a materialized array. `keccakPrefixSlice` accepts a full word followed by a variable-length calldata slice. The length must leave room for the header without word overflow. The test uses a six-bit length.
- **Bounds.** The optimizer emits reasons that `Facts.derive` checks against the graph and earlier inequalities. For `g = j >>> s`, clearing the low bits gives `g <<< s ≤ j`. Given `j < 2^k` and `s ≤ k`, the next boundary satisfies `(g <<< s) + (1 <<< s) ≤ 2^k`. Equality occurs for `j = 127, s = 7`. With `k = 7`, the largest butterfly index is at most `127 + 3 × 128 = 511`. A positive shift also puts either twiddle index below 128. Each use cites its premises, including the loop invariants.
- **Ordered failures.** The old layout ran the decoder before a validation loop whose result was discarded. Even dead nodes received numbers during graph ordering, so checking for a missing mapping could miss that loop. The compiler now includes required projections among the roots before ordering, drops them from the returned values and preserves source order across direct loop requirements. GenArr still demands evidence for each preceding successful loop when proving a later failure.
- **Surface and specialization.** Typed `mulmod`, `bitNot` and `clz` work on words. The packed-lane code uses `loadWord`, `calldataLength` and `leadingZeros`. The frontend proves the range transformation before graph generation. Pure single-state hash folds with a statically proved dynamic limit up to 15 can use the existing cascade layout. The bound recognizer supports masks, remainders and non-wrapping literal differences. Fixed hash paths up to 32 turns specialize directly. Larger loops and early exits retain ordinary loop handling.

## Osaka execution

Gas counts direct revm execution including dispatch and memory. It excludes transaction intrinsic gas, calldata charges and deployment. Runtime sizes count deployed bytes.

### Falcon-512

KAT 16 used **831,083 gas** and **4,678 bytes** in release, saving 29,625 gas (3.44%) and 221 bytes against Wave 2b (860,708 gas, 4,899 bytes). The selected layout has zero in-loop array guards. Its certificate uses all three new rules.

All 100 KATs passed. Execution ranged from 830,261 to 835,559 gas with a mean of 832,671.15. The 5,000 differential cases agreed on 1,250 acceptances and 3,750 rejections. The run also checked 512 basis evaluations and inverses, 512 monomials, 512 noncanonical keys, adversarial inputs, padding and norm boundaries. Lean replayed KATs 0 and 16 and the two adjacent norm cases.

### leanSPHINCS

I ran all four runtimes on the same selector-prefixed `key0_0` and `kat` calls and on the full 696-input corpus. Both valid signatures returned one. The release competition selected the jump cascade from three passing layouts.

| Runtime | Bytes | `key0_0` gas | `kat` gas | Mean gas, all 696 |
| --- | ---: | ---: | ---: | ---: |
| Official | 11,582 | 81,822 | 81,770 | 59,409 |
| ZeroDev | 23,198 | 70,681 | 70,668 | 33,176 |
| Wave 2b | 23,667 | 71,194 | 71,181 | 72,609 |
| **f-8** | **23,353** | **72,463** | **72,450** | **73,754** |

On `key0_0`, f-8 saves 9,359 gas (11.44%) against official. On `kat` it saves 9,320 (11.40%). Both calls cost **1,269 more than Wave 2b** and **1,782 more than ZeroDev**. The loop uses a digit as the lower endpoint and computes the remaining length by subtraction. Wave 2b extracted the remaining length directly from a complemented word. The runtime shrank by 314 bytes, leaving 1,223 bytes below EIP-170.

All 696 outcomes matched each of the three controls, including 12 reverts. With invalid signatures included, f-8 used 14,345 more gas on average than official. The valid-call savings do not extend to that mix.

### Broadcaster

Replacing the remaining raw calldata and packed hash calls with `loadWord` and `keccakPacked` removed the low-level import. The deployed bytes match [c-11](compiler-opt-c11.md) exactly. The 3,788-byte runtime used 212,122 gas on `mainnet-slot-2` and 211,767 on `mainnet-slot-5`. All 45 revm cases and Lean replays matched the project expectations.

## Verification

**Falcon-512 (831,083 gas) and Broadcaster (212,122 gas) passed full verification and fresh audit.** Both audits matched the deployed bytes to the theorem, reported only `[propext, Quot.sound]`, passed both tamper checks and replayed all modules with `leanchecker --fresh AuditReplay`.

**leanSPHINCS (112 lines, 72,463 gas) passed the release build and 696/696 differential cases. Full verification and fresh audit are deferred until after the Stage s-3 merge.** I stopped the pre-merge verifier during `ArtifactPart25` after 25 modules compiled. The size below counts generated sources only. No completed proof or audit is claimed for this runtime.

The bytecode theorem relates execution to the Lean entry with chain-supplied hashes. It makes no claim about cryptographic security or a worst-case gas bound.

Wall times are in seconds from `/usr/bin/time -p` with overlapping workloads and existing Lake caches. The audit reuses generated proof sources. Proof size sums only the generated Lean files listed in `.adder/Artifact.modules`, including `Artifact`. It excludes imported libraries and build products.

| Project | Modules | Proof source bytes | Build | Verify | Audit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Falcon-512 | 6 | 515,459 | 270.24 | 52.95 | 154.44 |
| Broadcaster | 9 | 3,021,585 | 321.81 | 183.61 | 244.74 |
| leanSPHINCS | 27 generated | 7,653,166 | 1,485.91 | Deferred | Deferred |
| Broadcaster | 9 | 3,021,585 | 321.81 | 183.61 | 244.74 |

The Falcon parameter proof also passed `leanchecker Parameters`. Two additional runtime comparisons rejected a truncated file and a flipped final byte at offset 4,677.

### Regression checks

`lake build` (91 jobs), `lake build Adder.PreludeTest Adder.FactsTest`, `make build` and `make test` passed. The workspace suite reported **319/319 executed tests passed, 0 failed, 25 ignored**. The ignored tests are outside the default test run.

- `Adder.FactsTest` checks the aligned endpoint, a mismatched shift, a missing positive-shift premise and excessive input and shift bounds. The Rust butterfly test checks that 512 slots suffice while 511 slots or a shift of eight still need a guard.
- `Adder.PreludeTest` checks typed operations, packed byte order, array and calldata ranges, automatic specialization and the two-loop source. The Rust layout test checks that the validation loop precedes the array writer. An additional four-lane build with distinct error selectors verified in GenArr. Inputs `[16,0,1,1]` and `[0,16,1,1]` both returned the validation error. With `[16,1,1,1]` only the decoder failed, and `[2,3,1,1]` returned two.
- Four standalone fast builds of the new Prelude examples passed verification. I compared the runtimes to ethers Keccak for all 16 dynamic counts and six inputs each for packed buffers, array ranges and prefixed calldata, including zero length and zero padding. Five arithmetic cases agreed with integer arithmetic reduced to 256 bits, including a zero modulus and products wider than a word.

### Protected files

`Lang.lean`, `Plain.lean` and `Evm.lean` have zero diff against `55f6ba9`. `Check.lean`, `Gen.lean` and `Export.lean` have zero diff against `df6ec75`. The added lines pass the requested forbidden-token scan.

## Reproduction

Run from the repository root with the pinned toolchain and the local upstream fixtures. Falcon’s `make fetch` prepares its pinned inputs. For leanSPHINCS, the [c-8 notes](lean-sphincs.md) describe the external calldata corpus. Its 696 rows include the two valid calls and mutations generated with seed 164608. Its SHA-256 is `3f26d3c21e80a9758b7ae284b36122052ac3ba1009f53026eb682902e691d565`. The Wave 2b control was the saved 23,667-byte runtime with SHA-256 `0283227c32aa22cd62b1cd5b15270be0d66a76cebc960c97e508f942ccc59fd1`.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
export PATH="$PWD/target/release:$PATH"
(cd formal && lake build && lake build Adder.PreludeTest Adder.FactsTest)
make build && make test
(cd benchmarks/falcon512 && adder build -j 2 && adder profile &&
  adder verify -j 2 && adder audit -j 2)
(cd benchmarks/lean-sphincs && adder build -j 2 && adder profile)
make -C benchmarks/falcon512 vectors tamper
(cd benchmarks/broadcaster && adder build -j 2 && adder verify -j 2 &&
  make vectors profile && adder audit -j 2)
corpus=.context/tmp/c8-sphincs
runtime=benchmarks/lean-sphincs/.adder/out/sphincs.hex
evmrun diff "$corpus/meter/inputs/up.hex" "$runtime" 0 0 "in:$corpus/cases.txt"
for input in key kat; do
  for code in "$corpus/meter/inputs/up.hex" "$corpus/meter/inputs/hr.hex" "$runtime"; do
    evmrun call "$code" "$(cat "$corpus/meter/inputs/$input.cd")"
  done
done
```
