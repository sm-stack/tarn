# Dynamic returns and mixed-width ABI routes

Stage f-6 starts at `d6c9039`. The [six-route project](../../tests/fixtures/f6/src/Main.lean)
combines a scalar, a pair, `Unit`, a boolean, a word array and a byte string.
The verified dispatcher chooses the output length at runtime. Existing contracts
whose routes all have one static width keep their original exit.

## Trust boundary

The four audited files changed by **+7 / −4 lines** in total, including comments.
The diff can be reproduced with
`git diff --numstat d6c9039 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`.

| File | Added | Removed | Effect |
| --- | ---: | ---: | --- |
| Lang.lean | 2 | 1 | Add `Outcome.raw` for a successful byte sequence. |
| Plain.lean | 0 | 0 | Existing word operations suffice. |
| Evm.lean | 5 | 3 | Read exactly the requested range for partial-word returns. Resume a successful static call with the raw bytes. |
| Check.lean | 0 | 0 | Keep the existing fixed-width checker and memory witnesses. |

For any byte address and size, `DynamicReturn.return_exact` proves that decoding
the successful outcome of `execI .ret` gives `bytesAt mem ptr len`. This includes
empty ranges, unaligned pointers and partial words. For lengths divisible by 32,
the existing word representation has exactly those bytes by `bytesAt_words`.
For other lengths the machine records the byte list directly. A static call
copies the available prefix up to the requested output size, leaves the rest
of the destination alone and pushes success. Word-only satellite proofs rule
out raw results via `Dense.Good`.

As in the base model, `Runs` describes functional behavior with unbounded gas
and memory. The chain supplies hash and precompile semantics. Real calldata
uses a byte function zero-extended past the input. Runtime resource limits
still apply on chain.

## From a typed handler to RETURN

The frontend accepts a single dynamic `bytes` result as `BytesSlice` and a
single `uint256[]` as `CallArray U256` or `ArraySlice`, either directly or in
`May`. Handlers can compute subranges of calldata. The region test drops a
byte and takes the new length from a local array. This interface does not
serialize heap arrays, strings or nested dynamic tuples.

`returnSlots` reserves the widest static result or two words for a dynamic
header. The kernel computes a fixed-size internal list with the following
layout. Its length is independent of the size of the returned slice.

| Memory offset | Field | Meaning |
| ---: | --- | --- |
| 0 | h | Number of live header words |
| 32 | off | Absolute calldata byte offset |
| 64 | n | Number of bytes to copy |
| 96 onward | head | Static result or dynamic ABI header followed by unused slots |

* A static route writes its word count, two zeroes and the result words.
  `Unit` yields zero bytes. A two-word pair yields exactly 64 bytes.
* A byte slice of length `b` writes `[2, off, b, 32, b]` before unused slots.
  The ABI length is `64 + 32 * ceil(b / 32)` bytes.
* A word slice of length `k` writes `[2, off, 32*k, 32, k]`. The ABI length
  is `64 + 32*k` bytes. Both empty dynamic results contain the two header words.

The frontend checks `b < 2^248` or `k < 2^243` before scaling. Even for arbitrary
kernel outputs the exit maps an out-of-capacity head count to zero and uses
`n mod 2^248`. The proof checks the slot bound and shows that address arithmetic
and rounding fit in a word. These bounds exceed practical EVM memory capacity.

The structured backend emits a checked exit starting with the bounded count
sequence from `CountedReturn`. At `base = 96 + 32*h` it clears a word at
`base + n`, then executes `CALLDATACOPY(base, off, n)` and
`RETURN(96, 32 * (h + (n + 31) / 32))` with integer division. Clearing after
the live data keeps scratch contents and dirty calldata padding out of the
response. The base opcode cost is 121 gas. Copy and memory expansion depend on
the call and are included in the revm figures below.

## Proof and tamper coverage

[DynamicReturn.lean](../../formal/Adder/DynamicReturn.lean) checks the output
words with `checkOuts`, traces the instructions through the final `RETURN` and
proves their effect with `Rom.Block`. The lemmas `contents` and `payload_bytes`
separate the live head from the copied bytes and prove right padding.
`static_abi`, `bytes_abi` and `words_abi` identify the three encodings.
Reverts pass through unchanged. Both scalar and region proof generators
compose this proof with the source kernel. Branch plans name slots explicitly
when several equal literals could describe different output fields. The
checker validates the names against both predecessor states.

The project statement is
`∀ cd, Adder.Runs cd Verified.code (contract.entry.response cd)`.
The transparent response applies the encoder to the original dispatcher.
[ReturnSpec.lean](../../tests/fixtures/ReturnSpec.lean) additionally proves
the exact output of each dynamic route for a matching nonpayable call with
a complete head, a successful slice decode and a length within the guard.
Its dependency check includes the raw byte theorem and the exit proofs.

Each audit checks a truncated runtime and a replaced first opcode. The project
tests also alter the copy instruction, the rounding constant, the return
offset and the final opcode independently. Audit rejects each supplied runtime
at its changed byte. Verification rejects each mutated region runtime when
generating the proof against the original kernel.

## Osaka measurements

Gas is execution gas from revm. The optimized showcase is 1,039 bytes,
SHA-256 `fa9162f3c2ebb8eee2996cf73b5175079e680fc3982ffd6c0b207a8b33ee0a4e`.
The 24 manifest calls use 32,801 gas in total.

| Result or failure | Input cases in order | Gas in the same order |
| --- | --- | --- |
| Static | next, pair, ping, equal true, equal false | 1005, 1170, 1313, 1479, 1479 |
| uint256[] | 0 through 8 elements | 1541, 1547, 1553, 1559, 1565, 1571, 1577, 1583, 1589 |
| uint256[] | 64 elements | 1934 |
| bytes | 0, 5, 32, 33, 64 bytes | 1596, 1602, 1602, 1608, 1608 |
| Revert | truncated bytes, truncated array, invalid offset, unknown selector | 809, 421, 421, 669 |

I also compared 444 optimized revm outputs against independently assembled
ABI bytes. Each call used an input offset of 32, 96 or 288 relative to the
argument block, filled the gap with `0xaa` and appended 32 bytes of `0xfe`
after the payload. The payload byte at index `i` was `(29*i + 1) % 256`.
The byte lengths were 0 through 129, 255 through 257 and 4095 through 4097.
The array sizes were 0 through 8, 32, 64 and 128. Every response started
with offset 32 and the correct length, followed by the payload and exactly
enough zero bytes to reach the next word boundary.

## Fixed-width comparison

For each project I built the optimized runtime at the base revision, saved
the hex files and ran `adder profile`. I repeated the build and profile on
the migrated sources, comparing each call and all runtime and creation bytes,
including the external ROM. LOC counts physical lines in each `src/Main.lean`,
including proofs, comments and blank lines. Gas totals include expected reverts.

| Project under examples | Calls | Runtime bytes | Gas before → after | LOC before → after |
| --- | ---: | ---: | ---: | ---: |
| clz | 3 | 14 | 90 → 90 | 106 → 107 |
| rom | 2 | 144 + 513 | 2968 → 2968 | 43 → 43 |
| highlevel | 2 | 246 | 704 → 704 | 7 → 7 |
| highlevel/baby | 1 | 955 | 51197 → 51197 | 9 → 10 |
| highlevel/combinators | 2 | 470 | 6962 → 6962 | 11 → 11 |
| highlevel/merklePath | 4 | 343 | 2522 → 2522 | 10 → 11 |
| highlevel/refinement | 1 | 71 | 169 → 169 | 6 → 7 |
| tests/fixtures/f5/fast | 2 | 44 | 280 → 280 | 15 → 15 |
| tests/fixtures/f5/guarded | 2 | 21 | 74 → 74 | 14 → 13 |
| tests/fixtures/f5/merkle | 4 | 343 | 2522 → 2522 | 14 → 14 |
| tests/fixtures/f5/missing | 2 | 12 | 54 → 54 | 13 → 12 |
| tests/fixtures/f5/pair | 2 | 72 | 257 → 257 | 14 → 14 |
| tests/fixtures/f5/rlp | 10 | 321 | 4783 → 4783 | 35 → 35 |
| tests/fixtures/f5/standalone | 2 | 35 | 132 → 132 | 7 → 7 |
| tests/fixtures/f5/sum | 2 | 246 | 704 → 704 | 10 → 10 |
| tests/fixtures/f5/typed | 6 | 260 | 1711 → 1711 | 22 → 22 |

All 47 calls total 75,129 → 75,129 gas. The CLI runs manifest tests on the
fast build, so the comparison uses the optimized profile on each side.
The sum and Merkle projects use `[CallCtx]`, nominal words and typed folds.
The equivalence proofs retain reference functions for the original decoder.
CLZ takes a bounded input. ROM and combinators return typed tuples. The
packed examples use the implicit context and retain their bulk word output.
The refinement pair uses `May Word` with the original guards. The existing
enum, option, named error, field and address examples retain their syntax.

### Unchanged low-level baselines

I compared each runtime in the four low-level directories against its hex
from `git show d6c9039:<path>` and executed both with `evmrun call`. The
selector comes from the corresponding Makefile. The words below follow it.
All 20 byte comparisons and successful call results matched.

| Directory | Runtime | Argument words | Gas before → after |
| --- | --- | --- | ---: |
| calldata | horner-checked | `[7, 64, 3, 2, 3, 5]` | 525 → 525 |
| calldata | horner | `[7, 64, 3, 2, 3, 5]` | 391 → 391 |
| calldata | peek | `[1]` | 61 → 61 |
| calldata | sum-build | `[32, 3, 2, 3, 5]` | 214 → 214 |
| calldata | sum-checked | `[32, 3, 2, 3, 5]` | 416 → 416 |
| calldata | sum | `[32, 3, 2, 3, 5]` | 277 → 277 |
| merkle | pair | `[9, 3]` | 110 → 110 |
| merkle | step-at | `[9, 3, 1]` | 113 → 113 |
| merkle | verify-at | `[128, 7, 9, 1, 3, 2, 3, 5]` | 553 → 553 |
| merkle | verify-checked | `[96, 7, 9, 3, 2, 3, 5]` | 639 → 639 |
| merkle | verify | `[96, 7, 9, 3, 2, 3, 5]` | 503 → 503 |
| exp64 | pow | `[2, 7, 97]` | 4737 → 4737 |
| math | checked | `[2, 3, 5, 7]` | 148 → 148 |
| math | gf128-bits | `[2, 7]` | 4531 → 4531 |
| math | gf128 | `[2, 7]` | 1291 → 1291 |
| math | ints | `[2, 7]` | 227 → 227 |
| math | log2 | `[97]` | 196 → 196 |
| math | muldiv-plain | `[5, 7, 3]` | 148 → 148 |
| math | muldiv | `[5, 7, 3]` | 148 → 148 |
| math | words | `[2, 7, 3]` | 233 → 233 |

## Reproduction

Use the pinned Lean toolchain, Rust, Python and Foundry's `cast`. From the
repository root, run the following commands in order.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make test
(cd formal && lake build)
(cd formal && for m in Lang Plain Evm Check Expr Sound Satellite DynamicReturn Read Prelude PreludeSpans Gen GenArr GenBundle
 do lake env leanchecker "Adder.$m" || exit 1
 done)
make check
make -C examples/highlevel bench
export PATH="$PWD/target/release:$PATH"
cd tests/fixtures/f6
adder test --fuzz 60
adder build -j 1
adder profile
adder verify
adder audit
adder export --sol
python3 roundtrip.py
```

The benchmark compares equivalent entry policies byte for byte. Its separate
comparison against the permissive decoder includes the pre-existing 63 gas
for sum and `99 + 3*(n % 4)` for Merkle validation. Those costs are already
present in the trunk projects.

### Library-wide dependency check

The initial library scan found three generated theorem entries in the
original frontend helpers that used `Classical.choice`. In `Read`, factoring
the base case out of `closeFrame` makes the only recursive call structurally
decreasing. In `PreludeSpans`, passing `Nat.le_refl` explicitly proves the
parser endpoint valid. Both changes are outside the four audited files.

To include the two modules outside the default import tree and check every
theorem in every `Adder` module, run this from the repository root.

```sh
cd formal
lake build Adder.Buffer Adder.TurnProof
lake env lean --stdin <<'EOF'
import Adder
import Adder.Buffer
import Adder.TurnProof
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  for (name, info) in env.constants do
    unless info.isTheorem do continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless `Adder |>.isPrefixOf mod do continue
    let deps ← collectAxioms name
    total := total + 1
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do logError m!"{mod} {name} depends on {dep}"
  logInfo m!"Scanned {total} theorems"
EOF
```

## Verification record

| Gate | Result |
| --- | --- |
| `make test` | 276 passed across the workspace. Lake integration tests run separately through example checks. |
| `cd formal && lake build` | 86 jobs complete |
| Individual `leanchecker` | All 14 modules listed in the reproduction command passed, including the two unchanged core modules. |
| High-level Lean package | Built and replayed 13 modules individually, including the dispatcher laws in `ReturnSpec` and the updated equivalence proofs. |
| Dependency and token scans | All 11,092 theorem entries in the formal library, including the 44 under `Adder.Kernel.DynamicReturn`, used only `propext` and `Quot.sound`. Zero forbidden tokens in formal Lean sources. |
| Six-route showcase | 24 manifest vectors and 60 Lean versus revm fuzz calls passed. The optimized deployment passed 14 additional byte-for-byte payload checks. |
| ABI tooling | All six JSON output lists matched. Solidity export succeeded. All 20 Foundry codec round trips passed. |
| Proofs and audit | Mixed static widths, the six-route project and the region-backed slice passed verification, two built-in tamper checks each and kernel replay. Four additional runtime mutations failed audit and four failed verification. |
| `make -C examples/highlevel bench` | Passed all byte, result and gas assertions |
| `make check` | All six suites and seven example directories passed |
