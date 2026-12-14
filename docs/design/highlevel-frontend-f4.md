# Stage f-4 · Functional contracts and typed calldata

The [showcase](../../examples/highlevel) uses one Lean source file per contract.
With the same entry checks, the new Sum, Merkle, BabyScalar and array pipeline
produce the same bytes as their imperative counterparts. The two typed ABI
entries have measurable extra costs, including a small Merkle remainder cost.

## Source comparison

Counts include nonblank definition lines, the ABI attribute and the unroll
option. They exclude imports, namespace setup, comments and proof commands.
Sum counts `sumFrom` and `sumChecked`. Merkle counts `hashPair`, `rootFrom`
and `verifyChecked`. The excerpts show the operations that changed.

| Contract | Before | After | Lines |
|---|---|---|---:|
| [Sum](../../examples/highlevel/src/Main.lean) | `iterate n (0, first) fun _ (acc, pos) => (acc + cd pos, pos + 32)` | `xs.foldl cd 0 (fun acc x => acc + x)` | 12 → 4 |
| [Merkle](../../examples/highlevel/merklePath/src/Main.lean) | `keccak cd [choose first b a, choose first a b]` inside a cursor loop | `if b < a then keccak cd [b,a] else keccak cd [a,b]` inside `proof.foldl` | 15 → 6 |
| [BabyScalar](../../examples/highlevel/baby/src/Main.lean) | `(cd (2080 + 32 * i) >>> shift) &&& 18446744073709551615` and 64 explicit reads | `b.get cd j` and `returnWords! 64 buf` | 18 → 6 |
| [Combinators](../../examples/highlevel/combinators/src/Main.lean) | [Six mutable loops](../../examples/highlevel/Imperative.lean), including `ys[i] := xs[i] * 2` | `Array.map (fun x => x * 2) xs` and five other combinators | 21 → 8 |

```lean
def babyScalar (cd : Call) : May (List Word) := do
  let s := cd 0
  let a : PackedSlice := ⟨.u64, 1⟩
  let b : PackedSlice := ⟨.u64, 1 + 64⟩
  let buf ← PackedBuf.init .u64 64 (fun j => Fp.madd BabyBear (a.get cd j) s (b.get cd j))
  return returnWords! 64 buf
```

## Osaka execution gas

Measured with release `evmrun` on revm Osaka. Sizes are deployed runtime bytes.
Gas excludes deployment and transaction intrinsic costs. Arrays contain
`0 .. n-1`. Merkle uses root 7 and leaf 9. The table uses the projects'
optimized `adder build` outputs, independent of the fast `adder test` builds.

| Contract | Bytes before → after | Gas before → after | Δ |
|---|---:|---:|---:|
| Sum, unchecked, n = 16 | 159 → 159 | 505 → 505 | 0 |
| Sum, legacy checks, n = 16 | 231 → 231 | 644 → 644 | 0 |
| Sum, legacy → typed, n = 16 | 231 → 246 | 644 → 707 | +63 |
| Minimum, old → new `if`, (9,3) | 30 → 21 | 69 → 54 | −15 |
| Minimum, old → new `if`, (3,9) or (3,3) | 30 → 21 | 56 → 54 | −2 |
| Sorted pair, manual → conditional hashes | 30 → 30 | 110 → 110 | 0 |
| Verify, unchecked, n = 16 | 242 → 242 | 1,725 → 1,725 | 0 |
| Verify, legacy checks, n = 16 | 313 → 313 | 1,861 → 1,861 | 0 |
| Verify, legacy → typed, n = 16 | 313 → 343 | 1,861 → 1,960 | +99 |
| Verify, legacy → typed, n = 17 | 313 → 343 | 1,979 → 2,081 | +102 |
| BabyScalar, 256 lanes | 959 → 959 | 51,965 → 51,965 | 0 |
| Six array operations, eight elements | 474 → 474 | 3,493 → 3,493 | 0 |

The four-turn grouping matches the original examples. Across lengths 0 through
32 the typed Sum delta is **+63**. Both versions spend 93 gas per group and
48 per remainder element. Typed Verify costs **+99 + 3 × (n % 4)**. Both spend
394 per group. The typed layout updates the cursor after the hash and spends
121 per remainder step versus 118 for the original schedule. The extra cost
is bounded at 108 gas per call. Only 99 of that is fixed. Changing the ABI
policy back to the original gives byte identity for both loops and both tails.

### Conditional words

On `b061109`, guarding the two hash inputs cost 115 gas (32 B). Choosing
between two hashes cost 125 / 118 / 118 (46 B) on `(a,b) = (9,3), (3,9), (3,3)`.
Both now match manual `choose` at 110 (30 B), with a single hash and no jump.
For unchecked Verify at depth 16 these two spellings went from 1,892 (263 B)
and 2,036 (338 B) to 1,725 (242 B) respectively.

For the isolated minimum, the original `choose` cost 54 / 61 / 61 (28 B).
Both spellings now cost **54 gas on every path** (21 B). The reader eliminates
the redundant test against zero and proves the swapped-pair hash identity.
When the only result selects between the two words just compared, the
optimizer uses the existing checked arithmetic mask. Both operands are
already needed for the comparison. Other choices can still branch, and
held memory accesses retain their path conditions. An additional Osaka run
checked the minimum against 64 pairs of boundary values and 100 seeded
random 256-bit pairs. All 164 returned the expected word at 54 gas.

## Lowering and proof scope

* `ArraySlice` carries an absolute byte offset and an element count. The fold
  advances by 32 and reads calldata directly. The optional
  `set_option adder.unroll 4` selects the existing proved four-turn form for
  scalar exports. The default remains one. `get` indexes elements.
  `BytesSlice.byteAt` and `wordAt` both take byte offsets. Reads are unchecked
  and a final partial word can include adjacent data. `bs.keccak cd` hashes
  the slice through the existing byte-slice primitive.
* Open `Adder.Prelude` for the qualified word-array forms. `Array.tabulate`,
  `map` and `zipWith` write fresh outputs in place. Zip stops at the shorter
  input. The proof generator uses both live lengths, including a pre-loop
  witness when a loop renamed an input. It adds no runtime check. Folds and
  predicates scan all entries. Flags use nonzero truth and return 0 or 1.
  Direct comparisons already have that representation.
* `returnWords!` takes a literal count and evaluates the array once. Supply at
  least that many elements. This is a static result list for a word entry.
  The typed ABI result parser still excludes array returns.
* Packed views start at word indices, least significant lane first. Supported
  widths are 16, 32 and 64. The packed writer assumes each result fits a lane.
  `Fp.add` and `Fp.mul` use full-precision modular operations. `Fp.madd` wraps
  at 256 bits before reduction to preserve the original on arbitrary calldata.
  Keeping `s` outside the callback saved 889 gas in BabyScalar.
* With `refine = true`, f-1 found no applicable equation for BabyScalar.
  Its unrestricted scalar and lanes lack the bounds required for packed
  arithmetic, and the library has no matching multiply-add loop rule.
  The [positive control](../../examples/highlevel/refinement/src/Main.lean)
  composes `Array.tabulate`, `xorLanes4` and `returnWords!`. The verified
  library candidate won at **215 gas / 85 B** versus **758 gas / 310 B**.
  Nominal `U256`, `Bytes32` and modulus-indexed `Fp` types with range
  evidence remain work for f-5.

[Showcase.lean](../../examples/highlevel/Showcase.lean) proves the source
equalities for all calls, reusing the original checks for policy comparisons.
It also checks five kernel identities by reflexivity. The typed routes check
selectors, alignment, the full head and available tail space. For example,
Sum rejects an offset of zero that the old decoder can accept.
[Canonical.lean](../../examples/highlevel/Canonical.lean) proves agreement
of the generated single-route entries with the originals for correct selectors,
zero value, canonical offsets, lengths below 2^64 and complete data.
[ArraySpec.lean](../../examples/highlevel/ArraySpec.lean) proves all six
laws against Lean arrays and lists and connects them to the entire pipeline.
The dependency guards allow only `propext` and `Quot.sound`.

## Verification

`make test` passed 255 Rust unit tests. `make check` passed six test suites
and seven example suites, including the new project integration test.
All ten showcase cases passed. The five audits each matched the optimized
bytes to `Verified.code` and rejected both tampered runtimes. `leanchecker`
replayed 16 source modules and 15 generated modules across the five projects.
The four trusted files have an empty diff against `318f68c`.

## Reproduction

From the repository root, run the following in order.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make check
make -C examples/highlevel bench
```

The benchmark rebuilds the five scalar artifacts from the new definitions
with `--turns 16`, compares bytes against the checked-in examples, and checks
results and gas on canonical calls. It also compares both minimum spellings
and both ways to write the conditional hash. It builds the two imperative array
projects with the same manifests, tests and 200-run search as the showcase,
checks byte identity and measures two seeds and three packed inputs.
The historical conditional numbers used the same expressions on `b061109`
with the same pair inputs and four-turn Verify export.
