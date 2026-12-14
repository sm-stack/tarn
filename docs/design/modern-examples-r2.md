# Modern examples, stage r-2

Against `2729dee`, **zero gas regressions in 370,205 paired Osaka calls**.
Return bytes, revert status and revert bytes agreed, including 74,963 reverts.
31,240 calls got cheaper and 338,965 tied. Only `exp64/pow` changed runtime
among the 20 checked-in example kernels. It saved 30 bytes and up to 64 gas
per call. The compiler, cost model and trusted Lean files were unchanged.

## Source changes

| Example | Before | After |
|---|---|---|
| calldata | Explicit `wadd`, `wmul`, nested `.require` and `wiszero` | Scoped word operations in Sum, Horner and Peek. Array offsets start at `off + Cursor.afterSelector`. Sum uses ordered `require!` guards. Horner uses `ensure` to preserve its field input. |
| merkle | Word primitives for offsets, ordering and guards | The same array checks as Sum with a 100-byte head. Comparisons produce word flags for `choose`. Indexed hashing still extracts one bit. |
| exp64 | Three repeated calldata reads, nested outcomes and a final `choose` | Bind the three ABI words as entry arguments. Check their full widths with `&&`. Return early for zero base and oversized exponent. Keep the original tables and narrowing masks. |
| math | A final selection between short and long division, nested word primitives in GF multiplication | `require! prod1 < d` followed by `if !prod1 then return [prod0 / d]`. Scoped shifts, products and XOR in both GF kernels. Compute `every5` before opening the scope because its intermediate exceeds 256 bits. |
| clz, rom | Existing Adder projects | Audited and rebuilt unchanged, including binary search and inline ROM variants. |

For example, the first three nested requirements in `sumChecked` become
`require! !(callValue cd) && size >= 36 && off < 2 ^ 64`. The macro checks
each in order. The next checks still bound the length word, count and end of
the array. Sum, Verify, Pow and MulDivPlain now express failure through
`May (List Nat)`. Their `Runs` statements use `Outcome.of` and quantify over
every call. The external ABI is unchanged.

The six explicit `Build` kernels remain independent examples of that API,
including the byte-for-byte comparison with `mulDivPlain`. The `tests/do`
comparison kernel initially exceeded the new Pow size by 18 bytes. Giving
it the same entry arguments kept its explicit throws and two-sided branch.
It went from 6,136 to 6,118 bytes, with 49,016,607 → 48,678,226 gas on its
21,512 differential calls. Its size check now requires identical runtime
**and** gas files. These test-suite calls are separate from the example totals.

## Where the shorter spelling lost

- No decoder here requires an exact end. `readExact!` and `Cursor.requireEnd`
  would reject accepted suffixes. Pow reads three padded ABI words and checks
  the high bits. A packed `u128` reads only 16 bytes. Selectors remain unchecked.
  `abiUintArray` also enforces alignment and a minimum relative offset. The
  existing decoders allow gaps, unaligned offsets and even offsets into the
  head when the other bounds hold. Unchecked reads retain EVM zero padding.
- A four-way checked Sum using `Cursor.readWord` and `Cursor.takeWords`
  cost **347 vs 272 gas** on an empty array. Generic room checks and the
  masked count added work after the ABI bounds. The retained 64-bit caps
  let the decoder check the end directly without overflow.
- The `May` Horner trial shrank 306 → 258 bytes but cost up to **31 more gas**
  across 5,000 valid calls. The graph loaded `x` as a word and converted it
  for the loops. `ensure` retained the original field input and identical graph.
- Moving `require! x || y` ahead of Pow's zero-base branch tested `x` twice
  and raised `pow(0,1,1)` from 227 to **232** gas. Checking `y` only inside
  that branch costs **198**. The remaining bitwise operations select actual
  bits or combine word fragments. No loop had a valid early exit.

## Osaka measurements

Each row gives runtime bytes and **total execution gas** for its recorded
calls, before → after. Ranges include reverts. Repeated inputs count each
time a target runs them. The gate compared individual calls, including
the calldata digest, outcome and gas, before adding the totals.

| Runtime | Bytes | Calls | Reverts | Gas total | Gas per call |
|---|---:|---:|---:|---:|---:|
| `calldata/horner-checked` | 306 → 306 | 25,000 | 11,665 | 13,348,649 → 13,348,649 | 46–1,580 |
| `calldata/horner` | 236 → 236 | 10,000 | 0 | 8,171,346 → 8,171,346 | 166–1,461 |
| `calldata/peek` | 25 → 25 | 11,000 | 0 | 671,000 → 671,000 | 61 |
| `calldata/sum-build` | 73 → 73 | 10,000 | 0 | 6,246,784 → 6,246,784 | 70–1,174 |
| `calldata/sum-checked` | 231 → 231 | 25,000 | 11,665 | 8,390,491 → 8,390,491 | 37–881 |
| `calldata/sum` | 159 → 159 | 10,000 | 0 | 4,395,448 → 4,395,448 | 133–742 |
| `merkle/pair` | 30 → 30 | 6,000 | 0 | 660,000 → 660,000 | 110 |
| `merkle/step-at` | 33 → 33 | 11,000 | 0 | 1,243,000 → 1,243,000 | 113 |
| `merkle/verify-at` | 274 → 274 | 10,005 | 0 | 23,490,724 → 23,490,724 | 151–4,514 |
| `merkle/verify-checked` | 313 → 313 | 35,005 | 18,330 | 39,290,300 → 39,290,300 | 43–4,225 |
| `merkle/verify` | 242 → 242 | 15,005 | 0 | 32,024,761 → 32,024,761 | 146–4,089 |
| `math/checked` | 120 → 120 | 21,011 | 9,217 | 2,834,858 → 2,834,858 | 108–163 |
| `math/gf128-bits` | 2,010 → 2,010 | 11,006 | 0 | 49,868,186 → 49,868,186 | 4,531 |
| `math/gf128` | 608 → 608 | 11,006 | 0 | 14,208,746 → 14,208,746 | 1,291 |
| `math/ints` | 60 → 60 | 16,063 | 0 | 15,306,051 → 15,306,051 | 177–1,777 |
| `math/log2` | 109 → 109 | 11,000 | 0 | 2,156,000 → 2,156,000 | 196 |
| `math/muldiv-plain` | 147 → 147 | 16,000 | 5,864 | 3,371,256 → 3,371,256 | 95–404 |
| `math/muldiv` | 147 → 147 | 26,006 | 6,588 | 5,909,708 → 5,909,708 | 95–404 |
| `math/words` | 96 → 96 | 16,000 | 0 | 3,728,000 → 3,728,000 | 233 |
| `exp64/pow` | 6,148 → 6,118 | 27,024 | 11,285 | 76,131,607 → 75,168,081 | 49–5,833 → 49–5,777 |
| `clz/bitLength` | 14 → 14 | 5,520 | 0 | 165,600 → 165,600 | 30 |
| `clz/scan256` | 210 → 210 | 5,520 | 0 | 2,438,471 → 2,438,471 | 351–450 |
| `rom/external` | 144 → 144 | 5,262 | 5 | 15,282,346 → 15,282,346 | 32–2,907 |
| `rom/inline` | 614 → 614 | 5,260 | 4 | 1,088,178 → 1,088,178 | 32–207 |
| `exp64/Asks→pow` | 309 → 309 | 5,512 | 340 | 43,624,056 → 43,318,819 | 177–9,054 → 177–8,998 |
| `clz/Caller→bitLength` | 217 → 217 | 5,000 | 0 | 14,620,000 → 14,620,000 | 2,924 |
| `clz/Caller→scan256` | 217 → 217 | 5,000 | 0 | 16,687,748 → 16,687,748 | 3,311–3,344 |
| `rom/Caller→external` | 217 → 217 | 5,000 | 0 | 29,110,000 → 29,110,000 | 5,822 |
| `rom/Caller→inline` | 217 → 217 | 5,000 | 0 | 15,610,000 → 15,610,000 | 3,122 |
| **All calls** | | **370,205** | **74,963** | **450,073,314 → 448,804,551** | |

Caller rows give the caller's size and include the whole external call.
External ROM also uses a separate 513 → 513 byte data contract. The table
uses optimized builds. Separately, `adder test` uses fast builds. CLZ was
14 → 14 bytes and 30 → 30 gas for each of its three cases. External ROM
was 146 → 146 bytes plus the same ROM, with 2,913 → 2,913 gas for the valid
case and 61 → 61 for the invalid index.

On the manifest inputs the optimized ROM calls cost 2,907 and 61 gas
externally, 207 and 61 inline, unchanged in both builds. Binary search
cost 351, 362 and 450 gas for zero, one and the full-width word on both
revisions.

Direct Pow saved gas on 26,024 calls and tied on all 1,000 calls sending
value. Through Asks, 5,216 improved and 296 tied. For example,
`pow(1,1,1)` went from 4,711 to 4,647, `pow(1,2,1)` from 2,753 to 2,689,
and the empty reverts for `(0,0,1)` and `(1,1,0)` from 178 to 169 and
142 to 133 respectively. The model's maximum went from 5,949 to 5,891.
The fixture runs did not reach that maximum.

## Verification and reproduction

- `make test` passed 253 tests with 17 ignored by default. Full
  `make check` passed opcode parity, all six test suites and all six
  examples. This includes the CLZ and ROM project audits for both
  variants and the Pow packaging tests.
- Captured the baseline before editing. Rebuilt the four Lake packages with
  their `make regen` workflows and the two projects with `adder build`.
  Compared all resulting runtime files with the measured snapshots.
- For each revision, ran `make cost` (includes `diff`) in each Lake example,
  plus `make gas` in math and merkle. A temporary copy of the repository's
  `evmrun` logged the Adder side, both sides of the GF comparison and the
  Asks caller. Replayed the CLZ and ROM vectors from `src/project/smoke.rs`
  and project cases with the same Osaka `World`, including both CLZ entries
  on the three manifest inputs. Figures exclude intrinsic transaction gas,
  deployment, solver trials and deliberate corruption tests.
- Separately compared 2,064 ABI probes with and without value, varying
  truncation, suffixes, selector, offset, length and word boundaries.
  Checked Sum (460), Horner (524), Verify (588) and Pow (492) all agreed.
  No probe used more gas.
- Also replayed the seven fixed Forge packaging vectors in Osaka, separately
  from the table. Direct Pow used 18,539 → 18,244 gas. The packaged
  `AsksCompiled` caller (610 → 610 bytes) used 47,648 → 47,353 gas. All
  14 calls got cheaper. Forge's additional 256 fuzz runs checked behavior.
- Temporary Lean comparisons imported the final modules and put the
  original definitions from `git show 2729dee:…` in a separate namespace.
  All 14 plain entry results agree for arbitrary `cd : Call`, including
  `Outcome.of` where appropriate. Bytecode statements retain the
  `[propext, Quot.sound]` guards. These proofs cover the Lean model.
  Solidity equivalence, real Keccak and gas are tested empirically.
- Replayed 37 example modules individually with `lake env leanchecker`
  (11 calldata, 7 merkle, 3 exp64, 16 math), plus the three updated
  `Do` modules. This includes every generated artifact and Statements module.

The 14 plain entries live in multi-entry Lake packages. To run `adder check`
on each one, use a scratch project per entry and omit just the explicit
`plain_kernel` commands, which the project driver supplies. For example,
from the repository root, with the release binary built, run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
root=$PWD
mkdir -p .context/tmp
dir=$(mktemp -d "$root/.context/tmp/check-sum.XXXXXX")
mkdir "$dir/src"
sed '/^plain_kernel /d' examples/calldata/formal/Calldata/Sum.lean > "$dir/src/Main.lean"
printf 'name = "sumChecked"\nentry = "Calldata.sumChecked"\nadder_path = "%s"\n' "$root" > "$dir/Adder.toml"
(cd "$dir" && "$root/target/release/adder" check)
```

All 14 checks and the two in-place project checks passed twice. The final
warm runs reported 156–205 ms each. The six low-level Build kernels go
through their Lake checks. To repeat the gas comparison on the only changed
example runtime, run `make -C examples/exp64 cost` first to produce the
edge inputs, then

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
mkdir -p .context/tmp
git show 2729dee:examples/exp64/artifacts/pow.hex > .context/tmp/pow-old.hex
target/release/evmrun diff .context/tmp/pow-old.hex examples/exp64/artifacts/pow.hex \
  3 5000 fc58222a in:examples/exp64/out/edges3.txt each
```

Repeat with the other input flags from the example's `diff` target.
`each` reports the number of calls that cost more and the largest increase.
