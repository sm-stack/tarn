# Verified library refinement (f-1)

Enable the competition in `Adder.toml` with at least one representative
`[[test]]` case.

```toml
[build]
refine = true
```

For example, a contract can specify four independent modular additions on
two words. Lane zero occupies the least significant 64 bits.

```lean
import Adder.Swar
open Adder.Prelude Adder.Swar

def contract (cd : Call) : May (List Word) := do
  let x := cd 4
  let y := cd 36
  require! inRange4 KoalaBear x
  require! inRange4 KoalaBear y
  return [addLanes4 KoalaBear x y]
```

## How the proof works

1. **Source equality.** `Adder.Library` runs a separate simp set on the
   entry body, opening generated ABI handlers once. A library registers
   `@[adder_refine ←]` on a theorem of the form
   `Pre x → fast x = spec x`. The left side can also be
   `unpack (fast (pack x))`. The arrow makes the emitted expression
   use the fast side. `@[adder_fact]` registers auxiliary proofs for
   premises. Ordinary global simp lemmas do not enter these sets.
   Lean checks `contract.refined.same : contract.refined = contract`
   and the exporter checks its transitive dependencies against
   `propext` and `Quot.sound`.
2. **Reader and bytecode.** The reader composes that equality with its
   usual range-loop conversion and kernel correspondence proof. It
   publishes the resulting kernel and `contract.outcome` under the source
   entry. The existing rewrite, lowering, instruction and execution
   proofs then apply unchanged. The generator derives the claim from the
   original entry signature. In every demo the final theorem is

   ```lean
   ∀ cd, Adder.Runs cd Verified.code (Adder.Outcome.of (contract cd))
   ```

   This covers all calldata, including reverting paths. It preserves
   the words supplied to Keccak and the order of returned words.
   Gas remains an empirical measurement. The existing EVM model and
   its assumptions about chain primitives are unchanged.

The reader now reduces closed values through kernel reduction and typed
Lean decoders. This includes the reader's own acceptance predicates.
The four core files `Lang`, `Plain`, `Evm` and `Check` are unchanged.

## Premises and representation

* The successful continuation of `require!` has the corresponding
  nonzero flag as a local hypothesis through `ite_congr`. The discharger
  recognizes exact hypotheses, strict and non-strict Prelude comparisons,
  conjunctions, and decidable closed propositions. It obtains word bounds
  from `Call.word_lt` (including `arg0`, `arg1`, `argWord`) and wrapping
  add, subtract, multiply and exponentiation. `Read.bound` contributes
  inclusive endpoints for literals, masks, constant remainders and certain
  subtractions. A failed premise leaves that call alone. No new guard or
  theorem hypothesis is introduced.
* `Adder.Swar.Library` uses `inRange_ok` to turn a successful range guard
  into `InRange4`, a bound on all four lanes. `addLanes4` maps `Mod.add`
  over the lanes and reassembles the result. Its bridge to `addMod4`
  requires two word bounds, both range proofs and `p ≤ 2^62`. KoalaBear
  and BabyBear satisfy the modulus bound. Dropping the second guard permits
  noncanonical lanes, so the negative test includes `1 + (2p + 1)`.
* `xorLanes4` specifies four polynomial-basis binary field additions.
  XOR commutes with lane extraction, so `addBin` computes all four in
  one instruction for word inputs.
* `scaleRounds4` iterates four scalar multiplies on a tuple. Its bridge
  packs once with `join4`, runs a single multiplication per iteration
  and projects once with `split4`. For a scalar below 16 and at most
  eight rounds, 32-bit inputs fit. The induction maintains the bound
  `2^64 / 16^n` for each lane with `n` steps left. Shared tuple lets
  survive the transformation so each result projection uses the same loop.
  The low lane uses a mask and the high lane uses a 192-bit shift. This
  avoids two redundant operations whose removal after a loop could not
  be certified by the existing graph rewrite checker.

## Selection and replay

Refinement defaults off. With `refine = true`, a measured build tries
the ordinary exports and one extra whole-entry export, `Refined`.
Each layout must pass the manifest calls in Osaka revm. Rank by total
execution gas, then runtime bytes, preferring an ordinary export on an
exact tie. A failed optional export or an empty match set leaves the
ordinary competition available. `--fast` and builds without tests skip
refinement. Existing split-bundle fallback uses the original export.

The winning proof inputs travel with the runtime in `.adder/out/`.
An empty `<name>.frames` and a `<name>.refinement` marker containing
`library-v1` select a refined replay. Ordinary builds clear the marker.
Malformed markers and conflicting frame plans are rejected. Verification
regenerates the selected export from the project, checks the bytecode
against that kernel and rechecks the plan. Audit also checks the supplied
bytes, reruns the truncation and invalid-opcode tests, and replays the
export, artifact modules and statement with `leanchecker`.

Rules match visible calls. Arbitrary helper definitions, symbolic
inequality chains and custom predicates can require additional library
lemmas. Fusion uses a theorem for a whole region such as `scaleRounds4`.
There is no search over arbitrary sequences of operators or independent
subsets of matches. Both implementations must be readable Adder programs.
The refinement candidate uses the default frame placement. The guided
inlining search still runs on the original export.
A workload that changes its round distribution can change the winner.

## Osaka revm results

Each entry is **total execution gas / runtime bytes**. The optimizer uses
200 runs. Totals exclude intrinsic transaction gas and deployment. Both
rounds cases use the same contract and inputs `[2, 3, 5, 7]` with scalar 11.
Only the last calldata word changes. All five winners passed verification,
both tamper checks and audit replay with dependencies `[propext, Quot.sound]`.

| Manifest | Calls | Spec | Library | Winner |
| --- | ---: | ---: | ---: | --- |
| KoalaBear, valid sum and invalid lane | 2 | 528 / 215 | 326 / 138 | Library |
| Missing second range guard | 2 | 622 / 189 | No match | Spec |
| Scale, one round | 1 | 333 / 187 | 369 / 215 | Spec |
| Scale, eight rounds | 1 | 893 / 187 | 635 / 215 | Library |
| Binary addition, including bit 255 | 2 | 332 / 76 | 56 / 13 | Library |

The packed scale loop costs 38 gas per turn versus 80 for the tuple
loop. At one round conversion costs exceed the saving by 36 gas.
At eight rounds the packed version saves 258 gas and costs 28 extra bytes.

The following controls produced identical runtime bytes before and after the
change. The typed contracts and extended starter cases come from
`src/project/smoke.rs`. The nested-loop project is checked in separately.

| Control | Calls | 318f68c | f-1 |
| --- | ---: | ---: | ---: |
| Starter from `adder init` | 2 | 137 / 41 | 137 / 41 |
| Starter with wrong selector, nonpayable and wrapping cases | 5 | 330 / 41 | 330 / 41 |
| Typed mix | 3 | 626 / 128 | 626 / 128 |
| Typed routes | 5 | 2902 / 326 | 2902 / 326 |
| `tests/array/optimization` mix | 2 | 8834 / 333 | 8834 / 333 |

## Reproduce

From the repository root with the pinned toolchain, run the commands
sequentially. The integration test constructs temporary projects, asserts
both scores and the persisted choice, runs verification and audit, and
checks runtime and plan tampering and a subsequent fast rebuild.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make test
make check
cargo test --release --test project library_refinement -- --ignored --nocapture
(cd formal && for m in Adder.Read Adder.Library Adder.Swar.Library Adder.Swar Adder.SwarTest
 do lake env leanchecker "$m" || exit 1
 done)
```

For an individual project, run `adder build`, `adder profile`, `adder verify`
and `adder audit` in that order. Compare the emitted runtime hex directly
when comparing two revisions. Use the same manifest and point
`adder_path` at the corresponding checkout for each build.
