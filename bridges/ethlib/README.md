# Tarn and Osaka frame refinement

This Lean 4.36.0 package relates the unmodified Tarn bytecode interpreter to
[ethereum/EthLib at 8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e](https://github.com/ethereum/EthLib/tree/8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e)
at `Fork.fusaka`. Import `Bridge` and use the `Osaka` namespace.

**The unrestricted reverse implication is false.** With six gas, Osaka executes
`58 5f 5f f3` (PC, PUSH0, PUSH0, RETURN) and returns zero bytes without a call.
Tarn cannot decode PC. `Examples.coverage_needed` proves both facts against the
interpreters. For verified bytecode, use `verified_bytecode` directly. It needs no
separate instruction coverage proof.

## Build

From the repository root with Git and elan installed, fetch the pinned
sources once and run the bridge checks.

```sh
bridges/ethlib/fetch.sh && LEAN_NUM_THREADS=2 make check-bridge
```

The fetch script creates a shallow sparse checkout in `.upstream/`, checks
the remote, verifies HEAD against `ethlib.pin` and compares toolchains. Lake builds the
import closure of the executable spec from that checkout. It reads just
`Tarn.Lang`, `Tarn.Plain` and `Tarn.Evm` from `../../formal` as a local source
library. All build products live under the bridge's `.lake/`. The manifest has
no package dependencies. Neither Mathlib nor VCVio is needed.

`make check-bridge` fails if `.upstream/` is missing. Otherwise it runs
`lake build` in `bridges/ethlib/`, including [regression tests](Bridge/Examples.lean)
and [39 axiom checks](AxiomsCheck.lean) using `#guard_msgs`. The offline
`make check` target runs separately. To repeat just the axiom checks after
building, run `lake env lean AxiomsCheck.lean` from `bridges/ethlib/`.
The main theorems depend on
`[propext, Classical.choice, Quot.sound]`. EthLib's `TransactionState`, `Evm`,
`step`, `runFrame` and `processMessage` already have these dependencies.
The bridge introduces no additional trusted declarations.

## Choosing a theorem

All statements below take the actual initial frame gas `g : Nat`. See
[Bridge/Frame.lean](Bridge/Frame.lean) for the full signatures.

| Theorem | Additional evidence | Conclusion |
| --- | --- | --- |
| `runs_refines_ethlib_fusaka` | Tarn `Runs`, exact matching and `Paid` | Same halt, error and bytes, including REVERT data |
| `successful_run_agrees` | Tarn `Runs`, successful Osaka result and `Discipline` | Exact output agreement for arbitrary gas |
| `successful_run_reflects` | Successful Osaka result, `Discipline` and `Covered` | Constructs a Tarn run with the same output, including raw bytes |
| `no_oog_forgery_under_arbitrary_gas` | As above, plus output length divisible by 32 | `Runs cd code (.returns (words z.output))` |
| `verified_bytecode` | `∀ cd, Runs cd code (Outcome.of (entry cd))`, successful Osaka result and `Discipline` | Some `ws` satisfies `entry cd = .ok ws`, `Runs cd code (.returns ws)` and `bytes z.output = wordsBytes ws` |

## What the premises mean

- `Executes` starts at the ordinary bytecode frame after message setup. It uses
  EthLib's `startFrame`, `runFrame`, `step .fusaka` and recursive message runners
  with the official single-counter `Nat` meter. A run must produce a frame.
  Transaction validation, top-level precompile selection and transaction state
  equivalence are outside the statement.
- `StateRel` identifies `Tarn.Machine` with the running frame's PC, top-first
  unsigned stack and memory extended by zeros. It requires a clean error field,
  whole-word memory size and the actual jump flags. `Inputs` fixes total
  zero-padded calldata, size, value and Keccak modulo 2^256. Code is the byte
  list of the frame.
- [Matching](Bridge/Boundary.lean) checks environment reads at execution
  suffixes, including nested frames. EXTCODECOPY uses the low 160 bits.
  Tarn rejects STATICCALL operands at or above 2^160. Osaka masks them
  and can resolve delegated code or remap precompiles. The selected ordinary code or
  enabled precompile must agree. Tarn's abstract precompile function must
  match the real result for the input. Exact mode includes failures. Success
  mode requires matching only in successful invocations and for successful
  children. No ordinary child outcome is assumed.
- `Paid` excludes step and resume errors and requires each STATICCALL to
  actually launch a child. The depth limit can skip a call even with ample gas.
  Ordinary reverts are allowed. Exact precompile failures must match the oracle.
- `Discipline` requires a zero status on the caller stack to lead to REVERT or
  an exceptional halt in that invocation. It is a semantic obligation on the
  caller and its nested code. A bytecode theorem alone does not establish it.
  No lower bound on gas and no success assumption on subcalls is needed.
- [Covered](Bridge/Reverse.lean) requires decoding only on successful paths,
  all-ones STATICCALL gas operands, 160-bit addresses and nonempty ordinary targets. It assumes
  no Tarn run. Tarn omits STOP, fall-through, SIGNEXTEND, EXTCODEHASH and
  INVALID, and rejects short PUSH data and non-byte immediates. Osaka zero-pads
  short PUSH data. Its code already consists of bytes. For a
  non-word-sized RETURN Tarn uses `.raw`.

## Call-free certificates

[CallFree](Bridge/CallFree.lean) supplies two kernel-checkable shortcuts.
Start the scan with zero pending PUSH bytes. For any result frame and gas,
`callFree false (bytes msg.code) 0 = true` proves `discipline_of_callFree`.
With `true` the scan also excludes EXTCODECOPY, so
`matching_of_callFree` supplies `Matching` for every chain and mode.
Neither lemma needs an execution or success premise. The hash clause is
part of `Inputs` and still applies.

The scan accepts Tarn-decodable non-call instructions, STOP and INVALID.
It is sufficient and conservative. It checks even unreachable instructions,
skips PUSH data and rejects truncated pushes. The proof tracks the current
suffix across every live `Visit`, including dynamic jumps through the
JUMPDEST table. A terminal step has no live successor. The strict scan
therefore excludes both external account reads and child frames.

The [XMSS composition](../../benchmarks/lean-xmss-160/bridge/Composition.lean)
uses this strict certificate on the actual generated runtime. See the
[benchmark instructions](../../benchmarks/lean-xmss-160/README.md#level-3-ethlib-execution)
for the generated artifact and cache setup.

## Level 3 EthLib execution

In `Bridge.Fusaka`, the following implications hold for every Fusaka
message, transaction state, substate, initial gas amount and result frame.
The first uses the generated runtime directly. The second has no Tarn
compiler or interpreter definitions even in the definitions of its inputs.

```lean
variable {msg : Osaka.Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Osaka.Frame}

theorem ethlib_returns_one_implies_spec_true
    (eth : Osaka.Executes msg s u g z) (code : Verified.code = Osaka.bytes msg.code)
    (success : z.error = none) (one : Osaka.bytes z.output = wordsBytes [1]) :
    ValidABI msg ∧ run concrete (Spec.verify (publicKey msg) (payload msg) (signature msg)) = true

theorem frame_acceptance
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (success : z.error = none) (one : Osaka.bytes z.output = List.replicate 31 0 ++ [1]) :
    ValidABI msg ∧ run concrete (Spec.verify (publicKey msg) (payload msg) (signature msg)) = true
```

`input_ok` constructs the call from the message and uses EthLib's EVM
Keccak for the chain hash. `Bridge.runtime_local` checks 8,653 bytes
with kernel reduction. The scan skips PUSH operands, including embedded
`0xfa` and `0x3c`. Thus `Osaka.discipline_of_callFree` and
`Osaka.matching_of_callFree` discharge the control-flow and external
environment conditions. No precompile, satellite or gas bound is assumed.

EthLib and leanXMSS implement Keccak separately. The equality of their
hashes on arbitrary input needs a proof. `Bridge.KeccakEquiv.digest`
relates all 24 rounds, little-endian lanes, full 136-byte blocks, final
padding (including both suffix bits in one byte) and the 32-byte digest.
`keccak_word` proves the big-endian word conversion and `hash_matches`
supplies the Level 2 oracle agreement. There is no hash hypothesis.

The result concerns a successful ordinary bytecode frame after message
setup. It derives the ABI checks from the returned word, with calldata
size taken modulo 2^256 as in the entry. It does not establish deployment,
transaction admission, sufficient gas, or cryptographic security.
`runtimeNumber` elaborates to a numeral from the generated artifact.
`runtime_eq` independently checks its entire big-endian expansion against
`Verified.code`. The runtime equality in either theorem still needs to be
checked against the code being executed.

### Statement boundary

Each theorem has **40 local definition lines**. Count physical declaration
spans including type aliases and bodies, excluding preceding documentation,
imports, blank separators, proofs and external dependencies (Lean, EthLib,
leanXMSS and its libraries). The first four rows are shared, totaling 32.

| Source | Definitions with line counts | Lines |
| --- | --- | ---: |
| Osaka Decode, Loop | `Frame` 1, `Msg` 1, `children` 5, `execute` 2 | 9 |
| Osaka Frame, Memory | `start` 2, `Executes` 2, `bytes` 1 | 5 |
| FrameABI | `data` 1, `word` 1, `ValidABI` 5, `publicKey` 1, `payload` 1, `signature` 1 | 10 |
| Layout, Oracle | `Data` 1, `slice` 2, `run` 1, `concrete` 4 | 8 |
| Generated Statements and Tarn Evm, first theorem only | `Verified.code` 1, `bytesRev` 3, `bytesOf` 1, `wordsBytes` 3 | 8 |
| Composition, second theorem only | `runtimeNumber` 6 (including elaborator), `runtime` 2 | 8 |

`Inputs`, `Matching`, `Matches`, `Discipline`, `Call`, `Chain` and `Runs`
each contribute zero statement lines. Both proofs use the compiler's
correctness theorem internally. These counts measure local source to
review for the statements, excluding the proofs and their dependencies.

### Level 3 checks

After generating the benchmark proof and setting up the Level 2 cache
as described in the benchmark reproduction steps, run from the repository root.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$HOME/.foundry/bin:$PATH"
bridges/ethlib/fetch.sh
cd benchmarks/lean-xmss-160/bridge
lake build
lake build Composition
lake env lean Composition.lean
lake env leanchecker --fresh Composition
```

The optional target shares Level 2's Tarn dependency. The default build
continues to work without an EthLib checkout. The standalone Osaka package
keeps separate Lake outputs.

On Lean 4.36.0, both builds passed (7,530 and 7,886 jobs), all nine
composition guards passed, and `lake env leanchecker --fresh Composition`
exited 0 in 18 min 47 s. The standalone Osaka build passed all 39 guards
and `lake env leanchecker --fresh AxiomsCheck` exited 0.
The composition guards check these
`#print axioms` results.

```text
'Bridge.runtime_local' does not depend on any axioms
'Bridge.Fusaka.runtime_eq' does not depend on any axioms
'Bridge.KeccakEquiv.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.input_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.valid_eq' depends on axioms: [propext, Quot.sound]
'Bridge.Fusaka.keccak_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.hash_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.ethlib_returns_one_implies_spec_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.Fusaka.frame_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof route

[Decode](Bridge/Decode.lean) checks all 256 bytes in the kernel.
[Refinement](Bridge/Refinement.lean) proves `single_step` by dispatch, with
separate call preparation and resumption. [Call](Bridge/Call.lean) connects the
child gas to the actual payment. After memory and access costs, a STATICCALL
grants the smaller of the request and `left - left / 64`. Memory costs
`3*w + w^2 / 512` for `w` rounded-up words, charged by difference.
A failed child pushes zero, including on out-of-gas. The discipline therefore
rules out that continuation in a successful parent. [Loop](Bridge/Loop.lean)
unfolds EthLib's own interpreter. Forward simulation inducts on Tarn fuel.
Reverse simulation inducts on EthLib's decreasing measure and combines the
child and continuation fuel witnesses.
