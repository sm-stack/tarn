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
import closure of the executable spec from that checkout. It imports Tarn through the local `../../formal` package and uses the
[shared codec](../abi/README.md) for ABI proofs. `Osaka.callFree_dispatch_agrees`
connects canonical inputs and the checked handler result to the output of
a successful call-free EthLib frame. [The dispatch example](Bridge/Examples.lean)
constructs a successful four-gas frame for a method accepting the word 7
and proves its empty return decodes correctly. This standalone package needs neither Mathlib nor VCVio.

`make check-bridge` fails if `.upstream/` is missing. Otherwise it runs
`lake build` in `bridges/ethlib/`, including [regression tests](Bridge/Examples.lean)
and [46 axiom checks](AxiomsCheck.lean) using `#guard_msgs`. The offline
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

## ABI results for local contracts

[Bridge/ABI.lean](Bridge/ABI.lean) constructs `inputOf` using EthLib Keccak.
With `callFree true code 0 = true`, modeled execution, matching code and a
successful frame, `Osaka.callFree_agrees` supplies `SameOutcome`.

The execution result is equality between the modeled payload and EthLib's
output bytes. `Osaka.callFree_abi_agrees` uses a known encoding of the
modeled payload to establish `z.output = encodeTuple ts vs`.
`Osaka.callFree_returns_abi` assumes that output equality and recovers
the modeled return words for a word-returning entry. In both cases,
`decodeTuple ts z.output = some vs` follows directly from the equality,
`WellFormed ts vs` and `decodeTuple_encodeTuple`. Neither wrapper infers
canonical calldata from execution.

`Osaka.Examples.returns_bool` applies the first ABI wrapper to an eight-byte
program returning true. These wrappers do not establish frame success.

## Level 3 EthLib execution

The [SPHINCS-160 composition](../../benchmarks/lean-sphincs-160/README.md#level-3-ethlib-execution) proves canonical output equivalence and general acceptance for successful frames.

The optional [XMSS composition](../../benchmarks/lean-xmss-160/bridge/Composition.lean)
uses the strict scan on the generated runtime. Its separate benchmark
package imports lean-xmss, VCVio and Mathlib. See the
[Level 3 theorem and checks](../../benchmarks/lean-xmss-160/README.md#level-3-ethlib-execution)
for the external dependencies and reproduction steps. The XMSS theorem
assumes `msg.data.size < 2^256` to recover the exact natural-number length
from the entry's modular `CALLDATASIZE`. Its local statement boundary
counts the whole codec once and declaration spans for other definitions.

| Source | Definitions with line counts | Lines |
| --- | --- | ---: |
| Shared ABI | Entire `SolidityABI.lean`, counted once across contracts | 148 |
| Osaka Decode, Loop | `Frame` 1, `Msg` 1, `children` 5, `execute` 2 | 9 |
| Osaka Frame, Memory | `start` 2, `Executes` 2, `bytes` 1 | 5 |
| XMSS Oracle | `run` 1, `concrete` 4 | 5 |
| XMSS Composition | `runtimeNumber` 6 (including elaborator), `runtime` 2 | 8 |
| **Total** | **One shared file plus 27 definition lines** | **175** |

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
