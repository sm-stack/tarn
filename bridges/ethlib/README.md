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
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$HOME/.foundry/bin:$PATH"
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1
cd bridges/ethlib
./fetch.sh
lake build
lake env leanchecker --fresh AxiomsCheck
```

The fetch script creates a shallow sparse checkout in `.upstream/`, checks
the remote, verifies HEAD against `ethlib.pin` and compares toolchains. Lake builds the
import closure of the executable spec from that checkout. Lake reads Tarn from `../../formal` and the ERC-20 modules
`Main`, `Statements` and `Spec` from `../../tests/erc20/formal` as local sources. All build products live under the bridge's `.lake/`. The manifest has
no package dependencies. Neither Mathlib nor VCVio is needed.

`make check-bridge` fails if `.upstream/` is missing. Otherwise it runs
`lake build` in `bridges/ethlib/`, including [regression tests](Bridge/Examples.lean)
and [axiom checks](AxiomsCheck.lean) using `#guard_msgs`. The offline
`make check` target runs separately. To repeat just the axiom checks after
building, run `lake env lean AxiomsCheck.lean` from `bridges/ethlib/`.
The main theorems depend on
`[propext, Classical.choice, Quot.sound]`. EthLib's `TransactionState`, `Evm`,
`step`, `runFrame` and `processMessage` already have these dependencies.
The bridge introduces no additional trusted declarations.

## Choosing a theorem

All statements below take the actual initial frame gas `g : Nat`. See
[Bridge.lean](Bridge.lean) for the full signatures.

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

## Phase C stateful frames

Import `Bridge.StateRun` for the pinned TxProto interpreter, `Bridge.Block` for
the optional block reads and `Bridge.Token` for the ERC-20 application. Names in
this section are relative to `Osaka.Tx` unless qualified. The stateless API in
`Bridge` still uses `Osaka`.

`Rel cd m e` adds three pieces to `Osaka.StateRel m.toMachine e`.

* `Env` extends `Inputs` with the low 160 bits of caller and self, the static
  flag and all eleven fields of `context e.message`. Storage uses
  `currentTarget`, including when the code address differs.
* `World` compares all 256-bit keys in the current account, using big-endian
  keys and word-masked values. It reads EthLib's layered `getStorage` and
  `getTransientStorage` and compares the account balance and ordered frame
  logs. Each Tarn log gets the current address, 32-byte topics and the exact
  data bytes. An initial log prefix must already match that encoding. Usually
  both lists start empty. Transient storage is frame input within a transaction.
  Reset between transactions is external.
* `ret` compares the entire return buffer, even for a short copy window.

`Execution` packages code equality, the initial environment and world, actual
`Executes`, `Matching` and `Supported`. The latter restricts extension bytes at
running suffixes ending in the original result to local instructions and
requires the return buffer length to fit in a word at RETURNDATASIZE. It is a
path premise, including for the token. `Closed` excludes open request nodes.
The result `Agree` compares RETURN bytes (word or raw) and the final `World`,
or REVERT error and data. A modeled halt excludes success. The proof does
not identify error codes for every exceptional halt.

| Theorem | What it proves |
| --- | --- |
| `segment_agrees`, `lift_segment` | Simulation from a related suffix and from a fresh bytecode frame |
| `runs_refines_ethlib_fusaka` | Exact mode with a closed TxProto run and `Funded` |
| `no_oog_forgery_under_arbitrary_gas` | Any successful execution under `Discipline` agrees with the supplied closed run, including its storage, transient storage and logs |
| `halt_rejected` | A modeled halt cannot succeed under the same discipline |
| `static_halt`, `static_no_commit` | With valid operands TxProto halts on a protected static operation. EthLib exceptionally halts at a static SSTORE, TSTORE or LOG0–4 even without a gas bound |
| `rollback`, `zero_status_no_commit`, `child_oog_no_commit` | After failure, EthLib's `rollbackOnError` followed by `incorporateChild` restores the snapshot's persistent writes, clears, account writes and transient map and retains the parent's logs |

`Funded` includes `Osaka.Paid`. Additionally it rules out an error-bearing
next frame on extension steps. SSTORE can use `keepReads` to return an
exceptional halt inside `.ok (.next …)`. Gas and depth sufficiency are
semantic conditions on an execution, with no numerical bound computed here.
Use the separate static theorem for forbidden operations, since `Paid`
excludes step errors. A failed raw frame can still contain tentative changes.
`NoCommit` concerns the rollback and incorporation functions applied to that
frame with the supplied pre-message snapshot and parent. It makes no claim
about refunds, access accounting, simulation logs or final transaction receipts.

`Osaka.simulate_effects` strengthens the stock simulation to preserve the
world fields and logs of a stateless run. `closed_child` uses this result for
ordinary satellites and the actual EthLib precompile runner for precompiles.
`Osaka.resume_effects` handles success and rollback. This proof uses
`Osaka.single_step`, `TxProto.liftStep` and the recursive stock `Tarn.exec`
inside `segment`. `TxProto.lift_exec` alone covers only a wholly stateless
run. The arbitrary-gas result assumes a Tarn run. It does not construct a
reverse run from arbitrary Osaka bytecode. Discipline is still a caller
obligation.

### Block reads and Phase D

At the pinned base, `TxProto.Op` has no BlockCtx constructors.
`block_unsupported` proves `decodeAt = none` for every such byte, any tail
and PC. `Read.action` therefore defines a bridge-local transition on the same
TxProto state. `block_step` checks ORIGIN, GASPRICE, BLOCKHASH, COINBASE,
TIMESTAMP, NUMBER, PREVRANDAO, GASLIMIT, CHAINID, BASEFEE and BLOBBASEFEE
against the actual Fusaka step. `prefix_agrees` composes them with non-call
TxProto steps before a closed TxProto suffix, which can include calls. This
does not certify those reads as part of the pinned `TxProto.Runs`. When the
decoder gains these instructions, connect its cases to the read proofs.

Phase D needs a relation on open CALL and open STATICCALL replies, including
target resolution, value transfer, depth failures, reentrancy, nested changes
to the caller's storage, log emitter identities and rollback across frames.
The current proof covers only stateless satellites and precompiles for closed
STATICCALL. It starts after message setup and assumes an execution returning
a frame. It excludes transaction validation and host aborts.

### ERC-20

`Witness.lean` is the generated 1,235-byte runtime and cut. The original
`Statements.lean` checks the layout and replays its certificate locally.
To regenerate and compare the witness with Cargo installed, run
`./token.sh` here. Cargo output and generated comparison files go under
`.lake/`. Normal proof builds use the checked-in witness and require no Rust
build. The Lean proofs check the proposed code independently of the optimizer.

`Token.dispatch_closed` proves closure for all seven entries, including
invalid inputs. `Token.runtime` and `Token.successful_runtime` apply
`Verified.bytecode` to the two execution modes. `Token.initialization`
assumes fresh zeroed persistent slots, a valid non-static initialization call
and separation of the flag from the owner's key. The deployment factory must
install this code and initialize atomically before exposing the contract.
Factory behavior, authorization of the first caller and deployment are
external. `Token.reinitialization` proves an empty revert and rollback for
an already set flag. `Token.approval` and `Token.transferFrom_result` expose
the approval and finite/infinite allowance results.

`Token.conservation` transports `TokenSpec.runtime_conservation` for enabled
transfers between distinct addresses under its local slot separation
hypotheses. `Token.storage_conservation` states the sum of the two balances
and unchanged supply directly on EthLib storage, alongside the success word.
This is a single-call, two-balance statement. No global injectivity of
Keccak, induction over transaction histories or aggregate supply invariant
is claimed.

### Kernel replay and dependencies

`AxiomsCheck` imports `Bridge.Examples`, `Bridge.Block` and `Bridge.Token`.
Lean 4.36 accepts one root per `--fresh` invocation and replays all constants
in that root and its transitive imports into an empty environment. This
covers every bridge module, the token certificate and the stateless tests.
The guarded messages in [AxiomsCheck.lean](AxiomsCheck.lean) check these
Phase C results alongside the original checks. The EthLib frame interface
already uses `Classical.choice`. No extra trusted declaration is introduced.

```text
'Osaka.resume_effects' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.simulate_effects' depends on axioms: [propext, Classical.choice, Quot.sound]
'Verified.bytecode' depends on axioms: [propext, Quot.sound]
'TokenSpec.runtime_conservation' depends on axioms: [propext, Quot.sound]
'Osaka.Tx.Env.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.World.sstore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.World.tstore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Exceptional.failed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.caller_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.address_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.sload_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.tload_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.tstore_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.sstore_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.log_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.retCopy_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.retSize_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.extension_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.closed_child' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.World.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.segment_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.lift_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.runs_refines_ethlib_fusaka' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.no_oog_forgery_under_arbitrary_gas' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.halt_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.rollback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.zero_status_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.child_oog_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.static_halt' depends on axioms: [propext, Quot.sound]
'Osaka.Tx.static_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.block_unsupported' does not depend on any axioms
'Osaka.Tx.block_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.prefix_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.dispatch_closed' depends on axioms: [propext, Quot.sound]
'Osaka.Tx.Token.runtime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.successful_runtime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.initialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.reinitialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.approval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.transferFrom_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'Osaka.Tx.Token.storage_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
```
