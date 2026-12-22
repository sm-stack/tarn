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
and [127 axiom checks](AxiomsCheck.lean) using `#guard_msgs`. It then runs
`lake env leanchecker --fresh --verbose AxiomsCheck` over the entire
stateless and stateful import closure. The offline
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

## Phase C stateful frames

Import [Bridge.StateRun](Bridge/StateRun.lean) for the frozen v2 Tx model
and [Bridge.Token](Bridge/Token.lean) for the ERC-20 application. Names in
this section are relative to `Osaka.Tx` unless qualified. The stateless API in
`Bridge` still uses `Osaka`.

`Rel cd m e` adds three pieces to `Osaka.StateRel m.toMachine e`.

* `Env` extends `Inputs` with the low 160 bits of caller and self, the static
  flag and all fields of `context e.message`. The last one, `slotnum`, is
  zero, since EthLib has a slot number only from Glamsterdam. Storage uses
  `currentTarget`, including when the code address differs.
* `World` compares all 256-bit keys in the current account, using big-endian
  keys and word-masked values. It reads EthLib's layered `getStorage` and
  `getTransientStorage` and compares the account balance and the logs. `Own`
  holds only what this account emitted, so EthLib's `substate.logs` is first
  filtered by `address = currentTarget`. Each Tarn log gets the current
  address, 32-byte topics and the exact data bytes, and the order among own
  logs is compared. Logs of other addresses, and how they interleave with own
  ones, are not. An initial log prefix must already match that encoding.
  Usually both lists start empty. Transient storage is frame input within a transaction.
  Reset between transactions is external.
* `ret` compares the entire return buffer, even for a short copy window.

`Execution` packages code equality, the initial environment and world, actual
`Executes`, `Matching` and `Supported`. The latter restricts extension bytes at
running suffixes ending in the original result to local instructions and GAS.
RETURNDATASIZE pushes the length modulo 2^256 on both sides, so it needs no
bound on the buffer. [Token.supported](Bridge/Scan.lean)
derives this path premise from the token bytecode scan and the existing
environment and world relations. The scan skips PUSH data, checks fallthrough
and follows valid jump destinations. It excludes calls, external code reads
and GAS. [StoreExample.funded_store](Bridge/StoreExample.lean)
exhibits a concrete frame satisfying both `Execution` and `Funded` with
30,000 gas and a successful write of 1 to slot 0. `Closed` allows GAS as the only question.
The result `Agree e z r` follows the tree `r` from the frame `e`. At a leaf it
compares RETURN bytes (word or raw) and the final `World`, or REVERT error and data.
At a question it gives a frame that EthLib reaches from `e` with the same
`World`, the answer EthLib produces there and `Agree` from the next frame
with the continuation at that answer. A modeled halt excludes success. The proof does
not identify error codes for every exceptional halt.

| Theorem | What it proves |
| --- | --- |
| `segment_agrees`, `lift_segment` | Simulation from a related suffix and from a fresh bytecode frame |
| `runs_refines_ethlib_fusaka` | Exact mode with a closed Tx run and `Funded` |
| `no_oog_forgery_under_arbitrary_gas` | Any successful execution under `Discipline` agrees with the supplied closed run, including its storage, transient storage and logs |
| `halt_rejected` | A modeled halt cannot succeed under the same discipline |
| `static_halt`, `static_no_commit` | With valid operands Tx halts on a protected static operation. EthLib exceptionally halts at a static SSTORE, TSTORE or LOG0–4 even without a gas bound |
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
`Osaka.single_step`, `Tx.liftStep` and the recursive stock `Tarn.exec`
inside `segment`. `Tx.lift_exec` alone covers only a wholly stateless
run that copies no code from an empty account. The arbitrary-gas result assumes a Tarn run. It does not construct a
reverse run from arbitrary Osaka bytecode. Discipline is still a caller
obligation.

### Context and balance reads

[StateDispatch](Bridge/StateDispatch.lean) proves `context_step` for ORIGIN,
GASPRICE, BLOCKHASH, COINBASE, TIMESTAMP, NUMBER, PREVRANDAO, GASLIMIT,
CHAINID, SELFBALANCE, BASEFEE and BLOBBASEFEE. Given related frames and
one of these bytes at the PC, a successful EthLib step produces a related
successor under `Tx.step`. The proof covers arbitrary instruction
suffixes. The same `extension_next` lemma feeds `segment_agrees`.

[World](Bridge/World.lean) uses EthLib's `blockHash` for the 256 ancestors,
including the zero result outside the window. EthLib's `readNumber` aborts
on a number too large for a word. The step theorem assumes an actual
successful step. SELFBALANCE reads the current target account after the
incoming value transfer. Recording this read preserves the observed
world. [Preservation](Bridge/Preservation.lean) checks ordinary instructions
against EthLib dispatch independently of the stateless `Ordinary` relation.

### GAS

`gas_step` proves that a successful EthLib GAS step from a related frame is
the machine's `.ask .gas` boundary, answered with the gas EthLib has left after
paying for the instruction. `from_agrees` takes the answer from the actual run and
continues at it. [GasExample](Bridge/StoreExample.lean) is a concrete frame:
`GAS PUSH0 SSTORE PUSH0 PUSH0 RETURN` with 30,000 gas stores 29,998 in slot 0.
`GasExample.agrees` applies the refinement to it, and `GasExample.refuted`
shows that `Agree` fails for a source that stores 1 instead. The relation
says what one execution answered. It proves no bound on gas.

### Open calls

The other questions have no bridge rule. `Answered` is false for them, so
no refinement theorem here covers a tree that asks one.

What is proved is how a callee's logs enter `World`. After
`incorporateChild`, `World.returned` appends the logs that a successful callee
tree emitted from this address, as in a reentrant call. `World.foreign` keeps
the own logs unchanged when every callee log has another address, whether the
callee succeeds or fails. Both assume that slots, transient slots and balance
already match the state the callee left.
[LogExample](Bridge/StoreExample.lean) runs a concrete frame with 30,000 gas:
LOG0, a CALL to address 512 whose code emits LOG1, LOG1 and RETURN.
`emitters` shows that EthLib keeps three logs with the callee's in the middle.
`world` relates the last state to the two own logs. `missing_refused` and
`foreign_refused` show that dropping an own log or claiming the callee's breaks
the relation. `model` runs the same bytes in Tx, and `answered` evaluates the
tree at the reply that EthLib's callee corresponds to. That correspondence is
read off here, not derived by a bridge rule for CALL.

CREATE and CREATE2 stay without a rule. A CREATE address depends on the
creator's nonce, which `Store` does not hold, so only a bridge rule could
constrain `Created.ok addr`.

Phase D needs a relation on open CALL and open STATICCALL replies, including
target resolution, value transfer, depth failures, reentrancy, nested changes
to the caller's storage and rollback across frames.
The current proof covers only stateless satellites and precompiles for closed
STATICCALL. It starts after message setup and assumes an execution returning
a frame. It excludes transaction validation and host aborts.

### ERC-20

`Witness.lean` contains the 1,155-byte runtime, graph certificate and method cuts.
The ERC-20 `Statements.lean` checks the layout and replays each certificate
locally.
To regenerate and compare the witness with Cargo installed, run
`./token.sh` here. It uses the existing ERC-20 regeneration target and
compares its output with [Witness.lean](Witness.lean) and
[Creation.lean](Creation.lean), the 140-byte constructor. Normal proof builds
use the checked-in witness and require no Rust build. Lake reads `Main`,
`Statements` and `Spec` directly from `../../tests/erc20/formal`.

`Token.dispatch_closed` proves closure for all ten entries, including
invalid inputs. `Token.runtime` and `Token.successful_runtime` apply
`Verified.bytecode` to the two execution modes. `Token.initialization`
assumes fresh zeroed persistent slots, a valid non-static initialization call
and separation of the flag from the owner's key. It is for code installed
without the constructor. `Token.reinitialization` proves an empty revert and rollback for
an already set flag. `Token.approval` and `Token.transferFrom_result` expose
the approval and finite/infinite allowance results.

`Token.conservation` transports `TokenSpec.runtime_conservation` for enabled
transfers between distinct addresses under its local slot separation
hypotheses. `Token.storage_conservation` states the sum of the two balances
and unchanged supply directly on EthLib storage, alongside the success word.
This is a single-call, two-balance statement. No global injectivity of
Keccak, induction over transaction histories or aggregate supply invariant
is claimed.

### Creation messages

[Create.lean](Bridge/Create.lean) follows `processCreateMessage` of EthLib.
`creation_parts` splits it into the preparation, the frame of the init code
and the deposit. `creation_installs` states that a creation that succeeds
leaves an account whose code is the bytes the constructor theorem returns
(`returnedBytes`), with the storage and logs of its final `Own`.
`prepared_storage` proves that preparation leaves every slot zero, so no
freshness of the address is assumed. `Token.creation` applies this to
`initcode ++ abi.encode(owner, amount)`. The account then has the proved
runtime, the whole supply belongs to the owner, and the other slots are zero.

The theorems assume a message without value whose target is no precompile,
`Execution` and `Discipline` for the frame as for any other run, and that
Keccak-256 of the returned code is not the hash of empty code. `Execution`
includes `Supported`, which `supported_of_scan` cannot supply here because the
arguments after the code are arbitrary. Success is a premise. A deposit that
cannot be paid, more than 24,576 bytes (EIP-170) and a first byte 0xef
(EIP-3541) make the creation fail. The choice of the address, its collision
check, the sender's nonce and the rest of the transaction are outside.

### Kernel replay and dependencies

`AxiomsCheck` imports `Bridge.Examples` and `Bridge.Token`. Lean 4.36
replays each constant in this root and its dependencies in a fresh
environment. The guarded checks for `Verified.bytecode` and
`TokenSpec.runtime_conservation` require `[propext, Quot.sound]`.
The EthLib frame theorems also depend on `Classical.choice`.
