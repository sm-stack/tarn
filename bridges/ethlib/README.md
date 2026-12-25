# Tarn and EthLib frame refinement

This Lean 4.36.0 package relates the unmodified Tarn bytecode interpreter to
[ethereum/EthLib at 8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e](https://github.com/ethereum/EthLib/tree/8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e)
at `Fork.fusaka` (Osaka) and at `Fork.glamsterdam`. Import `Bridge` and use
the `Osaka` namespace, which holds the theorems of both forks. Each proof is
written once, for a fork from Osaka on and for its gas meter. The text below
speaks of Osaka, and [Glamsterdam](#glamsterdam) says what differs there.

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
a successful call-free EthLib frame. [The dispatch example](examples/BridgeExamples/Examples.lean)
constructs a successful four-gas frame for a method accepting the word 7
and proves its empty return decodes correctly. This standalone package needs neither Mathlib nor VCVio.

`make check-bridge` fails if `.upstream/` is missing. Otherwise it builds the
optimizer, generates the witnesses of `tests/erc20`, `tests/router` and
`tests/factory` where they are, since none is checked in, and runs
`lake build` in `bridges/ethlib/` and in `bridges/ethlib/examples/`. These
include [regression tests](examples/BridgeExamples/Examples.lean) and 268 axiom
checks using `#guard_msgs`: 191 of [the bridge](AxiomsCheck.lean) and 77 of
[the examples](examples/ExamplesCheck.lean) at Osaka, and 37 and 6 at
Glamsterdam ([bridge](AxiomsCheckGlamsterdam.lean),
[examples](examples/ExamplesCheckGlamsterdam.lean)). It then runs
`lake env leanchecker --fresh --verbose` over the entire stateless and
stateful import closure of `ExamplesCheck`, and then over that of
`ExamplesCheckGlamsterdam`. The two are targets of their own to keep each
replay under 4 GB. The offline
`make check` target runs separately. To repeat just the axiom checks after
building, run `lake env lean AxiomsCheck.lean` from `bridges/ethlib/` and
`lake env lean ExamplesCheck.lean` from `examples/`.
The main theorems depend on
`[propext, Classical.choice, Quot.sound]`. EthLib's `TransactionState`, `Evm`,
`step`, `runFrame` and `processMessage` already have these dependencies.
The bridge introduces no additional trusted declarations.

The package in this directory has the bridge alone. The contracts and concrete
frames that it is applied to are a package of their own in
[examples](examples/lakefile.toml), because their projects have modules named
`Main` and `Statements`. So a project can require the bridge beside its own.

## For your own contract

`tarn audit --ethlib` instantiates the bridge for a stateful project, in a
package that it writes to the project's `out/ethlib/`
([user guide](../../docs/user-guide.md#carry-the-theorem-to-ethereums-ethlib)).
It refuses a bridge whose sources are not those that `tarn` was built with, and
EthLib sources that are not the pinned commit. `make check-ethlib` runs it on six
small projects and compares the generated theorems with types written by hand in
[audit](audit/Erc20.lean). With `--fork glamsterdam` the package is
`out/ethlib-glamsterdam/`, and `make check-ethlib-glamsterdam` does the same
on seven projects with [these types](audit/glamsterdam/Erc20.lean). CI runs both
at night. `make check-ethlib-morpho` and `make check-ethlib-morpho-glamsterdam`
are for `benchmarks/morpho-blue` alone and take 35 minutes each.
`make check-ethlib-glamsterdam` also audits tests/pool built with
`--opt size` (`make check-ethlib-shared` alone): shared parts that return
through the stack, with immutable words behind them and no closed call.
`make check-ethlib-mutants` gives the audit and the kernel
[seven changes](audit/PermitMutants.lean) to the code of tests/permit around its
call of ecrecover, one of them a call of another address. Both refuse each.

Two of the projects, [tests/permit](audit/Permit.lean) and
[benchmarks/morpho-blue](audit/Morpho.lean), call ecrecover. Their theorems have
the premises of [closed calls of ecrecover](#closed-calls-of-ecrecover).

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

The first and the fourth have a form for Glamsterdam,
`runs_refines_ethlib_glamsterdam` and
`no_oog_forgery_under_arbitrary_gas_glamsterdam`, with the same premises. The
others hold for both forks as they are.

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
- `Sealed` marks a closed STATICCALL, one with the gas operand `W - 1`. Only
  there do `Matching`, `Paid` and `Discipline` ask anything of a call.
- `Paid` excludes step and resume errors and requires each closed STATICCALL
  to actually launch a child. The depth limit can skip a call even with ample gas.
  Ordinary reverts are allowed. Exact precompile failures must match the oracle.
- `Discipline` requires a zero status of a closed STATICCALL to lead to REVERT or
  an exceptional halt in that invocation. It is a semantic obligation on the
  caller and its nested code. A bytecode theorem alone does not establish it.
  No lower bound on gas and no success assumption on subcalls is needed.
- [Covered](Bridge/Reverse.lean) requires decoding only on successful paths,
  all-ones STATICCALL gas operands, 160-bit addresses and nonempty ordinary targets. It assumes
  no Tarn run. The stock machine omits STOP, fall-through, SIGNEXTEND, EXTCODEHASH and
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

## Glamsterdam

A frame there is `Glamsterdam.Frame`, `Evm .glamsterdam StateGasMeter`. Its
meter holds execution gas and, in a reservoir, the state gas of EIP-8037. State
gas that the reservoir cannot pay is spilt: it comes from the execution gas.
`Paid` and `Funded` speak of both, since a charge that neither covers is a step
error like any other. The meter follows from the fork through the class
`Metered`, which has two instances: `Nat` at Osaka and `StateGasMeter` here.
`start`, `Execution`, `Started` and the theorems about frames ask for it, so
none of them takes an `Evm .glamsterdam Nat`.

The theorems of a stateful frame have two premises that Osaka has not.

| Premise | Why |
| --- | --- |
| `apart : msg.currentTarget ≠ SYSTEM_ADDRESS` | EIP-7708 logs each transfer of ether in the name of the system address, `0xff..fe`. In a frame of that account the logs would be among its own, and the source emits none |
| `small : SmallInit (start msg t u g) z` | At each CREATE and CREATE2 of the frame `init.len ≤ 49152`. The `initLimit` of the model is 49152 at both forks, as on Osaka. Glamsterdam takes up to 131072 bytes, so between the two the model halts and the chain goes on. The scan proves the premise of a code that can reach neither opcode |

The rest is the same proof. These points are worth knowing.

* The machine has no rule for DUPN, SWAPN and EXCHANGE of EIP-8024 (0xe6 to
  0xe8) and Tarn emits none. `tightCode`, `plainCode` and `Scanned` take the
  fork after the code, Osaka if it is left out. At Glamsterdam they refuse
  a code in which one of the three can run.
* With `(makes := false)` the three also refuse a code in which CREATE or
  CREATE2 can run. `plain_small`, `Execution.small` and `Started.small` then
  give `small`, and `Scanned.modest` gives `Modest`. `Scanned.any` turns such a
  scan into the one that the other theorems take.
* A SELFDESTRUCT to the own address keeps the balance even where the same
  transaction made the account (EIP-8246). `Spent` says which of the two holds
  at each fork, and `Spent.either` holds at both.
* The gas left can rise, where spilt state gas comes back. So `Agree.wp_falls`
  and `Agree.wp_bound` ask there that the run spills none (`unspilt`).
  An ordinary transaction, whose reservoir is 0, spills at each SSTORE that
  fills a new slot, so `unspilt` covers no such run.
  `Agree.wp_gas` needs no such premise: no reading of GAS is above what the
  frame started with. That this is less than 2^256 stays a premise at both
  forks, since EthLib keeps the gas of a message as a natural number.
* `Faithful`, `Builds` and `Outer` contain `SmallInit` for the frames that
  they speak of. For [Template](Bridge/Template.lean) the class `Modest` says it
  of every run of a code, `Apart` is `apart`, and `Elsewhere` says that a new
  contract is not at the system address. At Osaka all of them are instances,
  so nothing is asked.

[GlamsterdamExample](examples/BridgeExamples/GlamsterdamExample.lean) runs three
codes of the examples in frames of Glamsterdam, where all premises hold
together: an SSTORE that spills 97,920 of state gas, a SELFDESTRUCT whose
transfer is logged, and a CREATE2 paid from the reservoir. The applications to
[a factory](#a-factory-and-its-wallets), [a vault](#a-vault-under-a-lock) and
[ERC-20](#erc-20) below are stated at Osaka only.

## Phase C stateful frames

Import [Bridge.StateRun](Bridge/StateRun.lean) for the machine of Tx, [Machine](../../formal/Tarn/Machine.lean),
and [Token](examples/BridgeExamples/Token.lean) for the ERC-20 application. Names in
this section are relative to `Osaka.Tx` unless qualified. The stateless API in
`Bridge` still uses `Osaka`.

`Rel cd m e` adds three pieces to `Osaka.StateRel`, taken of the PC, stack and
memory of `m : Tarn.EVM.State`.

* `Env` extends `Inputs` with the low 160 bits of caller and self, the static
  flag and all fields of `context e.message`. The last one, `slotnum`, is
  zero. EthLib has a slot number only from Glamsterdam, and the machine has no
  rule for SLOTNUM. Storage uses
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
`Executes`, `Matches` and `Occupied`. `Matches` is `Matching` for the frame's
own instructions, except that an EXTCODECOPY of an account without code in
`codeAt` asks nothing of the chain function: it is a question. A chain function
without any code leaves only closed STATICCALLs to match. `Occupied` means that
the account has a nonce or code, so no CREATE of a callee can take its address.
Every instruction with a rule in the machine has a step proved here, so no scan
of the bytecode is needed. `op_cases` in [StateDispatch](Bridge/StateDispatch.lean)
holds that: it checks over all 256 bytes that what the stock decoder does not
have is in `localOp` or in `far`, and a rule in neither fails the build.
SIGNEXTEND is `signextend_step` in [StateStep](Bridge/StateStep.lean). RETURNDATASIZE pushes the length modulo 2^256 on both sides, so it needs
no bound on the buffer. [StoreExample.funded_store](examples/BridgeExamples/StoreExample.lean)
exhibits a concrete frame satisfying both `Execution` and `Funded` with
30,000 gas and a successful write of 1 to slot 0.
The result `Agree e z r` follows the tree `r` from the frame `e`. At a leaf it
compares RETURN bytes (word or raw) and the final `World`, or REVERT error and data.
A SELFDESTRUCT ends as [below](#the-end-of-an-account).
A STOP ends as a RETURN of no words (`stop_ends` in
[StateDispatch](Bridge/StateDispatch.lean)).
At a question it gives a frame that EthLib reaches from `e` with the same
`World`, the answer EthLib produces there and `Agree` from the next frame
with the continuation at that answer. The path between two questions is
`Quiet`: it holds no open call, so a run cannot hide one from the tree. A modeled halt excludes success. The proof does
not identify error codes for every exceptional halt.

| Theorem | What it proves |
| --- | --- |
| `segment_agrees`, `lift_segment` | Simulation from a related suffix and from a fresh bytecode frame |
| `runs_refines_ethlib_fusaka` | Exact mode with a Tx run and `Funded` |
| `no_oog_forgery_under_arbitrary_gas` | Any successful execution under `Discipline` agrees with the supplied run, including its storage, transient storage and logs |
| `runs_refines_ethlib_glamsterdam`, `no_oog_forgery_under_arbitrary_gas_glamsterdam` | The two at Glamsterdam, with [two more premises](#glamsterdam) |
| `halt_rejected` | A modeled halt cannot succeed under the same discipline. `halt_rejected_glamsterdam` has the two more premises, and `halt_rejected_at` is for both forks |
| `static_halt`, `static_no_commit` | With valid operands Tx halts on a protected static operation. EthLib exceptionally halts at a static SSTORE, TSTORE or LOG0–4 even without a gas bound |
| `closed_agrees` | What the model computes for the callee of a closed STATICCALL is what EthLib's callee returns, with the world unchanged |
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

The callee of a closed STATICCALL runs by every rule of the machine, those the
stock machine lacks included. `closed_agrees` in
[Satellite](Bridge/Satellite.lean) proves that an answer the model computes for
it is EthLib's status and output, and that the callee leaves the world fields
and logs as they were. The model gives none where the callee asks, reads its own
account, writes or halts. `closed_child` goes on from there in the caller, and
takes precompiles from the actual EthLib runner. `Osaka.resume_effects` handles
success and rollback. The stock instructions come through `EVM.base_step` and
`Osaka.single_step`. The arbitrary-gas result assumes a Tarn run. It does not construct a
reverse run from arbitrary Osaka bytecode. Discipline is still a caller
obligation.

### Context and balance reads

[StateDispatch](Bridge/StateDispatch.lean) proves `context_step` for ORIGIN,
GASPRICE, BLOCKHASH, COINBASE, TIMESTAMP, NUMBER, PREVRANDAO, GASLIMIT,
CHAINID, SELFBALANCE, BASEFEE and BLOBBASEFEE. Given related frames and
one of these bytes at the PC, a successful EthLib step produces a related
successor under the machine's `step`. The proof covers arbitrary instruction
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
continues at it. [GasExample](examples/BridgeExamples/StoreExample.lean) is a concrete frame:
`GAS PUSH0 SSTORE PUSH0 PUSH0 RETURN` with 30,000 gas stores 29,998 in slot 0.
`GasExample.agrees` applies the refinement to it, and `GasExample.refuted`
shows that `Agree` fails for a source that stores 1 instead. The relation
says what one execution answered.

`Reach.gas` proves that gas never rises along a frame, calls that return some
included. `Agree.wp_bound` and `Agree.wp_falls` use it to move a claim proved
in Lean under `GasBound` or `GasFalls` ([Tx/Ghost](../../formal/Tarn/Tx/Ghost.lean))
to a frame that starts with less than 2^256 gas, beside any other assumption
that `Agree.wp_along` can discharge. `Agree.wp_tracked` is the form for a
tracker of your own. How much gas an instruction leaves is still not said.

### Open calls

`Answered s e f q ans` says that the step of EthLib from `e` to `f` answers
the question. For CALL, CALLCODE, DELEGATECALL and an open STATICCALL it names
the operands on the stack, the input bytes in memory and the callee's own
`ChildRun`. The reply is what that run left: its status, its output, and for
a success the storage, balance and own logs of the account at `f`. A call
that starts no callee (depth, balance) is answered `failed []`. EXTCODESIZE is
answered with the size of the code EthLib loads. The gas a callee gets is
EthLib's business and not part of the answer.

A callee can run any code, so three facts are proved of every EthLib run, by
induction over its messages. [Message](Bridge/Message.lean) and
[Callee](Bridge/Callee.lean) describe the message each opcode sends.
[Isolate](Bridge/Isolate.lean) shows that a run which never executes as the
account leaves its storage alone, that a failed one puts everything back,
and that a static one changes nothing. A callee may run the code of an
EIP-7702 delegate, which `Loads` names.

The [examples](examples/BridgeExamples/StoreExample.lean) are concrete runs that
[Drive](Bridge/Drive.lean) chains from single EVM steps, each a theorem of its
own. The kernel cannot evaluate a whole run in a reasonable amount of memory.

* `LogExample`: LOG0, a CALL to an account that emits LOG1, then LOG1. EthLib
  keeps three logs. `agrees` follows the source through the call,
  `answered` shows that the reply adds no log, and `missing_refused` and
  `foreign_refused` that dropping an own log or claiming the callee's breaks
  the relation.
* `ReentryExample`: the contract sets a transient flag and calls an account
  that calls it back. The second entry stores 7 in slot 1. `answered` shows that
  the reply carries the changed store, and that a reply with the old store,
  with another value, or claiming failure is not `Answered`.

### Reads of an account

[Look](Bridge/Look.lean) answers BALANCE, EXTCODESIZE, EXTCODEHASH and an open
EXTCODECOPY with what EthLib reads at that step. An earlier call may have
changed it.

| Theorem | What it proves |
| --- | --- |
| `own_balance` | BALANCE of the own address is the balance SELFBALANCE reads |
| `dead_hash` | EXTCODEHASH is 0 for an account that is absent or empty |
| `live_hash`, `known_hash` | Otherwise it is the hash the state records, and KECCAK256 of the code if the state records the true one. This covers an account with ether and no code |
| `blob_inside`, `blob_outside` | `Env` fixes BLOBHASH for every index: the hash of that blob, or 0 past the last one |

That a state records true hashes is a hypothesis of `known_hash`. Under EIP-7702
all of these see the designator that an account holds as its code. No theorem
here says that a nonzero size means a call runs that code.

### The end of an account

[Destroy](Bridge/Destroy.lean) says how a frame ends with SELFDESTRUCT
(`destroy_ends`). It succeeds with no output and keeps its writes and logs. The
code and the storage are still there, so `Faithful`, `locked_sound` and
`invariant_sound` go on to hold until the transaction ends. By `Spent`, an account
created in the same transaction is on the list to delete, and at Osaka its
balance is 0. An older one has 0, or what it had if it named itself, and so has
a new one at Glamsterdam. `Spent.either` is the
common consequence. The deletion itself, which EthLib does after the last
message, and what the beneficiary holds are not covered.
[DestroyExample](examples/BridgeExamples/DestroyExample.lean) is a concrete frame: it reads its
balance, copies the code of another account and sends that account its 5 wei.

### Creations by a contract

[Make](Bridge/Make.lean) splits EthLib's CREATE and CREATE2 step into the
three things it can do: halt, start no initcode, or send a creation message.
`Answered` names the operands, the initcode in memory and what became of it.
The answer is `ok addr` only where the child's last frame, after its code was
deposited, has no error. Every other creation is `failed`, with the child's
output as data, or none where no child ran.

| Theorem | What it proves |
| --- | --- |
| `Made.meets` | The step is the model's question, with an answer from which both go on |
| `create2_answer` | A CREATE2 that answers `ok addr` has `addr = create2At hash self salt init`, the low 160 bits of keccak(0xff ++ self ++ salt ++ keccak(init)) |
| `create_answer` | A CREATE that answers `ok addr` has EthLib's `createAddress` of the contract and its nonce |
| `factory_installs` | If the initcode has a proved constructor, `addr` had no code and no nonce before, its constructor started from zero storage, and right after the creation the account has the code it returned and the storage it left |

`create2At` takes the hash from `cd.chain.hash`, which `Env` ties to EthLib's
Keccak-256, so a Spec about the source can use it. `factory_installs` is for a
creation without value. Its premise `Builds` asks `Env`, `Matches` and
`Discipline` of the initcode's own frame. `plain_builds` proves it for an
[scanned](#which-code-needs-no-assumption) initcode, whatever its arguments
are. As in
[Creation messages](#creation-messages), the hash of the returned code must
not be that of empty code.

The conclusion is about the state right after the creation. A child that
runs SELFDESTRUCT later in the same transaction keeps its code until the
transaction ends and has none afterwards. No theorem here covers what the
transaction does after its last message.
[MakeExample](examples/BridgeExamples/MakeExample.lean) is such a run: a contract makes a child
with CREATE2 and calls it, and the child destroys itself. `answered` and
`lives` apply the theorems to it, and `born_and_gone` reads from EthLib's
state that the child has its code to the end and is on the list to delete.
The address was computed by the kernel from EthLib's `create2Address`.

### A factory and its wallets

[Deploy](examples/BridgeExamples/Deploy.lean) applies this to the factory of
[tests/factory](../../tests/factory/README.md). `Deploy.deployed` takes a frame
of the factory's proved runtime that ran `deploy(salt, owner)` and did not
fail. It gives:

* the one word returned, `create2At` of the factory, the salt and the initcode
  with the owner after it,
* the final `World`, in which the factory's mapping has the owner under that
  address,
* `Born`: at some frame of the run the address had no nonce and no code, and
  right after the creation it has the wallet's runtime `WalletRun.code`, the
  owner in slot 0 and zero in every other slot.

`WalletRun.bytecode` says what that runtime does. The premises are
`Started`, a chain function without code (`inspect` copies some) and the shape
of the call. Nothing is asked of the constructor's own frame: `Deploy.scanned`
holds for every owner, although the owner's 32 bytes stand behind the initcode
and may be any instruction. `Born` is not a claim about the end of the frame or
of the transaction. No EthLib run of this code is constructed. The calls in
revm are the test that such runs exist, and
[MakeExample](examples/BridgeExamples/MakeExample.lean) is the concrete run for the theorems
underneath.

[WalletRun](examples/BridgeExamples/WalletRun.lean) proves the three bytecode theorems again
from the projects' own `Wallet.Witness`, `Wallet.Creation` and
`Factory.Witness`.

### Reentrancy

[Reentry](Bridge/Reentry.lean) turns what a source proves about its replies
([Answers](../../formal/Tarn/Tx/Answers.lean)) into facts about EthLib runs.

| Theorem | What it proves |
| --- | --- |
| `Agree.wp` | A postcondition proved over all allowed answers holds of the EthLib frame, if EthLib's answers are allowed |
| `Agree.wp_tracked` | The same where an assumption may look at earlier answers |
| `locked_sound` | While a transient word is 1, no message changes the contract's storage or logs in its name, at any depth of calling back |
| `locked_run` | What a source proves under `Locked` holds of the frame, with no assumption about any callee |
| `invariant_sound` | A storage invariant that each entry keeps across its questions survives every message |
| `invariant_run` | The same for the contract's own frame, and the invariant holds wherever it asks |
| `static_answer` | In a static frame no open call changes storage, balance or own logs |

The source has to prove `Locks` or `Invariant` for its entry. Both exclude
DELEGATECALL and CALLCODE, which run foreign code as the account itself.
`locked_sound` also requires that an entry under the lock changes nothing.
`Locked` says nothing of the balance: anyone can send ether.

`Faithful` and `Outer` are hypotheses about the messages that come back to the
contract. Each runs the proved code (no precompile address, no code changed by
EIP-7702), and has an `Env`, `Matches` and `Discipline` of its own. `fits` is
the condition of the bytecode theorem on a call. It is `True` for most
contracts. One with immutables asks that `codeAt` has the account's code, and
the scan gives that for each message. What is left is `Carries`: the message
runs this code and no precompile. `Trace.faithful` proves it for a concrete run.

An invariant is asked for in two strengths. `Keeps` is about where a call
starts and ends, which is all that `invariant_sound` needs. `Invariant` adds
that it holds wherever the contract asks, and `invariant_run` then gives that
of the frame too. A run that fails may stop between two writes, and EthLib then
restores the state it started from.

[LockExample](examples/BridgeExamples/LockExample.lean) fills `Locks` and `Outer` together: a
contract of 31 bytes takes a transient lock and calls an account that calls it
back. `LockExample.unchanged` is `locked_run` at that frame, and
`LockExample.reentered` shows that a message to the contract is inside.

### Which code needs no assumption

`Matches` and `Discipline` come from the code alone where no run reaches a
closed STATICCALL. [Scan](Bridge/Scan.lean) decides it in one pass, which skips
the data of each PUSH and takes a STATICCALL only right after a PUSH of a gas
other than `W - 1`. `Scanned copies code` is what `plain_matches`,
`plain_discipline`, `plain_faithful`, `plain_builds` and `Started.outer` ask
for. There are two ways to it, and a third with the premises of the
[next section](#closed-calls-of-ecrecover).

| Test | Of | What it reads |
| --- | --- | --- |
| `tightCode copies front` | A front of the code, `Scanned.front` | Nothing behind the front. Each jump has to follow a PUSH of a place inside, and the last instruction may not fall through |
| `plainCode copies code` | All of it, `Scanned.whole` | Every byte but those between an instruction that does not fall through and the next JUMPDEST |
| `flowCode labels copies front` | A front of the code, `Scanned.flow`, with `(calls := true)` | Nothing behind the front, and nothing that no run reaches. Each jump goes to a known place, also one from deeper in the stack |

With `tightCode` the bytes behind may be anything: immutable words, an owner,
the image of a child. 0xfa, 0x3c and JUMPDEST in them change nothing
(`LockExample.untouched`). A code that jumps to a place from deeper in the
stack, as the return of an internal function does, has only `plainCode`, where
a JUMPDEST behind the code counts as reached. The vault, the factory and the
wallet's constructor below pass `tightCode`.

A code with an EXTCODECOPY passes with `copies`, and then the chain function
must have no code. A code with a closed STATICCALL to a pinned satellite passes
no test, and `Matches` and `Discipline` stay hypotheses.
`Env` holds of every message (`env`).

### Closed calls of ecrecover

`flowCode` of [Labels](Bridge/Labels.lean) follows literals through the stack. A
label is what a run is known to have on top of its stack, by PUSH, DUP, SWAP and
NOT, and whether a closed call of the frame has answered zero. One pass over the
bytes carries the labels, and a table gives those at each JUMPDEST. `tarn audit
--ethlib` computes the table and the kernel checks it, so a wrong one proves
nothing. The pass refuses a code unless on every path

- each jump goes to a literal place inside the front whose labels hold there,
- the gas of each STATICCALL is a literal, and with `W - 1` the address is 1,
- a run with a status of zero ends in REVERT without data, and makes no second
  closed call.

With `calls := false` it takes no closed call at all. That is the pass for shared
code with immutable words or an embedded contract behind it that never calls
ecrecover. Its theorems have none of the premises below.

`Discipline` and `Matches` then follow from what [Recover](Bridge/Recover.lean)
says of the frame:

| Premise | Says | Asked by |
| --- | --- | --- |
| `Native root z` | At each closed call of the run account 1 has no delegation. The precompile map of the transaction sends address 1 to itself. The frame inherits that map unchanged (`labelled`) | All |
| `Signs ch` | The chain function answers ecrecover as EthLib computes it. `ethChain` does by definition (`signs_eth`) | All |
| `Served root z` | Each closed call of the run starts its callee, and the callee ends without an error | Theorems about every end of a frame |

`Served` fails where the callee gets less than the 3000 gas of ecrecover, and
where the frame is at the depth limit of 1024. The model knows neither. Without
it, `Started.settles` gives a frame whose own gas lasts (`Fuelled`) one more
end: it does what the source does, or it reverts without data. A frame that
succeeds needs no `Served`.

A bad signature is no failure: ecrecover then succeeds and returns no bytes, in
EthLib and in the model.
[RecoverExample](Bridge/RecoverExample.lean) is such a call, in a frame of Osaka
and in one of Glamsterdam. In each `Native` and `Served` hold together. Which
key made a signature is EthLib's `Ecrecover.compute`, and nothing here says that
it is right.

`ethChain`, the chain function that these theorems read off a frame, answers
ecrecover by that definition, and no other precompile. The definition depends on
`Classical.choice`, so a statement that names `ethChain` does too.

[Template](Bridge/Template.lean) takes such a code with `Native` of each frame of
the contract. At Glamsterdam `Modest` of it stays an assumption, since only a
scan without closed calls proves it (`Scanned.modest`).

### Templates

[Template](Bridge/Template.lean) has the theorems to instantiate for a
contract. They take facts about each method of the dispatch table, about
`receive` and about `fallback`, and the source's claim about the call.

| Theorem | Facts for each method | Conclusion |
| --- | --- | --- |
| `Template.locked_run` | `Locks` | The frame returned what the source says, and `World`: EthLib's storage, transient storage, balance and logs are those of the source's final state |
| `Template.locked_sound` | `Locks` | A message sent under the lock leaves each slot of both storages as it was and logs nothing in the contract's name |
| `Template.invariant_run` | `Keeps I` | As the first, under `Preserves I`, and `I` of EthLib's final storage |
| `Template.invariant_sound` | `Keeps I` | Any message keeps `I` |
| `Template.create2_installs` | The child's constructor | Right after a CREATE2 without value: the address of EIP-1014, no contract there before, the runtime and each slot now |
| `Template.factory_run` | The same | The frame of the factory returned what the source says, with an address of which all of this holds |

`tarn audit --claim Bridge.Template.Osaka.Tx.Template.locked_run`, from
this directory, lists what each says. The conclusions use `SameOutcome`,
`World` and `seen`, which are equations about fields of EthLib's state, and no
definition of the template file but `Gives`, which is a premise. An entry
without `receive` and `fallback` is one with them by `External.dispatch_route`.
The head of the file lists every premise. The main ones are `Started`,
`Carries` for the messages that come back, success of the frame and, for the
child, that the hash of its runtime is not that of empty code. A creation with
value, one by CREATE and what happens to the child afterwards are not covered.

### An invariant of some calls

`Template.invariant_run` takes `Keeps I`, which is about every call there is. A
contract with mappings keeps an invariant only for calls whose slots are apart.
[Upheld](Bridge/Upheld.lean) takes `Upholds ok I entry` of
[Spec/Upholds](../../formal/Tarn/Tx/Spec/Upholds.lean), where the predicate `ok`
picks the calls, and asks that it hold of the messages of the run.

| Theorem | What it proves |
| --- | --- |
| `upheld_message` | A message leaves `I` true of the contract's storage if it finds it so, whoever sends it and also if it fails, where each message to the contract inside of it is `Picked` |
| `upheld_frame` | So does a frame of the contract that succeeds |

`Picked` is what is asked of each message to the contract: `Carries`, `ok` of
the call that the message is (`calledBy`) and, for code that calls ecrecover,
`Natives`. In `calledBy` the hash is EthLib's. Of other contracts nothing is
asked. The entry is cut down to the calls that `ok` picks, and the rest is
`invariant_sound` of `Reentry`.

At Glamsterdam `Template` needs `Modest`, which no scan with closed calls
proves. `Tiny` asks the same only of frames with `Native`, so here the scan
proves it for code that calls ecrecover too, if it creates no contract.

`tarn audit --ethlib --invariant <Module.theorem>` writes both for a project, in
`EthlibInvariant.lean`. [This](audit/MorphoInvariant.lean) is what it proves of
Morpho Blue and [this](audit/VaultInvariant.lean) of the vault below.

### A vault under a lock

[Vault](examples/BridgeExamples/Vault.lean) applies this to the ether vault of
[tests/router](../../tests/router/README.md), whose `withdraw` pays with a
CALL that forwards all gas. `Vault.locks` is the source's side of the lock.
`Vault.untouched` is `Template.locked_sound` for its runtime: while the lock is
1, no message changes the vault's storage or logs in its name.
`Vault.reopened` is `Template.invariant_sound` for "the lock is open": a message
that finds it open leaves it open, though it is closed where the vault pays. `Vault.withdrawal`
says of a `withdraw` frame that did not fail that the caller's balance and the
total fell by the amount once, the lock is open and one event was added,
whoever was paid. Its premises are `Started`, a call of the right shape, that
the hash does not put the caller's balance in slot 0, and `Carries` of the
messages back to the vault. The scan of its code gives `Matches` and
`Discipline`: its one STATICCALL, in `across`, is open. No theorem here covers
the vault's ether, and no EthLib run of this code is constructed. The calls in
revm are the test that such runs exist.

[VaultRun](examples/BridgeExamples/VaultRun.lean) proves the bytecode theorem again from the
project's `Safe.Witness`. A module cannot import the `Statements` of two
projects, since both state `Verified.bytecode`.

### ERC-20

Lake reads `Main`, `Statements`, `Spec` and the generated `Witness` and
`Creation` directly from `../../tests/erc20/formal`: the 1,155-byte runtime
and the 140-byte constructor with their certificates. `Statements` checks the
layout and each certificate.

`Token.runtime` and `Token.successful_runtime` apply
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
Keccak-256 of the returned code is not the hash of empty code.
[CreateExample](examples/BridgeExamples/CreateExample.lean) is a concrete creation for which all
of these hold together. The kernel evaluates EthLib's Keccak-256 there. Success is a premise. A deposit that
cannot be paid, more than 24,576 bytes (EIP-170) and a first byte 0xef
(EIP-3541) make the creation fail. The choice of the address and its collision
check belong to [who creates](#creations-by-a-contract), and the rest of the
transaction is outside.

### Kernel replay and dependencies

`ExamplesCheck` imports `AxiomsCheck` and every example at Osaka, and
`ExamplesCheckGlamsterdam` those of Glamsterdam. Lean 4.36
replays each constant in these roots and their dependencies in a fresh
environment. The guarded checks for `Verified.bytecode` and
`TokenSpec.runtime_conservation` require `[propext, Quot.sound]`.
The EthLib frame theorems also depend on `Classical.choice`.
