# Experimental stateful Tarn v1 · schema review

`Tarn.TxProto` is an opt-in experiment. The proofs target the **gasless
Tx model**. Neither the EthLib refinement bridge for stateful execution
nor atomic initialization in creation code is attached. The original
fixtures check hand-assembled runtimes against independent Lean programs. The
[transfer regression](../../../tests/tx/formal/Main.lean) and the
[seven-entry ERC-20](../../../tests/erc20/README.md) run the source
reader, Rust stack optimizer, certificate checker and experimental
`audit --tx` path together.

## Source tiers

| Proposed public name | Permitted observations and effects |
| --- | --- |
| `Pure α` | Stateless computation in the existing `Call → May α` environment, with checked arithmetic and explicit failures |
| `View α` (proposed) | Also read block context and storage, and make read-only queries |
| `Tx α` | Also write storage, append logs and perform open calls |

Use qualified surface names to avoid ambiguity with Lean's `Pure` class.
Provide one-way `Pure → View → Tx` lifts. Preserve every failure, result and
query continuation. A lifted read sees the current frame and leaves it
unchanged. Enforce these permissions at the surface and in the reader.
The existing stateless monad is `Tarn.Surface.Pure`. Its environment
is available through `tx.toCall`. The middle tier is future work.

Expose `Msg.value` from the inherited value, `Msg.sender` from the low 160
bits of the immediate caller, and `Msg.data` as the original calldata with
its byte length. Keep `origin` distinct from the caller. ABI wrappers enforce
payability, canonical argument encoding, selectors and bounds. The PoC
assembly fixtures consume words at offsets 0, 32, etc. directly. The generated
transfer uses the ABI argument offsets 4 and 36 and rejects high address bits.

## Frame interface

| Type | Fields and meaning |
| --- | --- |
| `TxCall extends Call` | Inherit `data`, `size`, `value`, `chain`. Require `caller`, `static`, `self` and `blockCtx` explicitly. |
| `BlockCtx` | `timestamp`, `number`, `chainid`, `coinbase`, `basefee`, `prevrandao`, `gasprice`, `origin`, `gaslimit`, `blobbasefee` as `Nat`, plus `blockhash : Nat → Nat`. |
| `Store` | Current address's `slot` and `temp` maps and `balance : Nat`. A future SELFBALANCE instruction must read `balance % W`. |
| `Own` | Mutable `store` and append-only `logs : List Log`. `Log` carries topics and bytes. |
| `Request` | Checked 160-bit address, value and exact input bytes. The value for a static query is zero. |
| `Reply` | `failed data` resumes with the saved frame. `ok data store addedLogs` replaces account state after reentrancy and appends the child logs to the saved prefix. |
| `RunWith α` | `pure a own`, terminal `raw data own`, `reverts data`, `halts`, `calls req own k` or `asks req own k`. An ask receives only a success bit and bytes. |
| `State extends Machine` | Keep PC, stack and memory. Add `own` and the complete latest return buffer `ret`, initially empty. |

`Tx α = TxCall → Own → RunWith α`. Bind threads ownership through `pure`
and beneath both interaction continuations. Revert and exceptional halt
discard frame effects. A failed child still supplies returndata. `From`
requires finite execution to the next node for **each** reply separately.
An unmodelled instruction or exhausted reflection budget supplies no proof.

[Machine](Machine.lean) gives the stock decoder priority and delegates base
operations to `execI`. Extend decoding only where needed. Mask storage reads
to 256 bits and address reads to 160 bits. Static writes, logs and nonzero
value calls halt for supported operands. Match stock `execI` on both CALL
and STATICCALL. Require `gas = W - 1` and `addr < 2^160` before exposing a
node. Invalid operands are stuck. Dynamic targets must be narrowed in
the code itself. Every supported non-halting CALL is open. STATICCALL uses stock precompile
and satellite execution when available and an ask otherwise. Resuming copies
only the returned prefix that fits in the output window, retaining the full
buffer even on failure. Out-of-bounds RETURNDATACOPY halts. Block fields are
reserved inputs here. Adding their opcodes still needs simulation proofs.
[Lift](Lift.lean) proves `lift_runs` for every stock run, every extension
of its call and every initial `Own`. [Logs](Logs.lean) proves preservation
along instruction sequences. [Spec](Spec.lean) derives `call_final_logs`
for every reply and every successful leaf, including raw returns, with
no restrictions on the store or log suffix supplied by the callee.

## Lower check and shared continuations

A [Frame](Store.lean) contains PC, symbolic stack, memory, `SymStore` and
`retId`. The root of the ordered write and log history determines `gen`.
The environment interprets snapshots and buffers independently.

| Reply | New storage root and pending effects | New buffer |
| --- | --- | --- |
| CALL succeeds | Root at `gen + 1` with the returned store and `old.logs ++ addedLogs` | `retId + 1` |
| CALL fails | Keep `gen` and all prior writes and logs | `retId + 1` |
| Open STATICCALL, either result | Keep `gen` and all prior writes and logs | `retId + 1` |

Every interaction observes the full pre-call frame. Old stack values and
memory copies retain their original indices. Scope checks reject references
to future snapshots. [History](History.lean) proves preservation with
`Extends.live` and `Extends.store`. Indices are local to the certificate. A loop
may rebind the current world and buffer only after proving its invariant.

1. [Check](Check.lean) walks to the next declared cut with local fuel.
   Both arms must match the **entire** advertised frame at its PC. A join
   leaf holds no copy of the suffix. `checkFrom` validates that suffix once.
   A forward cursor carries the PUSH skip count. Its fetch and destination
   checks are justified against the original code.
2. [Sound](Sound.lean) proves `checkSegments_sound` by induction on segments.
   It needs a successful check and `Segments.Ready`. At a join it instantiates
   the suffix theorem in the actual history of that arm. An open query needs
   an openness proof. A back edge requires `From` at the exact destination
   state. Boolean validation alone cannot discharge a cycle.
3. [Relay](Relay.lean) stages a slot write, transient flag and LOG0, selects
   a handler and sends a word. The two successful CALLs join at one length
   check. The loop makes one notification per remaining count. Its exit
   clears the flag and returns the last buffer length. Five local decisions
   cover setup, routing, the common check, loop body and exit.
   `notifications_sound` handles both replies by induction on the countdown.
   [Statements](Statements.lean) connects this to the independent `relay` tree.
   The segmented `balanceDelta` also carries an old balance and a new memory
   window across a cut.

Exact symbolic equality supports structured diamonds with compatible
frames. Different slot histories, stack expressions or indices need
separate paths or a proved merge rule. The prototype has one forward
continuation per link. Production should use named cut theorems and the
existing checked bytecode tables for arbitrary layouts and long jumps.

### Cost of a shared tail

[Diamonds](Diamonds.lean) tests a different calldata word at each fork.
The arms have different lengths and restore the incoming stack. For all
`n`, `fork_counts` proves that the segmented certificate has `n` branch
nodes and the expanded tree has `2^n − 1`. The `meaning` theorem shows
both denote the same result. The PUSH1 fixture covers up to eight forks.

Run `lake env lean Tarn/TxProto/Measure.lean` in `formal/` after `make lean`.
An earlier synchronous Lean 4.36.0 run before the generic cut rule on arm64 gave the following raw heartbeat
counts and elapsed times. Each row compares the same bytecode under the
same decision wrapper. The segmented side checks a conjunction of short
walks. The measurements include command elaboration and kernel checking
and exclude imports and the final soundness proof.

| Forks | Segmented, raw | Whole, raw | Segmented, ms | Whole, ms |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 187,229 | 201,177 | 12.254 | 13.279 |
| 2 | 304,037 | 466,371 | 21.022 | 27.324 |
| 4 | 538,763 | 1,963,892 | 36.735 | 121.054 |
| 6 | 773,023 | 7,982,970 | 53.942 | 491.608 |
| 8 | 1,007,385 | 33,942,675 | 72.403 | 2,148.515 |

Each added diamond cost about 117,000 raw heartbeats on the segmented
path. The linear claim proved above concerns branch count. Kernel costs
also depend on frame size, jump distance and expression sharing. A cut
with one incoming path can add overhead. For example, balanceDelta took
1,048,993 raw heartbeats across two decisions and 1,035,049 in one.

## Checked entries and the shared compiler

The executable regression in [Main](../../../tests/tx/formal/Main.lean)
has one nonpayable ABI dispatcher. It tests the selector in the high four
bytes of the first calldata word. The two arms check minimum argument
lengths and reject noncanonical addresses. Unknown selectors revert.
`transfer` loads the recipient **after** debiting the sender, so a
self-transfer restores the same slot. The add and subtract in source
are checked U256 actions. Both arithmetic failures revert with the full
36-byte `Panic(0x11)` payload, including a failure after the debit.

1. [Forward](../Surface/Forward.lean) selects `std_tx%` for a Tx result.
   It runs the checked StdDo lints, access rewriting, action checks and the
   same memoized scalar helper checks as `Pure`. The U256 instances in [Actions](Actions.lean) use
   `Surface.Checked.add` and `sub`. The old `tx_normalize` tactic is
   confined to the original hand-built tree experiments.
2. Import [Reader](Reader.lean) to enable Tx for `plain_kernel`.
   The ordinary reader has an optional action recognizer. Transform
   expands saturated Tx definitions such as `moveTokens` in both allowance
   arms after `checkControl` visits their dependencies. Reify handles binds, operands, guards and
   `mayIf`, and Program assembles the same `Ap` with `WOp.effect` bindings.
   The stateless interpreter refuses to compile those operations.
   The stateless driver imports no Tx modules. The import check in
   [ReadTest](../../Test/ReadTest.lean) guards this boundary.
3. [IR](IR.lean) interprets this ordered fragment of `Ap` over the symbolic
   store. Link assembles the equation `f.stdCore : f = IR.denote (IR.plan f.read)`
   by applying one lemma per action and per branch. A continuation gets
   the state left by its predecessor. Shared lemmas discharge checked
   arithmetic and aliasing. The reader closes the equation with
   [Link.checkEquation](../Surface/Read/Link.lean) and the kernel checks
   the whole proof. The serializer and Rust optimizer are outside this proof.
4. [Export](Export.lean) supplies a scoped `Exports Ap` instance.
   `ecomp` and `exportKernelNode` handle scalar expressions and the
   regular graph printer sends them to `tarn lean`. In
   [FGraph](../../../src/graph.rs) each effect has a predecessor edge.
   A guard consumes a predicate, each arm starts from the common
   predecessor, and a finish edge keeps its last effect live even when
   returning a constant. Ordered nodes are never interned. The ordinary
   word lowering, structured fork layout, stack search, branch
   reconciliation and revert emitter handle the result. Disable graph
   rewrites and scheduling variants that could duplicate or reorder
   effects. No storage optimization is enabled. The store's symbolic
   read-after-write rule models aliasing during validation.
5. [Join](Join.lean) consumes the optimizer's terminal JOIN offset and
   END step count. [Segments](Segments.lean) proposes a literal frame and
   source subtree per function or inner arm. The `tx_segments` command
   generates independent `decide +kernel` declarations for the common
   return, each body and the dispatcher. Each body advances a byte cursor
   to its entry and checks guards locally, without rebuilding the table.
   The dispatcher substitutes a certified subtree only on equality of PC,
   stack, memory, symbolic stores, logs, generation and returndata index.
   Reaching the common return without a certified arm fails. The final
   `segmented` theorem composes those declarations. Discovery is untrusted,
   and names supplied to the command are labels in source order.
   Shared work still includes checking the table and comparing the entire
   source tree. The split bounds the body walks, with some per-arm overhead
   for decoding the runtime literal and advancing to the entry.

   The stock `Kernel.tableOk` rejects unknown opcodes. Tx builds a
   same-length control-flow projection that retains PUSH widths,
   JUMPDEST, JUMPI and the return sequence. Other bytes become ADD.
   `destinations` proves equality of the two jump destination lists,
   including skips over PUSH data. Only the original bytes drive the
   body walker. At each dispatcher fork the original instruction must
   independently decode to the same JUMPI. Stock `Kernel.cforkVal`
   checks the operands and successors. `cforkVal_sound` and `liftJump`
   recover the original step with the untouched stack tail and frame.

   Each successful arm must supply one bounded word at the same PC.
   `Frame.joinOk` uses the stock `Kernel.all2` and `all2_rel` stack rule
   plus equality of memory, store history and reply index. Different
   arms can carry different histories into the suffix. The suffix
   receives the word as `wvar 0` with no scratch memory assumptions.
   `Kernel.lastOk` checks the common return once. `straight_exec` proves
   identical execution on the original code by matching every decoded
   instruction, including PUSH operands, through RETURN. Only JUMPDEST,
   PUSH and MSTORE may precede it. This excludes reads from the projected
   code and jumps into it. `last_sound` and `lift_exec` then preserve
   each arm's own state. The standalone transfer has no join. For a conditional
   update followed by more effects, return from both arms as in `spend`.
   Keep both arms before the terminal join even if one has fewer effects.
   This duplicates the common effects in code and checks both paths.
   [Statements](../../../tests/tx/formal/Statements.lean) composes these
   checks with the source equation for all calls and initial states.

   **Phase B.** The ADD projection in [Join.lean](Join.lean) is scoped to
   JUMPI branches and straight PUSH/MSTORE/RETURN tails with JUMPDEST
   markers. It keeps the stock [Check.lean](../Check.lean) unchanged.
   To lift general pure regions between effects through the existing
   checker, build per-region `Kernel.pieceOk` tables over the original
   instruction bytes and prove the entry and exit frame relations.
   Any extension of the stock checker needs separate review.
6. From the fixture's Lake package, `tarn audit --tx dispatch Witness.hex`
   checks the literal and compiled runtime, kernel type, transitive proof
   dependencies and fresh replay. It reports the five stock pins and
   fifteen additional SHA-256 pins for the kernel language, checked
   surface, stateful semantics and simulation proofs. The reviewed
   [pins](../../../build.rs) are independent of the project being audited.

Reproduce with the thread limits in the contributor guide.

```sh
make build lean
make -C tests/tx check audit
cd tests/tx/formal
lake env lean Main.lean
lake env lean Statements.lean
```

The last two commands measure synchronous reification plus source linking
and the kernel decisions, excluding imports. Lean reports one budget
unit per 1,000 raw heartbeats. The source fixture limits each command to
99,000 units. The extra `effects` fixture covers CALLER, ADDRESS, storage,
transient storage, discarded reads, repeated stores and LOG0 through LOG4.
The Rust trace test checks the exact order of those opcodes.
The [offline Osaka tests](../../../evmrun/tests/tx.rs) run with
`make -C tests/tx check` or the standalone `osaka` target. They commit
transactions in revm and compare return data, storage, logs, reverts,
gas and refunds without a node or RPC.
[Reject](../../../tests/tx/formal/Reject.lean) also walks the dependencies
of the compiled proof to guard the use of the shared fork, join and
terminal segment theorems.

Before splitting the dispatcher proof, a synchronous Lean 4.36.0 run on
arm64 gave the following measurements. Wall times include command
elaboration and vary with host load.

| Generated entry | Bytes | Reader and link, raw HB | Reader and link, ms | `decide +kernel`, raw HB | Decision, ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| transfer | 198 | 2,311,966 | 242.694 | 3,846,151 | 404.589 |
| dispatch | 307 | 3,349,271 | 353.788 | 11,162,909 | 1,264.442 |

The two source equations use 1.16% and 1.67% of the default 200,000
budget units. In this layout the arms meet at byte 300 and the shared
suffix takes six instructions. The checker verifies the offset and
instruction count for each new layout.

### Osaka costs

The 307-byte dispatcher consumes 12,125 execution gas on a transfer
between two nonzero balances that remain nonzero. Of this, 4,200 goes
to the cold reads, 5,800 to warm writes, 84 to the hashes and 1,756 to
LOG3. An empty recipient slot costs another 17,100. The calldata for
`transfer(0x1111111111111111111111111111111111111111, 10^18)` costs
21,632 including transaction base gas. Receipts use 33,757 and 50,857
respectively. A self-transfer executes in 7,325 gas before the 2,800
refund for restoring a slot. Receipt totals also depend on calldata
and the transaction gas floor. The optimizer's model omits dynamic
storage charges. These are execution measurements on seeded balances.

For scale, an OpenZeppelin
[ERC20 v5.4.0](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v5.4.0/contracts/token/ERC20/ERC20.sol)
subclass with only a constructor calling `ERC20("Token", "TKN")`, built
with solc 0.8.34 `--via-ir --optimize --optimize-runs 500 --evm-version osaka`,
used 34,140 and 51,240 receipt gas in the same two cases. Seed balances
at slot 0 and total supply at slot 2. The 383 gas difference includes
other selectors and token policy. It does not establish a general
compiler saving.

### Discipline for external calls

The closed STATICCALL rule for a satellite or default precompile must
check that **status zero leads to REVERT** before the frame can return
successfully. Enforce this in the checker even if an untrusted reader
or optimizer drops the guard. EIP-150 permits an adversarial gas limit
to cause subcall failure. A closed specification cannot justify keeping
writes or logs on that path.

Fallible operations such as `tryWord` must lower to an open `asks` node
with both continuations visible, including failure with empty bytes.
A stateful entry that requires failure atomicity must prove that every
such failure continuation reverts or halts. An open tree alone permits
a program to handle failure and commit. The discipline rules out that
success leaf wherever a gas-induced failure must roll back. This
distinction also requires explicit open-call classification for fallible
queries to known addresses. The generated fragment currently rejects
external calls. The original tree fixtures cover open interactions
independently. Apply this gate before adding queries to generated Tx.

### Remaining integration work

The ordered fragment handles acyclic tail joins with one returned word,
nested address mappings, one data word per log, and a limited set of
source primitives. The public dispatcher checks payability. Its standalone
transfer helper assumes its caller already dispatched. Neither imposes
a zero-address policy. Execution equivalence needs no hash injectivity.

For general continuations extend the existing reader's tuple packing,
helper discovery and loop rules with explicit status, return buffer and
frame arguments. Keep `refine_outcome` for stateless regions. For
interaction nodes match requests and visible frames, then prove each
continuation for **every** reply. Use the frame relation at joins and
an invariant with a decreasing bound at loop back edges. A response
strategy belongs in a specification proof only.

## ERC-20 runtime milestone

[Main](../../../tests/erc20/formal/Main.lean) implements a seven-selector
nonpayable entry with exact argument lengths. [Schema](Schema.lean)
turns `storage!` into literal base slots and nested key lookups. The
reader folds each address into the previous slot using `E.hash2`.
`event!` computes the signature topic during elaboration and emits a
word with up to three indexed addresses. [The lock](../../../tests/erc20/storage.lock.json)
records Solidity types, names, slots, offsets, widths and mapping bases.
An independent solc probe checks the accepted layout. Fields that would
share a word are rejected until the reader supports masked updates.

The finite and infinite allowance branches both end in `moveTokens`.
Only the finite branch debits allowance. Symbolic loads after the
allowance and balance writes replay the ordered updates with equality
tests on the actual keys, so the source equation holds even for aliases.
[Statements](../../../tests/erc20/formal/Statements.lean) checks eight
body certificates plus routing and the common return. The shared
transferFrom prefix through the allowance comparison belongs to routing.

[Spec](../../../tests/erc20/formal/Spec.lean) characterizes transfer
success and the exact returned state and event. It derives local balance
conservation for different addresses assuming that their two storage
locations and the total supply cell are distinct. Self-transfer balance
restoration needs no separation. The same movement lemma applies to
both transferFrom branches, with local separation of allowance, balances
and supply. The proofs cover the Approval event and allowance update,
finite spending, preservation of unlimited approval, minting and a
second initialization that reverts with the first frame intact.
The [Osaka fixture](../../../tests/erc20/README.md)
explains the independent Solady comparison and the deployment conditions.
Use fresh zeroed storage and initialize from a factory atomically. The
initializer accepts the first caller. Revert the creation transaction
if initialization fails. There is no creation code in this proof.

The gasless model abstracts hashes, precompiles and external replies. A real
world must supply admissible replies, including static restrictions, child
rollback, transient lifetime and ordered logs. Extend the separate
[EthLib bridge](../../../bridges/ethlib/README.md) for those obligations,
gas, depth and state correspondence. Anvil traces alone do not establish
that refinement or equivalence for all deployed ERC-20 contracts.
