# Experimental seven-entry ERC-20 runtime

[Main.lean](formal/Main.lean) is the source of the entire runtime.
`dispatch` accepts only the seven selectors below, zero message value,
canonical addresses and exact argument lengths. A successful mutation
returns the ABI word 1. Each getter returns one word. Bad ABI, unknown
selectors and repeated initialization revert with empty data. Arithmetic
failure reverts with `Panic(0x11)`. Zero amounts, self-transfers and the
zero address are permitted. There is no burn, mint after initialization,
metadata, permit or privileged spender. Spending a finite allowance
decrements it without emitting Approval. A maximum allowance never changes.

**Deployment requires a fresh account and atomic initialization.**
No constructor is generated or verified. The first caller of
`initialize(address,uint256)` selects the recipient and the entire supply.
A factory must create the runtime with zeroed storage, immediately call
initialize before any external handoff and revert the entire transaction
on failure. An intervening caller could claim the initial supply.
Other entries have no initialization guard. Reusing nonempty storage can
invalidate the supply invariant. The local harness installs runtime bytes
directly and controls the first transaction.

## Reproduction

From the repository root, with the pinned Lean toolchain and Rust
dependencies provisioned locally, run

```sh
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$HOME/.foundry/bin:$PATH"
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make build lean
make -C tests/erc20 check audit measure
```

- `check` runs offline with a provisioned toolchain. It checks the layout,
  exports `dispatch.read`, runs the Rust structured optimizer with IR
  checks and compiles the runtime theorem, specs and negative tests.
  It then runs the [Rust differential harness](../../evmrun/examples/erc20.rs)
  against the newly generated `formal/Witness.hex` with Cargo offline.
  The repository's `make check` includes this target. It needs no RPC,
  Solady source or Solidity compiler for this fixture.
- `audit` runs `tarn audit --tx dispatch Witness.hex` in `formal/`, including
  fresh kernel replay of Statements. It also runs `leanchecker --fresh Spec`.
- `measure` runs the timed Lean commands directly to avoid cached Lake
  messages. The generated witness, hex and other build outputs are ignored.
- The optional `osaka` comparison below adds Foundry, local solc 0.8.34
  and a pinned Solady source file. It writes `out/gas.json`.

## Offline differential test

One revm Osaka world commits 5,000 consecutive transactions, including
sender nonces. Each starts with cold slots. An independent Rust model
checks funds and allowance before updating either account. On every
transaction the runner checks success or REVERT, exact output bytes,
emitter, topics, event data and the entire nonzero storage map. Equality
of sparse maps also checks every absent or cleared word and detects writes
to unexpected slots. HALT always fails the test.

The first 29 transactions exercise short and trailing calldata, payment
on all seven entries and high bits in each address position before the
one-time guard can hide malformed input. The next 26 follow the table
below. A deterministic xorshift stream (seed `0x20a11`) supplies 4,945
further transactions, mixing getters, approvals, transfers and spends
with aliases, zero addresses and word boundaries. The run produced
2,856 successes, 2,144 reverts (2,110 arithmetic panics) and 1,641 logs.
Supply equaled the sum of balances after every transaction.

Credit overflow is unreachable with a conserved word-sized supply. One
additional probe sets a funded sender and a recipient at the maximum
balance after the sequence. The harness requires `Panic(0x11)`, no logs
and full rollback of the debit.

## Storage and events

[Schema.lean](../../formal/Tarn/TxProto/Schema.lean) expands `storage!`.
`Ledger.totalSupply` and `Ledger.initialized` are literal slots 0 and 1.
With `H(k,p) = keccak256(bytes32(k) ++ bytes32(p))`, balances use
`H(owner,2)` and allowances use `H(spender,H(owner,3))`. The keys and slot
numbers are big-endian. A field may be a byte-aligned unsigned integer of
8 through 256 bits, a Bool, an Address, or an address-keyed mapping with
another such field as value. The current API generates whole-slot indices
and mapping helpers. The author supplies canonical words for narrow
fields. The only narrow field here is the flag written as 1. Adjacent
scalars that Solidity would pack together are rejected until masked
updates are supported.

`make layout` generates `out/storage.lock.json` and diffs it against the
[committed lock](storage.lock.json). The lock records field names, types,
slots, offsets, widths and mapping bases. Review any drift for migration
compatibility before explicitly changing the committed file. The build
never updates it. `layoutLocked` checks the same bytes in Lean. The Osaka
suite compares every field with solc's `storageLayout` for `LayoutProbe`.
The runner derives raw storage keys with `evmrun::keccak`.

`event!` computes topic zero at elaboration from the canonical event
signature. This fragment supports up to three indexed addresses and one
U256 data word. Both Transfer and Approval use LOG3. The harness checks
the emitting address, all three topics and the exact data in every
receipt, including mint, self-transfers and zero transfers.

## What the proofs establish

The checked `tarn_do` reader derives `dispatch.stdCore`. The executable
exporter sends the ordered graph to the ordinary Rust optimizer. The
[certificate](formal/Statements.lean) checks the emitted bytes against
that source for every TxCall and Own. Eight bodies, the dispatcher and
the common return have separate kernel decisions. Segment names label
cuts discovered from the graph and emitted layout. Matching an arm
requires equality of its entire symbolic frame. The finite transferFrom
case has an additional allowance write before both balance updates.
Reusing the infinite arm's plan or omitting the finite arm fails in
[Negative.lean](formal/Negative.lean).

[Spec.lean](formal/Spec.lean) proves `transfer_result` with the exact
poststate, event and return value. For the transfer selector,
`dispatch_succeeds` characterizes success by zero payment, ABI validity,
a nonstatic frame, sufficient funds and a credit that fits after the
debit. `runtime_conservation` combines the runtime proof with unchanged
total supply, equal sum of the two balances, and unchanged unrelated
slots. This local statement assumes the two distinct accounts' slots
differ from each other and from slot 0. `self_balance` needs no hash
assumption. No global Keccak property enters compilation.

`approve_succeeds` characterizes the nonpayable ABI and static guard.
`runtime_approve` gives the exact allowance cell, Approval log and frame
outside that cell. `spend_result` characterizes a valid nonstatic
transferFrom using the remaining allowance and the same movement lemma
as transfer. The two `runtime_transferFrom_*` theorems prove finite debit
or preservation of the entire unlimited allowance word, local conservation,
unchanged supply, the Transfer log and unchanged unrelated slots. The
allowance cell must be separate from both balances and all three locations
from supply. The two balance keys may alias.

`runtime_initialize` proves the first mint, supply, flag, Transfer log
and unchanged unrelated slots given a clear flag and a mint key disjoint
from the flag. `runtime_init_twice` permits a different caller and arguments
on the second valid call. It proves an empty revert and preservation of
the entire first frame, including logs, under the terminal rollback rule.

**Proof boundary.** These theorems target the gasless Tx model, with the
hash supplied by the chain. Neither an EthLib refinement bridge for
stateful execution nor atomic initialization in creation code is
attached. Deployment, gas sufficiency and global invariants over
arbitrary histories remain outside these proofs.

The [Join.lean](../../formal/Tarn/TxProto/Join.lean) ADD projection keeps
the stock `Check.lean` unchanged. Its scope is JUMPI branches and straight
PUSH/MSTORE/RETURN tails with JUMPDEST markers. The checker confirms
the original branch and tail instructions and executes the bodies on
the original bytes. Phase B will lift general pure regions between
effects using per-region `pieceOk` tables on original instructions or
a separately reviewed checker update.

## Kernel measurements

These measurements predate the rebase onto the `Pure` reader. The synchronous
Lean 4.36.0 run on arm64 with LEAN_NUM_THREADS=2 included command
elaboration and checking and excluded imports. Source columns measure the
standalone reader and link proof. The dispatcher source measurement includes
all seven entries. The decision columns measure the ten separate
`decide +kernel` commands in the generated certificate. Each budget unit
is 1,000 raw heartbeats. The common return check includes the full instruction
table. Routing includes the transferFrom prefix through the allowance test.
Timings depend on host load.

| Entry | Source raw HB | Source ms | Decision raw HB | Decision ms |
| --- | ---: | ---: | ---: | ---: |
| initialize | 1,147,852 | 89.362 | 4,433,456 | 392.048 |
| totalSupply | 81,830 | 5.816 | 1,842,933 | 179.401 |
| balanceOf | 1,030,666 | 66.948 | 2,682,192 | 230.568 |
| allowance | 1,966,637 | 138.420 | 4,159,128 | 359.996 |
| transfer | 2,324,788 | 197.448 | 8,586,031 | 805.086 |
| approve | 1,103,750 | 70.860 | 4,058,510 | 353.111 |
| transferFrom | 3,598,565 | 277.486 | — | — |
| ↳ infinite | — | — | 5,133,102 | 441.018 |
| ↳ finite | — | — | 7,035,853 | 563.551 |
| dispatch | 5,646,375 | 452.399 | 12,211,767 | 1,183.572 |
| Table and return | — | — | 26,622,984 | 2,592.954 |

The ten decisions total 76,765,956 raw heartbeats in 7,101.305 ms.
Keeping the stock instruction table and proving that the Tx control
projection preserves jumps and the shared return increased total raw
heartbeats by 6.09% from 72,358,479 on the same bytes.
The split limits the size of independent body reductions. Shared work still
includes tree comparison, and each body advances its cursor to the entry
offset. There is no asymptotic bound on wall time. The compiled theorem
`Verified.bytecode`, all seven standalone source equations, `dispatch.stdCore`,
`IR.segmented` and all 17 public spec theorems report `[propext, Quot.sound]`.

### Cost of splitting

For a control measurement only, I replaced the timed segment commands
in a scratch module importing Main, Witness and Tarn.TxProto.Segments
with the following single decision on the same runtime. This decision
is absent from the compilation and audit paths.

```lean
open Tarn.TxProto
set_option Elab.async false
set_option maxRecDepth 16000
#measure_tx baseline in
example : IR.accepts Verified.code dispatch.read Verified.cut = true := by decide +kernel
```

| Runtime | Whole raw HB | Split raw HB, sum | Largest split raw HB | Whole ms | Split ms, sum |
| --- | ---: | ---: | ---: | ---: | ---: |
| tests/tx, 307 B | 12,724,368 | 14,895,798 | 6,748,352 | 1,147.105 | 1,194.806 |
| ERC-20, 1,235 B | 132,993,622 | 76,765,956 | 26,622,984 | 16,683.446 | 7,101.305 |

The two-entry case pays extra heartbeats for separate proofs. At seven
entries, splitting saves 42.3% in total heartbeats and 80.0% on the
largest decision. These sums omit cut discovery and final composition.

## Osaka comparison

[Reference.sol](Reference.sol) inherits the unmodified ERC20 implementation
from [Solady v0.1.26](https://github.com/Vectorized/solady/blob/acd959aa4bd04720d640bf4e6a5c71037510cc4b/src/tokens/ERC20.sol).
Provide a local copy of that file for the optional comparison.

```sh
make -C tests/erc20 osaka SOLADY=/absolute/path/to/solady/src/tokens/ERC20.sol
```

The target checks the source SHA-256
`0b96ce470f2ab3facccaa56c7aa9dd244dffb967ac9331f0747b5ad1c68f203d`
before compiling offline. It can reuse the checked file in
`out/reference/src/ERC20.sol`. The subclass supplies name, symbol and a
one-time initializer using `_mint`, and disables the Permit2 special case.
Foundry 1.7.1 with solc 0.8.34, Osaka, via IR and 500 optimizer runs
(`--optimizer-runs 500`) produced 1,944 runtime bytes for Solady.

Tarn has 7 selectors in 1,235 bytes. The Solady reference dispatches
13 selectors in a different order, including name, symbol, decimals,
permit, nonces and DOMAIN_SEPARATOR. Tarn uses Solidity layout with
one 64-byte Keccak input per balance and two nested 64-byte hashes per
allowance. Solady hashes a single 32-byte input for a balance and a
52-byte input for an allowance. Each consists of an address, eight zero
bytes, a four-byte seed and, for allowances, the spender. Dispatch,
storage layout, ABI checks and error payloads all affect the gas delta.
This comparison cannot isolate compiler optimization.

Two independent revm Osaka worlds use four local accounts. The suite starts
with 1,000 × 10¹⁸ tokens minted to the first account. Standard transfer
cases move 10¹⁸ units. Each call gets its own transaction, including
getters. The state progresses in table order. After each transaction the
suite checks status, successful return data, exact logs and the complete
storage map of each layout against the Rust model. The two transferFrom
cases labeled self and new use infinite allowance. The rollback case spends
a finite allowance from an unfunded account and must leave it intact.

The **receipt** columns use revm's `tx_gas_used()` including base gas, calldata, refunds
and the EIP-7623 floor. **Storage + log** sums the actual SLOAD, SSTORE
and LOG costs from the opcode trace. This amount was the same in
each pair. **Overhead** sums all remaining instruction costs before
refunds. It includes hashing, memory, dispatch, ABI and arithmetic checks.
For example, an existing-recipient transfer costs Tarn 11,756 + 497 =
12,253 execution gas. Its receipt also includes 21,632 intrinsic gas.
A self-transfer receives a 2,800 gas refund for restoring the slot.
The calldata floor can make receipts equal even when execution differs.

| Case | Tarn receipt | Solady receipt | Storage + log | Tarn overhead | Solady overhead |
| --- | ---: | ---: | ---: | ---: | ---: |
| initialize | 89,987 | 90,323 | 68,056 | 287 | 623 |
| repeat-init | 23,823 | 24,126 | 2,100 | 151 | 454 |
| totalSupply | 23,320 | 23,356 | 2,100 | 156 | 192 |
| transfer-new | 50,985 | 51,097 | 28,856 | 497 | 609 |
| transfer-existing | 33,885 | 33,997 | 11,756 | 497 | 609 |
| transfer-self | 26,285 | 26,397 | 6,956 | 497 | 609 |
| transfer-zero | 28,213 | 28,325 | 6,156 | 497 | 609 |
| balanceOf | 23,804 | 23,939 | 2,100 | 272 | 407 |
| approve-new | 45,911 | 45,826 | 23,856 | 435 | 350 |
| approve-existing | 28,811 | 28,726 | 6,756 | 435 | 350 |
| allowance | 24,278 | 24,509 | 2,100 | 390 | 621 |
| transferFrom-finite | 39,485 | 39,489 | 16,756 | 729 | 733 |
| low-allowance | 24,599 | 24,589 | 2,100 | 499 | 489 |
| approve-max | 29,123 | 29,038 | 6,756 | 435 | 350 |
| transferFrom-infinite | 36,552 | 36,537 | 13,856 | 696 | 681 |
| low-balance | 24,100 | 24,244 | 2,100 | 356 | 500 |
| approve-unfunded | 45,911 | 45,826 | 23,856 | 435 | 350 |
| rollback-allowance | 29,704 | 29,705 | 7,100 | 604 | 605 |
| approve-clear | 23,939 | 23,854 | 6,756 | 435 | 350 |
| transferFrom-self | 28,952 | 28,937 | 9,056 | 696 | 681 |
| transferFrom-new | 53,652 | 53,637 | 30,956 | 696 | 681 |
| transfer-empty-sender | 29,085 | 29,197 | 11,756 | 497 | 609 |
| unknown | 21,270 | 21,406 | 0 | 206 | 342 |
| nonpayable | 22,580 | 22,580 | 0 | 40 | 296 |
| high-address | 22,610 | 22,610 | 0 | 221 | 390 |
| short | 22,570 | 22,570 | 0 | 187 | 326 |

Tarn used less receipt gas in 14 cases and Solady in 9, with 3 ties.
A separate replay on Anvil Osaka matched all 52 receipt statuses,
`gasUsed` values and trace cost breakdowns. The comparison checks revert
status and rollback for both implementations. Tarn must also return
the precise panic payload on arithmetic errors. Solady uses custom
errors. A separate ABI check confirms that Solady accepts a trailing
byte on transfer, which Tarn rejects.
