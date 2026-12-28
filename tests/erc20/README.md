# Ten-entry ERC-20 runtime

[Main.lean](formal/Main.lean) is the source of the entire runtime.
`dispatch` accepts only the ten selectors below, zero message value,
canonical addresses and at least the ABI head length. A successful mutation
returns the ABI word 1. Name and symbol return three ABI words each. The other getters return one. Bad ABI, unknown
selectors and repeated initialization revert with empty data. Arithmetic
failure reverts with `Panic(0x11)`. Zero amounts, self-transfers and the
zero address are permitted. There is no burn, mint after creation,
permit or privileged spender. Spending a finite allowance
decrements it without emitting Approval. A maximum allowance never changes.

**Deploy with the constructor.** `construct(owner, amount)` in Main sets the
flag, mints the supply and emits Transfer in the creation transaction itself.
Send `out/Creation.hex` followed by the two ABI words. It is a 129-byte
prologue and the runtime. The constructor refuses value and an owner wider
than 160 bits. Missing argument bytes read as zeros, where solc reverts.

`initialize(address,uint256)` is for runtimes installed without the
constructor. After a creation it can only revert. A factory or a proxy that
uses it needs zeroed storage and must call it before any other caller can,
in the same transaction.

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
  exports the graph lowered alongside `dispatch.read`, runs the Rust
  structured optimizer with IR checks and compiles the runtime theorem,
  specs and negative tests.
  It then runs the [Rust differential harness](../../evmrun/examples/erc20.rs)
  against the newly generated `formal/Witness.hex` with Cargo offline.
  The repository's `make check` includes this target. It needs no RPC,
  Solady source or Solidity compiler for this fixture.
- `audit` runs `tarn audit` using [Tarn.toml](Tarn.toml), including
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

The 62 directed transactions cover invalid ABI inputs, payments, metadata,
trailing calldata and the receipt cases below. A deterministic xorshift
stream (seed `0x20a11`) supplies 4,938 further transactions. The run produced
2,860 successes, 2,140 reverts (2,106 arithmetic panics) and 1,639 logs.
Supply equaled the sum of balances after every transaction.

Credit overflow is unreachable with a conserved word-sized supply. One
additional probe sets a funded sender and a recipient at the maximum
balance after the sequence. The harness requires `Panic(0x11)`, no logs
and full rollback of the debit.

`creation` in the same runner sends creation transactions with
`out/Creation.hex` and the ABI words. It compares the installed code with the
proved runtime, and the storage and the log with the model, then runs the
directed calls above on the created account. Zero and maximal amounts, the
zero owner, trailing and missing argument bytes are covered. A payment and a
wide owner revert and leave neither code nor storage. `make tamper` changes a
byte of the prologue and of the runtime and requires `tarn build --proof-only` to fail.

## Storage and events

[Schema.lean](../../formal/Tarn/Tx/Schema.lean) expands `storage!`.
`Ledger.totalSupply` and `Ledger.initialized` are literal slots 0 and 1.
With `H(k,p) = keccak256(bytes32(k) ++ bytes32(p))`, balances use
`H(owner,2)` and allowances use `H(spender,H(owner,3))`. The keys and slot
numbers are big-endian. A field may be a byte-aligned unsigned integer of
8 through 256 bits, a Bool, an Address, or an address-keyed mapping with
another such field as value. The only narrow field here is the flag, alone
in its slot and written as the word 1. Fields that share a slot are masked,
as in the [vault](../vault/README.md).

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
that source for every TxCall and Own. The upper refinement has a kernel
decision of its own. The table, each method and both ways of transferFrom are
blocks, and `follows` decides that together they are the entry. A block starts
from the same machine tags at its PC for every frame. The finite transferFrom
arm has an allowance write before both balance updates. Substituting the infinite
body or omitting any block fails in [Negative.lean](formal/Negative.lean).

[Spec.lean](formal/Spec.lean) proves `transfer_result` with the exact
poststate, event and return value. For the transfer selector,
`dispatch_succeeds` characterizes success by zero payment, ABI validity,
a nonstatic frame, sufficient funds and a credit that fits after the
debit. `runtime_conservation` combines the runtime proof with unchanged
total supply, equal sum of the two balances, and unchanged unrelated
slots. This local statement assumes the two distinct accounts' slots
differ from each other and from slot 0. `self_balance` needs no hash
assumption. No global Keccak property enters compilation.

The claims about `transfer` itself read without the machine: `transfer_moves` says
what one that returns has done, `transfer_succeeds` when it does return,
`transfer_short` and `transfer_overflow` with which bytes it reverts, and
`transfer_keeps` that the supply stays. Each is proved `by tx_spec`.
`runtime_transfer_encoded` carries `transfer_succeeds` to the bytecode.

`approve_succeeds` characterizes the nonpayable ABI and static guard.
`runtime_approve` gives the exact allowance cell, Approval log and frame
outside that cell. `spend_result` characterizes a valid nonstatic
transferFrom using the remaining allowance and the same movement lemma
as transfer. The two `runtime_transferFrom_*` theorems prove finite debit
or preservation of the entire unlimited allowance word, local conservation,
unchanged supply, the Transfer log and unchanged unrelated slots. The
allowance cell must be separate from both balances and all three locations
from supply. The two balance keys may alias.

`runtime_create` proves for any owner, amount and trailing bytes that the
creation frame returns exactly `Verified.code`, with the supply, the flag,
the owner's balance, the Transfer log and every other slot unchanged. It
assumes that the owner's key is not the flag's slot. `runtime_created_once`
then gives the empty revert of any later `initialize`.

`runtime_initialize` proves the first mint, supply, flag, Transfer log
and unchanged unrelated slots given a clear flag and a mint key disjoint
from the flag. `runtime_init_twice` permits a different caller and arguments
on the second valid call. It proves an empty revert and preservation of
the entire first frame, including logs, under the terminal rollback rule.

**Proof boundary.** These theorems target the gasless Tx model, with the
hash supplied by the chain. The [EthLib bridge](../../bridges/ethlib/README.md#erc-20)
transports the checked runtime to an Osaka frame. Under its execution,
funding and separation hypotheses, `Osaka.Tx.Token.storage_conservation`
proves that a transfer between distinct addresses preserves their balance
sum and the supply slot. Deployment, atomic initialization in creation
code, gas sufficiency and invariants over arbitrary histories remain
outside these proofs.

The [Flow checker](../../formal/Tarn/Tx/Flow.lean) uses local
instruction tables on suffixes of the original runtime. Pure segments
run through the stock lower checker. Branches, ordered effects, revert
payloads and exits are verified at their actual PCs. The public theorem
concludes `Runs cd pre code (dispatch cd pre)`.

## Kernel measurements

Run `make -C tests/erc20 measure` for whole-module Main timings and
the kernel-only replay of each closed Boolean equality. The latter calls
`Lean.Kernel.isDefEq` after imports and excludes elaboration and proof
composition. One budget unit is 1,000 raw heartbeats. Times vary by host.
The source equations, `DAG.segmented`, `Verified.bytecode` and the public
specification theorems use only `[propext, Quot.sound]`.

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
Run the target with `RUNS=500` and `RUNS=2000` to set the same optimizer
run count on both compilers. Foundry uses solc 0.8.34 via IR for Osaka.

| Runs | Tarn bytes | Solady bytes | Change from Step 2 (1,235 B) |
| ---: | ---: | ---: | ---: |
| 500 | 913 | 1,944 | −322 |
| 2,000 | 959 | 2,184 | −276 |

These sizes and the receipts below are from before the entry was simplified by
what is known on the way. The 2,000-run runtime is 904 bytes now, and what its
methods cost is in [Gas of the Tx projects](../../docs/design/tx-gas.md).

The default 2,000-run runtime is the EthLib witness. At Osaka's 200 gas/B,
the smaller ten-entry runtimes save 64,400 and 55,200 gas respectively on
code deposit alone. Reprice deployment under Glamsterdam's applicable
schedule before projecting these savings. The gasless proof covers neither
deployment nor fees.

The Solady reference dispatches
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

Receipt gas includes base gas, calldata, refunds and the EIP-7623 floor.
Both Tarn builds gave identical receipts for all 26 original cases. The
last three columns compare Tarn with Step 2. Dispatch includes the prefix
through the matching selector JUMPI, or through rejection on a miss.
The old prefix loaded arguments and checked payment up front. The new
methods do that work locally. Body is the remaining execution overhead
excluding storage and logs, whose costs were unchanged. A floor can hide
a change in execution cost, particularly on malformed calls.

Only the unknown-selector ceiling changed. A linear miss checks the three
additional metadata selectors and costs 35 gas more than Step 2. Removing
the range guard saves 26 gas on each successful metadata call and 16 bytes
of runtime at both optimizer settings. All other Step 2 ceilings still apply.

| Case | Step 2 | Tarn 500 | Solady 500 | Tarn 2000 | Solady 2000 | Δ receipt | Δ dispatch | Δ body |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| initialize | 89987 | 89950 | 90323 | 89950 | 90308 | -37 | -31 | -6 |
| repeat-init | 23823 | 23795 | 24126 | 23795 | 24114 | -28 | -31 | 3 |
| totalSupply | 23320 | 23271 | 23356 | 23271 | 23356 | -49 | -31 | -18 |
| transfer-new | 50985 | 50942 | 51097 | 50942 | 51085 | -43 | -31 | -12 |
| transfer-existing | 33885 | 33842 | 33997 | 33842 | 33985 | -43 | -31 | -12 |
| transfer-self | 26285 | 26242 | 26397 | 26242 | 26385 | -43 | -31 | -12 |
| transfer-zero | 28213 | 28170 | 28325 | 28170 | 28313 | -43 | -31 | -12 |
| balanceOf | 23804 | 23750 | 23939 | 23750 | 23927 | -54 | -31 | -23 |
| approve-new | 45911 | 45870 | 45826 | 45870 | 45814 | -41 | -31 | -10 |
| approve-existing | 28811 | 28770 | 28726 | 28770 | 28714 | -41 | -31 | -10 |
| allowance | 24278 | 24219 | 24509 | 24219 | 24485 | -59 | -31 | -28 |
| transferFrom-finite | 39485 | 39469 | 39489 | 39469 | 39453 | -16 | -31 | 15 |
| low-allowance | 24599 | 24586 | 24589 | 24586 | 24565 | -13 | -31 | 18 |
| approve-max | 29123 | 29082 | 29038 | 29082 | 29026 | -41 | -31 | -10 |
| transferFrom-infinite | 36552 | 36536 | 36537 | 36536 | 36501 | -16 | -31 | 15 |
| low-balance | 24100 | 24069 | 24244 | 24069 | 24232 | -31 | -31 | 0 |
| approve-unfunded | 45911 | 45870 | 45826 | 45870 | 45814 | -41 | -31 | -10 |
| rollback-allowance | 29704 | 29691 | 29705 | 29691 | 29681 | -13 | -31 | 18 |
| approve-clear | 23939 | 23898 | 23854 | 23898 | 23842 | -41 | -31 | -10 |
| transferFrom-self | 28952 | 28936 | 28937 | 28936 | 28901 | -16 | -31 | 15 |
| transferFrom-new | 53652 | 53636 | 53637 | 53636 | 53601 | -16 | -31 | 15 |
| transfer-empty-sender | 29085 | 29042 | 29197 | 29042 | 29185 | -43 | -31 | -12 |
| unknown | 21270 | 21305 | 21406 | 21305 | 21406 | +35 | +35 | 0 |
| nonpayable | 22580 | 22580 | 22580 | 22580 | 22580 | 0 | 87 | 55 |
| high-address | 22610 | 22610 | 22610 | 22610 | 22610 | 0 | -31 | -8 |
| short | 22570 | 22570 | 22570 | 22570 | 22570 | 0 | -31 | 26 |
| name | — | 21334 | 21465 | 21328 | 21456 | — | — | — |
| symbol | — | 21356 | 21631 | 21350 | 21622 | — | — | — |
| decimals | — | 21348 | 21297 | 21348 | 21297 | — | — | — |
