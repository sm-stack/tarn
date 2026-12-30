# Reading what a Tarn proof rests on

This guide is for an auditor reviewing a Tarn contract for the first time. It
distinguishes the **Semantic TCB** (files you must read to understand what the
theorem states), **Integrity Pins** (files hashed by `tarn audit` for
supply-chain integrity), and components **Outside the TCB** (which you do not
need to read to trust a verified build).

Every build proves one core theorem about the runtime bytecode. For a stateful
project:

```lean
∀ (cd : TxCall) (pre : Own), Runs cd pre Verified.code (dispatch cd pre)
```

Read in plain English: "Called with `cd` when the account starts in state `pre`,
executing `Verified.code` produces the behavior specified by `dispatch cd pre`."
Because Lean's kernel checks the proof, how the optimizer found the bytes and
how the proof was constructed do not affect soundness. Auditing a Level 1 proof
means reading three things in order:

1. **What `Runs` means** (the EVM semantics in `Machine.lean` and its supporting definitions).
2. **What `dispatch` means** (the surface DSL, ABI decoding, and stateful action definitions).
3. **The contract specification** (`Main.lean`, plus `Spec.lean` if higher-level invariants are proved).

## 1. Semantic TCB: what to read, in order

Paths are under [formal/Tarn](../formal/Tarn). You only need to read files that
the theorem actually uses: `tarn audit --claim` prints the exact transitive
closure of constants reached by a statement.

| Order | Files | What they define |
| --- | --- | --- |
| 1 | [Lang](../formal/Tarn/Lang.lean), [Plain](../formal/Tarn/Plain.lean) | Calls, chain oracles, 256-bit words and arithmetic, byte operations |
| 2 | [Tx/Tree](../formal/Tarn/Tx/Tree.lean) | `TxCall`, account state `Own`, and `Run` (frame outcomes and external call questions) |
| 3 | [Machine](../formal/Tarn/Machine.lean) | EVM opcode semantics and `Runs` |
| 4 | [Core](../formal/Tarn/Core.lean) | Core imperative combinators: guards, reverts, and loops |
| 5 | `Types`, `Checked`, `PreludeSpec`, `Pure` in [Surface](../formal/Tarn/Surface) | `U256`, `Address`, checked arithmetic, and parameter decoders |
| 6 | [Surface/Dispatch](../formal/Tarn/Surface/Dispatch.lean), [SolidityABI](../formal/Tarn/SolidityABI.lean) | Method selectors, parameter decoding, and canonical ABI encoding |

**Stateless projects (`Pure`)** stop here, plus
[DynamicReturnDef](../formal/Tarn/DynamicReturnDef.lean) if a method returns
`bytes`, an array, or `RawReturn`, and [IR](../formal/Tarn/IR.lean) only for
low-level `Build` kernels. Their theorem replaces `dispatch cd pre` with
`ended own (Outcome.of ..)`: the call terminates with the function's output and
leaves account state unchanged.

**Claims that reach ordered actions** continue in [Tx](../formal/Tarn/Tx):

| Order | Files | When to read |
| --- | --- | --- |
| 7 | `Run`, `Actions`, `Field`, `External` | Always: storage, events, `msg.sender`, and the method dispatch table |
| 8 | `Calls`, `Query`, `Place`, `Signed`, `Recover` | When used: external calls and bytes, read-only `Query` methods, nested ABI values, signed integers, and `ecrecover` |
| 9 | `ImageDef`, `Bundle` | When used: constructors or immutables, or a contract split into facets |
| 10 | `Std` | The `Tarn.Tx.Std` helpers (`Ownable`, `ReentrancyGuard`, `SafeERC20`) that the contract calls |
| 11 | `Answers`, `Claims`, `Ghost` | Only when reviewing specifications in `Spec.lean` |

These modules contain definitions only, aside from four word-bound helper lemmas
in `Calls` and `Signed` needed inside definitions. Their proofs live in separate
modules (mostly suffixed with `Proof`).

Finally, read the project's `Main.lean`. At Level 1, `Main.lean` is the
specification: any bug in `Main.lean` is proved into the bytecode faithfully. If
the project includes `Spec.lean`, its theorems prove higher-level properties of
`Main.lean` and lift them to `Verified.code`.

## 2. Outside the TCB: what you do not need to read

A bug in any of the following components can cause a build to fail, but it
cannot certify incorrect bytecode:

- **The optimizer (`src/`, Rust)**: proposes candidate bytecode and a witness.
  Lean's kernel rejects invalid candidates.
- **The bytecode checker ([Check.lean](../formal/Tarn/Check.lean))**: validates
  bytecode against [Evm.lean](../formal/Tarn/Evm.lean) (a simpler stateless
  machine). [Proof/Sound](../formal/Tarn/Proof/Sound.lean) proves `Check` sound
  against `Evm`, and [Proof/Machine](../formal/Tarn/Proof/Machine.lean) lifts
  that soundness to `Machine.lean`. Neither `Check` nor `Evm` appears in the
  final theorem statement. For stateful bytecode, the proof modules under `Tx/`
  similarly prove each stateful step directly against `Machine.lean`.
- **Proof-producing modules**: `Proof/`, `Gen/`, `Surface/Read/`, and the proof
  production modules under `Tx/`.

**Why there is a single `Machine.lean`.** Both stateless and stateful theorems
target `Runs` in `Machine.lean`, giving auditors one EVM model to inspect. That
model is gasless and omits the 1,024-word stack cap and the 1,024-call depth
limit; behavior when execution exhausts gas or hits those limits sits outside
the theorem. Hashes, precompiles, and external-call responses are abstract
parameters, so the theorem holds for every value they can take.

## 3. Integrity pins vs. Semantic TCB: what `tarn audit` checks

Pinning a file by SHA-256 detects tampering in the library supply chain; it does
not automatically place that file in the Semantic TCB (for example, `Check.lean`
is pinned for integrity even though it is proved sound and sits outside the
Semantic TCB).

- **Integrity pins.** `tarn audit` verifies the exact SHA-256 of **29** library
  files for a stateless project and **97** (`29 + 68`) for a stateful project.
  The audit groups them into three categories:
  1. *Semantic definitions* (part of the Semantic TCB; read the ones reached by `--claim`).
  2. *Checker and proved lemmas* (outside the Semantic TCB; scanned and pinned for integrity).
  3. *Syntax, macros, proof production, and adjacent definitions* (pinned by SHA-256 alone because they define elaborators; read any definition modules such as `Surface/Types` and `SolidityABI` that `--claim` reports in the statement closure).
- **Token scan.** Project sources and the first two pinned groups are scanned to
  reject `sorry`, `axiom`, and prohibited meta/parser commands.
- **Strict axioms.** `Verified.bytecode` must depend strictly on
  `[propext, Quot.sound]`.
- **Fresh kernel replay.** `leanchecker --fresh` (and optionally `leap-kernel`
  with `--checker both` on stateless projects) re-verifies every proof in a
  clean kernel.
- **Exact bytecode match.** The runtime bytes supplied to `tarn audit` must
  match `Verified.code` byte for byte. For stateful contracts with immutables,
  `tarn audit` verifies the runtime prefix against `Verified.code` and prints
  each appended 32-byte immutable word separately without checking those values
  against expected arguments; verify the printed immutable words separately.

You still trust Lean's kernel and toolchain, the Tarn source revision used to
build the `tarn` binary, and that the target chain's EVM matches `Machine.lean`
(or EthLib when using `tarn audit --ethlib`). An audit confirms equivalence to
the specification, not that the specification matches your business intent.

## Reading one contract

`tarn audit --claim Statements.Verified.bytecode` follows definitions from
the type of the theorem. A pure table uses the 29 shared pins, including
`Tx/Tree` for the machine state. Its `CallBytes` is defined in
`Surface/PreludeSpec` as `CallArray (Fp 256)`. When the statement reaches
other `Tarn.Tx` modules, the report also lists imported transaction pins.

The common import loads elaborators for all three method grades. Before the
grade probe builds `Main`, the audit checks the shared pins and the origins
of imported modules. Extra imports must pass the scan for plain definitions
or match the reviewed hash of a frontend extension. An imported elaborator
can affect the source even when its name never occurs in the statement.
For a nonpayable table, `Verified.perMethod` applies
[`ABI.dispatch_nonpayable`](../formal/Tarn/Proof/Policy.lean) to the same runtime.

1. **Inspect the ABI surface:** run `tarn audit --summary` to review methods,
   4-byte selectors, and event topics.
2. **Inspect the theorem statement:** read `src/Statements.lean`. The `example` below
   `tx_segments` spells out the exact theorem type and compiles only if
   `Verified.bytecode` satisfies it. With *n* immutables it reads:

   ```lean
   example : ∀ (data : List Nat), data.length = 32*n → ∀ (cd : TxCall) (pre : Own),
       cd.chain.codeAt (cd.self % 2^160) = code ++ data →
       Runs cd pre (code ++ data) (dispatch cd pre) := bytecode
   ```

   When a contract embeds child creation code, `code ++ <child bytes>` appears
   in place of `code`.
3. **Inspect the statement closure:** run
   `tarn audit --claim Statements.Verified.bytecode` to list all premises,
   every transitive definition reached by the statement, and whether each module
   is pinned.
4. **Inspect macro expansion:** run `tarn audit --expanded` to review the
   contract after macro expansion.
5. **Verify deployed bytes:** run `tarn audit deployed.hex` to execute all
   integrity, axiom, replay, and byte-equality checks against on-chain code.

The full list of pinned files and security rules is documented in
[CLAUDE.md](../CLAUDE.md#trust-boundary).
