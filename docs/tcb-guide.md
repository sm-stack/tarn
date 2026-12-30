# Reading what a Tarn proof rests on

For an auditor who has never seen Tarn. It says which files give the theorem its
meaning, in the order to read them, and which files you can leave closed.

A build proves one theorem about the bytes to deploy. For a stateful project:

```lean
∀ (cd : TxCall) (pre : Own), Runs cd pre Verified.code (dispatch cd pre)
```

"Called as `cd`, with its account in state `pre`, the code does what `dispatch`
says." So you read three things: what `Runs` means, what `dispatch` means, and
the contract. How the bytes were found and how the proof goes do not matter,
since Lean's kernel checks the proof.

## What to read

Paths are under [formal/Tarn](../formal/Tarn). Stop where a project uses nothing
of a file: `tarn audit --claim` lists what the theorem reaches.

| | Files | What they say |
| --- | --- | --- |
| 1 | [Lang](../formal/Tarn/Lang.lean), [Plain](../formal/Tarn/Plain.lean) | A call, the chain around it, words and their arithmetic, bytes |
| 2 | [Tx/Tree](../formal/Tarn/Tx/Tree.lean) | `TxCall`, the state `Own` of the account, and `Run`: how a call ends and what it asks of other contracts |
| 3 | [Machine](../formal/Tarn/Machine.lean) | The EVM, one opcode at a time, and `Runs` |
| 4 | [Core](../formal/Tarn/Core.lean) | What the statements of a source mean: tests, reverts, loops |
| 5 | `Types`, `Checked`, `PreludeSpec`, `Pure` in [Surface](../formal/Tarn/Surface) | `U256`, `Address`, arithmetic that reverts, how a parameter is read |
| 6 | [Surface/Dispatch](../formal/Tarn/Surface/Dispatch.lean), [SolidityABI](../formal/Tarn/SolidityABI.lean) | Selectors, parameters and their encoding |

**A stateless project** (`Pure`) needs these. It also needs
[DynamicReturnDef](../formal/Tarn/DynamicReturnDef.lean) if it returns `bytes`, an
array or a `RawReturn`, and [IR](../formal/Tarn/IR.lean) only if it is a low-level `Build` kernel. Its
theorem has `ended own (Outcome.of ..)` in place of `dispatch cd pre`: the call
ends as the function says and leaves the state as it was.

**A stateful project** (`Tx`) goes on in [Tx](../formal/Tarn/Tx):

| | Files | When |
| --- | --- | --- |
| 7 | `Run`, `Actions`, `Field`, `External` | Always: storage, events, `msg.sender`, the table of methods |
| 8 | `Calls`, `Query`, `Place`, `Signed`, `Recover` | External calls and bytes, read-only methods that ask other accounts, nested ABI values, signed words, `ecrecover` |
| 9 | `ImageDef`, `Bundle` | A constructor or immutables, a contract split into facets |
| 10 | `Std` | The parts of the standard library that the source calls |
| 11 | `Answers`, `Claims`, `Ghost` | Only for the claims of a `Spec.lean` |

These files are definitions alone, but for four bounds of words in `Calls` and `Signed`
that a definition needs. Their proofs are in other files, most of them with a name that ends in `Proof`.

Then read `Main.lean` of the project. It is the specification: a mistake in it is
proved as faithfully as the rest. A `Spec.lean` says properties of it.

## What you need not read

- **The optimizer** (`src/`, Rust). It proposes bytes and a witness, and Lean
  refuses wrong ones.
- **[Check.lean](../formal/Tarn/Check.lean)**, the checker. It follows the code on
  [Evm.lean](../formal/Tarn/Evm.lean), a smaller machine for code without state, and
  [Proof/Sound](../formal/Tarn/Proof/Sound.lean) proves that what it accepts is
  right there. [Proof/Machine](../formal/Tarn/Proof/Machine.lean) carries that to
  `Machine.lean`. So neither `Check` nor `Evm` is in the statement, and a checker
  that takes wrong code would have no such proof. For stateful code the
  modules in `Tx/` add the steps with effects, each proved over `Machine.lean`.
- **Proofs**: `Proof/`, `Gen/`, `Surface/Read/`, and in `Tx/` what the audit lists
  as proof production.

**Why there is one `Machine.lean`.** Stateless and stateful theorems both say
`Runs` of that file, so there is one EVM to review. It has no gas, no limit of
1,024 words of stack and no limit of 1,024 calls inside each other. What a call that
meets one of these does is outside the theorem. Hashes, precompiles and the answers of other
contracts are parameters: the theorem holds for every value they take.

## What `tarn audit` checks

- **Pins.** Each file of the library that is listed has the SHA-256 that this
  `tarn` was built with: 29 for a stateless project, 97 for a stateful one. The
  report has them in three groups. *Semantic definitions* are for you to
  read. *Checker and lemmas* are proved. *Syntax, macros, proof production and
  the definitions beside them* have their hash alone. Some of these define words of
  the theorem, such as `Surface/Types` and `SolidityABI`: read those that `--claim`
  lists.
- **Token scan.** The project and the first two groups have no `sorry`, no
  `axiom`, and no macro or other command on the list of prohibited ones.
- **Axioms.** `Verified.bytecode` rests on `[propext, Quot.sound]` and no other.
- **Replay.** `leanchecker --fresh` checks the proofs again in a new kernel.
- **Bytes.** The runtime you give is the code in the theorem, byte for byte.

You still trust Lean's kernel and toolchain, the checkout of Tarn that built
`tarn`, and that the EVM of the chain does what `Machine.lean` says. The audit
does not say whether the contract is the one that you want.

## Reading one contract

1. `tarn audit --summary`: the methods, selectors and events.
2. `Statements.lean`: in `formal/` of a stateful project, in `.tarn/` of a stateless
   one. The `example` below `tx_segments` states the theorem in full and compiles
   only if `Verified.bytecode` proves it. With *n* immutables it reads:

   ```lean
   example : ∀ (data : List Nat), data.length = 32*n → ∀ (cd : TxCall) (pre : Own),
       cd.chain.codeAt (cd.self % 2^160) = code ++ data →
       Runs cd pre (code ++ data) (dispatch cd pre) := bytecode
   ```
   In one that embeds a contract to create, `code ++ <its bytes>` stands for `code`.
3. `tarn audit --claim Statements.Verified.bytecode`: the premises, and every
   definition under the statement with its module and whether it is pinned.
4. `tarn audit --expanded`: what the macros of the source stand for.
5. `tarn audit deployed.hex`: all checks above for the bytes from the chain.

The full list of files and rules is in [CLAUDE.md](../CLAUDE.md#trust-boundary).
