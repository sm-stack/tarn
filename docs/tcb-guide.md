# Reading what a Tarn proof rests on

Run `tarn audit deployed.hex` to compare the runtime with `Verified.code`,
check the library and replay the proof. Then run
`tarn audit --claim Statements.Verified.bytecode` to see the premises, axioms
and definitions reached from the theorem's type. Repeat with your spec
theorem and `--strict-axioms`. A claim report follows definitions without
replaying proofs. Its import list also covers code that can act at elaboration.

For a stateful entry the theorem typically says

```lean
∀ (cd : TxCall) (pre : Own), Runs cd pre Verified.code (dispatch cd pre)
```

Read `Runs`, then the dispatch table and the handlers in `src/Main.lean`.
Check the selectors with `tarn audit --summary` and the expansion with
`tarn audit --expanded`. Review `src/Statements.lean` for deployment premises
such as immutable words. Check those values separately against the intended
arguments. A proof of equivalence can faithfully preserve a bug in a handler.

## Two tiers of definitions

Counts are physical lines including comments and blanks, across the full
[pin inventory](../src/project/pins.rs). Paths start at [formal/Tarn](../formal/Tarn).
For a particular theorem, follow the reached definitions in the claim report.

| Tier | Files | Physical lines |
| --- | --- | ---: |
| 1. Calls, words and control | [Lang](../formal/Tarn/Lang.lean), [Plain](../formal/Tarn/Plain.lean), [Core](../formal/Tarn/Core.lean) | 492 |
| 1. Execution and state | [Machine](../formal/Tarn/Machine.lean), [Tx/Tree](../formal/Tarn/Tx/Tree.lean) | 598 |
| 1. Actions, calls and dispatch | `Tx/{Run,Actions,External,Calls,Query,Precompiles}` | 628 |
| 1. Deployment and bundles | `Tx/{ImageDef,Bundle}` | 145 |
| **Tier 1 core compiler semantics** | **13 files** | **1,863** |
| 2. Field arithmetic and return encoders | [Bn254](../formal/Tarn/Bn254.lean), [Surface/Return](../formal/Tarn/Surface/Return.lean) | 79 |
| 2. Specifications and signed words | `Tx/{Answers,Claims,Ghost,Signed}` | 328 |
| 2. Fields, calldata and standard library | `Tx/{Field,Place,Std}`, `Tx/Std/{Ownable,ReentrancyGuard,SafeERC20}` | 501 |
| **Tier 2 optional spec and library definitions** | **12 files** | **908** |

`Tx/Precompiles` includes `recover`. `Surface/Return` and `Bn254` sit in Tier 2
(outside Tier 1) and matter only when the contract or specification uses those
definitions. Importing a module for a tactic alone
does not put its definitions in the statement. Read any additional definitions
listed by the claim, including ABI decoding in `Surface/Dispatch`, the
`SolidityABI` codec, frontend instances and project dependencies.

## Integrity and replay

Full audit checks source origins and all **105 SHA-256 pins**. The build uses
the same inventory. The 31 shared pins and 74 additional pins group imports
independently of the two tiers. The unified library root is checked separately.

- Both tiers undergo token scanning. The six field, calldata and standard
  library files have the stricter project scan, including restrictions on
  instances and attributes.
- Two `Proved` pins also undergo token scanning. [Check](../formal/Tarn/Check.lean)
  (986 lines) supports Tier 1. [Proof/Sound](../formal/Tarn/Proof/Sound.lean)
  proves checker soundness and [Proof/Machine](../formal/Tarn/Proof/Machine.lean)
  connects it to the execution model. `Proof/WordBounds` (64 lines) supplies
  lemmas. These 1,050 lines are outside the semantic totals.
- The 78 `HashOnly` pins cover frontend code and proof production, including
  elaborators that can run during a build. These pins and the proved pins
  protect the supply chain. A hash cannot establish a theorem.
- Full audit checks compiler axioms against `[propext, Quot.sound]` and
  replays imported proofs with `leanchecker`, starting with a fresh kernel.
  The Rust optimizer, `TxExport` driver (native executable cache or interpreter),
  `Tx/Obligation.lean` sharding protocol, and witness generator sit outside the
  semantic TCB: they can propose invalid bytes, but Lean's kernel still checks
  every proof against the actual bytes.

Use a trusted Lean toolchain and Tarn checkout. Isolate third-party builds.
The EVM model omits gas exhaustion, the stack cap and call-depth limits.
Hashes, precompiles and external responses are parameters. Review how the
target chain and the specification instantiate these assumptions.
