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
| 1. Calls, words and control | [Lang](../formal/Tarn/Lang.lean), [Plain](../formal/Tarn/Plain.lean), [Core](../formal/Tarn/Core.lean) | 539 |
| 1. Execution and state | [Machine](../formal/Tarn/Machine.lean), [Tx/Tree](../formal/Tarn/Tx/Tree.lean) | 598 |
| 1. Actions and calls | `Tx/{Run,Actions,Calls,Query,Precompiles}` | 390 |
| 1. Deployment and bundles | `Tx/{ImageDef,Bundle}` | 114 |
| **Tier 1: core compiler semantics** | **12 files** | **1,641** |
| 2. Field arithmetic and return encoders | [Bn254](../formal/Tarn/Bn254.lean), [Surface/Return](../formal/Tarn/Surface/Return.lean) | 79 |
| 2. Typed actions, ABI encoding and dispatch | `Tx/{Typed,Encode,External}` | 283 |
| 2. Specifications and signed words | `Tx/{Answers,Claims,Ghost,Signed}` | 329 |
| 2. Fields, calldata and standard library | `Tx/{Field,Place,Std}`, `Tx/Std/{Ownable,ReentrancyGuard,SafeERC20}` | 501 |
| **Tier 2: typed surface, ABI, spec and library definitions** | **15 files** | **1,192** |

Tier 1 defines execution and the meaning of source operations over plain words.
Its transitive imports are the twelve files below and Lean's implicit `Init`.
There are no typed words, Solidity ABI codecs, theorem declarations or tactic
proofs in this tier. Term arguments such as `rfl` in `Tx/Query` are allowed.

## Auditor reading roadmap

Read 1 through 5 for bytecode execution and 6 through 12 for source semantics.
Every explicit import points to an earlier row. For a single claim, use
`tarn audit --claim` to select the definitions it reaches.

| # | File | Lines | Review question |
| ---: | --- | ---: | --- |
| 1 | `Lang` | 179 | Are word operations total at zero divisors, signed overflow and shifts of 256 or more? Do precompile addresses match the fork? |
| 2 | `Plain` | 190 | Does every `w*` operation agree with the EVM below 2^256? Does `precompileWord` right-pad short output with zeros? |
| 3 | `Tx/Tree` | 111 | Which chain answers can a `Question` receive, and what extra answers does it allow? Where are nonce and code, which `Own` omits? |
| 4 | `Machine` | 487 | Does `execute` implement the fork's rule for each opcode? Where the model has no rule, does it get stuck? |
| 5 | `Tx/Bundle` | 77 | For split contracts, does `Enters.enter` require known code, exclude precompiles and callee SELFDESTRUCT, and require caller failure after a failed DELEGATECALL? |
| 6 | `Core` | 170 | Do `MonadTarn` and the core operations describe the source? Do loops count correctly and out-of-bounds array accesses revert with `Panic(0x32)`? |
| 7 | `Tx/Run` | 84 | Does `bind` stop at revert, halt and SELFDESTRUCT and otherwise carry state forward? Do writes halt in static frames? |
| 8 | `Tx/Actions` | 83 | Can a `View` write or ask a question? Do block and call reads match `Machine`? |
| 9 | `Tx/Precompiles` | 37 | Does failure revert with empty data and success preserve the store, including for `recover`? |
| 10 | `Tx/ImageDef` | 37 | Does `output` return whole words in the same cases as RETURN? Does `ownData` select the last `n` words of the account's code? |
| 11 | `Tx/Calls` | 107 | Are addresses reduced to 160 bits and answers applied as in `Machine`? Compare the typed reply read in `Tx/Typed` with RETURNDATACOPY. |
| 12 | `Tx/Query` | 79 | Does `Query` prevent writes and require `reads` for every question? |

Compare the two big-endian encodings in `Lang`. `bytesOf 32` reverses the low
bytes, while `wordBytes` extracts each byte from high to low. Check their use
in `hashPair` in `Tx/Run` and the precompile inputs in `Tx/Precompiles`.

Next follow the claim into Tier 2. Start with `Tx/Typed` for typed reads and
constructors, `Tx/Encode` for argument layout and `Tx/External` for dispatch.
Review the remaining modules in the table as reached. A contract can also
depend on definitions in `HashOnly` modules, including `Surface/Types`,
`Surface/Dispatch`, `SolidityABI`, `Surface/Checked` and `Surface/PreludeSpec`.
Read those definitions and any project dependencies shown in the claim report.
Moving a declaration between tiers leaves its contribution to the claim intact.

## EIP checklist for `Machine.lean`

Compare these rules and assumptions with the deployment fork. The checklist
does not certify fork conformance. Line references point to the files above.
A stuck step supplies no evidence for `Runs`. A halt is an explicit outcome.

| Topic | EIP | Where | Check |
| --- | --- | --- | --- |
| Opcode table | | `Machine:66-147` | Each byte maps to the fork's instruction. CODESIZE 0x38, PC 0x58, MSIZE 0x59, INVALID 0xfe and SLOTNUM have no rule and are stuck (`Machine:12`) |
| PUSH0 to PUSH32 | 3855 | `Machine:150-164` | A truncated PUSH is stuck. The EVM pads it with zeros |
| JUMPDEST analysis | | `Machine:172-176, 327-331` | PUSH data cannot be a destination. An invalid jump is stuck. The EVM halts |
| Shifts | 145 | `Plain:55-58`, `Lang:35-37` | SHL, SHR, SAR for a shift of 256 or more |
| SIGNEXTEND, SDIV, SMOD | | `Machine:185-189`, `Lang:25-28` | Byte index 31 or more. The quotient of `-2^255` by `-1` |
| ADDMOD, MULMOD, EXP | | `Plain:26-31` | Full-width sum and product, 0 modulo zero and exponentiation modulo 2^256 |
| CLZ | 7939 | `Lang:40-42`, `Machine:93, 310` | 256 for zero |
| KECCAK256 | | `Machine:312`, `Lang:98-100` | The hash is a parameter. The theorem says nothing of Keccak-256 itself |
| Memory | 5656 | `Machine:192-200, 313-316` | MCOPY reads the memory from before the copy, so overlapping ranges behave as the EIP says. No gas, so no expansion cost, and MSIZE has no rule |
| Calldata | | `Machine:318-321`, `Lang:140-147` | `cd.data` is any function. Only a bundle theorem assumes zeros past `cd.size` (`Tx/Bundle:29`) |
| CODECOPY | | `Machine:196, 317` | Zeros past the end of the code |
| Return data | 211 | `Machine:262, 270-272, 322-324` | RETURNDATACOPY past the end halts. Creation clears the buffer on success and leaves revert data on failure |
| REVERT | 140 | `Machine:337` | The frame reverts with exactly the selected memory bytes. |
| Static frames | 214 | `Machine:259, 338, 358-361, 386, 393, 396` | SSTORE, TSTORE, LOG, CREATE, CREATE2, SELFDESTRUCT and CALL with value halt. CALLCODE with value does not |
| Transient storage | 1153 | `Machine:357, 359` | The environment clears transient storage at transaction end |
| Storage | 2200, 2929, 3529 | `Machine:356, 358` | The model omits stipend checks, warm and cold access costs and refunds |
| Calls | 7, 150, 2929 | `Machine:372-391` | The gas operand is recorded and not interpreted. An address of 2^160 or more is stuck. The 63/64 rule and the depth of 1024 are absent (`Machine:24-31`) |
| Closed STATICCALL | 214 | `Machine:232-240, 375-383, 413-447` | Gas `W - 1` marks it. The callee is static, has no value, may not read its own account and may not ask |
| Precompiles | 196, 197, 152, 198, 4844, 2537, 7951 | `Lang:52-92`, `Machine:375-379` | Addresses 1 to 17 and 0x100. What each computes is a parameter. Failure returns status 0 and no data |
| EXTCODESIZE, EXTCODEHASH, EXTCODECOPY, BALANCE | 1052, 7702 | `Machine:364-371` | EXTCODECOPY uses known code from `codeAt`. Other reads ask the environment. Which accounts may `codeAt` name, and can their code change (7702 delegation, 6780)? |
| CREATE, CREATE2 | 1014, 3860, 3541, 170 | `Machine:229, 270-272, 392-397` | Initcode over 49,152 bytes halts. Check the address and code installation rules separately |
| SELFDESTRUCT | 6780 | `Machine:338`, `Tx/Tree:103-105` | The frame ends before the transfer. Check deletion separately |
| Block and transaction | 1344, 1884, 3198, 4399, 4844, 7516 | `Machine:340-355`, `Tx/Tree:15-31` | Review `BlockCtx` and reduction to a word. BLOCKHASH's window is the environment's |
| LOG0 to LOG4 | | `Machine:360-361` | Topic order, and a stack too short is stuck |
| GAS | | `Machine:363` | The environment supplies the answer. No theorem bounds it |
| Stack | | `Machine:31` | The model omits the limit of 1024 items |
| Runs | | `Machine:452-477` | `From` asks for a finite `segment` per stretch, chosen after each answer. A stuck step prevents a `Runs` derivation |

## Integrity and replay

Full audit checks source origins and all **107 SHA-256 pins**. The build uses
the same inventory. The 31 shared pins and 76 additional pins group imports
independently of the two tiers. The unified library root is checked separately.

- Both tiers undergo token scanning. Tier 1 also rejects `theorem`, `lemma`
  and `by` outside comments and strings. Tests check each direct import and
  parse the full import graph with Lean. The seven `Plain` pins, including
  `Tx/Encode`, also prohibit instances and attributes.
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
  The Rust optimizer and witness generator can propose invalid bytes, but
  Lean must still accept the proof about the actual bytes.

Use a trusted Lean toolchain and Tarn checkout. Isolate third-party builds.
The EVM model omits gas exhaustion, the stack cap and call-depth limits.
Hashes, precompiles and external responses are parameters. Review how the
target chain and the specification instantiate these assumptions.
