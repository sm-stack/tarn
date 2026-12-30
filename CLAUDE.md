# CLAUDE.md

Guidance for AI coding agents working in this repository.

## Project Overview

An optimizing compiler for what a Solidity `pure` function may compute, plus
precompile calls. The function is written in Lean; the compiler returns EVM
bytecode and a Lean theorem that the bytecode computes the Lean source.

Decisions already made; do not reopen them without being asked:

- The source language is Lean. Existing Solidity or solc bytecode is not
  optimized.
- The optimizer (Rust) is untrusted: a checker written in Lean, proved sound
  once, checks every artifact with `decide +kernel`.
- The default output is a contract of its own, called from Solidity; solc
  is not involved.
- Inlining into a Solidity contract through Yul `verbatim` is the opt-in
  form, for functions too small to pay for a call.
- The EVM model is our own, in Lean core.
- Control flow in the checker is segments between checker states, joined by
  proved rules: `seg_sound`, `forkVal_sound`, `choose_sound`, `ways_sound`,
  `loop_sound`, `loop_leaves`, `revert_in`, `call_to`, `aside_to`.
- The lower check connects code to a lowered computation. The upper
  check establishes agreement with the source.

Projects support typed ABI methods, word and modular arithmetic, loops,
early exits, arrays, hashes, precompiles, ROM and split deployments.
Scalar proofs use a kernel of words. Array proofs use an array-aware
copy and `RefineArr`. The Yul fragment path has only a Rust check.

## Commands

```bash
tarn audit --summary                  # ABI routing table, head slots, entry, axioms and helpers
tarn audit --claim Spec.TokenSpec.conservation  # What a theorem says and rests on, exit 1 on any other axiom
make build                             # Optimizer, EVM runner, example crates
make test                              # Rust unit tests
make lean                              # Checker and its soundness proof
make rules                             # Tests, the library, then the check of each kernel under tests/
make check-smoke                       # Prebuild Lean, run isolated project tests on four workers
make check                             # Rules, examples and ABI proofs in one queue, separate from check-smoke
make check-tx                          # The stateful projects alone and their gas against docs/design/tx-gas.md, for a change to formal/Tarn/Tx
make check-ethlib                      # tarn audit --ethlib on six small projects and what it refuses, serial, after check-bridge
make check-ethlib-glamsterdam          # The same with --fork glamsterdam, on seven projects, and tests/pool built for size
make check-ethlib-mutants              # Changes to the code of tests/permit that the audit refuses, after check-ethlib
make check-ethlib-morpho               # The audit of benchmarks/morpho-blue, 35 minutes, after check-bridge and check-morpho; -glamsterdam for the other fork
make check-morpho                      # Build and proofs of benchmarks/morpho-blue alone, not part of check
make check-smith                       # Every generated method of tests/smith/ledger.txt, four minutes, not part of check; smith-ledger writes it
make check-scout                       # The scout of a split beside the full search on what is built, two minutes, at the end of check-tx
make check-safe                        # Build and proofs of benchmarks/safe alone, not part of check
make check-desk                        # tests/desk, a contract that is split at the real limit: two hours and a half, in no CI job
make check-seaport                     # Build and proofs of benchmarks/seaport alone, not part of check; audit-seaport also audits it
make check-solady                      # Builds and proofs of the fourteen contracts of benchmarks/solady, not part of check
make -C tests/do check                 # Lean proofs, tamper rejection, EVM comparison and packaging
make -C tests/do regen                 # Rebuild the proved artifact
make -C tests/do proofs                # Rewrite only its Lean proof
./target/release/evmrun prof <code> <nwords> [<address>=<code> ...] [plan:<file>] [pcs:<n>] [disasm]   # Gas by opcode, and by frame of each contract that ran
./target/release/evmrun split <code> <nwords> <count> [...]   # Where the gas goes: computing, copies needed, SWAP and POP, jumps, calls
./target/release/evmrun stretches <code> <calldata> <opcode> <n> ...   # One call's gas cut after the n-th run of an opcode, for each n
cargo run --release -p evmrun --example txgas -- --against docs/design/tx-gas.md   # Tx projects under Osaka and Glamsterdam: a success path that costs more fails, and a revert that costs over 16 more
./target/release/evmrun cost <code> <gas file> <nwords> <count> [...]   # The optimizer's cost model beside the runs: any difference fails
```

Needs `cargo`, `lake` (Lean 4.36.0) and `forge`; `verbatim` also needs solc
0.8.34 (`SOLC=<path>`). The compiler, tests and benchmarks use Rust, Lean 4
and Foundry; keep them free of Python, Node.js and JavaScript scripts. (The
isolated public docs site under `website/` uses Bun for Vocs and is never read
by compiler builds or `make check`.) Run
`cargo run --release -p bench -- --help` for measurement and fixture commands.
Run `make check` before calling a change to
`formal/`, `src/` or an artifact done. For documentation-only changes, build
nothing.

Each Makefile's head lists its other targets. Ask before running anything
much longer than five minutes.

## Architecture

Scalar pipeline: Lean source -> graph text -> shared copy -> lower -> codegen ->
bytecode, kernel of words, facts and witness -> `Gen` (runs both checks,
writes the artifact file) -> one `decide +kernel` per segment and per 400 facts -> `seg_sound`,
`last_sound` and `refine_outcome`. For field arithmetic in a straight line
the Rust check (`lift.rs`) runs first.

- `formal/Tarn/`: the Lean library: the language, the EVM model, the two
  checkers and their soundness, the reader of ordinary functions, `Gen`.
- `src/`: the optimizer, a library plus the `tarn` binary.
- `evmrun/`: a workspace crate over revm (Osaka), library and binary.
- `examples/` contains clz, highlevel, rom, swar and the stateful vault. Find
  the SWAR example in `examples/highlevel/baby` and measurements in
  `examples/swar`.
- `benchmarks/` has the stateful erc20, morpho-blue and safe, the
  basic orders of seaport, the math of a pool in uniswap-v3 (its proof peaks at
  3.0 GB), seven libraries, six stateful contracts and sha2 of solady (14
  projects) with proofs of what they do, and 11 stateless benchmarks covering
  airbender, broadcaster, curve-stableswap, falcon512, lean-sphincs-144,
  lean-sphincs-160, lean-xmss-160, mldsa, nitro-p384, ziren and zklighter.
- `tests/` contains straight, control, hash, do, array and meaning rule
  suites plus project fixtures. `tests/foundry` uses the Solidity export of
  stateful projects under `forge test`.
- `bridges/ethlib/` is a separate refinement package for frames of Osaka and
  Glamsterdam, without Mathlib.
  See its README for `Paid`, `Discipline` and the additional inherited
  `Classical.choice` dependency. Applications to contracts of `tests/` are the
  package in `examples/`, so that a project can require the bridge itself.

### Compiler and examples

Keep kernel-specific data, baselines and generators with their examples.
Use `docs/user-guide.md#starting-an-example` for dedicated Lake packages.
The project CLI reads Lean projects via `Tarn.toml` and exports graphs.
The low-level `tarn lean` command accepts graph text directly.

Start contracts with `import Tarn.Prelude` and `open Tarn.Surface`.
Mark Solidity methods `@[external]` for inference or give a signature
such as `@[external "add(uint256,uint256)(uint256)"]`. Mark shared
helpers `@[internal]`. These are the two public function attributes.
Tarn checks and inlines ordinary pure Lean helpers automatically. Declare
custom errors with `error!`. Closed frames are enabled by default.

Keep `Tarn.Spec` in separate user proof files. On Lean 4.36, enable
`set_option experimental.vcgen true` to use `vcgen`. For calls satisfying
`P`, `OnSuccess P x Q` and `Refines P x spec` allow even an unconditional
revert. `Succeeds P x Q` requires a return satisfying `Q`, and
`RefinesTotal P x spec` requires a return equal to `spec cd`.
`Succeeds.runs` lifts either total claim through `Verified.bytecode` to
an EVM return and its postcondition. `RevertsWhen` requires a revert and
can constrain its bytes.

On success, `newton_spec` proves the exact final Newton step
`y = (prev² + coeff) / (2 * prev + linear - d)`, no-overflow bounds,
a positive denominator and the stopping condition `|y - prev| ≤ 1`.
Global convergence to a real-valued root is outside its scope.

Use `tarn_do` for imperative `Pure` functions. `StdDo.lean` and `Forward.lean`
lint unsupported syntax, desugar array indexing and `unchecked do`, open scoped
checked instances, and delegate control flow and bindings to Lean's standard
`do` elaborator; `Read/StdDo.lean` then proves a kernel-checked equality
theorem (`f.stdCore`) normalizing the elaborated term to Core. Reserve
`kernel_do` for internal low-level `May`, `Id` and `Except` kernels in tests
and library macros. It preserves source arithmetic and uses unchecked array
operations.

`calldata_file` in `[[test]]` and `[[profile]]` supplies complete input bytes
inside the project. Omit selectors, argument lists and function names.

### Trust Boundary

Read the proposition in `Statements.lean` and follow the definitions it
uses. `docs/tcb-guide.md` is the short form of this section for an outside
auditor. `tarn audit --claim <Module.theorem>` prints that list for one theorem,
stateless or stateful, from the project's directory or from a Lake package.
Repeat `--claim` for several theorems. Each is judged by itself, and the modules
of the project are compiled again once for all of them:

- `assumptions` sums up the premises, the code that they give an account with
  its SHA-256, the fork of EthLib and the axioms, read from the compiled
  theorem. `price fork` is from the project and in no theorem.
- `definitions` has the text of the claims of `Tx/Claims`, of `Runs`,
  `RunsBundle`, `Run.wp` and of the answers (`WORDS` in `closure.rs`), where
  the statement reaches them and their file has the pinned hash.
- `closure` starts from the theorem's type and enters every definition,
  instance and inductive type. It takes the types of theorems, never their
  proofs. It gives the lines of each module and warns of each constant that is
  neither Lean's nor in a file whose hash is its pin.
- `axioms` enters every proof. An axiom other than `propext`, `Quot.sound` and
  `Classical.choice` is an error with exit code 1. `Classical.choice` is one
  too under `--strict-axioms`, which claims in `Verified` and `Created` always
  have, and there an edited pinned module among the imports, a module of Tarn
  in the closure that no pin covers and a toolchain other than the library's
  are errors as well.
  The `#guard_msgs` pins stay beside it.

It replays no proof: `tarn audit` and `leanchecker --fresh` do. The current
output goes before the lists below, which say what the files are for. For a
high-level project, divide the reading list into three categories:

1. **Definitions reachable from the theorem statement**:
   - `Machine.lean` (487 lines: the EVM, with `Runs`, and `ended`, the end of
     a frame that does what a pure function says) over `Tx/Tree.lean` (111
     lines: `TxCall`, `Own`, `Run`), `Lang.lean` (193 lines: `Call`, `Chain`,
     `Precompile`, signed word ops, `maskFor`, `bytesOf`, `wordsBytes`,
     `readWords` and `Outcome`), `Plain.lean` (256 lines: pure primitives and
     `Kernel.preAt`), and `Core.lean` (113 lines; imports `Plain.lean`, not
     `Kernel.lean` or `IR.lean`). Stateful projects read the same machine.
     `Evm.lean` is in no statement: `Check.lean` is proved against that
     stock machine, `Verified.stock` states its result, and
     `Proof/Machine.lean` takes it over (`runs_of_pins`).
   - `DynamicReturnDef.lean` (58 lines at `formal/Tarn/DynamicReturnDef.lean`:
     `count`, `limit`, `payload`, `encode`, `result`, `Pair.encode`,
     `Pair.result`, where slice length wraps by `n % 2^248`, and
     `RawReturn` with its `result`): only for dynamic-slice and raw returns.
   - `IR.lean` (552 lines: internal graph IR `Op`, `Node`, `Loops`, `evalNode`,
     `Compiled`, `outcomeOf`, and helper lemmas) — only for low-level `Build`
     kernels, never in high-level `Verified.bytecode`.
   - For standard `@[external]` contracts, `Surface/Dispatch.lean` and
     `SolidityABI.AbiType` enter the `Verified.bytecode` dependency closure.
     `Verified.encodedCall` also depends on the codec in `SolidityABI.lean`
     and the input, validity and decoding definitions in `Surface/Dispatch.lean`.
     The proofs live in `Proof/Abi*.lean`.
   - `src/Main.lean`, its imports, the configured entry, and whichever of
     `Pure.lean`, `Types.lean`, `Checked.lean`, `PreludeSpec.lean`,
     `For.lean` (the turns of a `for`), `Proof/WordBounds.lean`
     (`Call.word_lt`, a bound that `Word256.read` carries), `Cursor.lean`,
     `ByteSwap.lean`, `Precompiles.lean` (including every `Precompiles.tryWord`,
     where EIP-150 can leave gas for a failure arm), and `StdDo.lean` lines
     1–151 (`Action` and arithmetic/loop instances) the contract actually uses.
   - `Precompile.ofAddr` covers 0x01–0x0a, seven BLS12-381 operations, and
     P256Verify at 0x100; default failure (`none`) must REVERT unless
     `Precompiles.tryWord` opts into local fallback.
2. **Pinned library macros (audited once)**:
   - Review ABI layout and wrappers in `PreludeABI`, `SurfaceAbi` and `Prelude`,
     checked arithmetic and indexing in `StdDo`, `tarn_do` and `kernel_do` in
     `Forward`, helper registration in `Helpers`, and `Packed`, `Buffer` and
     `Table` macros once per pinned version.
     Use `tarn audit --expanded` to follow a particular project.
     Of a stateful one it prints what each macro defined, with
     `pp.explicit`, and `--expanded <name>` starts from that definition.
3. **Proofs and syntax-only linters (outside the semantic TCB)**:
   - `Evm.lean`, `Check.lean`, `Proof/Sound.lean`, `Proof/Machine.lean`, `DynamicReturn.lean` (exit bytecode &
     proofs, 372 lines), `StdDo.lean` and `Forward.lean` lint checks, `Read/`
     normalizer, `Gen/`, and the Rust optimizer.

`tarn audit` checks 29 SHA-256 pins under `formal/Tarn/`. No definition of a
project may be or build an instance of a data class over types of the library
alone, so that `a + b` of two `U256` means what the library says
(`src/project/Instances.lean`). The one exception is a `CallCtx` or `ChainCtx`
of the very call that the theorem gives the entry: in the entry, in its table
of methods or in a copy of the reader that the entry is not made of. A definition
whose type does not reduce far enough to tell is refused too. Turning on an
instance that the library has, by `open` of a namespace with `scoped` ones or
by `let _ : C := <library instance>`, defines nothing new: it is visible in the
source and outside this check. The
audit also scans project sources and the nine core, IR and checker files (`Lang`, `Plain`,
`Tx/Tree`, `Machine`, `Core`, `DynamicReturnDef`, `IR`, `Proof/WordBounds`,
`Check`) for prohibited tokens. The audit of a stateful project scans
`Tx/{Actions,External,Calls,Answers,Run,ImageDef,Recover,Query,Signed,Claims,Ghost,Bundle}` as well,
and none of them runs a command. `Tx/Field`, `Tx/Place`, `Tx/Std` and the modules under `Tx/Std/` are scanned as strictly
as an unpinned module: they may define no syntax, instance or attribute.
Only a Spec imports `Claims` and `Ghost`. But for `Schema`, which those
of `Std/` import, none of these files imports a module of `Tx/` that is hash-pinned only. `Tx/Immutable` and `Tx/Constructor` are, because they
contain `elab`, and no statement names a definition of theirs. So are the rules and
lemmas in `Tx/{Run,Answers,Ghost,Recover}Proof`, and `Tx/ActionTypes`, which registers
`Tx`, `View` and `Query` as the types of an action.
The remaining files use exact hashes alone because the library defines
elaborators. They are `Prelude`, `Precompiles`, `SolidityABI` and these modules in
`Surface/` – `Pure`, `Types`, `Checked`, `Do`, `For`, `PreludeSpec`, `PreludeABI`,
`SurfaceAbi`, `Cursor`, `StdDo`, `Dispatch`, `Forward`, `Packed`, `Buffer`, `Table`,
`Helpers` and `ByteSwap`.

The security suite follows transitive imports of `Tarn.Prelude` and requires
pins for syntax, macros, elaborators and initializers. Only proof production
in `Surface/Read/`, `Proof/` and `Gen/` is exempt. Imports through those
directories are still checked. These hashes cannot
establish that the entry, its wrappers or its dependencies express the
intended specification. `lean-toolchain` is held to the pin (`doctor::PIN`), but
not the installed files behind that name. Use a trusted toolchain and Tarn
checkout. Run third-party builds in isolation because Lake and Lean can execute
project code.

#### Stateful projects

Set `kind = "tx"`, `name`, `entry` and optionally `constructor`,
`immutables` (words after the deployed runtime), `optimizer_runs`, `fork`
(`"glamsterdam"` by default or `"osaka"`: what a deployed byte costs), `opt`
(`"gas"` by default or `"size"`: the fewest bytes, where repeated code becomes
subroutines), `max_regress` (what a call that returns may cost more to save
bytes, 0 by default), `[weights]` (how often a method is called against the
others, 1 by default) and `join_after` (how many steps a method may repeat after
its `if`s before what follows is compiled once, 256 by default) in `Tarn.toml`.
A build for gas over the EIP-170 limit shares code until it fits, that of the
methods with the lowest weights first. There and for size a build with a region
(steps of the source that three places share) is compared with the one without
by the same objective, and `[region]` in the output says which was kept. One that is
over the limit after that too becomes a router and facets (`facets.rs`), with a
`[facets]` line for each. `TARN_SPLIT_LIMIT` lowers the limit in a test. The
theorem of such a bundle is in `Bundled/Theorem.lean`. `Bundled/Constructor.lean` has
`Bundled.create`, the constructor of Main after a test of each facet's code hash,
and `Statements.lean` states `tx_deploys` of it. `Bundled.lean` imports both and
has nothing else, so that each is replayed by itself. The Lake package in `formal/` supplies
`Main.lean` and `Statements.lean`. Reserve `Witness.lean`, `Witness.hex` and
`Creation.lean` for generation, `Bundled.lean` with `Bundled/` where the contract
is split, and `Witness/` where the code has 8 KB or more: there `parts.rs` puts the
witness (`Code.lean`) and the checks of `tx_segments` in modules of 300 theorems
(`Part1.lean` and on), and `Witness.lean` only imports the last. A split contract
has no such parts. `written` in `tx.rs` lists what a build wrote, and an audit
refuses any other source under these names. `TARN_PARTS=0,3`
does so in a test for any size, with three theorems each. With
`namespace = "Safe"` they are
`Safe/Witness.lean` and `Safe/Creation.lean`, so that one module can import
the witnesses of several projects.
`tarn init --tx <dir>` writes such a project with a Foundry test, whose output
goes to `forge-out/` and not to Tarn's `out/`. `tarn init` names the library at
the commit that a release binary was built from (`TARN_RELEASE_REV`) and, built
from source, at the tag `v<version of Cargo.toml>`. `--rev <rev>` names another and
`--local [path]` a checkout: tests use `--local`. From the manifest directory run
`tarn check` (Main alone, no code), `tarn build` (compile, prove and export),
`tarn audit [runtime]` and `tarn audit --summary`. `tarn test` runs `forge test` on the
proved export, building it first if the source changed, and names the Lean
line where the contract reverted (`forge.rs`). `tarn deploy` runs a Forge script
over the deployment library. `tarn build --no-verify`
leaves the proof and the export out, and `--proof-only` makes them for the
bytes already built. `diag.rs` adds a hint to the errors of the stateful reader
(`E019`). The export proves first and writes the ABI, an interface and a
deployment library for exactly those bytes.
The default runtime is `out/Witness.hex`.

1. **Statement definitions.** Read the entry and its dependencies, the
   shared definitions in `Lang.lean`, `Plain.lean`, `Core.lean`,
   `Machine.lean` (the EVM, with `Runs`), `Surface/Types.lean`, `Surface/Checked.lean`, `Surface/PreludeSpec.lean`
   (`errorPayload`, `argWord` and selectors), the ABI definitions
   (`Surface/Dispatch.lean`, `SolidityABI.lean`) and `Tarn.Tx` modules
   `Tree`, `Run`, `Actions` (including `boolWord`, and
   `fieldOf` and `withField` for fields that share a slot, and `Element` and
   `CallArray.item` for arrays), `Field` (what a getter or a setter of a
   declared field does, and where an element of a `Vector` lies) and `External`.
   A source with a struct that has a list, `bytes` or a struct in it also uses
   `Place`: where such a value lies in the calldata and what reads its parts. So
   does one that calls a method whose answer is no word, for `ReplyPlace`.
   A source that uses `Tarn.Tx.Std` also reads those of its modules that it
   calls. A source that compares two `Address` also uses the `DecidableEq` of
   `Schema`, and one with `+`, `-`, `*`, `/` or `%` the `May` operators of
   `Surface/Checked`. One that indexes an array in memory uses `Checked.get` and
   `Checked.set` there. With signed words also read `Signed`: the casts, `ofInt`,
   `neg` and the field of a storage word. A theorem about a router and its
   facets (`RunsBundle`) also reads `Bundle`: the closed DELEGATECALL, and
   `TxCall.Padded`, what it assumes of the calldata. For ecrecover also read
   `Tx.recover` in `Recover`: its answer is a parameter of the model. With
   immutables also read `ownData` and `View.immutable` in `ImageDef`: the
   theorem assumes that the account's code is the runtime and then the words. For a constructor also read there
   `codeArg`, `deploy`, `output`, `wordAt` and `returnedBytes`, and in its namespace
   `Constructor` what refuses value and reads the arguments. `Actions` imports `Proof/WordBounds` (64 lines over `Lang`): bounds of words, no definition. The gasless model begins after message setup. For
   calls of unknown code also read `delegate`, `callcode`, `codeSize`,
   `callData`, `forward` (with `packed` and `padding`), `replyBytes`, `replyAt`, `relay` and `succeed` in `Calls`,
   `received` in `Actions`, `Query` in `Query` and `output` in `ImageDef`. For bytes and
   arrays of any length also read `View.need` in `Actions` and, in `Calls`,
   `CallArray.bytes`, `slice` and `wordAt`, `encoded` with `Arg`, `returnBytes`,
   `logBytes` and `hashBytes`. For what is read of accounts and for
   SELFDESTRUCT also read `withCode`, `codeWord`, `codeWords` and `destroy`
   in `Calls`. For creations also read `create` and `installed` there, `initLimit`
   in `Machine.lean` and `embed` in `ImageDef`: the bytes of an
   embedded child follow the runtime in the theorem. A Spec about replies uses `Allowed`, `Run.wp`, `Locked`,
   `Preserves` and `Leaves` in `Answers`, one about a method `Tx.Succeeds`,
   `Tx.OnSuccess`, `Tx.Reverts`, `Tx.RevertsWith` and `Tx.Keeps` in `Claims`, and one that ties answers to each
   other `Tracked`, `Run.wpAlong`, `GasBound` and `GasFalls` in `Ghost`. `route` in `External` says when
   `receive` and `fallback` run. Without them empty calldata reverts even
   with value.
   The types in `Tree` are frozen as v2: a tree has one interaction form,
   `ask`, and `Question.Answer` types the reply. A closed STATICCALL has the
   gas operand `W - 1` and nothing else does. EXTCODECOPY of an account
   without code in `codeAt` asks for it. STOP ends a run with no words, and a run past the last byte
   is stuck. Opcodes without a rule are listed at the head of `Machine.lean`:
   CODESIZE, PC, MSIZE, INVALID and SLOTNUM, for the reasons in the Tx design.
2. **Frontend.** Review `Schema`, `Interface`, `Dispatch`, `Tables`, `Reader` and
   `Segments` with the shared frontend. `ActionTypes` registers the action types through `Surface/Helpers`. `Immutable` and
   `Constructor` have the commands `immutables!`, `tx_constructor` and `tx_deploys`, and lemmas.
   `struct!` (fields of a mapping's value) in `Schema` and `interface!` (stubs of
   calls) in `Interface` define nothing but terms over the actions above. `At S` there is
   the slot where a struct starts, typed by the struct.
   `struct!` and `storage!` say where a field lies, as a `Field`, and `Field.lean`
   says what is done with it. `raw f` in the list of `tx_dispatch` is a method
   with no parameters in the table: it reads its calldata itself.
   Rust recomputes the selectors of methods, of each `error!`, of each stub of
   `interface!` and payload of `Tx/Std`, and event topic0 from the elaborated
   signatures.
3. **Proof production.** `Link`, `SignedLink`, `ExternalProof`, `Lift`, `Graph`, `Piece`, `Buffer`, `Written`,
   `Boundary`, `Copy`, `Control`, `Counted`, `Loop`, `Turns`, `Join`, `Joining`, `Countdown`, `RunProof`, `RecoverProof`, `Open`, `Code`, `Create`, `Narrow`, `Bounds`, `Data`, `Flow`, `Fuse`,
   `Tidy`, `TidyProof`, `Tidying`, `Parts`, `Cfg`, `Follows`,
   `Regions`, `Mirror`, `Sharing`, `Asking`, `Regional`, `Following`, `Resume`, `Facet`,
   `Marking`, `Moved`, `Split`, `Splitting`,
   `Export`, `Generate`,
   normalization and the Rust optimizer produce or check witnesses. `Inverse`,
   `Cases`, `Reenter`, `Questions` and `Patch` serve the Spec and Negative files of projects,
   and so do `Proof/AbiPlace` (what a `Place` reads of a call that Solidity
   encodes), `Proof/AbiArgs` (`encoded` gives what the codec of `SolidityABI` does),
   `FieldProof`, `AnswersProof`, `GhostProof`, `StdProof` with `Std/*Proof`, `Rules`, `Frame`, `Triples`,
   `RuleSets` and the modules under `Tx/Spec/` (invariants through calls, sums over
   accounts, and in `Auto` the tactic `tx_spec` and the lemmas `.runs`). State what a method
   does with the claims of `Claims` and prove it `by tx_spec [..]`, with the
   definitions of the Spec in brackets. Keep a `Pairwise` condition over mapping slots in the statement. A claim of
   another shape is `Run.wp allowed ..`, never a `Triple`. The
   public claim names the source directly. `Token`, `Vault` and `Deploy` of
   `bridges/ethlib/examples` are separate Osaka refinements. Matching,
   Separation and Enabled remain hypotheses, along with funding for the exact
   execution result. `Vault` also has `Outer` and `Faithful`,
   and `Deploy` has `Builds` for the frame of the child's constructor.
   `tarn audit --ethlib` writes such a refinement for any Tx project, at
   Osaka or with `--fork glamsterdam`. `--invariant <Module.theorem>` also carries
   an invariant of a Spec (`Upholds` in `Tx/Spec/Upholds`) to every message of EthLib.
   It refuses a router and its facets.

Tx audit checks **97 pins** (29 stateless plus 68 additional). The
additional pins include shared proof modules that introduce syntax or
instances. Eighteen files of `Tx/` are also scanned for prohibited tokens, as
said [above](#trust-boundary). The transitive `Tarn.Tx.Dispatch` guard has no proof-directory
exception. Audit scans all project Lean sources under `formal/` outside
Lake's build directory, enforces reserved module roots, compares the
runtime to the kernel theorem and replays every proof below Statements
(`replay.rs`): `leanchecker --fresh Main`, then each module that Main does not
reach in a process of its own, over its imports as they were compiled. What
such a process does not look at is checked beside it:

- `Apart.lean` has the kernel make every inductive type again and compares it.
  It finds a constant of `Quot`, an unsafe constructor or recursor of a safe
  type and a name that a module after Main has again. Where two modules below
  Main prove one theorem, as Lean lets them, the one whose proof the first
  replay leaves out is replayed by itself too.
- `alone` finds a file or a directory that `leanchecker` would read beside the
  object of a module.
- `Seal` has the SHA-256 of each object of the project and the library from
  before the probe reads it. After the last process there have to be the same
  files with the same hashes, or the audit fails.

If one of the first two finds something, there is one `leanchecker --fresh
Statements`, and the audit prints why. An object whose list of names is not that
of its constants is refused without a replay, since none can be relied on there.
The toolchain's own modules are taken as they are.
Audit also checks the actual imports of Main against the scanned project,
the toolchain's Init, Std and Lean modules, and the selected Tarn checkout.
With `--ethlib` it checks those of the module it writes and of the Spec that
`--invariant` names, where the bridge and its EthLib are allowed as well.
Unpinned Tarn imports must pass the frontend token scan. Other packages
are rejected. The manifest entry must have a nonempty `tx_dispatch` table.
Use `raw_entry = true` only for low-level entries that do not use either
ABI dispatcher. Audit reports when selector checks are unavailable.
Every command of a stateful project holds its `lakefile.toml` to a list of
keys (`src/project/lakefile.rs`): `name`, `defaultTargets`, `[[require]]` with
`name`, `path`, `git`, `rev` and `subDir`, and `[[lean_lib]]` with `name`,
`roots` and a `srcDir` inside `formal/`. A `lakefile.lean` is refused, and
required packages are held to the same, the library to the `lakefile.toml` of
the checkout that this `tarn` was built from. Only `tarn` may be a git
dependency, of its own repository. Before the first call of Lake or Lean,
`lean-toolchain` has to name the pinned toolchain, since elan fetches and runs
whatever it names. That of a required package is held to the same, and every
Lake is started by `lake_command`, which keeps it from changing the file. Audit then asks Lake which file each module is compiled
from (`origin.rs`), those that a Spec of `--invariant` reaches included.
Extend the list only for a key that cannot change what is compiled or how.
A library from git, that of a stateless project too, has to be a release tag
or a full commit in the history of `main` or of a release (`clone.rs`). The
first use of a commit asks the repository.

A stateful audit removes the compiled modules of the project first, so that
Lake compiles what was scanned (`objects.rs`). It keeps the generated modules
and Statements, which it loads as data, type checks and replays. With
`--ethlib`, where a module it compiles imports them, or where Lake finds one
out of date, they go too and are compiled again. Statements may read one file,
`storage.lock.json`, in the theorem `layoutLocked`. The audit compares that file
with the compiled layout, which has to be that of the one `storage!` in Main and
what it imports (`layout.rs`). A lock without the theorem is refused. Before it
builds, it follows
the imports of what it will compile and refuses a module of any package but
the project, the library and, with `--ethlib`, the bridge (`imports.rs`). A
clone of the library under `.lake/packages` is compared with its commit and
built again. The files of EthLib are compared with the pinned commit.

What an audit still trusts:

- the objects of a library named by a path, which it never removes, and with
  `--ethlib` those of the bridge and of EthLib beside it. The report names the
  library;
- Lean's reader of object files, for the modules that it keeps. They come with
  the project and are read before their proofs are replayed. The hashes say that
  a file was the same before and after, and not that nobody changed it in
  between and back;
- the objects in `.tarn` of a stateless project: remove `.tarn` from a tree that
  others built before you audit it. Those of the library store are held to
  their seal alone;
- for `--summary` and `--expanded`, the objects of the library, a clone of Lake's
  included. They refuse a module of another package before they build, as an
  audit does;
- for `--claim`, the objects of the library and of every other package that the
  module imports. In a package without `Tarn.toml` it trusts all objects and the
  lakefile too: it checks the toolchain alone. Use it on a package of your own.
See [the Tx design](formal/Tarn/Tx/DESIGN.md) for scope and examples.

For standard `@[external]` methods the generated entry calls
`Tarn.ABI.dispatch` on `contract.entry.methods`. The table records selectors,
parameter layouts and typed handlers. The contract selects a single return
encoding for the table. The reader uses a
first-order specialization only after the kernel checks its equality to
the entry. Custom packed parsers keep their own wire format.

`tarn build` also generates `Verified.encodedCall` for these tables. It
specializes `Tarn.ABI.dispatch_encodeCall` to `Verified.code` and proves selector
uniqueness. A separate `decide +kernel` check of `layoutsOK` runs for every
table before the theorem. Each parameter must have a codec with matching
dynamic status and a byte width equal to 32 times its positive head word
count. A mismatch fails verification even if nobody supplies a concrete call.

Supply a method in the table, its `Canonical` arguments, any code pins and
a `TxCall` whose data, size, value and chain are the method's input. That
input is a zero-value `SolidityABI.encodeCall`. The result is the handler applied to `decodeArgs`,
with the contract's word, slice or pair return encoding. The proof covers
reverts too. `Canonical` requires successful encoding, a call size below
2^256, matching layouts, aligned bodies and type-specific bounds, including
the field modulus. Dynamic views start just after the encoded length word.
`Canonical.layout` proves that each body in calldata contains exactly the
bytes written by the codec, including padding. For concrete arguments,
`by decide +kernel` can prove `Canonical` directly.

For arbitrary successful calls, `Tarn.ABI.dispatch_sound` recovers the
selected method, selector equality, zero call value, enough bytes for the
full method head, word and slice reads, and the handler result.
Trailing bytes or noncanonical offsets can still be accepted. A strict
`decodeCall` conclusion needs separate canonicality checks.

At Level 3, bridges take `Verified.stock`. `Osaka.callFree_dispatch_agrees` combines the input theorem with
`Osaka.callFree_abi_agrees` for successful call-free frames and canonical
handler output. The EthLib layer retains its own assumptions.

- A final theorem quantifies over every `cd : TxCall` and every `own : Own`,
  the state of the account that runs. A kernel's meaning reads `cd.toCall`
  alone and leaves `own` as it was. Satellite and ROM
  bundles require the stated `cd.chain.codeAt` equalities on each call.
  Main checks the hashes at deployment only. Do not add restrictions on
  calldata to make a proof pass. Each byte is read modulo 256 by `bytesAt`.
  A theorem of a router and its facets (`RunsBundle`) is the one exception: it
  assumes `cd.Padded`, calldata of bytes that is zero past its end, as every
  real call has it. The router's copy is all that a facet reads. No theorem of
  a single code takes that premise.

- Each code of a bundle has a `copiesKnown` theorem in `Statements.lean`: an
  EXTCODECOPY in reach names a pinned account, since on any other the machine
  asks. A table that lies in the code can fail it, where a byte 0x5b of the
  data leads to a 0x3c through opcodes that all have a stock rule.
  `src/copies.rs` is the same scan: the build drops such a layout with `E018`.
  Put such a table in a ROM, which starts with STOP, never runs and so needs
  no scan (`runs_of_rom` in `Proof/Machine.lean`). `seal Tarn.EVM.Runs in` goes before a theorem that states
  `Runs` of a large entry: the elaborator else runs the entry.

- The hash is a parameter: `Chain` in `Lang.lean`. Which bytes a hash of
  parts takes is `cutBytes` there, and `keccakOf` in `Plain.lean`. A theorem about a kernel
  that hashes says nothing of Keccak-256 itself, and that KECCAK256 on a
  real chain is the model's (the bytes of memory, in order, and the
  digest as a word, big end first) is checked empirically by running
  each artifact against its baseline in revm.

- What a call of a function means is part of what is read of a kernel
  written with `Build`: `applied`, `callEnv` and `loopsBelow` in
  `IR.lean`. A function read from an ordinary Lean function adds
  nothing to read: `@[internal]` is the reader's, and the theorem states
  the function that calls, as written.
- An ordinary function that uses a signed operation adds to what is read
  `sdivW`, `smodW`, `sltW` and `sarW` with `signed`, `isNeg` and `mag` in
  `Lang.lean`: its `Statements.lean` names them.
- A kernel's modulus is part of what is read: `Compiled.modulus` in
  `IR.lean` and its default `P` in `Lang.lean`, the `Mod` operations in
  `Plain.lean`, and the `rfl` line in the example's `Statements.lean` that
  pins it.
- Report every edit to `Lang.lean`, `Plain.lean`, `Machine.lean`, `Tx/Tree.lean`,
  `Core.lean`, `DynamicReturnDef.lean`, `IR.lean` or
  `Tx/{Actions,External,Calls,Answers,Run,ImageDef,Recover,Query,Signed,Claims,Ghost,Bundle}.lean`,
  `Tx/{Field,Place,Std}.lean` or `Tx/Std/{Ownable,ReentrancyGuard,SafeERC20}.lean`
  as a change to what is trusted. Fail
  on unmodelled behavior.
- Never weaken `Check.lean` to make an artifact pass. Fix the optimizer or
  the witness.
- No `sorry`, no `native_decide`, no new axioms. Compiler proofs, including
  `Verified.bytecode`, depend only on `[propext, Quot.sound]`. User proofs
  in `Tarn.Spec`, including lifted theorems, inherit `Classical.choice`
  from `Std.WP`. Pin each final theorem with `#guard_msgs` over `#print axioms`.
- Lean core only: no Mathlib and no other dependency in `formal/`.
- Nothing in `src/` is trusted, so it needs no proof, but `lift.rs` shares no
  code with `lower.rs` or `codegen.rs`. Do not factor helpers across that
  line: the Rust check is only worth having while it is independent.
- `Gen.lean` is untrusted too: whatever it writes, the kernel checks.

### Frontend guardrails

An author reads the source and the auditor what it expands to. These keep the
two close. They hold for every change to what a contract can be written with:

1. **An ordinary definition first.** What a function, a structure or an
   argument can say gets no macro. A macro that has to be there gives data and
   names, and an ordinary definition beside it says what they mean, as
   `struct!` gives a `Field` and `Field.lean` the operations.
2. **A macro change shows its expansion.** Its PR has the diff of
   `tarn audit --expanded` for a project that uses it, and an `rfl` or a
   theorem that says what the expansion means without the macro.
3. **The macro files do not grow.** A test holds each to its line here. Raise
   one only in the PR that needs it, with the reason.

   | File under `formal/Tarn/` | Lines at most |
   | --- | ---: |
   | `Tx/Schema.lean` | 237 |
   | `Tx/Interface.lean` | 529 |
   | `Tx/Dispatch.lean` | 299 |
   | `Surface/StdDo.lean` | 345 |
   | `Surface/Forward.lean` | 140 |

4. **`Tarn.Tx.Std` has no macros and is pinned.** Its modules are definitions
   over a `Field`, a slot or an address that the contract passes. The lemmas
   for a Spec are beside them in `Std/*Proof`, unpinned. Neither adds syntax, an
   instance, an attribute or a method: the contract lists each method in its
   own `tx_dispatch`.
5. **No syntax with a hidden meaning.** What may revert, call, write or take a
   lock is visible where it is written. No modifier runs code around a
   method and no declaration adds a check that the method does not show.
   What a type of the ABI asks beyond its Lean type is the one exception. At a
   parameter, a field, an event, a call and a single result a U256 that does
   not fit reverts with no data, and so does a `Bytes4` with more than its four
   bytes in an event, a call or an answer. A parameter that is an array
   or `bytes`, or has one inside, reverts so for a length of 2^64 or more, before
   the method runs or where it reads the one inside. An event or a call with an
   array reverts so for a length of 2^59 or more and for a word of an element
   or of a struct that is no value of its type. An answer with several values, or
   with one that is no word, reverts so right after the call if it is too short or
   if a word among the values is none of its type. What a list, a struct or `bytes`
   in it asks is where the source reads it. The table of tx_dispatch shows the
   tests of a parameter and a result, and `tarn audit --expanded` all of them.

### Checking in the Kernel

`decide +kernel` is slow and keeps what it computes, so the shape of a check
decides whether it runs at all. The case behind each rule and what was
measured: `docs/design/kernel-check.md`.

- Never state one `decide` over a whole run: cut it into segments and join
  them with `seg_sound`.
- Never look something up by walking a list: use a `Trie` literal, tied to
  the list it stands for by one linear check (`graphOk`, `tableOk`).
- Keep big data out of the elaborator's reach (`code` is `@[irreducible]`),
  and state generated theorems so that their types match syntactically.
- Define kernel-evaluated functions by structural recursion, with `Nat.beq`
  and `cond` rather than `if` on a `Decidable` where it is hot.
- A code's table is checked a stretch at a time (`pieceOk`), and a file
  whose table is cut, or of 512 bytes or more, sets `Elab.async false`.
- A generated file is a `noncomputable section`, and names a body by its
  definition (`lowBody3`), never as the part of a structure a lookup finds.
- An equation that holds by unfolding a long term is stated for the kernel
  alone (`kernel_rfl`).
- The kernel unfolds the taller definition first: a lookup it must do goes
  inside a `match` on its result, and a sum folded over constants has the
  constant first (`Mod.add m c acc`).

### Generated Files

Never hand-edit a file that says "Generated ... Do not edit": the example's
`Consts.lean`, `Artifact.lean`, `LoopArtifact.lean`, `consts.rs` and the
`*Tamper.lean` files. Change the generator (`Tarn.Gen`, or the example
crate's `consts`) and rerun `make regen`, `make tamper` or `make consts`. Commit a derived file only when `make check` reads it and rebuilding it is
slow: the bytecode, the witness and what the cost model says of the code
(`<name>.gas`) under `examples/*/artifacts/` (three minutes of
search) and the generated Lean files. Everything else derived, the exported
graph included, goes under `examples/*/out/`, which git ignores. `Cargo.lock`
is committed: it pins revm, and the gas figures depend on it.

## Testing

- `make check-smoke` depends on `lean`. Keep generated files local to
  each worker. The full `highlevel_frontend`, `osaka_clz`, `osaka_rom` and
  `the_tutorial_works_to_the_letter` tests run by exact name under
  `make check` and are skipped in smoke. So are the `ethlib_invariant` tests,
  which need the EthLib sources: `make check-ethlib` runs them. Smoke audits reuse the prebuilt
  library. Normal audits replay the import closure with `leanchecker --fresh`.
- Project builds default to 200 optimizer runs. Weighted `[[profile]]` cases
  drive selection when present. The dedicated examples below have their
  own comparison settings.

- An artifact is done when three things hold: the Lean theorem builds, the
  tampered copies are refused (`make tamper`), and the EVM run agrees with
  the baseline on 5,000 inputs (`make diff`), called directly and from a
  Solidity contract.
- After a change to `src/`, rerun `regen` and compare gas and size with the
  previous artifact. An optimizer change that is not meant to change the
  output must reproduce it byte for byte.
- Where random words cannot reach a path (a point on a curve, say), the
  example's crate writes inputs of each kind with the answer expected, and
  `evmrun diff` runs them first (`in:<file>`). `cap:` keeps an input small
  and `bits:` gives it every size in turn.
- Test the checkers by attack: `tarn mutants` and `tarn inject` for the
  Rust check, `Gen.mutants` for the Lean one. A new checker rule needs a
  mutant that it refuses, and a kernel under `tests/` or `examples/` whose
  artifact passes through it: where only an example does, removing or
  rewriting the example loses the rule's one use. A tamper case proves two
  things: the mutant's instruction table is honest, and the checker
  refuses the run (`docs/design/testing.md`: the rules no artifact takes).
- Gas figures come from `evmrun` (revm, Osaka) and are execution gas, without
  the transaction's intrinsic cost. The baseline is solc 0.8.34, via-IR, 500
  runs, and the graph command takes the same number as `--runs` (500 unless given): a
  byte of code costs 200 gas once, spread over that many calls. The cost model in `codegen.rs` must agree with the measured gas; when
  it does not, the model is wrong.
- That agreement is checked: `tarn lean` writes `<name>.gas` beside each
  code, `evmrun diff` holds every call of a code to the file beside it,
  and each `make cost`, part of `check`, asks for a call on the costlier
  path and a turn of each loop (`docs/design/testing.md`: what is compared).
- An optimizer change for gas goes in only if an artifact of `examples/` or a
  held-out function outside the motivating case gains and no succeeding
  execution path gets more expensive.
- `coalesce` in `src/simplify.rs` may combine adjacent guards with identical
  revert payloads only within pure arithmetic blocks. Never cross arrays,
  hashes, precompiles, call boundaries, selector, length or header equality
  checks, or branches. A failing call may evaluate bounded extra pure
  arithmetic. Preserve the exact bytes of the first failing guard and keep
  header checks and checks before expensive operations short-circuiting.
- One that widens what builds goes in when a held-out function needs it.
- A `Check.lean` rule needs two unrelated users. No source is rewritten for gas:
  order that changes gas is a defect.
- Put EVM-level tests that need several contracts in Rust against the
  `evmrun` library, not in shell.
- Write tests as Arrange, Act, Assert.

## Reporting

- Reply in Korean, with technical terms left in English. Code, comments,
  commit messages and PR text are in English.
- Separate what was measured or verified from what is estimated, and say
  which commands produced a number.
- State what a proof does not cover whenever a result is reported as proved.

## Commits and PRs

- Start the subject with a capitalized imperative verb. No `feat:` or other
  prefix.
- No `Co-Authored-By` line, and no mention of AI tools in commits or PRs.
- Commit at the end of each stage of work without asking, once `make check`
  passes. Push, and open or edit a PR, only when asked.
- The repository is public (with `v0.1.0-beta.1` released). Keep third-party
  baselines under `examples/*/baseline/` and `tests/hash/baseline/` properly
  attributed with their licences in `docs/design/architecture.md`, and never
  commit secrets or private artifacts.

## Code Style

- Keep comments short and wrap near 80 columns. Give the reason for a design
  once, in the place that owns it, not at every use.
- Start each module with a doc comment saying what it does and what it does
  not: `//!` in Rust, `/- ... -/` in Lean.
- Follow the patterns already in a file before adding a new one.
- Check `Cargo.toml` for Rust dependencies. Add a dependency only when asked.
- Lean: state each final theorem in a `Statements.lean` that says what a
  reader has to review. A kernel that requires something is stated with
  `outcome`, one that does not with `denote`, each under `EVM.Runs` and `ended`.
- Write "modulus", not "field": it need not be prime.

## Design Notes

See [the design index](docs/README.md) before changing a subsystem.
Keep design documents focused on current behavior, proof obligations
and regression tests. Put worked examples in [the user guide](docs/user-guide.md)
and what is good style in [Idiomatic Tarn](docs/idiomatic-tarn.md), whose
examples and table of refused Lean a test holds to the compiler.
