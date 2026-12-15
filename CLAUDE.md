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
- Keep the private verifier sources under `.context/heldout/stark128/`.
- The EVM model is our own, in Lean core.
- Control flow in the checker is segments between checker states, joined by
  proved rules: `seg_sound`, `forkVal_sound`, `choose_sound`, `ways_sound`,
  `loop_sound`, `loop_leaves`, `revert_in`, `call_to`, `aside_to`.
- The check has two layers: the code computes the kernel of words the
  optimizer hands over, and that computes the source (`Refine.lean`).

The language today is part of the target: `input`, `const`, `add`, `mul` and
`neg` modulo the kernel's modulus, the word operations, `ite`, `loop`
with `pick`, `require`, and what a call brings: a calldata word at a
computed offset, the data's length, the value sent, and the hash of whole
words or of bytes of words. A loop's count is a
node of the kernel, its state is residues, words or both, its body sees
only its state and the turns left. A function is a body called on some
arguments; a loop inside a loop is a loop in a function the outer loop's
body calls. A body may require, and may stop its loop. A revert carries
bytes fixed in the kernel. Memory a kernel writes, a value a turn of a
loop computes kept in memory for the next and precompiles are goals, not
features.

## Commands

```bash
make build                             # Optimizer, EVM runner, example crates
make test                              # Rust unit tests
make lean                              # Checker and its soundness proof
make rules                             # Tests, the library, then the check of each kernel under tests/
make check                             # All of the above, then every example's check
make -C examples/exp64 check           # Lean proofs, tamper rejection, EVM comparison and packaging
make -C examples/exp64 regen           # Rebuild the proved artifact
make -C examples/exp64 proofs          # Rewrite only its Lean proof
make -C examples/exp64 pack            # Run the Solidity integration test in Forge
./target/release/evmrun prof <code> <nwords>   # Gas by opcode
./target/release/evmrun split <code> <nwords> <count> [...]   # Where the gas goes: computing, copies needed, SWAP and POP, jumps, calls
./target/release/evmrun stretches <code> <calldata> <opcode> <n> ...   # One call's gas cut after the n-th run of an opcode, for each n
./target/release/evmrun cost <code> <gas file> <nwords> <count> [...]   # The optimizer's cost model beside the runs: any difference fails
```

Needs `cargo`, `lake` (Lean 4.36.0) and `forge`; `verbatim` also needs solc
0.8.34 (`SOLC=<path>`). There is no Go and no Python here: write tooling as a
subcommand of `adder`, or of the example's crate when it serves one example.
The exception is anything that must run the checker itself, which is Lean
(`formal/Adder/Gen.lean`). Run `make check` before calling a change to
`formal/`, `src/` or an artifact done. For documentation-only changes, build
nothing.

Each Makefile's head lists its other targets. Ask before running anything
much longer than five minutes.

## Architecture

Pipeline: Lean source -> graph text -> shared copy -> lower -> codegen ->
bytecode, kernel of words, facts and witness -> `Gen` (runs both checks,
writes the artifact file) -> one `decide +kernel` per segment and per 400 facts -> `seg_sound`,
`last_sound` and `refine_outcome`. For field arithmetic in a straight line
the Rust check (`lift.rs`) runs first.

- `formal/Adder/`: the Lean library: the language, the EVM model, the two
  checkers and their soundness, the reader of ordinary functions, `Gen`.
- `src/`: the optimizer, a library plus the `adder` binary.
- `evmrun/`: a workspace crate over revm (Osaka), library and binary.
- `examples/<name>/`: one worked example each, with its own Makefile:
  `calldata`, `exp64`, `math` and `merkle`.
- `tests/<name>/`: kernels written to take a rule of the checker or a path
  of the optimizer, in the shape of an example: `straight`, `control`,
  `hash`, `do`, `array`; and `meaning`, hand kernels of `Kernel.lean` held to functions.

### Compiler and Examples

The root holds only code that works for any kernel. Everything about one
kernel lives in `examples/<name>/`: its Lean source and statements
(`formal/`, a Lake package that requires `../../../formal`), its constants,
its Solidity baseline (`baseline/`), its crate (`rust/`, a workspace member:
any Rust-source variant and the example's generators), its proved outputs
(`artifacts/`), and where it is packed a Solidity project that takes it
(`pack/`). Never name a kernel, a constant table or a baseline contract in
`src/`, `formal/Adder/` or `evmrun/`, an example's or a test's.

`examples/` holds only what someone would deploy: a function that exists
elsewhere, with a baseline that is not ours where there is one (a library
as deployed, a verifier's own code). A kernel written to take a rule of
the checker or a path of the optimizer is a test and lives in
`tests/<name>/`, a directory of the same shape at the same depth, so that
its Makefile and its Lake package read the root as an example's do. A
test's baseline is a Solidity version written here. The README's tables
of gas are made from `examples/` alone. `make rules` checks the library
and the tests, and `make check` goes on to the examples: after a change
to the checker, run the first before waiting for the second.

`adder` reads a graph file and nothing else. A new source front end writes
that text; it does not add a subcommand.

### Trust Boundary

Read the proposition in `Statements.lean` and follow the definitions it
uses. For a high-level project, the meaning of the specification includes
all of the following where used.

- `src/Main.lean`, its imports, the configured entry and any generated
  `entry`, `asWords` or `response` wrapper determine the function being proved.
- `PreludeSpec.lean`, `Types.lean`, `View.lean` and `Cursor.lean` cover word
  operations, type conversions, slices and calldata reads. Review the ABI
  layout in `PreludeABI.lean` and the expanded entry for selectors, argument
  decoding, value checks and reverts. `Prelude.lean` contains the frontend.
- Review `Precompiles.lean` and every use of `Precompiles.tryWord`. EIP-150
  can leave gas for the failure arm even when the subcall runs out of gas.
- `DynamicReturn.lean` encodes the response. Each dynamic calldata slice
  uses the byte length `n % 2^248` before copying and padding. This reduction
  wraps oversized lengths. Paired responses apply it to both slices.
- `Lang.lean` defines calls, chain inputs, words and outcomes, and also the
  language for kernels written with `Build`. `Plain.lean` gives the ordinary
  function primitives. `Evm.lean` defines instruction behavior and the
  `Runs` and `Returns` predicates. The model abstracts hashes and precompiles
  and does not establish gas or physical memory bounds.

`adder audit` pins the sources of `Lang`, `Plain`, `Evm` and `Check` to the
CLI build. These four hashes cannot establish that the entry, its wrappers
or its dependencies express the intended specification. Use a trusted
toolchain and Adder checkout. Run third-party builds in isolation because
Lake and Lean can execute project code.

- A final theorem quantifies over every `cd : Call`. Satellite and ROM
  bundles require the stated `cd.chain.codeAt` equalities on each call.
  Main checks the hashes at deployment only. Do not add restrictions on
  calldata to make a proof pass. Each byte is read modulo 256 by `bytesAt`.

- The hash is a parameter: `Chain` in `Lang.lean`. Which bytes a hash of
  parts takes is `cutBytes` there, and `keccakOf` in `Plain.lean`. A theorem about a kernel
  that hashes says nothing of Keccak-256 itself, and that KECCAK256 on a
  real chain is the model's (the bytes of memory, in order, and the
  digest as a word, big end first) is checked empirically by running
  each artifact against its baseline in revm.

- What a call of a function means is part of what is read of a kernel
  written with `Build`: `applied`, `callEnv` and `loopsBelow` in
  `Lang.lean`. A function read from an ordinary Lean function adds
  nothing to read: `@[plain_fn]` is the reader's, and the theorem states
  the function that calls, as written.
- An ordinary function that uses a signed operation adds to what is read
  `sdivW`, `smodW`, `sltW` and `sarW` with `signed`, `isNeg` and `mag` in
  `Lang.lean`: its `Statements.lean` names them.
- A kernel's modulus is part of what is read: `Compiled.modulus` and its
  default in `Lang.lean`, the `Mod` operations in `Plain.lean`, and the
  `rfl` line in the example's `Statements.lean` that pins it.
- Treat every edit to `Lang.lean`, `Plain.lean` or `Evm.lean` as a change
  to what is trusted: say so, and keep the model on the safe side (fail on anything not
  modelled) rather than guess at behavior.
- Never weaken `Check.lean` to make an artifact pass. Fix the optimizer or
  the witness.
- No `sorry`, no `native_decide`, no new axioms. Theorems depend on `propext`
  and `Quot.sound` only; pin each final theorem with `#guard_msgs` over
  `#print axioms`.
- Lean core only: no Mathlib and no other dependency in `formal/`.
- Nothing in `src/` is trusted, so it needs no proof, but `lift.rs` shares no
  code with `lower.rs` or `codegen.rs`. Do not factor helpers across that
  line: the Rust check is only worth having while it is independent.
- `Gen.lean` is untrusted too: whatever it writes, the kernel checks.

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
`*Tamper.lean` files. Change the generator (`Adder.Gen`, or the example
crate's `consts`) and rerun `make regen`, `make tamper` or `make consts`. Commit a derived file only when `make check` reads it and rebuilding it is
slow: the bytecode, the witness and what the cost model says of the code
(`<name>.gas`) under `examples/*/artifacts/` (three minutes of
search) and the generated Lean files. Everything else derived, the exported
graph included, goes under `examples/*/out/`, which git ignores. `Cargo.lock`
is committed: it pins revm, and the gas figures depend on it.

## Testing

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
- Test the checkers by attack: `adder mutants` and `adder inject` for the
  Rust check, `Gen.mutants` for the Lean one. A new checker rule needs a
  mutant that it refuses, and a kernel under `tests/` or `examples/` whose
  artifact passes through it: where only an example does, removing or
  rewriting the example loses the rule's one use. A tamper case proves two
  things: the mutant's instruction table is honest, and the checker
  refuses the run (`docs/design/testing.md`: the rules no artifact takes).
- Gas figures come from `evmrun` (revm, Osaka) and are execution gas, without
  the transaction's intrinsic cost. The baseline is solc 0.8.34, via-IR, 500
  runs, and `adder` takes the same number as `--runs` (500 unless given): a
  byte of code costs 200 gas once, spread over that many calls. The cost model in `codegen.rs` must agree with the measured gas; when
  it does not, the model is wrong.
- That agreement is checked: `adder lean` writes `<name>.gas` beside each
  code, `evmrun diff` holds every call of a code to the file beside it,
  and each `make cost`, part of `check`, asks for a call on the costlier
  path and a turn of each loop (`docs/design/testing.md`: what is compared).
- An optimizer change for gas goes in only if, outside the code behind it, an
  artifact of `examples/` or a held-out function gains and no path gets dearer.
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
- The repository is private, and holds code of others: the baselines under
  `examples/*/baseline/` and `tests/hash/baseline/` (each with its licence in
  `docs/design/architecture.md`). Ask before anything that would make them
  public.

## Code Style

- Keep comments short and wrap near 80 columns. Give the reason for a design
  once, in the place that owns it, not at every use.
- Start each module with a doc comment saying what it does and what it does
  not: `//!` in Rust, `/- ... -/` in Lean.
- Follow the patterns already in a file before adding a new one.
- Rust: `adder` depends on `ruint` and `serde_json` (for solc's standard
  JSON), `evmrun` on `revm`. Add a dependency only when asked.
- Lean: state each final theorem in a `Statements.lean` that says what a
  reader has to review. A kernel that requires something is stated with
  `Runs` and `outcome`, one that does not with `Returns` and `denote`.
- Write "modulus", not "field": it need not be prime.

## Design Notes

`docs/design/` holds each decision as it was made: the reason, the rules by
name, the figures, what was tried and not adopted, what is not done. Read
the file before changing what it covers:

- `control-flow.md`: segments, branches, requirements, loops, dispatch.
- `memory.md`: the model's memory, the checker's, stores and hashes of bytes.
- `calls.md`: functions, calls, regions, results written at an address.
- `layers.md`: the kernel of words, the certificate, a hint, sums at once.
- `reader.md`: `plain_kernel`, `iterate`, `unrolled`, `upto`, `@[plain_fn]`, a choice of outcomes.
- `layout.md`: the optimizer's order, branches, jumps by a table (and the
  checker's rule for one), a loop's shape, depth of swap, memory.
- `language.md`: a call's data, hashes, the modulus, residues and words.
- `kernel-check.md`: what `decide +kernel` evaluates, a generated file.
- `verbatim.md`: a fragment, `yul.rs`.
- `packaging.md`: a contract handed to a Solidity project: `deploy`, `pack`.
- `testing.md`: the rules and tamper cases artifacts take, the cost check.
- `architecture.md`: a module, an example or a test, code of others.
- `docs/starting-an-example.md` is the guide to a new example, no record.

This file holds rules, commands and where things go, and changes only when
one of those does. The record of a stage (what was built, what was measured,
what was not done) goes in the file of `docs/design/` that owns the topic.
Past 300 lines, something here belongs there.
