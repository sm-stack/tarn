# Adder

Write a pure function in Lean, get optimized EVM bytecode, and a Lean theorem
that the bytecode computes the Lean source.

The target is whatever a Solidity `pure` function may do, plus precompile
calls. Today the language covers one case of that: arithmetic over the BN254
scalar field (`input`, `const`, `add`, `mul`), a conditional (`ite`) and a
loop whose number of turns is an input (`loop`), all compiled by the
optimizer and proved.

Worked example, `examples/poseidon2` (revm, Osaka). All three rows answer the
Solidity call `permute(uint256,uint256,uint256,uint256)`:

| Poseidon2 permutation (t = 4) | gas | size | proof |
|---|---:|---:|---|
| hand-written `Poseidon2T4.sol` (solc 0.8.34, via-IR, 500 runs) | 28,378 | 4,625 B | Halmos, separate |
| Adder, straight-line | 13,130 | 6,383 B | `permute_bytecode` |
| Adder, the 56 partial rounds as a loop | 17,496 | 3,896 B | `permute_loop_bytecode` |

A Solidity contract that calls the straight-line build at another address
through an `interface` spends 17,186 gas on its first call in a transaction.

## How it is trusted

The optimizer (Rust) is not trusted. It reads the node graph Lean exports and
returns bytecode plus a witness: the node each CALLDATALOAD and each arithmetic
instruction claims to make. A checker written in Lean replays the bytecode on
tags instead of words, following jumps as they are taken. Its soundness is
proved once (`seg_sound`, `last_sound`), and each artifact is checked by
`decide +kernel`, a few hundred instructions at a time.

Control flow that depends on an input has its own rules. A branch is checked
on both sides, which join by reaching the same checker state. A loop's body is
checked once, and `loop_sound` covers every number of turns by induction.
`examples/control` compiles two kernels with them, each against a Solidity
version on 5,000 inputs:

| kernel | Adder | solc 0.8.34 | proof |
|---|---:|---:|---|
| `pick(c, x)`: `x * x` or `x + x`, by `c` | 67 B, 75 gas | 118 B, 197 gas | `pick_bytecode` |
| `pow(x, n)`: a loop of `n` turns | 108 B, 69 gas a turn | 129 B, 76 gas a turn | `pow_spec`: returns `x ^ n mod p` for every `n` |

## Layout

    formal/Adder/      the Lean library
      Lang.lean        the language and its meaning
      Build.lean       writing a kernel with `do`
      Evm.lean         EVM semantics: seventeen instruction kinds, a program counter
      Check.lean       the checker
      Sound.lean       its soundness proof
      Loop.lean        the rule for a loop with an input number of turns
      Trie.lean        a lookup structure the kernel reads quickly
      Gen.lean         writes the Lean file that proves an artifact (untrusted)
      Export.lean      graph text for the optimizer
    src/               the optimizer (library and the `adder` binary)
      graph.rs         hash-consed field graph, its text form, constant folding
      period.rs        finds a repeated segment (a loop)
      lower.rs         ADD vs ADDMOD from value bounds
      codegen.rs       beam search over stack layouts -> bytecode
      lift.rs          bytecode -> graph again, and the witness for Lean
      yul.rs           `verbatim` wrapper, IR function replacement, solc on Yul
    evmrun/            revm (Osaka) runner: prof, diff, gas, call
    examples/poseidon2/
      formal/          Lean source, constants, artifacts, statements (own Lake package)
      artifacts/       bytecode and witness of the proved builds
      baseline/        forge harness around the unmodified Poseidon2T4.sol
      rust/            the same kernel written in Rust (no Lean proof from here),
                       and the generator for the constants
    examples/control/  a kernel that branches and one that loops on an input,
                       each against a Solidity version

The root holds nothing specific to one kernel; `adder` reads a graph file.

## Run

    make check                             # everything below plus the library
    make -C examples/poseidon2 check       # Lean proofs, tamper rejection, 5,000-input EVM comparison
    make -C examples/poseidon2 regen       # rebuild the proved artifacts from Lean (about 3 minutes)
    make -C examples/poseidon2 evm         # Rust-source path, flat and loop (about 5 minutes)
    make -C examples/poseidon2 verbatim    # Yul `verbatim` forms

Needs `cargo`, `lake` and `forge`; `verbatim` also needs solc 0.8.34
(`SOLC=<path>`).

    adder lean <graph> <outdir> <name>       bytecode Lean can check, straight-line and looped, with witnesses
    adder evm <graph> <outdir> <name>        cheapest bytecode, straight-line and looped
    adder fragment <graph> <outdir> <name>   body of a Yul `verbatim`, and a wrapper object
    adder mutants <graph> <hexfile> <count> <outdir>
    adder inject <graph> <count> <outdir>
    adder inline <ir.yul> <function prefix> <fragment.hex> <out.yul>
    adder yul <in.yul> <out.hex>

    evmrun prof <code> <nwords>
    evmrun diff <codeA> <codeB> <nwords> <count> [<selector>] [<address>=<code> ...]
    evmrun gas|call <code> <calldata hex> [<address>=<code> ...]

## Output forms

- A contract of its own (the default), deployed once and called from
  Solidity. A kernel written with `arg` reads its inputs after the four
  selector bytes, so a Solidity `interface` call reaches it; the selector is
  not examined, so one contract holds one function. The theorem covers all of
  its bytes.
- A stack fragment for Yul `verbatim` (opt-in, for functions too small to pay
  for a call): inputs on the stack, outputs left in their place, no memory
  touched. `adder inline` replaces one function body in the Yul IR solc emits
  for a Solidity contract. `verbatim` exists only in standalone Yul; Solidity
  inline assembly rejects it. No theorem covers this form yet.

## Limits

- A loop's count is a calldata word. Its body sees only its state and may not
  use memory; loops do not nest, and none may sit inside a branch. Only
  constants and calldata words may be kept across a loop: a value computed
  before it and read after it must be carried in its state.
- A loop tests its counter at the head, two jumps a turn, and a branch always
  becomes a jump, never a branch-free select. Every input is loaded before
  the first branch whether or not the path taken reads it.
- Kernels that branch or loop on an input are checked by Lean only: the Rust
  check follows neither, and there are no tamper cases for them yet.
- The optimizer keeps a Lean graph node for node: it neither folds constants
  nor shares equal nodes.
- The language has no subtraction, comparison, memory, hashing or
  precompiles yet, and so no way to reject an input or to hold several
  functions behind a dispatcher.
- No SHL in the Lean semantics, so proved builds double with ADD.
- `Evm.lean` is a small model written here: no gas, no stack limit, memory
  only in aligned whole words. Its agreement with a real EVM rests on the revm
  run.
- The Lean source is not yet proved equal to a Poseidon2 specification.
- A value deeper than 16 stack slots makes codegen fail: no memory spilling.
- Checking the instruction table is one evaluation over the whole code, and
  takes about 2.4 GB for 6 KB of bytecode.

`examples/poseidon2/baseline/src/hash/Poseidon2T4.sol` is a copy from
privacy-boost-backend (Apache-2.0, Sunnyside Labs).
