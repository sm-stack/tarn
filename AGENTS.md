# Tarn Contributor Guide

This repository contains **Tarn**, a formally verified optimizing compiler from
Lean 4 to EVM bytecode with translation validation (`[propext, Quot.sound]`,
zero `sorry`, zero `native_decide`, zero `solc` in the TCB).

For full internal architecture, proof engineering rules, and optimization
conventions, read [CLAUDE.md](CLAUDE.md). For authoring Tarn smart contracts
and proving specs with `tarn_spec`, see [skills/tarn/SKILL.md](skills/tarn/SKILL.md).

## Key Directories

- `formal/Tarn/`: Lean 4 checker, EVM/Core semantics, unified surface DSL (`import Tarn`, `Pure ⊂ View ⊂ Tx`, `tarn_do`), and `Tarn.Tx.Spec.Auto` (pinned to Lean 4.36.0 in `formal/lean-toolchain`).
- `src/`: Untrusted Rust optimizer, CLI (`tarn`), and proof witness emitter.
- `evmrun/`: Local revm execution & profiling runner.
- `benchmarks/`: 11 verified stateless benchmarks (Post-Quantum, ZK, DeFi, Storage Proof, ECDSA) plus full stateful contracts and core libraries (ERC-20, Morpho Blue, Safe v1.4.1, Seaport 1.6 basic orders, Uniswap v3 pool math, and Solady).
- `website/`: Public Vocs documentation site (isolated from Rust/Lean builds).
- `skills/tarn/`: Reusable skill package for authoring and auditing Tarn contracts.

## Everyday Commands

Always bound parallelism on laptops:

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
```

- `make build`: build release Rust workspace (`target/release/tarn`)
- `make test`: run Rust unit tests
- `make lean`: build `Tarn`, the ordered witness generator, and `Test`
- `make check`: full opcode parity + rules + test + example suite
- `make check-smoke`: strict project end-to-end smoke suite
- `cd website && bun install && bunx tsc --noEmit && bun run build`: build docs site

## Non-Negotiable Safety Rules

- Never add `sorry`, `axiom`, `native_decide`, or `Classical.choice` to `formal/Tarn/` compilation proofs (`Verified.bytecode` must stay on `[propext, Quot.sound]`).
- `src/project/pins.rs` pins **105 files** across two semantic reading tiers plus supply-chain integrity pins:
  - **Tier 1 Core Compiler Semantics (`Semantic`, 13 files / 1,863 LOC)**: `formal/Tarn/{Lang,Plain,Tx/Tree,Machine,Core}.lean` and `formal/Tarn/Tx/{Run,ImageDef,Actions,Precompiles,Calls,Query,External,Bundle}.lean` (scanned by `source::library`).
  - **Tier 2 Optional Spec & Standard Library (`Optional` + `Plain`, 12 files / 908 LOC)**: `formal/Tarn/{Bn254,Surface/Return}.lean` and `formal/Tarn/Tx/{Answers,Claims,Ghost,Signed}.lean` (`Optional`, 6 files / 407 LOC, scanned by `source::library`), plus `formal/Tarn/Tx/{Field,Place,Std}.lean` and `formal/Tarn/Tx/Std/{Ownable,ReentrancyGuard,SafeERC20}.lean` (`Plain`, 6 files / 501 LOC, scanned with strict project rules prohibiting instances and attributes).
  - **Supply-Chain Integrity Pins (outside semantic TCB)**: 2 `Proved` files (`Check.lean`, `Proof/WordBounds.lean`, 1,050 LOC, scanned by `source::library`) and 78 `HashOnly` files (frontend macros, elaborators, and proof production).
  - Report every edit to Tier 1, Tier 2, or `Check.lean` as a change to what is trusted or checked.
- Keep `website/` completely isolated from `make check` (no Node/Bun dependency in compiler builds).
