# Tarn — Agent & Contributor Guide

This repository contains **Tarn**, a formally verified optimizing compiler from
Lean 4 to EVM bytecode with translation validation (`[propext, Quot.sound]`,
zero `sorry`, zero `native_decide`, zero `solc` in the TCB).

For full internal architecture, proof engineering rules, and optimization
conventions, read [CLAUDE.md](CLAUDE.md). For authoring Tarn smart contracts
and proving specs with `tarn_spec`, use the skill in
[skills/tarn/SKILL.md](skills/tarn/SKILL.md).

## Key Directories

- `formal/Tarn/` - Lean 4 checker, EVM/Core semantics, surface DSL (`tarn_do`), and `Tarn.Tx.Spec.Auto` (pinned to Lean 4.36.0 in `formal/lean-toolchain`).
- `src/` — Untrusted Rust optimizer, CLI (`tarn`), and proof witness emitter.
- `evmrun/` — Local revm execution & profiling runner.
- `benchmarks/`: 11 verified stateless benchmarks (Post-Quantum, ZK, DeFi, Storage Proof, ECDSA) and a stateful ERC-20.
- `website/` — Public Vocs documentation site (isolated from Rust/Lean builds).
- `skills/tarn/` — Reusable agent skill for Claude Code, OpenAI Codex, and open agents.

## Everyday Commands

Always bound parallelism on laptops:

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
```

- `make build` — build release Rust workspace (`target/release/tarn`)
- `make test` — run Rust unit tests
- `make lean` builds `Tarn`, the ordered witness generator and `Test`
- `make check` — full opcode parity + rules + test + example suite
- `make check-smoke` — strict project end-to-end smoke suite
- `cd website && bun install && bunx tsc --noEmit && bun run build` — build docs site

## Non-Negotiable Safety Rules

- Never add `sorry`, `axiom`, `native_decide`, or `Classical.choice` to `formal/Tarn/` compilation proofs (`Verified.bytecode` must stay on `[propext, Quot.sound]`).
- Treat `formal/Tarn/{Lang,Plain,Tx/Tree,Machine,Core,Check}.lean` as the pinned TCB/checker boundary: `build.rs` and `tarn audit` pin their SHA-256 digests.
- Stateful statements also read `formal/Tarn/Tx/{Actions,External,Calls,Answers,Run,ImageDef,Recover,Query,Signed,Claims,Ghost,Bundle}.lean`, which are pinned and scanned for prohibited tokens. Their lemmas are in `formal/Tarn/Tx/{Run,Answers,Ghost,Recover}Proof.lean` and `formal/Tarn/Tx/{Immutable,Constructor}.lean`, which have their hash alone. What a declared field, a place in the calldata and the standard modules do is in `formal/Tarn/Tx/{Field,Place,Std}.lean` and `formal/Tarn/Tx/Std/{Ownable,ReentrancyGuard,SafeERC20}.lean`, pinned and scanned as strictly as a project. Report every edit to these eighteen, as to the files above, as a change to what is trusted.
- Keep `website/` completely isolated from `make check` (no Node/Bun dependency in compiler builds).
