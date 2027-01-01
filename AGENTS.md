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
- `cargo test` or `make test-units` runs fast Rust tests without Lean or Forge.
- `make test` runs workspace tests including the CLI suites. `make test-project`
  runs just the project suite. Both enable `--features project-tests`.
- `make lean` builds `Tarn`, the ordered witness generator and `Test`
- `make check` — full opcode parity + rules + test + example suite
- `make check-smoke` — strict project end-to-end smoke suite
- `cd website && bun install && bunx tsc --noEmit && bun run build` — build docs site

## Non-Negotiable Safety Rules

- Never add `sorry`, `axiom`, `native_decide`, or `Classical.choice` to `formal/Tarn/` compilation proofs (`Verified.bytecode` must stay on `[propext, Quot.sound]`).
- `build.rs` and `tarn audit` share 115 SHA-256 pins. Paths below are relative to `formal/Tarn/`. Report every edit to either tier or the checker as a change to what is trusted. Report changes to integrity pins separately.
- **Tier 1: core compiler semantics** covers 12 files (1,641 lines) in `{Lang,Plain,Machine,Core}.lean` and `Tx/{Tree,Bundle,Run,Actions,Precompiles,ImageDef,Calls,Query}.lean`. Keep the import graph closed over these modules and implicit `Init`. No theorem or lemma declarations, tactic proofs or frontend extensions belong here.
- **Tier 2: typed surface, ABI, spec and library definitions** covers 22 files (2,065 lines) in `Bn254.lean`, `SolidityABI.lean`, `Surface/{Word,Types,CheckedDef,AbiRead,Dispatch,Return}.lean`, `Tx/{Typed,Encode,External,Signed,Answers,Claims,Ghost,Invariants,Field,Place,Std}.lean` and `Tx/Std/{Ownable,ReentrancyGuard,SafeERC20}.lean`. Imports stay within both tiers, the three bounds modules and implicit `Init`. No theorem, lemma or tactic proof is allowed except the caller-side binder default `:= by decide)`. The stricter `Plain` scan also applies to `SolidityABI`, `Surface/{Word,AbiRead}`, `Tx/{Encode,Field,Place,Std}` and the three standard modules.
- The four `Proved` pins are `Check.lean` and `Proof/{WordBounds,TypedBounds,TxBounds}.lean`. The 77 `HashOnly` pins include frontend code and proof production. Read all definitions the claim reaches, including those in integrity-only modules. See [the auditor roadmap](docs/tcb-guide.md).
- For Specs, list all public theorems in `axioms_within [propext, Quot.sound] for` or check each final theorem with `#guard_msgs` and `#print axioms`.
- Keep `website/` completely isolated from `make check` (no Node/Bun dependency in compiler builds).
