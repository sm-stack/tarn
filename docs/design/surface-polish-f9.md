# Stage f-9 · Surface readability and benchmark migration

The three projects now live in [benchmarks](../../benchmarks/). Line counts include comments and blank lines. Gas is direct revm execution on the same fixtures as [f-8](readability-gaps-f8.md). The f-8 figures come from that report.

| Project | Main.lean lines, f-8 → f-9 | Fixture | f-8 gas | f-9 gas | Runtime bytes | Checks |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| [Broadcaster](../../benchmarks/broadcaster/src/Main.lean) | 163 → 164 | mainnet-slot-2 | 212,122 | 209,840 | 3,762 | 45 revm cases and 45 Lean replays passed |
| [Falcon-512](../../benchmarks/falcon512/src/Main.lean) | 223 → 122 | KAT 16 | 831,083 | 831,083 | 4,678 | 100 KATs, 5,000 differential cases and four Lean replays passed |
| [leanSPHINCS](../../benchmarks/lean-sphincs/src/Main.lean) | 112 → 103 | key0_0 | 72,463 | Deferred | Deferred | `adder check` passed in 38.07 s |

Broadcaster saves 2,282 gas. Falcon's [Tables.lean](../../benchmarks/falcon512/src/Tables.lean) holds the other 101 lines, keeping its combined source at 223 lines.

The leanSPHINCS release build stopped during source export. The release build, 696 differential cases, gas measurement, verification and fresh audit are deferred until after the s-4 merge. Source export alone exceeded the 30-second budget for a quick build.

## What changed

`View α` supplies one call to the computation and propagates reverts. The ABI infers Broadcaster's signature from `@[external]`. Existing `[CallCtx]` and `May` contracts still work. Falcon and leanSPHINCS keep their custom input formats. Pure SPHINCS helpers take the call explicitly and use `digest` with the same typed packing rules as `keccak`.

| f-8 | f-9 |
| --- | --- |
| `let accountKey := keccakPacked [(account.val,12,20)]` | `let accountKey ← keccak account` |
| `let digest := keccakPacked [(seed,0,32), (counter,24,8)]` | `let digest ← keccak (seed, Bytes8.counter counter)` |
| `(z >>> 112 <<< 112) == root` | `(high18 z).padded == root` |

The SPHINCS path uses `foldRange`. The forest and WOTS+ hashes consume `mapRange` arrays of 18-byte prefixes. Shared helpers are listed under `[build].frames` in each applicable manifest. None of the three contracts unwraps words with `.val`, opens the old operator scope, or uses `Id.run do`, `[CallCtx]` or `@[plain_fn]`.

## Verification and regression checks

Broadcaster and Falcon-512 each passed one `adder verify -j 2` followed by one `adder audit -j 2`. Both reported only `[propext, Quot.sound]`, passed two tamper checks and completed `leanchecker --fresh AuditReplay`. The proofs cover the generated runtime against the Lean entry. Gas figures are measurements on the named fixtures.

`lake build` passed all 97 jobs. `make build`, 228 Rust library tests, and the project tests for manifest frames and migrated paths passed. Lean tests cover word operators, mixed-width packing, slice reads, both forms of range combinator and ABI inference.

The diff is empty for `Lang.lean`, `Plain.lean` and `Evm.lean` against `55f6ba9` and for `Check.lean` and `build.rs` against `df6ec75`.
