# Stage c-12b — Split optimizer parity

All four workloads used less execution gas and fewer runtime bytes with the
same number of satellites. The largest change was in the counted-loop fixture,
which saved 546 gas across its two cases (9.3%). Build and verification times
varied in both directions.

## Measurements

Each cell shows the release binary at `b1ad764` → c-12b. Gas is the sum of
revm execution gas across the manifest tests. Runtime size includes Main and
all satellites. Deployment is measured separately. Times are wall seconds.

| Fixture | Execution gas | Runtime B | Satellites | Build s | Verify s |
| --- | ---: | ---: | ---: | ---: | ---: |
| c10/bundle | 4,352 → 4,344 | 340 → 339 | 1 → 1 | 8.62 → 5.52 | 6.49 → 6.37 |
| c10/multi | 3,909 → 3,816 | 547 → 521 | 1 → 1 | 4.48 → 4.66 | 7.79 → 8.03 |
| c10/consumer | 3,568 → 3,506 | 418 → 397 | 1 → 1 | 2.57 → 4.73 | 6.25 → 7.98 |
| c12b | 5,888 → 5,342 | 589 → 575 | 1 → 1 | 8.85 → 7.61 | 9.58 → 8.86 |

| Fixture | Main B | Satellite B | CREATE2 deployment gas | Fresh audit s |
| --- | ---: | ---: | ---: | ---: |
| c10/bundle | 205 → 204 | 135 → 135 | 135,085 → 134,885 | 90.81 → 96.62 |
| c10/multi | 277 → 251 | 270 → 270 | 176,605 → 171,399 | 93.46 → 95.77 |
| c10/consumer | 183 → 162 | 235 → 235 | 150,739 → 146,525 | 95.02 → 98.11 |
| c12b | 233 → 219 | 356 → 356 | 185,045 → 182,239 | 93.33 → 92.37 |

Both binaries used the same sources and manifests, including the new c12b
fixture. The original consumer proof cap of 200 allowed the optimized baseline
to stay in one contract (250 B, 637 gas). Both columns use **170** to force a
split. Keep this change in mind when comparing with older consumer results.

The c12b module limit is 425 B with at most two contracts. On success,
`advance` runs 16 times. The baseline put `rounds` in Main as a separate frame.
The winner inlined `rounds@advance` and unrolled its four turns. Success cost
fell from 5,821 to 5,285 gas. The local `checkedStep` guard rejects zero before
the loop, reducing revert cost from 67 to 57 gas. Only the successful case
guided optimization. Both versions made one remote call to `finish` on success
and zero on revert. These measurements demonstrate a local frame saving in a
split program. They do not demonstrate remote revert propagation or a removed
satellite call.

## Search and proof boundaries

- The bounded object remains available for fallback. The optimizer competes
  layouts for the original export, the winning inline placement when different,
  and an optional joint placement. Each export keeps its own frame IDs and
  rewrite evidence. The existing layout key removes duplicates. Workers run
  under `--opt-jobs` and results are compared in submission order.
- The trials combine pinning, hot frames, lane and modular rewrites, cascade,
  array forwarding where applicable, and stack schedules up to beam 6 and
  5 moves. Tuning is per bundle with frame specialization. Each candidate is
  partitioned and linked as a unit. The runs tried nine distinct layouts for
  bundle, six each for multi and consumer, and nine per placement for c12b.
- Counted-loop candidates use the smallest free space across their linked
  owners, including replicas, subject to the configured module limit and
  EIP-170. The rewrite ceiling is 768 nodes at six estimated bytes per node
  (4,608 B). Up to eight distinct bodies compete in disjoint batches of at
  most three IDs per backend invocation. Each batch takes its tightest budget.
  The bundle trial used 4,608 B. The c12b trials used 156 B before inlining
  and 173 B after it. Actual linked size and proof weight still gate admission.
- Caller-specific trials can re-export a small local guard with an empty
  revert payload or a helper with one counted loop of 2–32 turns. The planner
  bounds copies by 96 nodes and 512 B per pair and tries at most two such
  pairs individually. Terminating turns stay out of loop expansion. The
  split graph keeps reverting frames local. The reader rejected a separately
  framed guard during fixture development, so the fixture uses an ordinary
  local helper. A unit test covers guarded frame eligibility.
- Cut estimates include 100 gas per warm STATICCALL and a 2,500 surcharge
  per first target access per transaction, argument and result serialization,
  memory expansion, array copies and dispatcher comparisons. A two-call
  scalar test matches the estimated overhead against revm. Memory reuse and
  variable copy sizes are estimates for general graphs. Sampled cuts compete
  on measured gas with a deployment estimate for code deposit, CREATE2 and
  the constructor's EXTCODEHASH check. Sharing and replication use the same
  ranking. Constructor checks are charged only at deployment.
- Split object trials enable IR checking. Before publishing, the optimizer
  runs full GenBundle generation in a temporary directory. If a speculative
  winner fails, the next candidate competes with the bounded fallback still
  available. Kernel verification and fresh replay remain separate checks.

## Reproduction and checks

Build each release binary with `make build`. Use the c-12b fixture files for
both binaries. From `c10/bundle`, `c10/multi`, `c10/consumer` and `c12b` under [tests/fixtures](../../tests/fixtures/), run the
following with the corresponding binary on PATH.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
/usr/bin/time -p adder build --verify-ir -j 2 --opt-jobs 2
adder profile
adder test
/usr/bin/time -p adder verify -j 2
/usr/bin/time -p adder audit -j 2
```

These are single runs with shared Lean dependencies, differing cache states
and some overlapping work. They do not establish a build speedup. All eight
runs passed their revm tests, verification and audit. Each audit checked the
satellite pin, matched the runtime to `Verified.code`, replayed all modules
with `--fresh`, reported only `[propext, Quot.sound]`, passed both tamper checks
and reported a clean source scan.

The release tests passed for the library (230) and binary (64). Nine focused
integration tests covered nested satellites, replication, array transforms,
private scratch, deployment and failure traces, and reuse of satellite proofs.
The new deployment test covers all four winners, rejects missing or incorrect
satellite code, accepts the pinned deployment and compares c12b manifests
with one and four optimizer workers. The fast consumer build also split and
verified at the revised cap.

The protected diffs are empty for `Lang.lean`, `Plain.lean` and `Evm.lean`
against `55f6ba9`, and for `Check.lean` and `build.rs` against `df6ec75`.
