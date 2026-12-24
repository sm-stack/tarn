# Airbender verification record

This run used Lean 4.36.0 and two threads per Lean process. Times are
wall seconds on a shared laptop. The final Lake build used cached
dependencies and previously compiled modules.

| Command | Seconds |
| --- | ---: |
| `tarn check` | 5.020 |
| `tarn test` | 38.734 |
| `tarn build --no-verify --strict-trials -j 2 --opt-jobs 2` | 737.857 |
| `tarn build --proof-only -j 2` | 381.842 |
| `tarn audit -j 2` | 327.601 |
| `tarn test --profile` | 0.048 |
| `forge test -j 2 -vv` | 1.293 |
| `lake build` | 12.823 |
| `lake env leanchecker Bridge` | 27.375 |

All 33 optimization trials, 153 proof modules, two tamper checks and
54 Forge tests passed. See the [audited runtimes](../README.md) and the
[scope of the component bridge](README.md).

## All 30 local theorems

| Module | Theorems |
| --- | --- |
| [Arithmetic](Arithmetic.lean) | `reduce_eq`, `mul_eq`, `mul_lt`, `add_exact` (private), `sub_exact` (private), `interpolate_eq`, `eqFactor_eq`, `constant_eq`, `eval_eq` |
| [Batch](Batch.lean) | `coefficient_eq`, `accumulator_eq`, `handoff_combine`, `handoff_error`, `handoff_holds` |
| [Bridge](Bridge.lean) | `entry_eq`, `bytecode_with_arklib_batch` |
| [Factored](Factored.lean) | `eqFactor_weight`, `sumcheck_round` |
| [Handoff](Handoff.lean) | `loop_eq`, `handoff_loop`, `bind_pure` (private), `handoff_eq` |
| [Prime](Prime.lean) | `cast_squares` (private), `prime` |
| [Round](Round.lean) | `constant_coeff`, `round_check`, `round_eval` |
| [Scalar](Scalar.lean) | `scalar_fold`, `scalar_security`, `eqKernel_eq` |

## Lean output

The following `#print axioms` reports include the generated compilation
theorem and referenced upstream results. For private declarations the
commands were appended to temporary copies of their defining modules,
which accounts for Lean's `_stdin` prefix.

```text
'AirBridge.reduce_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.mul_lt' does not depend on any axioms
'AirBridge.interpolate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.eqFactor_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.constant_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.accumulator_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.handoff_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.handoff_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.handoff_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.bytecode_with_arklib_batch' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.eqFactor_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.sumcheck_round' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.loop_eq' depends on axioms: [propext, Quot.sound]
'AirBridge.handoff_loop' depends on axioms: [propext]
'AirBridge.handoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.constant_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.round_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.round_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.scalar_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.scalar_security' depends on axioms: [propext, Classical.choice, Quot.sound]
'AirBridge.eqKernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Verified.bytecode' depends on axioms: [propext, Quot.sound]
'Whir.FoldingRound.scalar_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Whir.FoldingRound.scalar_claimSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Whir.FoldingRound.scalar_mcaBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Whir.LinearClaim.holds_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Whir.LinearClaim.error_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sumcheck.Summand.checkedSumcheck_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sumcheck.Summand.zeroCheck_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.AirBridge.cast_squares' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.AirBridge.add_exact' depends on axioms: [propext]
'_private._stdin.0.AirBridge.sub_exact' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.AirBridge.bind_pure' does not depend on any axioms
```
