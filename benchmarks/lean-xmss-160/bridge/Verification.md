# leanXMSS-160 verification record

This run used Lean 4.36.0 and two threads per Lean process. Times are
wall seconds on a shared laptop. The final Lake build used cached
dependencies and previously compiled modules.

| Command | Seconds |
| --- | ---: |
| `tarn test` | 0.842 |
| `tarn build --no-verify -j 2 --opt-jobs 2` | 17.535 |
| `tarn test --profile` | 0.005 |
| `tarn build --proof-only -j 2` | 609.440 |
| `tarn audit -j 2 --checker both` | 921.828 |
| `forge test -j 2 -vv` | 0.319 |
| `lake build` | 493.18 |
| `lake env leanchecker --fresh Bridge` | 1112.46 |

Tarn accepted 9 of 11 optimization trials with two expected layout skips
and no internal errors. The profile reports 80 stride-16 switches.
All 67 proof modules and both tamper checks passed. The bridge's exported
graph and frame list matched the contract exports byte for byte.
The dual replay used Lean's fresh checker and leap-kernel, which checked
12,314 declaration groups. All 8,653 bytes matched `Verified.code`.

The runtime SHA-256 is
`fd5127abd44d341169d37439ea311185cd3d609d4727441f5ab1eeb67a2b891c`.
The audited theorem statement SHA-256 is
`77b92a89b71890826b02b8d43daa40bc96b99870f4d96fb367c601bd51dbde06`.
See the [runtime measurements and security assumptions](../README.md).

## All 85 local theorems

| Module | Theorems |
| --- | --- |
| [ABI](ABI.lean) | `scheme_verifier`, `revert_view` (private), `pass` (private), `decode`, `entry_equiv_upstream` |
| [Bridge](Bridge.lean) | `bytecode_equiv_upstream`, `bytecode_returns_one_implies_spec_true` |
| [Encoding](Encoding.lean) | `snoc`, `bound`, `be_succ`, `roundtrip`, `be_length`, `number_be`, `number_append`, `number_take`, `number_drop`, `be_inj` |
| [Entry](Entry.lean) | `digit_eq`, `word_lt`, `index_eq`, `index_lt`, `run_digits`, `chunks_ok`, `run_leaf`, `root_eq`, `climb_lt`, `accepts_equiv_upstream` |
| [Layout](Layout.lean) | `slice_length`, `slice_add`, `take_slice`, `drop_slice`, `flatten_slices`, `chunks_slice`, `zip_indices` |
| [Oracle](Oracle.lean) | `run_pure`, `run_bind`, `run_map`, `run_mapM`, `run_fold`, `absorb`, `run_hash`, `hash_length`, `concrete_forward` |
| [Packing](Packing.lean) | `word_be`, `data_slice`, `read_word`, `read_high`, `input_pair`, `input_high`, `input_node`, `input_nat`, `input_map`, `hash_input`, `hash_node`, `fold_eq`, `high_len`, `high_number`, `mask`, `opAdd`, `opMul`, `opSub`, `opShl`, `opShr`, `opAnd`, `opOr` |
| [Paths](Paths.lean) | `join`, `header_eq`, `zero_suffix`, `chain_suffix`, `tree_suffix`, `fold_high`, `bit_zero`, `run_th`, `complement_digit`, `endpoint_eq`, `leaf_eq`, `climb_eq` |
| [Sum](Sum.lean) | `digit_sum`, `and_step`, `mask_pair`, `lane_step`, `lane_bounds`, `horizontal`, `fast_sum`, `digitSum_eq` |

## Lean output

The following `#print axioms` reports include the generated compilation
theorem and referenced upstream results. For private declarations the
commands were appended to temporary copies of their defining modules,
which accounts for Lean's `_stdin` prefix.

```text
'Bridge.scheme_verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.entry_equiv_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.bytecode_equiv_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.bytecode_returns_one_implies_spec_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.snoc' depends on axioms: [propext, Quot.sound]
'Bridge.bound' depends on axioms: [propext, Quot.sound]
'Bridge.be_succ' depends on axioms: [propext, Quot.sound]
'Bridge.roundtrip' depends on axioms: [propext, Quot.sound]
'Bridge.be_length' depends on axioms: [propext, Quot.sound]
'Bridge.number_be' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.number_append' depends on axioms: [propext, Quot.sound]
'Bridge.number_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.number_drop' depends on axioms: [propext, Quot.sound]
'Bridge.be_inj' depends on axioms: [propext, Quot.sound]
'Bridge.digit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.word_lt' depends on axioms: [propext, Quot.sound]
'Bridge.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.index_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.run_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.chunks_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.run_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.root_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.climb_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.accepts_equiv_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.slice_length' depends on axioms: [propext]
'Bridge.slice_add' depends on axioms: [propext, Quot.sound]
'Bridge.take_slice' depends on axioms: [propext, Quot.sound]
'Bridge.drop_slice' depends on axioms: [propext, Quot.sound]
'Bridge.flatten_slices' depends on axioms: [propext, Quot.sound]
'Bridge.chunks_slice' depends on axioms: [propext, Quot.sound]
'Bridge.zip_indices' depends on axioms: [propext, Quot.sound]
'Bridge.run_pure' does not depend on any axioms
'Bridge.run_bind' depends on axioms: [propext, Quot.sound]
'Bridge.run_map' depends on axioms: [propext, Quot.sound]
'Bridge.run_mapM' depends on axioms: [propext, Quot.sound]
'Bridge.run_fold' depends on axioms: [propext, Quot.sound]
'Bridge.absorb' depends on axioms: [propext, Quot.sound]
'Bridge.run_hash' depends on axioms: [propext, Quot.sound]
'Bridge.hash_length' depends on axioms: [propext, Quot.sound]
'Bridge.concrete_forward' depends on axioms: [propext, Quot.sound]
'Bridge.word_be' depends on axioms: [propext, Quot.sound]
'Bridge.data_slice' depends on axioms: [propext, Quot.sound]
'Bridge.read_word' depends on axioms: [propext, Quot.sound]
'Bridge.read_high' depends on axioms: [propext, Quot.sound]
'Bridge.input_pair' depends on axioms: [propext]
'Bridge.input_high' depends on axioms: [propext]
'Bridge.input_node' depends on axioms: [propext]
'Bridge.input_nat' depends on axioms: [propext, Quot.sound]
'Bridge.input_map' depends on axioms: [propext, Quot.sound]
'Bridge.hash_input' depends on axioms: [propext, Quot.sound]
'Bridge.hash_node' depends on axioms: [propext, Quot.sound]
'Bridge.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.high_len' depends on axioms: [propext, Quot.sound]
'Bridge.high_number' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.opAdd' does not depend on any axioms
'Bridge.opMul' does not depend on any axioms
'Bridge.opSub' does not depend on any axioms
'Bridge.opShl' does not depend on any axioms
'Bridge.opShr' does not depend on any axioms
'Bridge.opAnd' depends on axioms: [propext]
'Bridge.opOr' depends on axioms: [propext]
'Bridge.join' depends on axioms: [propext, Quot.sound]
'Bridge.header_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.zero_suffix' depends on axioms: [propext]
'Bridge.chain_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.tree_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.fold_high' depends on axioms: [propext]
'Bridge.bit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.run_th' depends on axioms: [propext, Quot.sound]
'Bridge.complement_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.endpoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.leaf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.climb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.digit_sum' depends on axioms: [propext, Quot.sound]
'Bridge.and_step' depends on axioms: [propext, Quot.sound]
'Bridge.mask_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.lane_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.lane_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.fast_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bridge.digitSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'leanXMSS.correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'leanXMSS.unforgeability' depends on axioms: [propext, Classical.choice, Quot.sound]
'leanXMSS.unforgeabilityMultiUser' depends on axioms: [propext, Classical.choice, Quot.sound]
'Verified.bytecode' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.Bridge.revert_view' does not depend on any axioms
'_private._stdin.0.Bridge.pass' depends on axioms: [propext]
```
