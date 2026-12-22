/-
STATEMENTS for the straight-line test kernels. They are tests: each was
written to take a path of the optimizer or a rule of the checker, and none
is meant to be used.

`mix_bytecode`, `sixteen_bytecode`, `sixteen_loop_bytecode` and
`wide_bytecode` state ordinary Lean functions. To read them takes the
functions (`Straight/Mix.lean`, `Straight/Sixteen.lean`,
`Straight/Wide.lean`), the arithmetic they are
written with (`formal/Tarn/Plain.lean`, and `P` in `Lang.lean`),
`List.foldl`, and `Machine.lean` with `Call` and `W`: nothing of the kernel
language.

`sixteenBuild_bytecode` states a kernel written with `Build`
(`sixteenBuild` in `Straight/Sixteen.lean`): to read it takes `IR.lean`
(and `Lang.lean`, what a kernel means) and `Machine.lean`.

The checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

`Machine.lean` reads with `Tx/Tree.lean`. Each `_stock` theorem is what the
checker proves, on the machine of `Evm.lean`: a step of the proof, and
nothing to review.
-/
import Tarn.Proof.Machine
import Straight.Mix
import Straight.MixArtifact
import Straight.Sixteen
import Straight.SixteenArtifact
import Straight.SixteenLoopArtifact
import Straight.SixteenBuildArtifact
import Straight.Wide
import Straight.WideArtifact

open Tarn
open Tx (TxCall Own)

namespace Straight

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `IR.lean`). -/

example : mix.kernel.modulus = P := rfl
example : sixteen.kernel.modulus = P := rfl
example : wide.kernel.modulus = P := rfl

/-! The one written with `Build` is too long for the elaborator to unfold:
    the same `rfl`, checked by Lean's kernel alone (`kernel_rfl`). -/

kernel_rfl sixteenBuild_modulus : (compile sixteenBuild).modulus = P

/-- The bytes compiled from `mix`. They keep ten of the sixteen constants
    on the stack and six in memory, after the four words returned. -/
def mixCode : List Nat := MixArtifact.code

theorem mix_stock (cd : Call) :
    Returns cd mixCode (mix (cd 4) (cd 36) (cd 68) (cd 100)) := by
  have h : Returns cd mixCode (mix.kernel.denote cd) := MixArtifact.returns cd
  rwa [mix.denote] at h

/-- On every calldata the code returns the four numbers `mix` gives for
    the four argument words. -/
theorem mix_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own mixCode (EVM.ended own (.returns (mix (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100)))) :=
  (EVM.runs_of_stock (by decide +kernel) mix_stock cd own :)

/-- info: 'Straight.mix_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mix_bytecode

/-- The straight-line build of `sixteen`. -/
def sixteenCode : List Nat := SixteenArtifact.code

/-- The build that runs the sixteen rounds as a loop over a table of
    their constants. -/
def sixteenLoopCode : List Nat := SixteenLoopArtifact.code

theorem sixteen_stock (cd : Call) :
    Returns cd sixteenCode (sixteen (cd 4) (cd 36)) := by
  have h : Returns cd sixteenCode (sixteen.kernel.denote cd) := SixteenArtifact.returns cd
  rwa [sixteen.denote] at h

/-- On every calldata the straight-line code returns the two numbers
    `sixteen` gives for the two argument words. -/
theorem sixteen_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sixteenCode (EVM.ended own (.returns (sixteen (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sixteen_stock cd own :)

theorem sixteen_loop_stock (cd : Call) :
    Returns cd sixteenLoopCode (sixteen (cd 4) (cd 36)) := by
  have h : Returns cd sixteenLoopCode (sixteen.kernel.denote cd) := SixteenLoopArtifact.returns cd
  rwa [sixteen.denote] at h

/-- The same for the loop build. -/
theorem sixteen_loop_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sixteenLoopCode (EVM.ended own (.returns (sixteen (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sixteen_loop_stock cd own :)

/-- info: 'Straight.sixteen_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sixteen_bytecode

/-- info: 'Straight.sixteen_loop_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sixteen_loop_bytecode

/-- The bytes compiled from `sixteenBuild`: those of `sixteenCode`. -/
def sixteenBuildCode : List Nat := SixteenBuildArtifact.code

theorem sixteenBuild_stock (cd : Call) :
    Returns cd sixteenBuildCode (denote sixteenBuild cd) :=
  SixteenBuildArtifact.returns cd

/-- On every calldata the code returns what `sixteenBuild` denotes. -/
theorem sixteenBuild_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sixteenBuildCode (EVM.ended own (.returns (denote sixteenBuild cd.toCall))) :=
  (EVM.runs_of_stock (by decide +kernel) sixteenBuild_stock cd own :)

/-- info: 'Straight.sixteenBuild_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sixteenBuild_bytecode

/-- The bytes compiled from `wide`. They keep some of its words in
    memory, after the word returned. -/
noncomputable def wideCode : List Nat := WideArtifact.code

theorem wide_stock (cd : Call) :
    Returns cd wideCode (wide (cd 4) (cd 36)) := by
  have h : Returns cd wideCode (wide.kernel.denote cd) := WideArtifact.returns cd
  rwa [wide.denote] at h

/-- On every calldata the code returns the number `wide` gives for the
    two argument words. -/
theorem wide_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own wideCode (EVM.ended own (.returns (wide (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) wide_stock cd own :)

/-- info: 'Straight.wide_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wide_bytecode

end Straight
