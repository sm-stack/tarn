import Tarn.Prelude
-- Negation must require an explicit opt-in outside checked syntax.
open Lean Elab Command in
run_cmd liftTermElabM do
  let ty ← Term.elabTerm (← `(Neg (Tarn.IntN 8))) none
  if (← Meta.synthInstance? ty).isSome then throwError "unexpected global wrapping negation"

open scoped Tarn.Surface.Unchecked

namespace Tarn.SignedTest
open Tarn.Surface

set_option maxRecDepth 4096

run_cmd do
  for n in [1:33] do
    let bits := n * 8
    unless ABI.signedBits? s!"int{bits}" == some bits do throwError "bad ABI width {bits}"
  for name in ["int0", "int7", "int12", "int264", "int08", "uint128"] do
    unless (ABI.signedBits? name).isNone do throwError "unexpected signed type {name}"

error! Negative(int128 small, int256 large)

@[external] def signedPair (x : I128) (y : I256) : May (I128 × I256) := kernel_do
  if y < 0 then throw (Negative x y)
  return (x / 2, y >>> 1)

@[external] def smaller (x : I128) (y : I256) : I256 :=
  let a : I256 := ⟨x.val, x.bound⟩
  if a ≤ y then a else y

def lanes (a b : IntN 8) := (a % b, decide (a > b))
plain_kernel lanes

run_cmd do discard <| Prelude.exportContract `Tarn.SignedTest.router
plain_kernel router.entry

/-- info: 'Tarn.SignedTest.router.entry.specialized.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms router.entry.specialized.same

private def response (cd : Call) : Bool × List Nat :=
  match router.entry cd with
  | .ok words => (true, words)
  | .error bytes => (false, bytes)

private def input (selector : Nat) (args : List Nat) : Call :=
  let bytes := selectorBytes selector ++ args.flatMap wordBytes
  ⟨fun i => bytes[i]?.getD 0, bytes.length, 0, { hash := fun _ => 0 }⟩

example : response (input 0xe39bd805 [W-7,6]) = (true, [2,0,0,W-3,3]) := by decide +kernel
example : response (input 0xa5b1610b [W-7,W-6]) = (true, [1,0,0,W-7,0]) := by decide +kernel
example : response (input 0xa5b1610b [2^127,0]) = (false, []) := by decide +kernel
example : response (input 0xe39bd805 [W-2^127-1,0]) = (false, []) := by decide +kernel
example : response (input 0xe39bd805 [1,W-1]) = (false, (Negative 1 (-1))) := by decide +kernel

example : Prelude.checkedSigned (W-2^127) 128 = .ok (W-2^127) := rfl
example : Prelude.checkedSigned (2^127-1) 128 = .ok (2^127-1) := rfl
example : Prelude.checkedSigned (W-1) 256 = .ok (W-1) := rfl
example : Prelude.checkedSigned (W-128) 8 = .ok (W-128) := rfl
example : Prelude.checkedSigned 128 8 = .error [] := rfl
example : Prelude.checkedSigned (W-129) 8 = .error [] := rfl
example : (-(IntN.ofWord 128 : IntN 8)).val = W-128 := by decide +kernel
example : ((-7 : I256) % 3).val = W-1 := rfl
example : ((-7 : I128) >>> 1).val = W-4 := rfl
example : ((-128 : IntN 8) / -1).val = W-128 := by decide +kernel
example : ((127 : IntN 8) + 1).val = W-128 := by decide +kernel

/-- error: IntN width must be a multiple of 8 from 8 to 256 -/
#guard_msgs in
@[external] def bad (x : IntN 12) := x

end Tarn.SignedTest
