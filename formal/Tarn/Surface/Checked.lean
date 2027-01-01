/- Surface syntax for checked arithmetic and reverts. -/
import Tarn.Surface.CheckedDef
import Tarn.Surface.PreludeSpec
import Lean

namespace Tarn.Surface

scoped macro "revert! " err:term : doElem => `(doElem| throw $err)
scoped macro "require! " flag:term ", " err:term : doElem =>
  `(doElem| if !($flag : Bool) then revert! $err)
scoped macro "require! " flag:term : doElem => `(doElem| require! $flag, [])
scoped macro "requireErr! " flag:term ", " err:term : doElem =>
  `(doElem| require! $flag, $err)

scoped macro "evmPanic! " code:term : doElem =>
  `(doElem| revert! (panicPayload $code))

/-- Check the logical element count before reading from the view's calldata. -/
def _root_.Tarn.CallArray.get {α β : Type} [CallArray.Reader α β]
    (xs : CallArray α) (i : Nat) : Pure β := Pure.withCall do
  if i < xs.len then return xs.getUnchecked i
  else evmPanic! 0x32

-- Materialize static strings before the reader visits the contract.

open Lean in
scoped macro "revertString! " msg:str : doElem =>
  `(doElem| revert! $(quote (stringPayload msg.getString)))

open Lean in
private partial def liftArithmetic (t : Term) : MacroM Term := do
  match t with
  | `(($x)) => liftArithmetic x
  | `($x + $y) => `((← Checked.lift (Checked.Arithmetic.add $(← liftArithmetic x) $(← liftArithmetic y))))
  | `($x - $y) => `((← Checked.lift (Checked.Arithmetic.sub $(← liftArithmetic x) $(← liftArithmetic y))))
  | `($x * $y) => `((← Checked.lift (Checked.Arithmetic.mul $(← liftArithmetic x) $(← liftArithmetic y))))
  | `($x / $y) => `((← Checked.lift (Checked.Arithmetic.div $(← liftArithmetic x) $(← liftArithmetic y))))
  | `($x % $y) => `((← Checked.lift (Checked.Arithmetic.mod $(← liftArithmetic x) $(← liftArithmetic y))))
  | `(- $x) => `((← Checked.lift (Checked.Arithmetic.sub 0 $(← liftArithmetic x))))
  | _ => pure t

/-- Lift arithmetic nodes in evaluation order, propagating the first panic. -/
scoped macro "checked! " e:term:0 : term => do
  let lifted ← liftArithmetic e
  `(do return $lifted)

scoped macro "unchecked " "do " body:doSeq : term => `(open scoped Tarn.Surface.Unchecked in do $body)

end Tarn.Surface
