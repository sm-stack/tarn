/- A caller-owned table has no word slot. A table allocated inside a
   word procedure can be discharged before returning its results. -/
import Tarn
open Tarn.Surface Tarn.Surface.Pure
open scoped Tarn.Surface.WordOps

def foldWords (off : Nat) : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 4 (0 : Nat)
    for i in [0:4] do
      xs[i] := Tarn.Surface.loadWord (off + i * 32)
    return [xs[1] + xs[3]]

def folded : Tx (List Nat) := Tarn.Tx.View.toTx (liftM (foldWords 0))
plain_kernel folded
/-- info: 'folded.procedures.foldWords.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms folded.procedures.foldWords.link
/-- info: 'folded.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms folded.stdCore

-- One argument followed by more than one graph slice. The effects
-- belong to the open, the write and the return of the procedure.
namespace Tarn.Read
open Lean Meta Elab Tx

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
run_meta do
  let n := DAG.Obligation.visited + 2
  let nodes := .wvar 0 :: (List.range n).map Kernel.Node.num ++ (List.range 3).map fun i => .wvar (n+i+1)
  let raw : DAG.Entry := ⟨nodes,.built 0 1 (.put 0 33 (.done 33)) {} .close (.finish [0])⟩
  let out ← IO.ofExcept (DAG.Tidying.guess raw (arity := 1))
  declareBody `writeAndClose 1 raw out.entry out.tidy
  unless (← getEnv).contains `writeAndClose.tidyAt2 do
    throwError "expected a separate buffer obligation"

/-- info: 'writeAndClose.tidyBody' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms writeAndClose.tidyBody
end Tarn.Read
