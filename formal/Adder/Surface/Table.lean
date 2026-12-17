/- Compute word tables at elaboration. Only the literal enters the contract. -/
import Lean

namespace Adder.Surface
open Lean Elab Command

theorem table_lt (xs : Array Nat) (bound : Nat)
    (h : xs.all (fun x => decide (x < bound)) = true) :
    ∀ i, i < xs.size → xs[i]! < bound := by
  intro i hi
  rw [getElem!_pos xs i hi]
  exact of_decide_eq_true (Array.all_eq_true.mp h i hi)

/-- Evaluate a closed, safe expression once. The declaration itself is a
    literal array. The kernel checks the generator against that literal. -/
scoped elab "table! " name:ident ":" &"Array" &"Nat" ":=" value:term : command => do
  let xs ← liftTermElabM <| unsafe Term.evalTerm (Array Nat)
    (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) value
  unless xs.size < 2^32 && xs.all (· < 2^256) do
    throwErrorAt value "a literal array has fewer than 2^32 entries, each below 2^256"
  let words := xs.map (fun n => quote n : Nat → Term)
  elabCommand (← `(def $name : Array Nat := #[$words,*]))
  let eqName := mkIdentFrom name (name.getId.appendAfter "_eq")
  elabCommand (← `(theorem $eqName : $name = $value := by decide +kernel))
  let ltName := mkIdentFrom name (name.getId.appendAfter "_lt")
  let bound := quote (xs.foldl (fun m x => max m (x+1)) 0)
  elabCommand (← `(theorem $ltName : ∀ i, i < ($name).size → $name[i]! < $bound :=
    table_lt $name $bound (by decide +kernel)))

end Adder.Surface
