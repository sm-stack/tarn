/- Compute word tables at elaboration. Only the literal enters the contract. -/
import Lean

namespace Adder.Surface
open Lean Elab Command

/-- Evaluate a closed, safe expression once. The declaration itself is a
    literal array, so no generator enters the kernel or the contract. -/
scoped elab "table! " name:ident ":" &"Array" &"Nat" ":=" value:term : command => do
  let xs ← liftTermElabM <| unsafe Term.evalTerm (Array Nat)
    (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) value
  unless xs.size < 2^32 && xs.all (· < 2^256) do
    throwErrorAt value "a literal array has fewer than 2^32 entries, each below 2^256"
  let words := xs.map (fun n => quote n : Nat → Term)
  elabCommand (← `(def $name : Array Nat := #[$words,*]))

end Adder.Surface
