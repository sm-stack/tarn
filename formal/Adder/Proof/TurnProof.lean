/- Elaboration support for very large generated continuation proofs. -/
import Lean.Elab.SyntheticMVars
import Lean.Meta.Closure

namespace Adder.Kernel.GenArr
open Lean Elab Term Meta

-- The generated term can have thousands of nested binders. Avoid retaining
-- the editor's info tree for every intermediate local context.
elab "adder_run% " t:term:max : term <= expected =>
  withEnableInfoTree false <| elabTermAndSynthesize t expected

-- Check a loop's continuation separately, abstracting its dependencies.
-- Expand local lets when closing the proof so the auxiliary theorem does
-- not depend on the whole sequence of preceding intermediate states.
elab "adder_turn% " t:term:max : term <= expected => do
  let e ← elabTermAndSynthesize t expected
  let ty ← instantiateMVars (← inferType e)
  unless ← isProp ty do throwError "expected a proof of the turn"
  mkAuxTheorem ty e (zetaDelta := true) (cache := false)

end Adder.Kernel.GenArr
