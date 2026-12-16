/- Elaboration support for generated proofs. Keep independent of the
   generator so that changing proof emission leaves prior parts reusable. -/
import Lean.Elab.SyntheticMVars
import Adder.Proof.ArrLoop
import Adder.Proof.HeapRegion

namespace Adder.Kernel.GenArr

-- Solve a step's postponed goals before abstracting it over the enclosing
-- continuations. Otherwise every binder can revisit all the later goals.
syntax (name := adderStep) "adder_step% " term:max : term
open Lean.Elab.Term in
@[term_elab adderStep] def elabAdderStep : Lean.Elab.Term.TermElab :=
  fun stx expected => Lean.Elab.Term.elabTermAndSynthesize stx[1] expected

-- The stub checks lengths before its state argument. Project the word
-- list from the proved entry so those goals have no metavariables.
abbrev frameArgs {μ : Nat} {cd : Call} {L : Loops} {env : Env} {st : St}
    {stack : (Nat → Nat) × (Nat → List Nat)} {g : List Node} {s m}
    (_ : AState μ cd L (fenv env st stack) g s m) : List Nat := st.words

end Adder.Kernel.GenArr
