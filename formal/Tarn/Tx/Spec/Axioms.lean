/- Check the dependencies of every public theorem written in this module.
   This is a build check. The external auditor walks the proofs independently. -/
import Lean

namespace Tarn.Tx.Spec
open Lean Elab Command

/-- Exclude implementation details and declarations generated for inductives. -/
def publicTheorem (env : Environment) (n : Name) : Bool :=
  !isPrivateName n && !n.isInternalDetail && !n.hasMacroScopes &&
  !(n.getString! == "eq_def" && env.contains n.getPrefix) && !(env.getProjectionFnInfo? n).isSome && !isAuxRecursor env n && !isNoConfusion env n &&
  (env.find? n).any (· matches .thmInfo _)

/-- List the allowed dependencies and the complete public surface of this file. -/
elab "axioms_within " "[" allowed:ident,* "]" " for " names:ident+ : command => do
  let env ← getEnv
  let allowed ← allowed.getElems.mapM (fun n => liftCoreM <| realizeGlobalConstNoOverloadWithInfo n)
  let mut seen : NameSet := {}
  for id in names do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    unless (env.find? n).any (· matches .thmInfo _) do throwErrorAt id "{n} is not a theorem"
    if seen.contains n then throwErrorAt id "duplicate theorem {n}"
    seen := seen.insert n
    for a in ← collectAxioms n do
      unless allowed.contains a do throwErrorAt id "{n} depends on {a}, outside the allowed set"
  for (n,_) in env.constants.map₂.toList do
    if publicTheorem env n && !seen.contains n && !(← liftCoreM <| Meta.isEqnThm n) then
      throwError "missing public theorem {n} in axioms_within"

end Tarn.Tx.Spec
