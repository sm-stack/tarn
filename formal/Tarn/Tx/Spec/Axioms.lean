/- Check the dependencies of every public theorem written in this module.
   This is a build check. The external auditor walks the proofs independently. -/
import Lean

namespace Tarn.Tx.Spec
open Lean Elab Command

/-- Tactics emit nested lemmas under the declaration being elaborated.
    Authored declarations have their own source ranges, even with internal names. -/
private def nestedProof (env : Environment) (n : Name) : Bool :=
  n.isInternal && env.contains n.getPrefix &&
    (declRangeExt.find? (level := .server) env n).isNone &&
    (declRangeExt.find? (level := .exported) env n).isNone

/-- Only skip declarations Lean identifies as private or generated.
    Names like proof_1 are valid public claims. Keep Closure.publicClaims in sync. -/
def publicTheorem (env : Environment) (n : Name) : Bool :=
  !isPrivateName n && !nestedProof env n && !isAuxRecursor env n && !isNoConfusion env n &&
  (env.getProjectionFnInfo? n).isNone && !Meta.Match.isMatchEqnTheorem env n &&
  !(isReservedName env n && (Meta.declFromEqLikeName env n).isSome) &&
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
