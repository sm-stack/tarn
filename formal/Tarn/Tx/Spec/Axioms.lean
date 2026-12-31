/- Check the dependencies of every public theorem written in this module.
   This is a build check. The external auditor walks the proofs independently. -/
import Lean

namespace Tarn.Tx.Spec
open Lean Elab Command

/-- An authored theorem can predate the definition that reserves its name.
    Check the source range before filtering equation and matcher helpers.
    Keep Closure.publicClaims in sync. -/
def publicTheorem (env : Environment) (n : Name) : Bool := Id.run do
  if isPrivateName n || !(env.find? n).any (· matches .thmInfo _) then return false
  -- A generated projection can carry the source range of its field.
  if isAuxRecursor env n || isNoConfusion env n || (env.getProjectionFnInfo? n).isSome then return false
  if (declRangeExt.find? (level := .exported) env n).isSome ||
      (declRangeExt.find? (level := .server) env n).isSome then return true
  if n.isInternal && env.contains n.getPrefix then return false
  if Meta.Match.isMatchEqnTheorem env n then return false
  if isReservedName env n && (Meta.declFromEqLikeName env n).isSome then return false
  -- Query the same equation table as Meta.isEqnThm in the supplied environment.
  return !(Meta.eqnsExt.getState env).mapInv.contains n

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
    if !seen.contains n && publicTheorem env n then
      throwError "missing public theorem {n} in axioms_within"

end Tarn.Tx.Spec
