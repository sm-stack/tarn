import Tarn.Surface.Read.Base

namespace Tarn.Read

open Lean Meta Elab Term Command

def coreView (d : ConstantInfo) : Bool :=
  d.type.getForallBody.isAppOf ``Surface.Pure &&
    d.value?.any fun v => v.getUsedConstants.any fun c =>
      c == ``Surface.StdDo.run || c.getPrefix == `Tarn.Core

def actionBody? (monad : Name) (e : Expr) : MetaM (Option Expr) := do
  let .const n [] := e.getAppFn | return none
  let some (.defnInfo info) := (← getEnv).find? n | return none
  unless info.type.getForallBody.isAppOf monad && info.type.getNumHeadForalls == e.getAppNumArgs do
    return none
  return some (info.value.beta e.getAppArgs)

end Tarn.Read
