import Statements
set_option Elab.async false
set_option maxRecDepth 16000

#print axioms dispatch.stdCore
#print axioms Tarn.Tx.DAG.segmented
#print axioms Verified.bytecode
#print axioms Created.bytecode

open Lean Elab Command

-- Replay only the closed Boolean comparison in each checked theorem.
-- Keep IO, elaboration, imports and noise from Lake's log cache outside.
private def measureKernel (name : Name) : CommandElabM Nat := do
  let env ← getEnv
  let some info := env.find? name | throwError "missing {name}"
  let some (_,lhs,rhs) := info.type.eq? | throwError "expected an equality for {name}"
  let start ← IO.monoNanosNow
  let before ← IO.getNumHeartbeats
  let .ok true := Lean.Kernel.isDefEq env {} lhs rhs | throwError "kernel rejected {name}"
  let used := (← IO.getNumHeartbeats) - before
  let ns := (← IO.monoNanosNow) - start
  logInfo m!"{name}  {used} raw heartbeats  {ns / 1000} μs"
  return used

run_cmd do
  for n in [``Verified.upperCheck, ``Verified.blocksFollow, ``Verified.program.at0Check, ``Verified.initTokenCheck,
      ``Verified.totalSupplyCheck, ``Verified.balanceOfCheck, ``Verified.allowanceCheck,
      ``Verified.transferCheck, ``Verified.approveCheck, ``Verified.transferFromCheck,
      ``Verified.infiniteCheck, ``Verified.finiteCheck, ``Verified.nameCheck, ``Verified.symbolCheck,
      ``Verified.decimalsCheck,
      ``Created.upperCheck, ``Created.checked] do
    discard <| measureKernel n
