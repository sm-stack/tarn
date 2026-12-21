import ExtraProofs
import Lean.Elab.Command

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

-- Check the work per unit against the smallest instance. The allowance
-- covers changes in trie depth and layout. Wall time is informational.
private def series (names : List Name) : CommandElabM Unit := do
  let mut first := 0
  for name in names, i in [:names.length] do
    let raw ← measureKernel name
    if i == 0 then first := raw
    if raw == 0 || 4 * raw > 5 * (i+1) * first then
      throwError "unexpected kernel work per unit at {name}"

run_cmd do
  discard <| measureKernel ``Verified.checked
  series [``Share4.checked, ``Share8.checked, ``Share12.checked, ``Share16.checked]
  series [``Diamond2.checked, ``Diamond4.checked, ``Diamond6.checked, ``Diamond8.checked]
