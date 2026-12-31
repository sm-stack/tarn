/- `tx_segments` over three modules: First schedules checks and Second checks a bin, and this
   file states the claim as Statements does. What an earlier module has is
   compared, so a theorem of another statement, or another entry, code or cut
   under a name, is refused. `make check` runs this file. -/
import Second
import Wrong

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let jobs := (Tarn.Tx.DAG.Resume.jobs.getState env).filter fun j => j.space == `Verified
  let some first := (Tarn.Tx.DAG.Resume.partition 10 jobs)[0]? | throwError "missing first bin"
  unless !first.isEmpty && jobs.size > first.size do throwError "expected multiple bins"
  for job in jobs do
    let name := job.space ++ job.name
    if first.any (·.name == job.name) then
      unless env.contains name && env.getModuleIdxFor? name == env.getModuleIdx? `Second do
        throwError "missing sibling proof {name}"
    else if env.contains name then throwError "unexpected sibling proof {name}"
  if env.contains `Verified.bytecode then throwError "the claim is there"

namespace Verified
set_option tarn.parts 6 in
tx_segments dispatch code witness cuts states

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bytecode

/-- error: this module has stated Verified.bytecode already -/
#guard_msgs in tx_segments dispatch code witness cuts states
end Verified

/-- Whether the claim is stated in the namespace `n` without an error, over
    what a module imported has there. -/
def accepted (n : Name) : CommandElabM Bool := do
  let saved ← get
  modify fun s => {s with messages := {}}
  withNamespace n do
    try elabCommand (← `(set_option tarn.parts 6 in tx_segments $(mkIdent `dispatch) $(mkIdent `Verified.code)
      $(mkIdent `Verified.witness) $(mkIdent `Verified.cuts) $(mkIdent `Verified.states)))
    catch e => logException e
  let s ← get
  set saved
  let claim := n ++ `bytecode
  return !s.messages.hasErrors && s.env.contains claim && !(← liftCoreM do setEnv s.env; collectAxioms claim).contains ``sorryAx

run_cmd
  unless (← getEnv).contains `Wrong.Cut.tidyAt0 do throwError "no cut"
  -- The same name with the value that belongs there passes.
  unless ← accepted `Right do throwError "Right is refused"
  for n in [`Statement,`Entry,`Code,`Claim,`Cut] do
    if ← accepted (`Wrong ++ n) then throwError "Wrong.{n} is accepted"
