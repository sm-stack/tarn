/- Time a synchronous Lean command including elaboration and checking.
   Imports and any proofs using the command are outside the interval. -/
import Lean.Elab.Command

open Lean Elab Command

elab "#measure_tx " label:ident " in " cmd:command : command => do
  let start ← IO.monoNanosNow
  let initial ← IO.getNumHeartbeats
  elabCommand cmd
  let used := (← IO.getNumHeartbeats) - initial
  let ns := (← IO.monoNanosNow) - start
  logInfo m!"{label.getId}  {used / 1000} heartbeats ({used} raw)  {ns / 1000} μs"
