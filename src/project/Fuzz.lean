import Export

-- Evaluate the original definition. A failed requirement must short-circuit
-- before any allocation or iteration that it guards.
open Lean Elab Command Tarn.Read in
run_cmd do
  let name ← liftTermElabM <| sourceEntry `@ENTRY@
  let (takesCall, n, kind) ← liftTermElabM <| signature name
  let cd := mkIdent `cd
  let args ← (Array.range n).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let call ← `($(mkIdent name) $args*)
  let body ← match kind with
    | .number => `(Tarn.Outcome.returns [$call])
    | .list => `(Tarn.Outcome.returns $call)
    | .outcome => pure call
    | .may => `(Tarn.Outcome.of $call)
-- @RAW_TYPE@
  let body ← if (Tarn.Prelude.returnSlots (Tarn.Prelude.routesFor (← getEnv) name)).isSome then
    `($(mkIdent (name ++ `response)) $cd)
  else match ← liftTermElabM <| rawReturn? `@ENTRY@ with
    | some n => `(Tarn.Kernel.RawReturn.result $(quote n) $body)
    | none => pure body
  elabCommand (← `(def $(mkIdent `tarnOracle) ($cd : Tarn.Call) : Tarn.Outcome := $body))

-- A line is the value sent, then the bytes of the call's data. A
-- precompile has no meaning here: one the source asks for fails, and
-- `dbgTrace` says so on a line before the result of its call (`#eval`
-- keeps a trace in order with what `IO` prints). The runner takes the
-- result of such a call for no oracle.
#eval do
  for line in (← IO.FS.lines "fuzz.inputs") do
    let numbers := (line.splitOn " ").filterMap String.toNat?
    let data := (numbers.drop 1).toArray
    -- The answer hangs on the input, or the trace would be said once.
    let cd : Tarn.Call := {data := fun i => data[i]?.getD 0, size := data.size, value := numbers.headD 0,
                            chain := {hash := Tarn.ABI.keccak256,
                                      precompile := fun _ input => dbgTrace "tarn-pre" fun _ =>
                                        if input.length > 1000000000 then some [] else none}}
    let (status, bytes) := match tarnOracle cd with
      | .returns ws => ("return", ws.flatMap Tarn.wordBytes)
      | .raw bs => ("return", bs)
      | .reverts bs => ("revert", bs)
    IO.println s!"oracle {status} {String.intercalate " " (bytes.map toString)}"
