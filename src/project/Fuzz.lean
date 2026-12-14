import Export

-- Evaluate the original definition. A failed requirement must short-circuit
-- before any allocation or iteration that it guards.
open Lean Elab Command Adder.Read in
run_cmd do
  let name ← liftTermElabM <| sourceEntry `@ENTRY@
  let (takesCall, n, kind) ← liftTermElabM <| signature name
  let cd := mkIdent `cd
  let args ← (Array.range n).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let call ← `($(mkIdent name) $args*)
  let body ← match kind with
    | .number => `(Adder.Outcome.returns [$call])
    | .list => `(Adder.Outcome.returns $call)
    | .outcome => pure call
    | .may => `(Adder.Outcome.of $call)
  let body ← if (Adder.Prelude.returnSlots (← getEnv)).isSome then
    `($(mkIdent (name ++ `response)) $cd) else pure body
  elabCommand (← `(def $(mkIdent `adderOracle) ($cd : Adder.Call) : Adder.Outcome := $body))

#eval do
  for line in (← IO.FS.lines "fuzz.inputs") do
    let data := ((line.splitOn " ").filterMap String.toNat?).toArray
    let cd : Adder.Call := {data := fun i => data[i]?.getD 0, size := data.size, value := 0,
                            chain := {hash := Adder.ABI.keccak256}}
    let (status, bytes) := match adderOracle cd with
      | .returns ws => ("return", ws.flatMap Adder.wordBytes)
      | .raw bs => ("return", bs)
      | .reverts bs => ("revert", bs)
    IO.println s!"oracle {status} {String.intercalate " " (bytes.map toString)}"
