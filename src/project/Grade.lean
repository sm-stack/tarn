import Main
import Tarn

open Lean in
run_cmd do
  let env ← getEnv
  let name := "@ENTRY@".toName
  let table := (Tarn.Tx.External.tables.getState env).any (·.1 == name)
  let raw := (env.find? name).any (·.type.isAppOf ``Tarn.Tx.Tx)
  IO.println s!"Tarn grade {if table then "ordered" else if raw then "raw" else "pure"}"
