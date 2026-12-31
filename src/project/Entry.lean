import Main
import Tarn

open Lean in
run_cmd do
  let env ← getEnv
  let name := "@ENTRY@".toName
  let valid ← Elab.Command.liftTermElabM do
    let some info := env.find? name | return false
    Meta.isDefEq info.type (mkConst ``Tarn.Tx.External.Entry)
  unless valid do
    throwError "expected a contract or a raw Tx entry at {name}"
  let table := (Tarn.Tx.External.tables.getState env).any (·.1 == name)
  IO.println s!"Tarn entry {if table then "table" else "raw"}"
