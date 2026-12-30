/- Prints each attribute, the first token of each command and every token that
   Lean, Std and the library have, those of every namespace included. A test
   holds the source scan to the list. -/
import Lean
import Std
import Tarn.Tx.Dispatch
import Tarn.Tx.Timer
import Tarn.Tx.Spec.Pure
open Lean

run_cmd Elab.Command.liftCoreM do
  let spaces := (← getEnv).constants.fold (fun (s : NameSet) n _ => s.insert n.getPrefix) {}
  for n in spaces.toList do activateScoped n
  let parsers := (Parser.parserExtension.getState (← getEnv)).categories
  let first (category : Name) := ((parsers.find? category).map
    (·.tables.leadingTable.toList.map (·.1))).getD []
  for n in (← attributeMapRef.get).toList.map (·.1) ++ first `attr do
    IO.println s!"attribute {n.toString (escape := false)}"
  for n in first `command do IO.println s!"command {n.toString (escape := false)}"
  for t in (Parser.getTokenTable (← getEnv)).values do IO.println s!"token {t}"
