import Api
import Tarn.Tx.Generate
open scoped Tarn.Tx.DAG

def main (args : List String) : IO Unit := do
  let [name, mode] := args | throw (IO.userError "expected entry and mode")
  let (ap, entry) ← match name with
    | "Api" => pure (dispatch.ap, dispatch.read)
    | "Context" => pure (contextEntry.ap, contextEntry.read)
    | "Metadata" => pure (metadata.ap, metadata.read)
    | _ => throw (IO.userError "unknown entry")
  if mode == "graph" then Tarn.exportGraph ap
  else Tarn.Tx.DAG.emitEntry name name entry
