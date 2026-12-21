/- All graph nodes come from the same Ap as the source equation. -/
import Main
import Tarn.Tx.Generate

open Tarn.Tx.DAG

def main (args : List String) : IO Unit := do
  match args with
  | ["transfer"] => Tarn.exportGraph transfer.ap
  | ["effects"] => Tarn.exportGraph effects.ap
  | ["spend"] => Tarn.exportGraph spend.ap
  | ["cert"] => do
    emitEntry "transfer" "Single" transfer.read
    emitEntry "effects" "Effects" effects.read
    emitEntry "spend" "Spend" spend.read
  | _ => throw (IO.userError "expected transfer, effects, spend or no argument")
