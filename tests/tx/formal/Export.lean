/- All graph nodes come from the same Ap as the source equation. -/
import Main

open scoped Tarn.TxProto.IR

def main (args : List String) : IO Unit := do
  match args with
  | [] => Tarn.exportGraph dispatch.read
  | ["transfer"] => Tarn.exportGraph transfer.read
  | ["effects"] => Tarn.exportGraph effects.read
  | ["spend"] => Tarn.exportGraph spend.read
  | _ => throw (IO.userError "expected transfer, effects, spend or no argument")
