import Main

open scoped Tarn.TxProto.IR

def main (args : List String) : IO Unit := do
  match args with
  | [] => Tarn.exportGraph dispatch.read
  | ["layout"] => IO.print Ledger.layout
  | _ => throw (IO.userError "expected layout or no arguments")
