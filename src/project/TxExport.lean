import Main
import Tarn.Tx.Generate
open scoped Tarn.Tx.DAG

def main (args : List String) : IO Unit := do
  if args.isEmpty then Tarn.exportGraph _root_.@ENTRY@.ap
  else Tarn.Tx.DAG.emitEntry "Witness" "Witness" _root_.@ENTRY@.read
