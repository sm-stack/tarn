/- Export the entry's graph, lay it out with the command in the arguments
   and emit the certificate, all from one import of Main. -/
import Main
import Tarn.Tx.Generate
open scoped Tarn.Tx.DAG

def main (args : List String) : IO Unit := do
  let cmd :: args := args | throw (IO.userError "expected the optimizer command")
  IO.FS.withFile "../out/Witness.graph" .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try Tarn.exportGraph _root_.@ENTRY@.ap finally discard <| IO.setStdout out
  -- The child prints the trace on this process's output.
  let code ← (← IO.Process.spawn { cmd, args := args.toArray }).wait
  unless code == 0 do throw (IO.userError s!"the optimizer exited with {code}")
  Tarn.Tx.DAG.emitEntry "Witness" "Witness" _root_.@ENTRY@.read
