/- Export a constructor's graph, lay it out with the command in the arguments
   for a runtime of the given length and emit its certificate. -/
import Main
import Tarn.Tx.Generate
open scoped Tarn.Tx.DAG

def main (args : List String) : IO Unit := do
  let size :: cmd :: args := args
    | throw (IO.userError "expected the runtime length and the optimizer command")
  let some image := size.toNat? | throw (IO.userError "invalid runtime length")
  IO.FS.withFile "../out/Prologue.graph" .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try Tarn.exportGraph _root_.@CREATE@.ap finally discard <| IO.setStdout out
  let code ← (← IO.Process.spawn { cmd, args := args.toArray }).wait
  unless code == 0 do throw (IO.userError s!"the optimizer exited with {code}")
  Tarn.Tx.DAG.emitEntry "Prologue" "Prologue" _root_.@CREATE@.read image "@NAMESPACE@"
