/- Export the entry's graph, lay it out with the command in the arguments
   and emit the certificate, all from one import of Main. -/
import Main
import Tarn.Tx.Generate
import Tarn.Tx.Segments
open scoped Tarn.Tx.DAG

def main (args : List String) : IO Unit := do
  let cmd :: args := args | throw (IO.userError "expected the optimizer command")
  IO.FS.withFile "../out/Witness.graph" .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try Tarn.exportGraph _root_.@ENTRY@.ap finally discard <| IO.setStdout out
  -- Initcode that the entry's creations run follows the code.
  let image := embedded_image% _root_.@ENTRY@
  let args := if image.isEmpty then args else args ++ ["--image",toString image.length]
  let digits (n : Nat) := String.ofList [Nat.digitChar (n / 16 % 16),Nat.digitChar (n % 16)]
  IO.FS.writeFile "../out/Embedded.hex" (String.join (image.map digits))
  -- The child prints the trace on this process's output.
  let code ← (← IO.Process.spawn { cmd, args := args.toArray }).wait
  unless code == 0 do throw (IO.userError s!"the optimizer exited with {code}")
  Tarn.Tx.DAG.emitEntry "Witness" "Witness" _root_.@ENTRY@.read image.length "@NAMESPACE@"
  -- The entry that `tx_segments` checks: `Tidying.find`'s, or what `fuse`
  -- leaves. tarn compares the number with the names in Statements. After it
  -- stands how many methods are asked for one after another.
  IO.println s!"arms {_root_.@ENTRY@.read.tidied.1.body.methods.length} {linear_methods% _root_.@ENTRY@}"
