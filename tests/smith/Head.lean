/- What stands before the generated methods: what they use of the ABI and of
   storage, and `Smith.lay`, which has the optimizer lay one method out and the
   checker follow the code. It says how that ended and goes on after a refusal.
   Any other error it calls broken, and the test fails.
   It proves nothing: `tarn build` does, for the cases that the ledger gives a
   peak of memory. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Generate
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface
set_option linter.all false

abi_struct! Pair { fst : U256, snd : U256 }
abi_struct! Items { of : Address, items : CallArray U256 }
error! Bad (n : U256)
storage! S { cell : U256, map : Mapping U256 U256 }

/-- As TxExport.lean does it for a project, in the order of the source and with
    no region: the graph, the layout and the witness, with the buffers higher
    where the optimizer asks for that. -/
def Smith.lay (name cmd : String) (body : Tx.DAG.Arms) (image : Nat) : IO Unit := do
  let out (x : String) := s!"../out/{name}.{x}"
  let rec go : Nat → List Nat → Tx.DAG.Entry → Graph → IO Unit
    | left,under,entry,graph => do
      let drawn ← IO.ofExcept (Tx.DAG.redraw entry graph under)
      IO.FS.withFile (out "graph") .write fun h => do
        let was ← IO.setStdout (.ofHandle h)
        try drawn.print finally discard <| IO.setStdout was
      let run ← IO.Process.output {cmd, args := #["lean",out "graph","../out",name,"--verify-ir","--runs","200","--byte-gas","1530","--fit","24576"]}
      if run.exitCode == 0 then return ← Tx.DAG.emitEntry name name entry image "Verified" "" under
      -- Exit code 1 is a layout less. With another one the optimizer crashed.
      unless run.exitCode == 1 do
        throw (.otherError run.exitCode s!"the optimizer exited with {run.exitCode}: {run.stderr}")
      let none_ := IO.userError "the optimizer exited with 1"
      let left+1 := left | throw none_
      unless ← System.FilePath.pathExists (out "under") do throw none_
      let some least := ((← IO.FS.readFile (out "under")).trimAscii.toString.splitOn " ").mapM (·.toNat?)
        | throw (.protocolError 1 "the room below the buffers is not read")
      IO.FS.removeFile (out "under")
      let next := least.zipIdx.map fun (at_,i) => max at_ (under.getD i 0)
      if next == under then throw none_
      go left next entry graph
  try
    let (entry,graph) ← IO.ofExcept (Tx.DAG.lowerMany body)
    go 4 [] entry graph
    IO.println "smith proves"
  catch
    | .userError why => IO.println s!"smith refused:{why}"
    | why => IO.println s!"smith broken:{why}"

