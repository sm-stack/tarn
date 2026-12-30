/- What stands before the generated methods: what they use of the ABI and of
   storage, and `Smith.lay`, which has the optimizer lay one method out and the
   checker follow the code. It says how that ended and goes on after a refusal.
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
    | 0,_,_,_ => throw (.userError "the buffers find no room")
    | left+1,under,entry,graph => do
      let drawn ← IO.ofExcept (Tx.DAG.redraw entry graph under)
      IO.FS.withFile (out "graph") .write fun h => do
        let was ← IO.setStdout (.ofHandle h)
        try drawn.print finally discard <| IO.setStdout was
      let run ← IO.Process.output {cmd, args := #["lean",out "graph","../out",name,"--verify-ir","--runs","200","--byte-gas","1530","--fit","24576"]}
      if run.exitCode == 0 then return ← Tx.DAG.emitEntry name name entry image "Verified" "" under
      unless run.exitCode == 1 && (← System.FilePath.pathExists (out "under")) do
        throw (.userError s!"the optimizer exited with {run.exitCode}: {run.stderr}")
      let some least := ((← IO.FS.readFile (out "under")).trimAscii.toString.splitOn " ").mapM (·.toNat?)
        | throw (.userError "the room below the buffers is not read")
      IO.FS.removeFile (out "under")
      go left (least.zipIdx.map fun (at_,i) => max at_ (under.getD i 0)) entry graph
  try
    let (entry,graph) ← IO.ofExcept (Tx.DAG.lowerMany body)
    go 4 [] entry graph
    IO.println "smith proves"
  catch why => IO.println s!"smith refused:{why}"

