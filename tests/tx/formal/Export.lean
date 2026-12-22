/- All graph nodes come from the same Ap as the source equation. The
   arguments are the command that lays the graphs out. -/
import Main
import Tarn.Tx.Generate
import Pipeline

open Tarn.Tx.DAG Pipeline

/-- Each certificate is written for the namespace Verified. Give it its own. -/
private def install (name : String) : IO Unit := do
  let rename := fun
    | "namespace Verified" => s!"namespace {name}"
    | "end Verified" => s!"end {name}"
    | line => line
  let text ← IO.FS.readFile s!"../out/{name}.lean"
  writeChanged s!"{name}.lean" ("\n".intercalate ((text.splitOn "\n").map rename))

def main (optimize : List String) : IO Unit := do
  capture "../out/transfer.graph" (Tarn.exportGraph transfer.ap)
  capture "../out/effects.graph" (Tarn.exportGraph effects.ap)
  capture "../out/spend.graph" (Tarn.exportGraph spend.ap)
  run optimize
  emitEntry "transfer" "Single" transfer.read
  emitEntry "effects" "Effects" effects.read
  emitEntry "spend" "Spend" spend.read
  ["Single","Effects","Spend"].forM install
