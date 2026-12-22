/- Export the entries of Api, run the command in the arguments on them and
   join their certificates into one module. -/
import Api
import Tarn.Tx.Generate
import Pipeline
open Tarn.Tx.DAG Pipeline

def main (optimize : List String) : IO Unit := do
  capture "../out/Api.graph" (Tarn.exportGraph dispatch.ap)
  capture "../out/Context.graph" (Tarn.exportGraph contextEntry.ap)
  capture "../out/Metadata.graph" (Tarn.exportGraph metadata.ap)
  run optimize
  emitEntry "Api" "Api" dispatch.read
  emitEntry "Context" "Context" contextEntry.read
  emitEntry "Metadata" "Metadata" metadata.read
  let mut text ← IO.FS.readFile "../out/Api.lean"
  for name in ["Context","Metadata"] do
    let part ← IO.FS.readFile s!"../out/{name}.lean"
    let lines := (part.splitOn "\n").filter fun line => !line.startsWith "import "
    text := text ++ ("\n".intercalate lines).replace "Verified" name
  writeChanged "ApiWitness.lean" text
