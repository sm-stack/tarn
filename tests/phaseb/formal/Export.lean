import Fixtures
import Pipeline
open Tarn.Tx.DAG

def fixtures : List Fixture :=
  [{name := "Totals", program := totals, turn := some increment},
   {name := "Notify", program := notify},
   {name := "NameWords", program := nameWords, buffer := some false},
   {name := "EchoBytes", program := echoBytes, buffer := some true}] ++
  ([2,4,6,8].map fun k => {name := s!"Diamond{k}", program := diamonds k}) ++
  ([4,8,12,16].map fun d => {name := s!"Share{d}", program := sharing d})

def main (optimize : List String) : IO Unit := do
  emitFixtures fixtures ["graph"]
  Pipeline.run optimize
  Pipeline.keep "Kernels.lean" (emitFixtures fixtures [])
