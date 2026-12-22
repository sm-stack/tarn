import Ordered
import Tarn.Tx.Build
import Pipeline

open Tarn.Tx.DAG

def fixtures : List Fixture :=
  [{name := "Sweep", program := sweep, turn := some bump},
   {name := "SelectAmount", program := selectAmount},
   {name := "Ticker", program := ticker, buffer := some false},
   {name := "Mirror", program := mirror, buffer := some true}]

def main (optimize : List String) : IO Unit := do
  emitFixtures fixtures ["graph"]
  Pipeline.run optimize
  Pipeline.keep "Kernels.lean" (emitFixtures fixtures [])
