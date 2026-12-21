import Ordered
import Tarn.Tx.Build

open Tarn.Tx.DAG

def main := emitFixtures
  [{name := "Sweep", program := sweep, turn := some bump},
   {name := "SelectAmount", program := selectAmount},
   {name := "Ticker", program := ticker, buffer := some false},
   {name := "Mirror", program := mirror, buffer := some true}]
