import Adder.Export
import Sphincs.Pieces

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["climb"] => Adder.exportGraph Sphincs.climb.kernel
  | ["climb8"] => Adder.exportGraph Sphincs.climb8.kernel
  | ["chain"] => Adder.exportGraph Sphincs.chain.kernel
  | ["chain3"] => Adder.exportGraph Sphincs.chain3.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: climb, climb8, chain, chain3"
    return 1
  return 0
