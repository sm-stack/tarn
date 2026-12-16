import Adder.Surface.Export
import Hashes.Pieces

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["climb"] => Adder.exportGraph Hashes.climb.kernel
  | ["climb-by4"] => Adder.exportGraph Hashes.climb.by4.kernel
  | ["climb-by8"] => Adder.exportGraph Hashes.climb.by8.kernel
  | ["climb8"] => Adder.exportGraph Hashes.climb8.kernel
  | ["chain3"] => Adder.exportGraph Hashes.chain3.kernel
  | ["leaf4"] => Adder.exportGraph Hashes.leaf4.kernel
  | ["leaf4-walk"] => Adder.exportGraph Hashes.leaf4.placing.walk.kernel
  | ["hops"] => Adder.exportGraph Hashes.hops.upto.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: climb, climb-by4, climb-by8, climb8, chain3, leaf4, leaf4-walk, hops"
    return 1
  return 0
