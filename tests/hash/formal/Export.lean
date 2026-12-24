import Tarn.Surface.Export
import Hashes.Pieces
import Hashes.Stretch

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["climb"] => Tarn.exportGraph Hashes.climb.kernel
  | ["climb-by4"] => Tarn.exportGraph Hashes.climb.by4.kernel
  | ["climb-by8"] => Tarn.exportGraph Hashes.climb.by8.kernel
  | ["climb8"] => Tarn.exportGraph Hashes.climb8.kernel
  | ["chain3"] => Tarn.exportGraph Hashes.chain3.kernel
  | ["leaf4"] => Tarn.exportGraph Hashes.leaf4.kernel
  | ["leaf4-walk"] => Tarn.exportGraph Hashes.leaf4.placing.walk.kernel
  | ["hops"] => Tarn.exportGraph Hashes.hops.upto.kernel
  | ["stretch"] => Tarn.exportArrays Hashes.stretch.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: climb, climb-by4, climb-by8, climb8, chain3, leaf4, leaf4-walk, hops, stretch"
    return 1
  return 0
