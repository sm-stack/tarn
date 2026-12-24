import Tarn.Gen.GenArr
import Hashes.Pieces
import Hashes.Stretch

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "climb-by1" :: rest =>
    Tarn.Gen.main Hashes.climb.kernel "Hashes.climb.kernel" ["Hashes.Pieces"] rest (some "Hashes.climb.denote")
  | "climb-by4" :: rest =>
    Tarn.Gen.main Hashes.climb.by4.kernel "Hashes.climb.by4.kernel" ["Hashes.Pieces"] rest (some "Hashes.climb.by4.denote")
  | "climb-by8" :: rest =>
    Tarn.Gen.main Hashes.climb.by8.kernel "Hashes.climb.by8.kernel" ["Hashes.Pieces"] rest (some "Hashes.climb.by8.denote")
  | "climb8" :: rest => Tarn.Gen.main Hashes.climb8.kernel "Hashes.climb8.kernel" ["Hashes.Pieces"] rest
  | "chain3" :: rest => Tarn.Gen.main Hashes.chain3.kernel "Hashes.chain3.kernel" ["Hashes.Pieces"] rest
  | "leaf4-called" :: rest =>
    Tarn.Gen.main Hashes.leaf4.kernel "Hashes.leaf4.kernel" ["Hashes.Pieces"] rest (some "Hashes.leaf4.denote")
  | "leaf4-walk" :: rest =>
    Tarn.Gen.main Hashes.leaf4.placing.walk.kernel "Hashes.leaf4.placing.walk.kernel" ["Hashes.Pieces"] rest
      (some "Hashes.leaf4.placing.walk.denote")
  | "hops" :: rest =>
    Tarn.Gen.main Hashes.hops.upto.kernel "Hashes.hops.upto.kernel" ["Hashes.Pieces"] rest (some "Hashes.hops.upto.denote")
  | "stretch" :: rest => Tarn.Kernel.GenArr.main Hashes.stretch.kernel "Hashes.stretch.kernel" ["Hashes.Stretch"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: climb-by1, climb-by4, climb-by8, climb8, chain3, leaf4-called, leaf4-walk, hops, stretch"
    return 1
