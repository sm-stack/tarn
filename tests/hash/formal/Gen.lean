import Adder.Gen
import Hashes.Pieces

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "climb-by1" :: rest =>
    Adder.Gen.main Hashes.climb.kernel "Hashes.climb.kernel" ["Hashes.Pieces"] rest (some "Hashes.climb.denote")
  | "climb-by4" :: rest =>
    Adder.Gen.main Hashes.climb.by4.kernel "Hashes.climb.by4.kernel" ["Hashes.Pieces"] rest (some "Hashes.climb.by4.denote")
  | "climb-by8" :: rest =>
    Adder.Gen.main Hashes.climb.by8.kernel "Hashes.climb.by8.kernel" ["Hashes.Pieces"] rest (some "Hashes.climb.by8.denote")
  | "climb8" :: rest => Adder.Gen.main Hashes.climb8.kernel "Hashes.climb8.kernel" ["Hashes.Pieces"] rest
  | "chain3" :: rest => Adder.Gen.main Hashes.chain3.kernel "Hashes.chain3.kernel" ["Hashes.Pieces"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: climb-by1, climb-by4, climb-by8, climb8, chain3"
    return 1
