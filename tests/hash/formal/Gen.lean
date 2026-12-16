import Adder.Gen.Gen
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
  | "leaf4-called" :: rest =>
    Adder.Gen.main Hashes.leaf4.kernel "Hashes.leaf4.kernel" ["Hashes.Pieces"] rest (some "Hashes.leaf4.denote")
  | "leaf4-walk" :: rest =>
    Adder.Gen.main Hashes.leaf4.placing.walk.kernel "Hashes.leaf4.placing.walk.kernel" ["Hashes.Pieces"] rest
      (some "Hashes.leaf4.placing.walk.denote")
  | "hops" :: rest =>
    Adder.Gen.main Hashes.hops.upto.kernel "Hashes.hops.upto.kernel" ["Hashes.Pieces"] rest (some "Hashes.hops.upto.denote")
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: climb-by1, climb-by4, climb-by8, climb8, chain3, leaf4-called, leaf4-walk, hops"
    return 1
