import Adder.Gen
import Sphincs.Pieces
import Sphincs.Verify

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "climb-by1" :: rest =>
    Adder.Gen.main Sphincs.climb.kernel "Sphincs.climb.kernel" ["Sphincs.Pieces"] rest (some "Sphincs.climb.denote")
  | "climb-by4" :: rest =>
    Adder.Gen.main Sphincs.climb.by4.kernel "Sphincs.climb.by4.kernel" ["Sphincs.Pieces"] rest (some "Sphincs.climb.by4.denote")
  | "climb-by8" :: rest =>
    Adder.Gen.main Sphincs.climb.by8.kernel "Sphincs.climb.by8.kernel" ["Sphincs.Pieces"] rest (some "Sphincs.climb.by8.denote")
  | "climb8" :: rest => Adder.Gen.main Sphincs.climb8.kernel "Sphincs.climb8.kernel" ["Sphincs.Pieces"] rest
  | "chain" :: rest => Adder.Gen.main Sphincs.chain.kernel "Sphincs.chain.kernel" ["Sphincs.Pieces"] rest
  | "chain3" :: rest => Adder.Gen.main Sphincs.chain3.kernel "Sphincs.chain3.kernel" ["Sphincs.Pieces"] rest
  | "leaf" :: rest => Adder.Gen.main Sphincs.otsLeaf.kernel "Sphincs.otsLeaf.kernel" ["Sphincs.Pieces"] rest
  | "verify" :: rest => Adder.Gen.main Sphincs.verify.kernel "Sphincs.verify.kernel" ["Sphincs.Verify"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: climb, climb8, chain, chain3, leaf, verify"
    return 1
