import Adder.Gen
import BabyJubJub.Source

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "key" :: rest =>
    Adder.Gen.main BabyJubJub.isValidPublicKey "BabyJubJub.isValidPublicKey" ["BabyJubJub.Source"] rest
  | "key-early" :: rest =>
    Adder.Gen.main BabyJubJub.isValidPublicKeyEarly "BabyJubJub.isValidPublicKeyEarly" ["BabyJubJub.Source"] rest
  | "key-require" :: rest =>
    Adder.Gen.main BabyJubJub.requireValidPublicKey "BabyJubJub.requireValidPublicKey" ["BabyJubJub.Source"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: key, key-early, key-require"
    return 1
