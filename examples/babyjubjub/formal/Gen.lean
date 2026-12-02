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
  -- The functions of `BabyJubJub.contract`, in its order.
  | "contract" :: rest =>
    Adder.Gen.contractMain
      [⟨0x3e99c395, BabyJubJub.isValidPublicKeyEarly, "BabyJubJub.isValidPublicKeyEarly"⟩,
        ⟨0xa91e37a2, BabyJubJub.requireValidPublicKey, "BabyJubJub.requireValidPublicKey"⟩]
      ["BabyJubJub.Source"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: key, key-early, key-require, contract"
    return 1
