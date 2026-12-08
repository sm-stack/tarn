import Adder.Gen
import Mimc.Sponge

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sponge" :: rest => Adder.Gen.main Mimc.mimcSponge.kernel "Mimc.mimcSponge.kernel" ["Mimc.Sponge"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: sponge"
    return 1
