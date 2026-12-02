import Adder.Gen
import Poseidon2.Source
import Poseidon2.Sponge

/-- The generator for the permutation, and after the argument `sponge`, for `hashUpTo5`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sponge" :: rest => Adder.Gen.main Poseidon2.hashUpTo5 "Poseidon2.hashUpTo5" ["Poseidon2.Sponge"] rest
  | _ => Adder.Gen.main Poseidon2.permute "Poseidon2.permute" ["Poseidon2.Source"] args
