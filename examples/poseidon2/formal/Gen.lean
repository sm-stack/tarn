import Adder.Gen
import Poseidon2.Source
import Poseidon2.Sponge
import Poseidon2.Plain

/-- The generator for the permutation; after the argument `sponge`, for
    `hashUpTo5`; and after `plain`, for the permutation written as ordinary
    functions. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sponge" :: rest => Adder.Gen.main Poseidon2.hashUpTo5 "Poseidon2.hashUpTo5" ["Poseidon2.Sponge"] rest
  | "sponge-called" :: rest =>
    Adder.Gen.main Poseidon2.hashUpTo5Called "Poseidon2.hashUpTo5Called" ["Poseidon2.Sponge"] rest
  | "plain" :: rest =>
    Adder.Gen.main Poseidon2.permutePlain.kernel "Poseidon2.permutePlain.kernel" ["Poseidon2.Plain"] rest
  | _ => Adder.Gen.main Poseidon2.permute "Poseidon2.permute" ["Poseidon2.Source"] args
