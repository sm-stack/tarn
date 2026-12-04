import Adder.Export
import Poseidon2.Source
import Poseidon2.Sponge
import Poseidon2.Plain

/-- `lake env lean --run Export.lean` prints the permutation's graph; with
    the argument `sponge`, that of `hashUpTo5`; and with `plain`, that of
    the permutation written as ordinary functions. -/
def main (args : List String) : IO Unit :=
  match args with
  | ["sponge"] => Adder.exportGraph Poseidon2.hashUpTo5
  | ["sponge-called"] => Adder.exportGraph Poseidon2.hashUpTo5Called
  | ["plain"] => Adder.exportGraph Poseidon2.permutePlain.kernel
  | _ => Adder.exportGraph Poseidon2.permute
