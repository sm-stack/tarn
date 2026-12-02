import Adder.Export
import Poseidon2.Source
import Poseidon2.Sponge

/-- `lake env lean --run Export.lean` prints the permutation's graph, and
    with the argument `sponge`, that of `hashUpTo5`. -/
def main (args : List String) : IO Unit :=
  match args with
  | ["sponge"] => Adder.exportGraph Poseidon2.hashUpTo5
  | _ => Adder.exportGraph Poseidon2.permute
