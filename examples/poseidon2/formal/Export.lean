import Adder.Export
import Poseidon2.Sponge

/-- `lake env lean --run Export.lean` prints the graph of `hashUpTo5` with
    the permutation called; with the argument `placed`, with it written
    out where it is called. -/
def main (args : List String) : IO Unit :=
  match args with
  | ["placed"] => Adder.exportGraph Poseidon2.hashUpTo5.placed.kernel
  | _ => Adder.exportGraph Poseidon2.hashUpTo5.kernel
