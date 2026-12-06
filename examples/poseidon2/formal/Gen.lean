import Adder.Gen
import Poseidon2.Sponge

/-- The generator for `hashUpTo5`, the permutation called. -/
def main (args : List String) : IO UInt32 :=
  Adder.Gen.main Poseidon2.hashUpTo5.kernel "Poseidon2.hashUpTo5.kernel" ["Poseidon2.Sponge"] args
