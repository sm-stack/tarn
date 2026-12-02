import Adder.Gen
import Poseidon2.Source

def main (args : List String) : IO UInt32 :=
  Adder.Gen.main Poseidon2.permute "Poseidon2.permute" ["Poseidon2.Source"] args
