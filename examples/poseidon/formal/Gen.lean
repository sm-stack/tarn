import Adder.Gen
import Poseidon.T3

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "t3" :: rest => Adder.Gen.main Poseidon.poseidonT3.kernel "Poseidon.poseidonT3.kernel" ["Poseidon.T3"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: t3"
    return 1
