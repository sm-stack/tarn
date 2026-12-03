import Adder.Gen
import Poseidon.T3
import Poseidon.T4

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "t3" :: rest => Adder.Gen.main Poseidon.poseidonT3.kernel "Poseidon.poseidonT3.kernel" ["Poseidon.T3"] rest
  | "t4" :: rest => Adder.Gen.main Poseidon.poseidonT4.kernel "Poseidon.poseidonT4.kernel" ["Poseidon.T4"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: t3, t4"
    return 1
