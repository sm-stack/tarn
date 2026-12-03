import Adder.Gen
import Algebra.Plain

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "plain" :: rest => Adder.Gen.main Algebra.plain "Algebra.plain" ["Algebra.Plain"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: plain"
    return 1
