import Adder.Gen
import Algebra.Plain
import Algebra.Both

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "plain" :: rest => Adder.Gen.main Algebra.plain "Algebra.plain" ["Algebra.Plain"] rest
  | "both" :: rest => Adder.Gen.main Algebra.both.kernel "Algebra.both.kernel" ["Algebra.Both"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: plain, both"
    return 1
