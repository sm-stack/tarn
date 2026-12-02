import Adder.Gen
import Math.MulDiv
import Math.Words

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "muldiv" :: rest => Adder.Gen.main Math.mulDiv "Math.mulDiv" ["Math.MulDiv"] rest
  | "words" :: rest => Adder.Gen.main Math.words "Math.words" ["Math.Words"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: muldiv, words"
    return 1
