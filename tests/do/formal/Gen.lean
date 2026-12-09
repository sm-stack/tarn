import Adder.Gen
import Do.Pow
import Do.Sum

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pow" :: rest =>
    Adder.Gen.main Do.powChecked.kernel "Do.powChecked.kernel" ["Do.Pow"] rest (some "Do.powChecked.outcome")
  | "sum-checked-by1" :: rest =>
    Adder.Gen.main Do.sumChecked.kernel "Do.sumChecked.kernel" ["Do.Sum"] rest (some "Do.sumChecked.outcome")
  | "sum-checked-by4" :: rest =>
    Adder.Gen.main Do.sumChecked.by4.kernel "Do.sumChecked.by4.kernel" ["Do.Sum"] rest
      (some "Do.sumChecked.by4.outcome")
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: pow, sum-checked-by1, sum-checked-by4"
    return 1
