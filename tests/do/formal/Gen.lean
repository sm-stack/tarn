import Adder.Gen.Gen
import Do.Pow
import Do.Sum
import Do.For
import Do.Stop
import Do.Scalar

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "forks" :: rest => Adder.Gen.main Scalar.forksKernel "Scalar.forksKernel" ["Do.Scalar"] rest
  | "stop" :: rest => Adder.Gen.main Scalar.stopKernel "Scalar.stopKernel" ["Do.Scalar"] rest
  | "pow" :: rest =>
    Adder.Gen.main Do.powChecked.kernel "Do.powChecked.kernel" ["Do.Pow"] rest (some "Do.powChecked.outcome")
  | "sum-checked-by1" :: rest =>
    Adder.Gen.main Do.sumChecked.kernel "Do.sumChecked.kernel" ["Do.Sum"] rest (some "Do.sumChecked.outcome")
  | "sum-checked-by4" :: rest =>
    Adder.Gen.main Do.sumChecked.by4.kernel "Do.sumChecked.by4.kernel" ["Do.Sum"] rest
      (some "Do.sumChecked.by4.outcome")
  | "verify" :: rest =>
    Adder.Gen.main Do.verify.kernel "Do.verify.kernel" ["Do.For"] rest (some "Do.verify.outcome")
  | "verify-at" :: rest =>
    Adder.Gen.main Do.verifyAt.kernel "Do.verifyAt.kernel" ["Do.For"] rest (some "Do.verifyAt.outcome")
  | "rounds" :: rest =>
    Adder.Gen.main Do.rounds.kernel "Do.rounds.kernel" ["Do.For"] rest (some "Do.rounds.outcome")
  | "sum-until" :: rest =>
    Adder.Gen.main Do.sumUntil.kernel "Do.sumUntil.kernel" ["Do.Stop"] rest (some "Do.sumUntil.outcome")
  | "first-over" :: rest =>
    Adder.Gen.main Do.firstOver.kernel "Do.firstOver.kernel" ["Do.Stop"] rest (some "Do.firstOver.outcome")
  | "mix-until" :: rest =>
    Adder.Gen.main Do.mixUntil.kernel "Do.mixUntil.kernel" ["Do.Stop"] rest (some "Do.mixUntil.outcome")
  | "largest" :: rest =>
    Adder.Gen.main Do.largest.kernel "Do.largest.kernel" ["Do.Stop"] rest (some "Do.largest.outcome")
  | "sum-odd" :: rest =>
    Adder.Gen.main Do.sumOdd.kernel "Do.sumOdd.kernel" ["Do.Stop"] rest (some "Do.sumOdd.outcome")
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: forks, stop, pow, sum-checked-by1, sum-checked-by4, verify, verify-at, rounds, sum-until,\n      first-over, mix-until, largest, sum-odd"
    return 1
