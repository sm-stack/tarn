import Tarn.Surface.Export
import Do.Pow
import Do.Sum
import Do.For
import Do.Stop
import Do.Scalar

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph.
    `as-written-*` are the examples' kernels the loops with `for` are held
    to: read from `iterate` as it is written, not unrolled. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["forks"] => Tarn.exportGraph Scalar.forksKernel
  | ["stop"] => Tarn.exportGraph Scalar.stopKernel
  | ["pow"] => Tarn.exportGraph Do.powChecked.kernel
  | ["sum-checked"] => Tarn.exportGraph Do.sumChecked.kernel
  | ["sum-checked-by4"] => Tarn.exportGraph Do.sumChecked.by4.kernel
  | ["verify"] => Tarn.exportGraph Do.verify.kernel
  | ["verify-at"] => Tarn.exportGraph Do.verifyAt.kernel
  | ["rounds"] => Tarn.exportGraph Do.rounds.kernel
  | ["sum-until"] => Tarn.exportGraph Do.sumUntil.kernel
  | ["first-over"] => Tarn.exportGraph Do.firstOver.kernel
  | ["mix-until"] => Tarn.exportGraph Do.mixUntil.kernel
  | ["largest"] => Tarn.exportGraph Do.largest.kernel
  | ["sum-odd"] => Tarn.exportGraph Do.sumOdd.kernel
  | ["as-written-verify"] => Tarn.exportGraph Merkle.verify.kernel
  | ["as-written-verify-at"] => Tarn.exportGraph Merkle.verifyAt.kernel
  | _ =>
    IO.eprintln "usage: forks | stop | pow | sum-checked | sum-checked-by4 | verify | verify-at | rounds | sum-until | first-over | mix-until | largest | sum-odd | as-written-verify |\n       as-written-verify-at"
    return 1
  return 0
