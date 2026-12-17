import Adder.Surface.Export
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
  | ["forks"] => Adder.exportGraph Scalar.forksKernel
  | ["stop"] => Adder.exportGraph Scalar.stopKernel
  | ["pow"] => Adder.exportGraph Do.powChecked.kernel
  | ["sum-checked"] => Adder.exportGraph Do.sumChecked.kernel
  | ["sum-checked-by4"] => Adder.exportGraph Do.sumChecked.by4.kernel
  | ["verify"] => Adder.exportGraph Do.verify.kernel
  | ["verify-at"] => Adder.exportGraph Do.verifyAt.kernel
  | ["rounds"] => Adder.exportGraph Do.rounds.kernel
  | ["sum-until"] => Adder.exportGraph Do.sumUntil.kernel
  | ["first-over"] => Adder.exportGraph Do.firstOver.kernel
  | ["mix-until"] => Adder.exportGraph Do.mixUntil.kernel
  | ["largest"] => Adder.exportGraph Do.largest.kernel
  | ["sum-odd"] => Adder.exportGraph Do.sumOdd.kernel
  | ["as-written-verify"] => Adder.exportGraph Merkle.verify.kernel
  | ["as-written-verify-at"] => Adder.exportGraph Merkle.verifyAt.kernel
  | _ =>
    IO.eprintln "usage: forks | stop | pow | sum-checked | sum-checked-by4 | verify | verify-at | rounds | sum-until | first-over | mix-until | largest | sum-odd | as-written-verify |\n       as-written-verify-at"
    return 1
  return 0
