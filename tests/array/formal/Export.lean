import Adder.Surface.Export
import Arr.Functions
import Arr.Rom
import Arr.Nested
import Arr.Slices
import Arr.Workspace
import Arr.Scoped
import Arr.Precompiles
import Arr.Versions
import Arr.Resize

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sort-unique"] => Adder.exportArrays Arr.sortUnique.kernel
  | ["layer"] => Adder.exportArrays Arr.layer.kernel
  | ["batch-inv"] => Adder.exportArrays Arr.batchInv.kernel
  | ["run-max"] => Adder.exportArrays Arr.runMax.kernel
  | ["pack-runs"] => Adder.exportArrays Arr.packRuns.kernel
  | ["window"] => Adder.exportArrays Arr.window.kernel
  | ["tariff"] => Adder.exportArrays Arr.tariff.kernel
  | ["score"] => Adder.exportArrays Arr.score.kernel
  | ["distribute"] => Adder.exportArrays Arr.distribute.kernel
  | ["scan-rows"] => Adder.exportArrays Arr.scanRows.kernel
  | ["two-pass"] => Adder.exportArrays Arr.twoPass.kernel
  | ["digest"] => Adder.exportArrays Arr.digest.kernel
  | ["tagged"] => Adder.exportArrays Arr.tagged.kernel
  | ["odd-totals"] => Adder.exportArrays Arr.oddTotals.kernel
  | ["filter-pair"] => Adder.exportArrays Arr.filterPair.kernel
  | ["scaled"] => Adder.exportArrays Arr.scaled.kernel
  | ["buckets"] => Adder.exportArrays Arr.buckets.kernel
  | ["power"] => Adder.exportArrays Arr.power.kernel
  | ["sha"] => Adder.exportArrays Arr.sha.kernel
  | ["compact"] => Adder.exportArrays Arr.compact.kernel
  | ["shrink"] => Adder.exportArrays Arr.shrink.kernel
  | ["snapshot"] => Adder.exportArrays Arr.snapshot.kernel
  | ["forkBuffer"] => Adder.exportArrays Arr.forkBuffer.kernel
  | _ =>
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | pack-runs | window | tariff | score | distribute | scan-rows | digest | tagged | filter-pair | odd-totals | scaled | buckets | power | sha | shrink | snapshot | compact | forkBuffer"
    return 1
  return 0
