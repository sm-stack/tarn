import Tarn.Surface.Export
import Arr.Functions
import Arr.Rom
import Arr.Nested
import Arr.Slices
import Arr.Workspace
import Arr.Scoped
import Arr.Precompiles
import Arr.Versions
import Arr.Resize
import Arr.Sized
import Arr.Leaf

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sort-unique"] => Tarn.exportArrays Arr.sortUnique.kernel
  | ["layer"] => Tarn.exportArrays Arr.layer.kernel
  | ["batch-inv"] => Tarn.exportArrays Arr.batchInv.kernel
  | ["run-max"] => Tarn.exportArrays Arr.runMax.kernel
  | ["pack-runs"] => Tarn.exportArrays Arr.packRuns.kernel
  | ["window"] => Tarn.exportArrays Arr.window.kernel
  | ["gates"] => Tarn.exportArrays Arr.gates.kernel
  | ["tariff"] => Tarn.exportArrays Arr.tariff.kernel
  | ["score"] => Tarn.exportArrays Arr.score.kernel
  | ["distribute"] => Tarn.exportArrays Arr.distribute.kernel
  | ["scan-rows"] => Tarn.exportArrays Arr.scanRows.kernel
  | ["two-pass"] => Tarn.exportArrays Arr.twoPass.kernel
  | ["digest"] => Tarn.exportArrays Arr.digest.kernel
  | ["tagged"] => Tarn.exportArrays Arr.tagged.kernel
  | ["odd-totals"] => Tarn.exportArrays Arr.oddTotals.kernel
  | ["filter-pair"] => Tarn.exportArrays Arr.filterPair.kernel
  | ["scaled"] => Tarn.exportArrays Arr.scaled.kernel
  | ["buckets"] => Tarn.exportArrays Arr.buckets.kernel
  | ["power"] => Tarn.exportArrays Arr.power.kernel
  | ["sha"] => Tarn.exportArrays Arr.sha.kernel
  | ["compact"] => Tarn.exportArrays Arr.compact.kernel
  | ["shrink"] => Tarn.exportArrays Arr.shrink.kernel
  | ["snapshot"] => Tarn.exportArrays Arr.snapshot.kernel
  | ["forkBuffer"] => Tarn.exportArrays Arr.forkBuffer.kernel
  | ["sized"] => Tarn.exportArrays Arr.sized.kernel
  | _ =>
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | pack-runs | window | tariff | score | gates | distribute | scan-rows | digest | tagged | filter-pair | odd-totals | scaled | buckets | power | sha | shrink | snapshot | compact | forkBuffer | sized"
    return 1
  return 0
