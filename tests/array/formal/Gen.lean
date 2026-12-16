import Adder.Gen.GenArr
import Arr.Functions
import Arr.Rom
import Arr.Nested
import Arr.Slices
import Arr.Workspace
import Arr.Scoped
import Arr.Precompiles
import Arr.Versions
import Arr.Resize

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  let imports := ["Arr.Functions"]
  match args with
  | "sort-unique" :: rest => Adder.Kernel.GenArr.main Arr.sortUnique.kernel "Arr.sortUnique.kernel" imports rest
  | "layer" :: rest => Adder.Kernel.GenArr.main Arr.layer.kernel "Arr.layer.kernel" imports rest
  | "batch-inv" :: rest => Adder.Kernel.GenArr.main Arr.batchInv.kernel "Arr.batchInv.kernel" imports rest
  | "run-max" :: rest => Adder.Kernel.GenArr.main Arr.runMax.kernel "Arr.runMax.kernel" imports rest
  | "pack-runs" :: rest => Adder.Kernel.GenArr.main Arr.packRuns.kernel "Arr.packRuns.kernel" imports rest
  | "window" :: rest => Adder.Kernel.GenArr.main Arr.window.kernel "Arr.window.kernel" imports rest
  | "tariff" :: rest => Adder.Kernel.GenArr.main Arr.tariff.kernel "Arr.tariff.kernel" ["Arr.Rom"] rest
  | "score" :: rest => Adder.Kernel.GenArr.main Arr.score.kernel "Arr.score.kernel" ["Arr.Rom"] rest
  | "distribute" :: rest => Adder.Kernel.GenArr.main Arr.distribute.kernel "Arr.distribute.kernel" ["Arr.Nested"] rest
  | "scan-rows" :: rest => Adder.Kernel.GenArr.main Arr.scanRows.kernel "Arr.scanRows.kernel" ["Arr.Nested"] rest
  | "two-pass" :: rest => Adder.Kernel.GenArr.main Arr.twoPass.kernel "Arr.twoPass.kernel" ["Arr.Nested"] rest
  | "digest" :: rest => Adder.Kernel.GenArr.main Arr.digest.kernel "Arr.digest.kernel" ["Arr.Slices"] rest
  | "tagged" :: rest => Adder.Kernel.GenArr.main Arr.tagged.kernel "Arr.tagged.kernel" ["Arr.Slices"] rest
  | "odd-totals" :: rest => Adder.Kernel.GenArr.main Arr.oddTotals.kernel "Arr.oddTotals.kernel" ["Arr.Workspace"] rest
  | "filter-pair" :: rest => Adder.Kernel.GenArr.main Arr.filterPair.kernel "Arr.filterPair.kernel" ["Arr.Workspace"] rest
  | "scaled" :: rest => Adder.Kernel.GenArr.main Arr.scaled.kernel "Arr.scaled.kernel" ["Arr.Scoped"] rest
  | "buckets" :: rest => Adder.Kernel.GenArr.main Arr.buckets.kernel "Arr.buckets.kernel" ["Arr.Scoped"] rest
  | "power" :: rest => Adder.Kernel.GenArr.main Arr.power.kernel "Arr.power.kernel" ["Arr.Precompiles"] rest
  | "sha" :: rest => Adder.Kernel.GenArr.main Arr.sha.kernel "Arr.sha.kernel" ["Arr.Precompiles"] rest
  | "compact" :: rest => Adder.Kernel.GenArr.main Arr.compact.kernel "Arr.compact.kernel" ["Arr.Resize"] rest
  | "shrink" :: rest => Adder.Kernel.GenArr.main Arr.shrink.kernel "Arr.shrink.kernel" ["Arr.Versions"] rest
  | "snapshot" :: rest => Adder.Kernel.GenArr.main Arr.snapshot.kernel "Arr.snapshot.kernel" ["Arr.Versions"] rest
  | "forkBuffer" :: rest => Adder.Kernel.GenArr.main Arr.forkBuffer.kernel "Arr.forkBuffer.kernel" ["Arr.Versions"] rest
  | _ => do
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | pack-runs | window | tariff | score | distribute | scan-rows | digest | tagged | filter-pair | odd-totals | scaled | buckets | power | sha | shrink | snapshot | compact | forkBuffer, then the generator's arguments"
    return 1
