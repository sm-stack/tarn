import Showcase
import Imperative
import Adder.Surface.Export

open Adder HighLevel
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

plain_kernel imperative
plain_kernel BabyScalar.compute

namespace Compare
open Adder.Prelude

def minimum (a b : Word) := if b < a then b else a
def manual (a b : Word) := choose (b < a) b a
def inputs (cd : Call) (a b : Word) :=
  keccak cd [if b < a then b else a, if b < a then a else b]

plain_kernel minimum
plain_kernel manual
plain_kernel inputs

end Compare

/-- Emit comparable kernels in one Lean invocation. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  let save (name : String) (write : IO Unit) : IO Unit := do
    let file ← IO.FS.Handle.mk (dir ++ "/" ++ name ++ ".graph") .write
    IO.withStdout (IO.FS.Stream.ofHandle file) write
  save "min" (exportGraph Compare.minimum.kernel)
  save "manual" (exportGraph Compare.manual.kernel)
  save "inputs" (exportGraph Compare.inputs.kernel)
  save "sum" (exportGraph uncheckedSum.by4.kernel)
  save "sum-checked" (exportGraph sumChecked.by4.kernel)
  save "pair" (exportGraph hashPair.kernel)
  save "verify" (exportGraph uncheckedVerify.by4.kernel)
  save "verify-checked" (exportGraph verifyChecked.by4.kernel)
  save "imperative" (exportArrays imperative.kernel)
  save "scalar" (exportArrays BabyScalar.compute.kernel)

open Lean in
run_cmd do
  for n in [``imperative.outcome, ``BabyScalar.compute.outcome, ``Compare.minimum.denote,
            ``Compare.manual.denote, ``Compare.inputs.denote] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"
