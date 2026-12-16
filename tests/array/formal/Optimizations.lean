import Adder.Surface.Export
import Adder.Gen.GenArr
import Adder.Proof.Rewrite
import Arr.Optimizations

open Adder Adder.Kernel Adder.Kernel.Simplify

private def ctx (xs : List Adder.Kernel.Node) : Ctx := ⟨Gen.ofList xs,xs.length,.nil,0,[],[]⟩

-- The lookup needs both the right contents and the right upper bound.
private def lookupCtx (bits mask : Nat) := ctx [
  .alit [1,2], .word 0, .num mask, .op .and [1,2], .num bits,
  .num 1, .op .shl [5,3], .op .shr [6,4], .num 3, .op .and [7,8]]

example : packed (lookupCtx 9 1) 9 (.aget 0 3) = true := by decide +kernel
example : packed (lookupCtx 5 1) 9 (.aget 0 3) = false := by decide +kernel
example : packed (lookupCtx 9 3) 9 (.aget 0 3) = false := by decide +kernel

private def stores := ctx [.avar 0, .num 1, .word 0, .aset 0 1 2, .aset 3 2 1]
example : writer stores 1 32 3 = some 2 := by decide +kernel
example : writer stores 1 32 4 = none := by decide +kernel

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    Adder.exportArrays Arr.updates.kernel
    return 0
  GenArr.main Arr.updates.kernel "Arr.updates.kernel" ["Arr.Optimizations"] args
