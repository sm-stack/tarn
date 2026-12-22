/- Code that takes the initcode or the operator from another place than the
   source says. Each case replaces bytes of the checked artifact and is
   refused where the original passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified
open Deployer.Witness (witness cuts)

private def accepts (a : Arm) (bs : List Nat) (l : Layout := cuts) :=
  check dispatch.read.nodes witness l bs a.1 a.2 none

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (a : Arm) (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => accepts a code && !accepts a bs
  | none => false

/-- `make` is the end of the routing tree, outside every method. -/
private def makeArm : Arm := (dispatch.read.body,cut 0 [])

example : (patch code makeArm.2.pc [0xf5] [0xf5]).any (accepts makeArm) = true := by decide +kernel

/-! ### Where the initcode is

It has the 26 bytes after the code, and the operator the 32 after them. -/

theorem size : Child.code.length = 26 := by decide +kernel

/-- PUSH2 of a place in the initcode, and in the operator. -/
private def image (n : Nat) := 0x61 :: Tarn.bytesOf 2 (code.length + n)
private def operator (n : Nat) := image (26 + n)

theorem rejectImageOffset : refused makeArm (image 0 ++ [0x5f,0x39]) (image 1 ++ [0x5f,0x39]) = true := by
  decide +kernel
theorem rejectOperatorAsImage : refused makeArm (image 0 ++ [0x5f,0x39]) (operator 0 ++ [0x5f,0x39]) = true := by
  decide +kernel
theorem rejectLongImage : refused makeArm ([0x60,0x1a] ++ image 0) ([0x60,0x3a] ++ image 0) = true := by
  decide +kernel

/-! ### Where the operator is -/

theorem rejectImageAsOperator : refused operatorArm (operator 0) (image 0) = true := by decide +kernel
theorem rejectOperatorOffset : refused operatorArm (operator 0) (operator 1) = true := by decide +kernel
theorem rejectOperatorLength : refused operatorArm [0x60,0x20,0x61] [0x60,0x1f,0x61] = true := by decide +kernel
theorem rejectOperatorOfMake : refused makeArm (operator 0) (image 0) = true := by decide +kernel
theorem rejectOperatorOfOpen : refused setOpenArm (operator 0) (image 0) = true := by decide +kernel
/-- With another length for the initcode the word is somewhere else. -/
theorem rejectOtherImage : (accepts operatorArm code &&
    !accepts operatorArm code {cuts with image := 0} &&
    !accepts operatorArm code {cuts with image := cuts.image + 1}) = true := by decide +kernel

/-! ### Who may make a child -/

theorem rejectAnyone : refused makeArm [0x83,0x16] [0x83,0x17] = true := by decide +kernel
theorem rejectOpened : refused makeArm [0x60,0xa0,0x1c] [0x60,0xa1,0x1c] = true := by decide +kernel
theorem rejectBoth : refused makeArm [0x82,0x14,0x17] [0x82,0x14,0x16] = true := by decide +kernel
theorem rejectZero : refused makeArm [0x24,0x35,0x80,0x61] [0x24,0x35,0x59,0x61] = true := by decide +kernel
theorem rejectOpenByAnyone : refused setOpenArm [0x84,0x16,0x90,0x14] [0x80,0x16,0x90,0x14] = true := by decide +kernel

end Verified
