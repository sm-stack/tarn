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

private def accepts (b : Block) (i : Info) (bs : List Nat) (l : Layout := cuts) :=
  blockHolds tidied.nodes witness l bs infos b i

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  match patch code i.entry.pc old new with
  | some bs => accepts b i code && !accepts b i bs
  | none => false

/-- `make` is the end of the routing tree, outside every method. -/
private def makeBlock : Block := ⟨tidied.body,.stop⟩
private def makeInfo : Info := {entry := cut 0 []}

example : (patch code makeInfo.entry.pc [0xf5] [0xf5]).any (accepts makeBlock makeInfo) = true := by decide +kernel

/-! ### Where the initcode is

It has the 26 bytes after the code, and the operator the 32 after them. -/

theorem size : Child.code.length = 26 := by decide +kernel

/-- PUSH2 of a place in the initcode, and in the operator. -/
private def image (n : Nat) := 0x61 :: Tarn.bytesOf 2 (code.length + n)
private def operator (n : Nat) := image (26 + n)

theorem rejectImageOffset : refused makeBlock makeInfo (image 0 ++ [0x5f,0x39]) (image 1 ++ [0x5f,0x39]) = true := by
  decide +kernel
theorem rejectOperatorAsImage : refused makeBlock makeInfo (image 0 ++ [0x5f,0x39]) (operator 0 ++ [0x5f,0x39]) = true := by
  decide +kernel
theorem rejectLongImage : refused makeBlock makeInfo ([0x60,0x1a] ++ image 0) ([0x60,0x3a] ++ image 0) = true := by
  decide +kernel

/-! ### Where the operator is -/

theorem rejectImageAsOperator : refused operatorBlock operatorInfo (operator 0) (image 0) = true := by decide +kernel
theorem rejectOperatorOffset : refused operatorBlock operatorInfo (operator 0) (operator 1) = true := by decide +kernel
theorem rejectOperatorLength : refused operatorBlock operatorInfo [0x60,0x20,0x61] [0x60,0x1f,0x61] = true := by decide +kernel
theorem rejectOperatorOfMake : refused makeBlock makeInfo (operator 0) (image 0) = true := by decide +kernel
theorem rejectOperatorOfOpen : refused setOpenBlock setOpenInfo (operator 0) (image 0) = true := by decide +kernel
/-- With another length for the initcode the word is somewhere else. -/
theorem rejectOtherImage : (accepts operatorBlock operatorInfo code &&
    !accepts operatorBlock operatorInfo code {cuts with image := 0} &&
    !accepts operatorBlock operatorInfo code {cuts with image := cuts.image + 1}) = true := by decide +kernel

/-! ### Who may make a child -/

theorem rejectAnyone : refused makeBlock makeInfo [0x84,0x16] [0x84,0x17] = true := by decide +kernel
theorem rejectOpened : refused makeBlock makeInfo [0x60,0xa0,0x1c] [0x60,0xa1,0x1c] = true := by decide +kernel
theorem rejectBoth : refused makeBlock makeInfo [0x16,0x14,0x17] [0x16,0x14,0x16] = true := by decide +kernel
theorem rejectZero : refused makeBlock makeInfo [0x24,0x35,0x80,0x60] [0x24,0x35,0x59,0x60] = true := by decide +kernel
theorem rejectOpenByAnyone : refused setOpenBlock setOpenInfo [0x84,0x16,0x18,0x60] [0x80,0x16,0x18,0x60] = true := by decide +kernel

end Verified
