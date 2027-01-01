/- Places and lengths of what the contract writes, each changed in one place of
   the runtime, and a test of a word that is copied. The original passes each
   check that refuses the change. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands fused.nodes witness cuts code infos b i old && refuses fused.nodes witness cuts code infos b i old new

/-! ### A struct that the method makes -/

/-- The bytes of the inner struct start two words behind its own start. -/
theorem rejectInner : refused wrapBlock wrapInfo [0x60,0x40,0x60,0xa0,0x52] [0x60,0x60,0x60,0xa0,0x52] = true := by decide +kernel
/-- The array lies behind them, wherever they end. -/
theorem rejectArray : refused wrapBlock wrapInfo [0x19,0x16,0x60,0xc0,0x01] [0x19,0x16,0x60,0xa0,0x01] = true := by decide +kernel
/-- The place of its second element counts from behind the length. -/
theorem rejectElement : refused wrapBlock wrapInfo [0x16,0x60,0x60,0x01,0x87] [0x16,0x60,0x80,0x01,0x87] = true := by decide +kernel
/-- It has two elements. -/
theorem rejectCount : refused wrapBlock wrapInfo [0x60,0x02,0x90,0x91,0x52] [0x60,0x03,0x90,0x91,0x52] = true := by decide +kernel

/-! ### Bytes behind the list of a loop -/

-- The offsets share the product of the length and 32.
private def stride := [0x60,0x20,0x83,0x02,0x90]
private def offsets := [0x60,0xe0,0x01,0x95,0x50,0x60,0x80,0x01]

/-- Their place in the struct is behind as many words as the list has. -/
theorem rejectBehind :
    (refused screenBlock screenInfo stride (stride.set 1 0x10) &&
     refused screenBlock screenInfo offsets (offsets.set 6 0xa0)) = true := by decide +kernel
/-- The bytes behind the struct are behind the list and the bytes in it. -/
theorem rejectOuter :
    (refused screenBlock screenInfo stride (stride.set 1 0) &&
     refused screenBlock screenInfo offsets (offsets.set 1 0xc0)) = true := by decide +kernel

/-! ### What lies in the calldata -/

/-- An item that is received has five words, which are all copied. -/
theorem rejectCopied : refused authorizeBlock authorizeInfo [0x60,0xa0,0x82,0x02] [0x60,0x80,0x82,0x02] = true := by decide +kernel
/-- The recipient of each is its fifth word. -/
theorem rejectTested : refused authorizeBlock authorizeInfo [0x60,0x80,0x90,0x61,0x0f,0x5a] [0x60,0x60,0x90,0x61,0x0f,0x5a] = true := by decide +kernel
/-- The place of the bytes is behind both lists. -/
theorem rejectExtra : refused authorizeBlock authorizeInfo [0x80,0x61,0x01,0x80,0x01,0x60,0x1f] [0x80,0x61,0x01,0x60,0x01,0x60,0x1f] = true := by decide +kernel

end Verified
