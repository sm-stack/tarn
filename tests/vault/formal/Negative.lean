/- Code that reads or writes the wrong bits of a shared word, or the wrong
   bytes after the runtime. Each case finds one instruction of the checked
   artifact, replaces it and is refused where the original passes. -/
import Spec

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

/-- error: expected Bool, Address or a byte-aligned U8 through U256 -/
#guard_msgs in
storage! Ragged { flag : Bool, odd : U12 }

/-- error: expected Address, Bool or U256 -/
#guard_msgs in
immutables! Narrow { fee : U16 }

-- A mapping keeps its slot to itself, and a field that does not fit moves on.
storage! Mixed { a : U8, m : Mapping Address U16, b : U128, c : U136, d : U120 }
example : Mixed.a = 0 ∧ Mixed.b = 2 ∧ Mixed.c = 3 ∧ Mixed.d = 3 := by decide +kernel
example : Mixed.d.of (2^256-1) = 2^120-1 ∧ Mixed.d.of (2^136) = 1 := by decide +kernel

/-- Where `old` first stands at or after byte `n`. -/
private def find (old : List Nat) : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | b :: bs, at_, n =>
    match Nat.ble n at_ && (b :: bs).take old.length == old with
    | true => some at_
    | false => find old bs (at_+1) n

/-- The code with the first `old` from `n` on replaced, if there is one. -/
private def patch (code : List Nat) (n : Nat) (old new : List Nat) : Option (List Nat) :=
  match find old code 0 n, old.length == new.length with
  | some i, true => some (code.take i ++ new ++ code.drop (i+old.length))
  | _, _ => none

namespace Verified

private def accepts (a : Arm) (bs : List Nat) :=
  check dispatch.read.nodes witness cuts bs a.1 a.2 none

/-- The patch applies, and the check of the arm it lies in refuses it. -/
private def refused (a : Arm) (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => !accepts a bs
  | none => false

-- Replacing bytes by themselves leaves the arm accepted.
example : refused setFeeArm [0x60,0xa8,0x1b] [0x60,0xa8,0x1b] = false ∧
    (patch code setFeeArm.2.pc [0x60,0xa8,0x1b] [0x60,0xa8,0x1b]).isSome = true := by decide +kernel

private def keepFee := 0x7f :: Tarn.bytesOf 32 (2^256-1-(2^16-1)*2^168)

theorem rejectWriteShift : refused setFeeArm [0x60,0xa8,0x1b] [0x60,0xa0,0x1b] = true := by decide +kernel

-- One more byte is cleared, the low one of the nonce, or the flag's.
theorem rejectClobberNonce : refused setFeeArm keepFee
    (0x7f :: Tarn.bytesOf 32 (2^256-1-(2^24-1)*2^168)) = true := by decide +kernel
theorem rejectClobberPaused : refused setFeeArm keepFee
    (0x7f :: Tarn.bytesOf 32 (2^256-1-(2^24-1)*2^160)) = true := by decide +kernel
-- Nothing of the old word is kept.
theorem rejectClobberAll : refused setFeeArm keepFee (0x7f :: Tarn.bytesOf 32 0) = true := by decide +kernel
-- The old fee is not cleared first.
theorem rejectDirtyField : refused setFeeArm keepFee
    (0x7f :: Tarn.bytesOf 32 (2^256-1)) = true := by decide +kernel
theorem rejectSkippedMerge : refused setFeeArm [0x60,0xa8,0x1b,0x17] [0x60,0xa8,0x1b,0x03] = true := by
  decide +kernel
-- A fee of 17 bits would reach the nonce.
theorem rejectWideFee : refused setFeeArm [0x80,0x61,0xff,0xff,0x10] [0x80,0x62,0x01,0xff,0xff] = true := by
  decide +kernel

theorem rejectReadShift : refused fieldsArm [0x60,0xa8,0x1c] [0x60,0xb0,0x1c] = true := by decide +kernel
theorem rejectReadMask : refused fieldsArm [0x61,0xff,0xff,0x16] [0x61,0x7f,0xff,0x16] = true := by decide +kernel
theorem rejectReadUnmasked : refused fieldsArm [0x61,0xff,0xff,0x16] [0x61,0xff,0xff,0x17] = true := by
  decide +kernel

/-! A word that is used again has no instruction to say so. The slot it
    is read from has to hold it. -/

-- The nonce is taken from the slot below, and the fee from no slot at all.
theorem rejectOtherSlot : refused depositArm [0x5b,0x80,0x60,0xb8,0x1c] [0x5b,0x81,0x60,0xb8,0x1c] = true := by
  decide +kernel
theorem rejectNoSlot : refused fieldsArm [0x54,0x80,0x81,0x82] [0x54,0x80,0x81,0x5f] = true := by decide +kernel
-- The high half is written over another word than the one just written.
theorem rejectStaleHalf : refused depositArm [0x92,0x16,0x82,0x60,0x80,0x1b] [0x91,0x16,0x82,0x60,0x80,0x1b] = true := by
  decide +kernel

/-- The flow with every alias of another node: the word written or read last
    is not the one that is used. -/
private def misnamed : Flow → Flow
  | .alias y j p => .alias (y-1) j (misnamed p)
  | .read q j p => .read q j (misnamed p)
  | .write t x y p => .write t x y (misnamed p)
  | .require i d p => .require i d (misnamed p)
  | .arg i j p => .arg i j (misnamed p)
  | p => p

theorem rejectMisnamed : (accepts depositArm code && accepts fieldsArm code &&
    misnamed depositArm.1 != depositArm.1 && misnamed fieldsArm.1 != fieldsArm.1 &&
    !accepts (misnamed depositArm.1,depositArm.2) code &&
    !accepts (misnamed fieldsArm.1,fieldsArm.2) code) = true := by decide +kernel

/-! Word 0 is at 959 and word 1 at 991. -/

theorem dataOffset : code.length = 959 := by decide +kernel

theorem rejectOffsetBefore : refused setFeeArm [0x61,0x03,0xbf,0x5f,0x39] [0x61,0x03,0xbe,0x5f,0x39] = true := by
  decide +kernel
theorem rejectOffsetAfter : refused setFeeArm [0x61,0x03,0xbf,0x5f,0x39] [0x61,0x03,0xc0,0x5f,0x39] = true := by
  decide +kernel
theorem rejectOtherWord : refused setFeeArm [0x61,0x03,0xbf,0x5f,0x39] [0x61,0x03,0xdf,0x5f,0x39] = true := by
  decide +kernel
theorem rejectPastEnd : refused capOfArm [0x61,0x03,0xdf,0x5f,0x39] [0x61,0x03,0xff,0x5f,0x39] = true := by
  decide +kernel
theorem rejectShortCopy : refused capOfArm [0x60,0x20,0x61,0x03,0xdf] [0x60,0x1f,0x61,0x03,0xdf] = true := by
  decide +kernel
-- The caller must not choose the word.
theorem rejectCalldata : refused capOfArm [0x61,0x03,0xdf,0x5f,0x39] [0x61,0x03,0xdf,0x5f,0x37] = true := by
  decide +kernel

end Verified

namespace Created

private def refused (old new : List Nat) : Bool :=
  match patch code 0 old new with
  | some bs => !check create.read.nodes witness cuts bs fused.body (cut 0 []) none
  | none => false

example : refused [0x61,0x03,0xff,0x5f,0xf3] [0x61,0x03,0xff,0x5f,0xf3] = false ∧
    (patch code 0 [0x61,0x03,0xff,0x5f,0xf3] [0x61,0x03,0xff,0x5f,0xf3]).isSome = true := by decide +kernel

-- The words are not returned, or only the first is.
theorem rejectNoWords : refused [0x61,0x03,0xff,0x5f,0xf3] [0x61,0x03,0xbf,0x5f,0xf3] = true := by decide +kernel
theorem rejectOneWord : refused [0x61,0x03,0xff,0x5f,0xf3] [0x61,0x03,0xdf,0x5f,0xf3] = true := by decide +kernel
-- Word 0 is stored a byte off, or where word 1 goes.
theorem rejectStoreOffset : refused [0x61,0x03,0xbf,0x52] [0x61,0x03,0xc0,0x52] = true := by decide +kernel
theorem rejectStoreSwap : refused [0x61,0x03,0xbf,0x52] [0x61,0x03,0xdf,0x52] = true := by decide +kernel

end Created
