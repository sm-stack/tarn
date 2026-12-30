/- Loops that call, and calls on one side of a condition, whose code does
   something other than the source says. Each case replaces bytes of the
   checked artifact and is refused where the original passes. What a loop or
   a join may not do with a reply is in tests/calls and tests/phaseb. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old && refuses tidied.nodes witness cuts code infos b i old new

/-- The same for bytes that the code has before the block starts. -/
private def refusedAhead (b : Block) (i : Info) (old new : List Nat) : Bool :=
  (patch code 0 old old).any (fun bs => blockHolds tidied.nodes witness cuts bs infos b i) &&
    (patch code 0 old new).any fun bs => !blockHolds tidied.nodes witness cuts bs infos b i

/-! ### `payAll`: a CALL in every turn -/

theorem rejectOnePayee : refused payAllBlock payAllInfo [0x84,0x86,0x61,0xc3,0x50,0xf1] [0x84,0x33,0x61,0xc3,0x50,0xf1] = true := by
  decide +kernel
theorem rejectOneAmount : refused payAllBlock payAllInfo [0x84,0x86,0x61,0xc3,0x50,0xf1] [0x34,0x86,0x61,0xc3,0x50,0xf1] = true := by
  decide +kernel
theorem rejectIgnoredFailure : refused payAllBlock payAllInfo [0xf1,0x61,0x02,0x7a,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd] [0xf1,0x61,0x02,0x7a,0x57,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b] = true := by
  decide +kernel
/-- Into the turn with no test. -/
theorem rejectUntested : refusedAhead payAllBlock payAllInfo [0x5b,0x82,0x82,0x10,0x61,0x02,0x35,0x57] [0x5b,0x5b,0x5b,0x5b,0x61,0x02,0x35,0x56] = true := by
  decide +kernel
/-- The event's word is not stored. A callee cannot have put it in memory. -/
theorem rejectKeptMemory : refused payAllBlock payAllInfo [0x92,0x5f,0x52,0x7f] [0x92,0x50,0x5b,0x7f] = true := by
  decide +kernel
/-- The size of a reply is where the index is. It is zero before the first
    turn only. -/
theorem rejectReplyAsIndex : refusedAhead payAllBlock payAllInfo [0x57,0x5f,0x5f,0x5b] [0x57,0x3d,0x5f,0x5b] = true := by
  decide +kernel
/-- What is stored and what is returned change places. -/
theorem rejectReturnedTotal : refusedAhead payAllBlock payAllInfo [0x57,0x5f,0x55,0x5f,0x52] [0x57,0x5f,0x52,0x5f,0x55] = true := by
  decide +kernel

/-! ### `payOne`: a CALL on one side -/

theorem rejectToldAlways : refusedAhead sentBlock sentInfo [0x61,0x01,0x3e,0x57,0x5f,0x54] [0x50,0x61,0x01,0x3e,0x56,0x5b] = true := by
  decide +kernel
theorem rejectToldNever : refusedAhead sentBlock sentInfo [0x5b,0x61,0x01,0x3e,0x57] [0x5b,0x50,0x5b,0x5b,0x5b] = true := by
  decide +kernel
theorem rejectToldValue : refused toldBlock toldInfo [0x60,0x24,0x60,0x1c,0x5f] [0x60,0x24,0x60,0x1c,0x34] = true := by decide +kernel
theorem rejectOtherWord : refused toldBlock toldInfo [0x81,0x60,0x20,0x52] [0x82,0x60,0x20,0x52] = true := by
  decide +kernel
/-- Who listened is counted as one who did not. -/
theorem rejectMissedAlways : refused toldBlock toldInfo [0xf1,0x60,0x5c,0x57] [0xf1,0x50,0x5b,0x5b] = true := by
  decide +kernel
/-- The sum that was read before the call is not read after it. -/
theorem rejectNoRead : refusedAhead heardBlock heardInfo [0x5b,0x5f,0x54,0x80] [0x5b,0x5f,0x3d,0x80] = true := by decide +kernel

/-! ### `makeAll`: a CREATE2 in every turn -/

theorem rejectOneSalt : refused makeAllBlock makeAllInfo [0x60,0x01,0x01,0x93] [0x60,0x00,0x01,0x93] = true := by
  decide +kernel
theorem rejectSaltOfIndex : refused makeAllBlock makeAllInfo [0x82,0x60,0x3a] [0x83,0x60,0x3a] = true := by decide +kernel
/-- The argument or the initcode is taken to be in memory since the last
    turn. Both are zero there in the first one. -/
theorem rejectKeptArgument : refused makeAllBlock makeAllInfo [0x81,0x60,0x1a,0x52] [0x81,0x50,0x5b,0x5b] = true := by
  decide +kernel
theorem rejectKeptInitcode : refused makeAllBlock makeAllInfo [0x5f,0x39,0xf5] [0x50,0x50,0xf5] = true := by decide +kernel
theorem rejectIgnoredCreation : refused makeAllBlock makeAllInfo [0x80,0x60,0xe6] [0x30,0x60,0xe6] = true := by
  decide +kernel
theorem rejectTest : refused makeAllBlock makeAllInfo [0x80,0x84,0x10,0x60,0xc9] [0x80,0x84,0x11,0x60,0xc9] = true := by
  decide +kernel

/-! ### What the simpler entry leaves out

`i < to.length` and the two lengths that are equal answer for the second
array, and `dst ≤ 2^160 - 1` for the mask of the address. -/

/-- None of the checks that are left can go, whatever the plan says of it. -/
theorem allChecksNeeded : allNeeded fused tidied tidy = true := by decide +kernel

/-- The source with another node in place of each that `f` changes. -/
private def proposed (f : Tarn.Kernel.Node → Tarn.Kernel.Node) : Bool :=
  tidyOk ⟨fused.nodes.map f,fused.body⟩ tidied tidy
example : proposed id = true := by decide +kernel

-- A bound one bit higher leaves an address that is none.
theorem rejectHighBound :
    proposed (fun | .num n => .num (cond (n == 2^160-1) (2^161-1) n) | n => n) = false := by decide +kernel

/-- PUSH20, LT and the JUMPI of `dst ≤ 2^160 - 1`, and as many JUMPDEST. -/
private def bound := [0x80,0x73] ++ Tarn.bytesOf 20 (2^160-1) ++ [0x10,0x60,0xc5,0x57]

/-- The checks of a loop's turn, the first left out. -/
private def unbounded : Flow → Flow
  | .loop h (.require _ _ p) q => .loop h p q
  | .loop h p q => .loop h (unbounded p) q
  | .require i d p => .require i d (unbounded p)
  | .arg i j p => .arg i j (unbounded p)
  | .read q j p => .read q j (unbounded p)
  | p => p

/-- Neither the source nor the code compares the address, and the code does
    not cut it. There is nothing by which the CALL is one. -/
theorem rejectUnboundedAddress : unbounded payAllBlock.body ≠ payAllBlock.body ∧
    (patch code payAllInfo.entry.pc bound (List.replicate 26 0x5b)).any (fun bs =>
      blockHolds tidied.nodes witness cuts bs infos {payAllBlock with body := unbounded payAllBlock.body} payAllInfo) = false := by decide +kernel
example : (patch code payAllInfo.entry.pc bound bound).any (fun bs =>
    blockHolds tidied.nodes witness cuts bs infos payAllBlock payAllInfo) = true := by decide +kernel

/-! ### Which way a test jumps

A loop and a condition jump where their word is not zero. Each code below
tests the opposite and is changed nowhere else. -/

/-- EQ for LT in the head. Up to the length it holds exactly where LT does
    not: the loop ends at once, or runs past the last payment. -/
theorem rejectFlippedLoop : refusedAhead payAllBlock payAllInfo [0x5b,0x82,0x82,0x10,0x61] [0x5b,0x82,0x82,0x14,0x61] = true := by
  decide +kernel
theorem rejectFlippedMakeLoop : refused makeAllBlock makeAllInfo [0x80,0x84,0x10,0x60,0xc9] [0x80,0x84,0x14,0x60,0xc9] = true := by
  decide +kernel
/-- EQ for XOR: lists of one length are refused, and others are paid. -/
theorem rejectFlippedCheck : refusedAhead payAllBlock payAllInfo [0x91,0x81,0x18,0x60] [0x91,0x81,0x14,0x60] = true := by
  decide +kernel

/-- The condition right after the test of the first CALL with its two sides
    exchanged. -/
private def flipped : Flow → Flow
  | .choose i (.choose j a b) c => .choose i (.choose j b a) c
  | .require i d p => .require i d (flipped p)
  | .read q j p => .read q j (flipped p)
  | .arg i j p => .arg i j (flipped p)
  | .ask q x j p => .ask q x j (flipped p)
  | p => p

/-- The code is right for the source and wrong for the exchanged one. -/
theorem rejectFlippedSides : (flipped sentBlock.body != sentBlock.body &&
    blockHolds tidied.nodes witness cuts code infos sentBlock sentInfo &&
    !blockHolds tidied.nodes witness cuts code infos {sentBlock with body := flipped sentBlock.body} sentInfo) = true := by decide +kernel

end Verified
