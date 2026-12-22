/- Loops that call, and calls on one side of a condition, whose code does
   something other than the source says. Each case replaces bytes of the
   checked artifact and is refused where the original passes. What a loop or
   a join may not do with a reply is in tests/calls and tests/phaseb. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (a : Arm) (old new : List Nat) : Bool :=
  stands dispatch.read.nodes witness cuts code a old && refuses dispatch.read.nodes witness cuts code a old new

/-! ### `payAll`: a CALL in every turn -/

theorem rejectOnePayee : refused payAllArm [0x85,0x85,0x61,0xc3,0x50,0xf1] [0x85,0x33,0x61,0xc3,0x50,0xf1] = true := by
  decide +kernel
theorem rejectOneAmount : refused payAllArm [0x85,0x85,0x61,0xc3,0x50,0xf1] [0x34,0x85,0x61,0xc3,0x50,0xf1] = true := by
  decide +kernel
theorem rejectIgnoredFailure : refused payAllArm [0xf1,0x60,0x01,0x90,0x14] [0xf1,0x60,0x00,0x90,0x14] = true := by
  decide +kernel
/-- Into the next turn with no test. -/
theorem rejectUntested : refused payAllArm [0x94,0x50,0x61,0x02,0x44,0x56] [0x94,0x50,0x61,0x02,0x61,0x56] = true := by
  decide +kernel
/-- The event's word is not stored. A callee cannot have put it in memory. -/
theorem rejectKeptMemory : refused payAllArm [0x90,0x5f,0x52,0x7f] [0x90,0x50,0x5b,0x7f] = true := by decide +kernel
/-- The size of a reply is where the index is. It is zero before the first
    turn only. -/
theorem rejectReplyAsIndex : refused payAllArm [0x5f,0x5f,0x92,0x50,0x94] [0x3d,0x5f,0x92,0x50,0x94] = true := by
  decide +kernel
/-- The sum is stored before the loop ends. -/
theorem rejectEarlySum : refused payAllArm [0x5f,0x55,0x50,0x5f,0x52] [0x5f,0x55,0x5f,0x5f,0x52] = true := by
  decide +kernel

/-! ### `payOne`: a CALL on one side -/

theorem rejectToldAlways : refused sentArm [0x60,0x01,0x82,0x14] [0x60,0x01,0x80,0x14] = true := by decide +kernel
theorem rejectToldNever : refused sentArm [0x60,0x01,0x82,0x14] [0x60,0x02,0x82,0x14] = true := by decide +kernel
theorem rejectToldValue : refused toldArm [0x60,0x24,0x60,0x1c,0x5f] [0x60,0x24,0x60,0x1c,0x34] = true := by decide +kernel
theorem rejectOtherWord : refused toldArm [0x82,0x60,0x20,0x52] [0x81,0x60,0x20,0x52] = true := by decide +kernel
/-- Who listened is counted as one who did not. -/
theorem rejectMissedAlways : refused toldArm [0xf1,0x60,0x01,0x90,0x14] [0xf1,0x60,0x02,0x90,0x14] = true := by
  decide +kernel
/-- The sum that was read before the call is not read after it. -/
theorem rejectNoRead : refused heardArm [0x5b,0x5f,0x54,0x92] [0x5b,0x5f,0x3d,0x92] = true := by decide +kernel

/-! ### `makeAll`: a CREATE2 in every turn -/

theorem rejectOneSalt : refused makeAllArm [0x60,0x01,0x85,0x01,0x94] [0x60,0x00,0x85,0x01,0x94] = true := by
  decide +kernel
theorem rejectSaltOfIndex : refused makeAllArm [0x83,0x60,0x3a] [0x81,0x60,0x3a] = true := by decide +kernel
/-- The argument or the initcode is taken to be in memory since the last
    turn. Both are zero there in the first one. -/
theorem rejectKeptArgument : refused makeAllArm [0x82,0x60,0x1a,0x52] [0x82,0x50,0x5b,0x5b] = true := by decide +kernel
theorem rejectKeptInitcode : refused makeAllArm [0x5f,0x39,0xf5] [0x50,0x50,0xf5] = true := by decide +kernel
theorem rejectIgnoredCreation : refused makeAllArm [0x80,0x61,0x00,0x91] [0x30,0x61,0x00,0x91] = true := by
  decide +kernel
theorem rejectTest : refused makeAllArm [0x81,0x81,0x10,0x61,0x00,0x73] [0x81,0x81,0x11,0x61,0x00,0x73] = true := by
  decide +kernel

/-! ### Which way a test jumps

A loop and a condition jump where their word is not zero. Each code below
tests the opposite and is changed nowhere else. -/

/-- EQ for LT in the head. Up to the length it holds exactly where LT does
    not: the loop ends at once, or runs past the last payment. -/
theorem rejectFlippedLoop : refused payAllArm [0x5b,0x82,0x85,0x10,0x61] [0x5b,0x82,0x85,0x14,0x61] = true := by
  decide +kernel
theorem rejectFlippedMakeLoop : refused makeAllArm [0x5b,0x81,0x81,0x10,0x61] [0x5b,0x81,0x81,0x14,0x61] = true := by
  decide +kernel
/-- XOR for EQ: told if it did not ask, and not if it did. -/
theorem rejectFlippedBranch : refused sentArm [0x60,0x01,0x82,0x14] [0x60,0x01,0x82,0x18] = true := by decide +kernel

/-- The condition with its two sides exchanged. -/
private def flipped : Flow → Flow
  | .choose i a b => .choose i b a
  | p => p

/-- The code is right for the source and wrong for the exchanged one. -/
theorem rejectFlippedSides : (flipped sentArm.1 != sentArm.1 &&
    check dispatch.read.nodes witness cuts code sentArm.1 sentArm.2 none &&
    !check dispatch.read.nodes witness cuts code (flipped sentArm.1) sentArm.2 none) = true := by decide +kernel

end Verified
