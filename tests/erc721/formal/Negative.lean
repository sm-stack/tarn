/- Codes that would let the wrong account move a token or leave the wrong
   state. Each change is of one place in the checked runtime, and the check
   of the arm refuses it. -/
import Spec
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses dispatch.read.nodes witness cuts code

-- The caller is the owner or the account approved, and that slot is cleared.
private def who := [0x90,0x8a,0x16,0x85,0x14,0x17,0x5f,0x10]
private def clear := [0x5f,0x90,0x55,0x84,0x5f,0x52]

theorem original : (stands dispatch.read.nodes witness cuts code transferFromArm who &&
    stands dispatch.read.nodes witness cuts code transferFromArm clear) = true := by decide +kernel

/-- The approval survives the transfer. -/
theorem rejectKeptApproval : refused transferFromArm clear [0x50,0x5b,0x5b,0x84,0x5f,0x52] = true := by
  decide +kernel
/-- Being the owner and approved is asked, not one of them. -/
theorem rejectBoth : refused transferFromArm who [0x90,0x8a,0x16,0x85,0x14,0x16,0x5f,0x10] = true := by
  decide +kernel
/-- Anybody may move the token. -/
theorem rejectAnybody : refused transferFromArm who [0x90,0x8a,0x16,0x85,0x14,0x17,0x5f,0x14] = true := by
  decide +kernel
/-- The token goes to the zero address. -/
theorem rejectZeroReceiver : refused transferFromArm [0x80,0x5f,0x10,0x61]
    [0x5f,0x5f,0x14,0x61] = true := by decide +kernel
/-- The receiver gains two. -/
theorem rejectCredit : refused transferFromArm [0x80,0x54,0x60,0x01,0x81,0x01]
    [0x80,0x54,0x60,0x02,0x81,0x01] = true := by decide +kernel
/-- The owner is not written. -/
theorem rejectKeptOwner : refused transferFromArm [0x90,0x55,0x80,0x84,0x55]
    [0x90,0x55,0x5b,0x5b,0x5b] = true := by decide +kernel
/-- The id is a word of data and not a topic. -/
theorem rejectTopics : refused transferFromArm [0x5f,0xa4,0x00] [0x5f,0xa3,0x00] = true := by decide +kernel

/-- STOP ends a method without words, and only that. Going on is no end. -/
theorem rejectFallThrough : refused transferFromArm [0x5f,0xa4,0x00] [0x5f,0xa4,0x5b] = true := by decide +kernel
/-- The owner is not returned. -/
theorem rejectNoWords : refused ownerOfArm [0x5f,0x52,0x60,0x20,0x5f,0xf3] [0x5f,0x52,0x60,0x20,0x5f,0x00] = true := by
  decide +kernel
/-- The transfer stops before it writes. -/
theorem rejectEarlyStop : refused transferFromArm clear [0x00,0x90,0x55,0x84,0x5f,0x52] = true := by decide +kernel

/-- An account that is not the owner approves. -/
theorem rejectApprover : refused approveArm [0x91,0x82,0x14,0x61]
    [0x91,0x80,0x14,0x61] = true := by decide +kernel
/-- The minter is read from the calldata. -/
theorem rejectMinter : refused mintArm [0x5f,0x39,0x5f,0x51,0x84,0x16] [0x5f,0x37,0x5f,0x51,0x84,0x16] = true := by
  decide +kernel
/-- A token that exists is minted again. -/
theorem rejectRemint : refused mintArm [0x84,0x54,0x16,0x15] [0x84,0x54,0x16,0x19] = true := by decide +kernel

end Verified
