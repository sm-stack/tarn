/- Where the contract reads in a reply and what it tests of it, each changed in
   one place of the runtime. The original passes each check that refuses the
   change. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old && refuses tidied.nodes witness cuts code infos b i old new

/-! ### Words at fixed places -/

/-- An answer of four words has all of them. -/
theorem rejectShort : refused reserves1Block reserves1Info [0x3d,0x60,0x80,0x11] [0x3d,0x60,0x60,0x11] = true := by decide +kernel
/-- The flag is the third one. -/
theorem rejectWord :
    refused reserves1Block reserves1Info [0x60,0x20,0x60,0x40,0x5f,0x3e] [0x60,0x20,0x60,0x20,0x5f,0x3e] = true := by decide +kernel

/-! ### A struct -/

/-- Its head has nine words. -/
theorem rejectHead : refused quoteBlock quoteInfo [0x61,0x01,0x20,0x11] [0x61,0x01,0x00,0x11] = true := by decide +kernel
/-- An item of its list has four words. -/
theorem rejectItem : refused quoteBlock quoteInfo [0x60,0x80,0x90,0x04] [0x60,0x60,0x90,0x04] = true := by decide +kernel
/-- The amount is the last of the four words of the fee. -/
theorem rejectMember :
    refused quoteBlock quoteInfo [0x60,0x60,0x01,0x60,0x20,0x90] [0x60,0x40,0x01,0x60,0x20,0x90] = true := by decide +kernel
/-- The tick has 24 bits. -/
theorem rejectTick : refused quoteBlock quoteInfo [0x62,0x80,0x00,0x00,0x81] [0x62,0x40,0x00,0x00,0x81] = true := by decide +kernel

/-! ### Two lists -/

/-- An offset leads to no byte past the end. -/
theorem rejectOffset : refused generateBlock generateInfo [0x5f,0x82,0x03,0x81,0x11] [0x5f,0x82,0x03,0x81,0x10] = true := by decide +kernel
/-- An item that is received has five words. -/
theorem rejectReceived : refused generateBlock generateInfo [0x60,0xa0,0x90,0x04] [0x60,0x80,0x90,0x04] = true := by decide +kernel
/-- The kind is a `uint8`, and the recipient the fifth word. -/
theorem rejectTested :
    (refused generateBlock generateInfo [0x51,0x80,0x60,0xff,0x10] [0x51,0x80,0x61,0xff,0x10] &&
     refused generateBlock generateInfo [0x60,0x80,0x01,0x60,0x20,0x90,0x5f,0x3e] [0x60,0x60,0x01,0x60,0x20,0x90,0x5f,0x3e]) = true := by
  decide +kernel
/-- A word that is read while the list is written lies below the list. -/
theorem rejectBelow :
    refused generateBlock generateInfo [0x85,0x01,0x60,0x20,0x81,0x5f,0x3e,0x5f,0x51] [0x85,0x01,0x60,0x40,0x81,0x5f,0x3e,0x5f,0x51] = true := by
  decide +kernel

end Verified
