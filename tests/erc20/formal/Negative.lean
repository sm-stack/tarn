import Spec
import Lean

open Tarn.TxProto

/-- error: expected Bool, Address or a byte-aligned U8 through U256 -/
#guard_msgs in
storage! TooWide { field : U264 }

/-- error: packed neighbours require masked writes -/
#guard_msgs in
storage! Packed { x : Bool, y : U8 }

/-- error: expected Mapping Address value -/
#guard_msgs in
storage! WrongKey { bad : Mapping Bool U256 }

storage! Widths { small : U8, large : U256, addr : Address, pool : Mapping Address U32 }
example : Widths.small = 0 ∧ Widths.large = 1 ∧ Widths.addr = 2 := by decide +kernel

/-- error: expected indexed Address -/
#guard_msgs in
event! Bad (indexed who : U256) (amount : U256)

storage! Reordered {
  initialized : Bool, totalSupply : U256, balances : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256)
}

example : Reordered.layout ≠ Ledger.layout := by decide +kernel

namespace Verified
set_option maxRecDepth 16000

-- The finite branch must actually perform the allowance write.
theorem rejectUnlimitedPlan :
    IR.bodyPlan code (cut.getD (0, 0)).1 finiteArm.1 ≠ infiniteArm.2 := by decide +kernel

theorem rejectMissingFinite :
    IR.dispatchOk code (cut.getD (0, 0)).1 arms.dropLast dispatch.read = false := by decide +kernel
end Verified

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (n, c) in env.constants do
    if let .thmInfo _ := c then
      let short := (privateToUserName? n).getD n
      if [`Tarn.TxProto, `Verified, `TokenSpec, `dispatch.stdCore, `transfer.stdCore,
          `layoutLocked].any (·.isPrefixOf short) then
        let deps ← collectAxioms n
        if deps.any (fun dep => dep != `propext && dep != `Quot.sound) then
          throwError "unexpected dependency on {short} {deps}"
        checked := checked + 1
  logInfo m!"Audited {checked} theorem declarations including generated declarations"
