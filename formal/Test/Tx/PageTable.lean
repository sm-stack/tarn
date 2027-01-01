import Tarn.Tx.PageRelay
import Tarn.Tx.PageSegments

namespace Test.Tx.PageTable
open Tarn.Tx.PackedCall

-- The original copy checks the byte index and the 32-byte copy length.
-- The local offset points past the final RETURN and the data separator.
private def flat : List Nat :=
  [0x80,0x60,3,0x10,0x5f,0x57,0x81,0x60,32,0x18,0x5f,0x57,
   0x60,20,0x01,0x5f,0x39,0x5f,0x5f,0xf3,7,8,9,10]

private def accepted (off last : Nat) : Bool :=
  let dst := [0x61,0,off,0x01,0x5f,0x39,0x5f,0x5f,0xf3,0xfe,7,8,9,last]
  match discoverPlan flat dst 0 "0 20 0 2" with
  | .error _ => false
  | .ok plan =>
    let page : Page := ⟨flat,dst,0,32,plan,[],none⟩
    plan.member ⟨0,0,some 2⟩ && plan.range page.check 0 plan.count

#guard accepted 10 10
#guard !accepted 11 10
#guard !accepted 10 11

end Test.Tx.PageTable

namespace Test.Tx.PageTable.Transfer
open Tarn Tarn.Tx.PackedCall

-- A PUSH0/POP prefix and a relay with an empty stack. The successor
-- jumps to byte 8, returns, then has a table containing a JUMPDEST
-- followed by own-account reads. The table begins just after byte 12.
tx_image source "5f505f5ff3"
tx_image caller "5f505b365f6020375f5f366020015f60ff5f19fa61001f573d5f5f3e3d5ffd5b3d5f5f3e3d5ff3"
tx_image callee "60205f5f376008565b5f5ff3fe47545b5c"
def pins : List (Nat × List Nat) := []
noncomputable def childPage : Option Target := some ⟨255,callee,⟨2,5,some 0⟩,0⟩

set_option tarn.pageChecks true in
set_option tarn.shard 0 in
tx_page demo source caller 0 32 "0 2 0 0\n2 2 2 0\n" pins childPage

example : EVM.Satellite.independent callee 0 = false := by decide +kernel
example : demoPlan.range demo.check 1 1 = false := by decide +kernel

set_option tarn.pageChecks true in
set_option tarn.shard 1 in
tx_page demo source caller 0 32 "0 2 0 0\n2 2 2 0\n" pins childPage

theorem demoPlanRelay : demoPlan.range (Relay.check demo 12) (demoPlan.count - 1) 1 = true :=
  by decide +kernel

theorem demoPlanChecked : Relay.Covered demo 12 :=
  ⟨1, by decide +kernel, demoPlanAt0, demoPlanRelay⟩

theorem demoRuns {cd : Tx.TxCall} (ready : demo.ready cd) :
    ∀ n, At (demo.image cd) ⟨0,0,some 0⟩ n :=
  Relay.runs ready demoPlanChecked (by decide +kernel)

/-- info: 'Test.Tx.PageTable.Transfer.demoRuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms demoRuns

-- Fail closed on a jump into the data, a forged bound, an indirect
-- target, or an executable read. PUSH payloads cannot end the scan.
#guard !EVM.Direct.scan 4 [0x60,5,0x56,0x00,0xfe,0x5b,0x54] 0 0 false
#guard !EVM.Direct.scan 6 [0x60,5,0x56,0x00,0xfe,0x5b,0x54] 0 0 false
#guard !EVM.Direct.scan 3 [0x5f,0x35,0x57,0xfe,0x5b,0x5c] 0 0 false
#guard !EVM.Direct.scan 3 [0x60,0xfe,0x47,0xfe] 0 0 false
#guard EVM.Direct.scan 3 [0x61,0xfe,0x54,0xfe,0x47] 0 0 false

end Test.Tx.PageTable.Transfer
