import Adder.Spec

open Adder Adder.Surface Adder.Spec Std.WP
set_option experimental.vcgen true

namespace SpecTest

-- Load the first calldata word, store it at offset zero and return 32 bytes.
def code : List Nat := [0x5f, 0x35, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]
def entry : View (List Nat) := fun cd => .ok [cd 0 % W]

theorem bytecode (cd : Call) : Runs cd code (Outcome.of (entry cd)) := by
  refine ⟨7, ?_⟩
  change some (Outcome.returns [Adder.loadWord (storeWord (fun _ => 0) 0 (cd 0)) 0]) = some (.returns [cd 0 % W])
  rw [Kernel.loadWord_store_same]

/-- info: 'SpecTest.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bytecode

theorem echoTotal : RefinesTotal (fun cd => cd 0 < W) entry (fun cd => [cd 0]) := by
  rw [RefinesTotal, Succeeds, Triple.iff]
  intro cd h
  change [cd 0 % W] = [cd 0]
  rw [Nat.mod_eq_of_lt h]

/-- info: 'SpecTest.echoTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms echoTotal

theorem evm_echo_total (cd : Call) (h : cd 0 < W) :
    ∃ res, Returns cd code res ∧ res = [cd 0] :=
  echoTotal.runs bytecode cd h

/-- info: 'SpecTest.evm_echo_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evm_echo_total

theorem echo : Refines (fun cd => cd 0 < W) entry (fun cd => [cd 0]) :=
  echoTotal.onSuccess

theorem evm_echo (cd : Call) (h : cd 0 < W) (res : List Nat) (run : Returns cd code res) :
    res = [cd 0] :=
  echo.returns bytecode cd h res run

/-- info: 'SpecTest.evm_echo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evm_echo

example : RevertsWhen (fun _ => True) (Core.fail [42] : View Nat) (· = [42]) := by
  vcgen

example : OnSuccess (fun _ => True) (Core.ret 7 : View Nat) (fun n _ => n = 7) := by
  vcgen

-- Even a trivial postcondition cannot admit a revert on a valid call.
example (cd : Call) : ¬ Succeeds (· = cd) (fun _ => .error [42] : View Nat) (fun _ _ => True) :=
  fun h => h.le_wp cd rfl

theorem succeeds (ok : Bool) : Succeeds (fun _ => ok = true)
    (Core.seq (Core.req ok [42]) (fun _ => Core.ret 7) : View Nat) (fun n _ => n = 7) := by
  vcgen
  simp_all

/-- info: 'SpecTest.succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms succeeds

theorem refinesTotal (n : Nat) :
    RefinesTotal (fun _ => True) (Core.ret n : View Nat) (fun _ => n) := by
  vcgen

/-- info: 'SpecTest.refinesTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refinesTotal

end SpecTest
