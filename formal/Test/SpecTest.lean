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

theorem echo : Refines (fun cd => cd 0 < W) entry (fun cd => [cd 0]) := by
  rw [Refines, OnSuccess, Triple.iff]
  intro cd h
  change [cd 0 % W] = [cd 0]
  rw [Nat.mod_eq_of_lt h]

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

end SpecTest
