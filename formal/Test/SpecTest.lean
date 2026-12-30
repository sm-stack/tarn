import Tarn.Spec

open Tarn Tarn.Tx Tarn.Surface Tarn.Spec Std.WP
set_option experimental.vcgen true

namespace SpecTest

-- Load the first calldata word, store it at offset zero and return 32 bytes.
def code : List Nat := [0x5f, 0x35, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]
def entry : Pure (List Nat) := fun cd => .ok [cd 0 % W]

theorem stock (cd : Call) : Tarn.Runs cd code (Outcome.of (entry cd)) := by
  refine ⟨7, ?_⟩
  change some (Outcome.returns [Tarn.loadWord (storeWord (fun _ => 0) 0 (cd 0)) 0]) = some (.returns [cd 0 % W])
  rw [Kernel.loadWord_store_same]

theorem bytecode (cd : TxCall) (own : Own) : EVM.Runs cd own code (EVM.ended own (Outcome.of (entry cd.toCall))) :=
  EVM.runs_of_stock (F := fun cd => Outcome.of (entry cd)) (by decide +kernel) stock cd own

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

theorem evm_echo_total (cd : TxCall) (own : Own) (h : cd.toCall 0 < W) :
    ∃ res, EVM.Runs cd own code (.pure res own) ∧ res = [cd.toCall 0] :=
  echoTotal.runs bytecode cd own h

/-- info: 'SpecTest.evm_echo_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evm_echo_total

theorem echo : Refines (fun cd => cd 0 < W) entry (fun cd => [cd 0]) :=
  echoTotal.onSuccess

theorem evm_echo (cd : TxCall) (own t : Own) (h : cd.toCall 0 < W) (res : List Nat)
    (run : EVM.Runs cd own code (.pure res t)) : res = [cd.toCall 0] :=
  echo.returns bytecode cd own h res t run

/-- info: 'SpecTest.evm_echo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evm_echo

example : RevertsWhen (fun _ => True) (Core.fail [42] : Pure Nat) (· = [42]) := by
  vcgen

example : OnSuccess (fun _ => True) (Core.ret 7 : Pure Nat) (fun n _ => n = 7) := by
  vcgen

-- Even a trivial postcondition cannot admit a revert on a valid call.
example (cd : Call) : ¬ Succeeds (· = cd) (fun _ => .error [42] : Pure Nat) (fun _ _ => True) :=
  fun h => h.le_wp cd rfl

theorem succeeds (ok : Bool) : Succeeds (fun _ => ok = true)
    (Core.seq (Core.req ok [42]) (fun _ => Core.ret 7) : Pure Nat) (fun n _ => n = 7) := by
  vcgen
  simp_all

/-- info: 'SpecTest.succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms succeeds

theorem refinesTotal (n : Nat) :
    RefinesTotal (fun _ => True) (Core.ret n : Pure Nat) (fun _ => n) := by
  vcgen

/-- info: 'SpecTest.refinesTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refinesTotal

/-! The same runtime for entries that describe their result: one head word and
an empty tail. -/

def slice : Pure (List Nat) := fun cd => .ok [1, 0, 0, cd 0 % W]
def pair : Pure (List Nat) := fun cd => .ok [1, 0, 0, 0, 0, 0, 0, cd 0 % W]

theorem slice_total : Succeeds (fun _ => True) slice (fun r cd => r = [1, 0, 0, cd 0 % W]) := by
  rw [Succeeds, Triple.iff]
  exact fun _ _ => rfl

theorem pair_total : Succeeds (fun _ => True) pair (fun r cd => r = [1, 0, 0, 0, 0, 0, 0, cd 0 % W]) := by
  rw [Succeeds, Triple.iff]
  exact fun _ _ => rfl

example (cd : TxCall) (own : Own) :
    ∃ r, EVM.Runs cd own code (.pure (Kernel.DynamicReturn.encode cd.toCall r) own) ∧
      r = [1, 0, 0, cd.toCall 0 % W] :=
  slice_total.runs_slice bytecode cd own trivial

example (cd : TxCall) (own t : Own) (res : List Nat) (run : EVM.Runs cd own code (.pure res t)) :
    res = [cd.toCall 0 % W] := by
  obtain ⟨_,eq,rfl⟩ := slice_total.onSuccess.returns_slice bytecode cd own trivial res t run
  exact eq

example (cd : TxCall) (own : Own) :
    ∃ r, EVM.Runs cd own code (.pure (Kernel.DynamicReturn.Pair.encode cd.toCall r) own) ∧
      r = [1, 0, 0, 0, 0, 0, 0, cd.toCall 0 % W] :=
  pair_total.runs_pair bytecode cd own trivial

example (cd : TxCall) (own t : Own) (res : List Nat) (run : EVM.Runs cd own code (.pure res t)) :
    res = [cd.toCall 0 % W] := by
  obtain ⟨_,eq,rfl⟩ := pair_total.onSuccess.returns_pair bytecode cd own trivial res t run
  exact eq

-- A raw return: some bytes of the last word, whole words, none, and a revert.
example : Kernel.RawReturn.result 34 (.returns [1, 0x0203 * 2 ^ 240]) = .raw (List.replicate 31 0 ++ [1, 2, 3]) := rfl
example : Kernel.RawReturn.result 32 (.returns [5, 6]) = .returns [5] := rfl
example : Kernel.RawReturn.result 0 (.returns []) = .returns [] := rfl
example : Kernel.RawReturn.result 34 (.reverts [7]) = .reverts [7] := rfl

end SpecTest
