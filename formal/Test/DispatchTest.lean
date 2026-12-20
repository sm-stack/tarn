import Tarn.Proof.AbiDispatch
import Tarn.Prelude

namespace DispatchTest

open Tarn Tarn.ABI
open Tarn.Surface
@[external] def identityN (x : U256) := x
@[external] def blobSize (x : BytesSlice) (xs : CallArray U256) : U256 := .ofNat (x.len + xs.len)
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
run_cmd do discard <| Tarn.Prelude.exportContract `DispatchTest.contract

theorem distinct : Distinct contract.entry.methods :=
  List.pairwise_map.mp (show (contract.entry.methods.map Method.selector).Nodup by decide +kernel)

def first : Method := contract.entry.methods[0]
def second : Method := contract.entry.methods[1]

def inputs : List SolidityABI.AbiValue := [.bytes ⟨#[1,2,3]⟩,.seq [.num 9,.num 10]]
theorem static_ok : Canonical first [.num 13] := by
  decide +kernel

theorem dynamic_ok : Canonical second inputs := by
  decide +kernel

-- These calls exercise the exported table, including both tail offsets.
theorem static_call (chain : Chain) :
    contract.entry (first.input chain [.num 13]) = .ok [13] := by
  exact (dispatch_encodeCall distinct (List.getElem_mem (l := contract.entry.methods) (n := 0) (by decide +kernel))
    static_ok chain).trans rfl

theorem dynamic_call (chain : Chain) :
    contract.entry (second.input chain inputs) = .ok [5] := by
  exact (dispatch_encodeCall distinct (List.getElem_mem (l := contract.entry.methods) (n := 1) (by decide +kernel))
    dynamic_ok chain).trans rfl

example : decodeArgs [.tail none false, .tail (some .uint256) true] inputs =
    ((100,3),(164,2),()) := rfl

theorem dynamic_runs (chain : Chain) (code : List Nat)
    (model : ∀ cd, Runs cd code (Outcome.of (contract.entry cd))) :
    Runs (second.input chain inputs) code (.returns [5]) :=
  runs_encodeCall (enc := .words) distinct (List.getElem_mem (l := contract.entry.methods) (n := 1) (by decide +kernel))
    dynamic_ok chain (model _)

/-- info: 'DispatchTest.static_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DispatchTest.static_call

/-- info: 'DispatchTest.dynamic_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DispatchTest.dynamic_call

/-- info: 'DispatchTest.dynamic_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DispatchTest.dynamic_runs

/-- info: 'Tarn.ABI.Canonical.layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.ABI.Canonical.layout

/-- info: 'Tarn.ABI.dispatch_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.ABI.dispatch_sound

/-- info: 'Tarn.ABI.dispatch_encodeCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.ABI.dispatch_encodeCall

/-- info: 'Tarn.ABI.runs_encodeCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.ABI.runs_encodeCall

end DispatchTest
