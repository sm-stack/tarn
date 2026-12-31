import Tarn
import Tarn.Proof.Policy

/-- info: 'Tarn.ABI.dispatch_nonpayable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.ABI.dispatch_nonpayable

namespace DispatchTest
open Tarn Tarn.ABI Tarn.Surface Tarn.Tx

def identityN (x : U256) : Pure U256 := pure x
def blobSize (x : Tarn.Surface.CallBytes) (xs : CallArray U256) : Pure U256 :=
  pure (.ofNat (wadd x.len xs.len))

contract sample [identityN, blobSize]
contract repeated [identityN "identityN(uint256)(uint256)"]
/-- error: conflicting ABI signature for DispatchTest.identityN: already registered as identityN(uint256)(uint256), requested renamed(uint256)(uint256) -/
#guard_msgs in
contract conflicting [identityN "renamed(uint256)(uint256)"]

abbrev first : External.Method := sample.methods[0]
abbrev second : External.Method := sample.methods[1]

example : layoutsOK sample.methods = true := by decide +kernel

private def malformed (p : AbiParam) : External.Method :=
  ⟨0, [.bool,p], (fun _ _ => .ok (pure [])), false⟩

example : layoutsOK [first, malformed (.int 12)] = false := by decide +kernel
example : layoutsOK [first, malformed (.tuple [.bool,.address] 1 false)] = false := by decide +kernel
example : layoutsOK [first, malformed (.tuple [.bytes] 1 false)] = false := by decide +kernel
example : layoutsOK [first, malformed (.tuple [.bool] 0 false)] = false := by decide +kernel

def inputs : List SolidityABI.AbiValue := [.bytes ⟨#[1,2,3]⟩,.seq [.num 9,.num 10]]
theorem static_ok : Canonical first [.num 13] := by decide +kernel
theorem dynamic_ok : Canonical second inputs := by decide +kernel

theorem static_call (cd : TxCall) (pre : Own) (h : cd.value = 0) :
    sample (External.input first [.num 13] cd) pre = .pure [13] pre :=
  External.dispatch_encodeCall sample.distinct (List.getElem_mem (l := sample.methods) (n := 0) (by decide))
    static_ok cd pre (.inr h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem dynamic_runs (cd : TxCall) (pre : Own) (h : cd.value = 0) (code : List Nat)
    (model : ∀ cd pre, Runs cd pre code (sample cd pre)) :
    Runs (External.input second inputs cd) pre code (.pure [5] pre) :=
  External.runs_encodeCall sample.distinct (List.getElem_mem (l := sample.methods) (n := 1) (by decide))
    dynamic_ok cd pre (.inr h) (model _ _)

/-- info: 'DispatchTest.static_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DispatchTest.static_call

/-- info: 'DispatchTest.dynamic_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DispatchTest.dynamic_runs

end DispatchTest
