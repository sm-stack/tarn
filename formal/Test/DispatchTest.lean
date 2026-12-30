import Tarn.Proof.AbiDispatch
import Tarn.Proof.Policy
import Tarn

/-- info: 'Tarn.ABI.dispatch_nonpayable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.ABI.dispatch_nonpayable

namespace DispatchTest

open Tarn Tarn.ABI
open Tarn.Surface
def identityN (x : U256) := x
def blobSize (x : CallBytes) (xs : CallArray U256) : U256 := .ofNat (x.len + xs.len)
def scalars (b : Bool) (_ : Address) (_ : IntN 256) (_ : Fp 97) (_ : Bytes32) := b
def nested (pair : U256 × Bool) (_ : Address × CallBytes) (_ : Array Bool) := pair.1
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
contract [identityN, blobSize, scalars "scalars(bool,address,int256,uint256,bytes32)(bool)", nested]

-- Repeating an inferred signature explicitly is valid. A rename changes the selector.
contract repeated [identityN "identityN(uint256)(uint256)"]
/-- error: conflicting ABI signature for DispatchTest.identityN: already registered as identityN(uint256)(uint256), requested renamed(uint256)(uint256) -/
#guard_msgs in
contract conflicting [identityN "renamed(uint256)(uint256)"]

theorem distinct : Distinct contract.entry.methods :=
  List.pairwise_map.mp (show (contract.entry.methods.map Method.selector).Nodup by decide +kernel)

def first : Method := contract.entry.methods[0]
def second : Method := contract.entry.methods[1]

example : layoutsOK contract.entry.methods = true := by decide +kernel

-- Corrupt a later method, including the second parameter, to test both traversals.
private def malformed (p : AbiParam) : Method :=
  ⟨0, [.bool,p], (fun _ _ => .ok []), false⟩

example : layoutsOK [first, malformed (.int 12)] = false := by decide +kernel
example : layoutsOK [first, malformed (.tuple [.bool,.address] 1 false)] = false := by decide +kernel
example : layoutsOK [first, malformed (.tuple [.bytes] 1 false)] = false := by decide +kernel
example : layoutsOK [first, malformed (.tuple [.bool] 0 false)] = false := by decide +kernel

theorem scalar_inputs : Canonical contract.entry.methods[2]
    [.flag true, .num (2^160 - 1), .num (2^256 - 1), .num 96,
     .bytes (SolidityABI.encodeWord 42)] := by decide +kernel

theorem nested_inputs : Canonical contract.entry.methods[3]
    [.seq [.num 7,.flag false], .seq [.num 1,.bytes ⟨#[1,2,3]⟩],
     .seq [.flag true,.flag false]] := by decide +kernel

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


example (chain : Chain) : Tarn.ABI.dispatch ([] : List Method) (callOf chain .empty) (.perMethod (.ok [17])) =
    .ok [17] := by rfl
end DispatchTest
