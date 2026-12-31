import Tarn
import Api
import ApiWitness

open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 12000
namespace Verified

tx_segments dispatch code witness cuts states [update, query]
tx_encoded_call dispatch code

theorem payableCall (cd : TxCall) (pre : Own) :
    let m := dispatch.methods[0]
    let c := {cd with value := 1}
    Runs (External.input m [.num 1, .num 2, .flag true] c) pre code
      (External.invoked m [.num 1, .num 2, .flag true] c
        (External.input m [.num 1, .num 2, .flag true] c) pre) :=
  @encodedCall dispatch.methods[0] [.num 1, .num 2, .flag true]
    (List.getElem_mem _) (by decide +kernel) {cd with value := 1} pre (.inl rfl)

theorem viewCall (cd : TxCall) (pre : Own) :
    let m := dispatch.methods[1]
    let c := {cd with value := 0, static := true}
    Runs (External.input m [] c) pre code (External.invoked m [] c (External.input m [] c) pre) :=
  @encodedCall dispatch.methods[1] [] (List.getElem_mem _)
    (by decide +kernel) {cd with value := 0, static := true} pre (.inr rfl)

/-- error: @[payable] requires a Tx, View or Query method -/
#guard_msgs in
@[payable]
def invalidPayment : Tarn.Surface.Pure Tarn.U256 := pure 1

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

-- Change a real opcode, skipping PUSH data.
private def mutate (op replacement : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, n+1 => x :: mutate op replacement xs n
  | x :: xs, 0 =>
    if x = op then replacement :: xs
    else x :: mutate op replacement xs (if 0x60 ≤ x ∧ x ≤ 0x7f then x - 0x5f else 0)

def rejected (op replacement : Nat) :=
  let bad := mutate op replacement code 0
  bad != code && !DAG.accepts dispatch.read witness cuts bad

theorem selectorChanged : rejected 0x14 0x10 = true := by decide +kernel
theorem paymentIgnored : rejected 0x34 0x5f = true := by decide +kernel
theorem revertRemoved : rejected 0xfd 0xf3 = true := by decide +kernel
end Verified

/-- info: 'Tarn.Tx.External.dispatch_encodeCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms External.dispatch_encodeCall
/-- info: 'Tarn.Tx.External.runs_encodeCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms External.runs_encodeCall

/-- info: 'Tarn.Tx.View.preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms View.preserves

-- These terms must fail during elaboration, even before reification.
#check_failure (show View Unit from sstore 0 1)
#check_failure (show View Unit from tstore 0 1)
#check_failure (show View Unit from logWords [] [])
#check_failure (show View (Bool × List Nat) from call ⟨0, 0, []⟩)
#check_failure (Vault.credit.get true)
#check_failure (Vault.owner.set false)
#check_failure (Vault.active.set (0 : Tarn.U256))

namespace Verified
theorem viewReadChanged : rejected 0x54 0x5c = true := by decide +kernel
theorem writeChanged : rejected 0x55 0x5d = true := by decide +kernel
theorem mappingChanged : rejected 0x20 0x01 = true := by decide +kernel
theorem eventChanged : rejected 0xa3 0xa2 = true := by decide +kernel
end Verified

namespace Context
tx_segments contextEntry code witness cuts states []
tx_encoded_call contextEntry code

/-- info: 'Context.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Context.encodedCall

def rejected (op : Nat) :=
  let bad := Verified.mutate op 0x5f code 0
  bad != code && !DAG.accepts contextEntry.read witness cuts bad

set_option maxHeartbeats 8000000 in
theorem contextChanged :
    [0x32,0x3a,0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x4a].all rejected = true :=
  by decide +kernel
end Context

namespace Metadata
tx_segments metadata code witness cuts states []
tx_encoded_call metadata code

/-- info: 'Metadata.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Metadata.encodedCall

-- Change a byte of a PUSH literal in the string body after the selector.
private def changeString : List Nat → List Nat
  | op :: b :: rest =>
    if 0x63 ≤ op ∧ op ≤ 0x7f then op :: (b ^^^ 1) :: rest
    else op :: changeString (b :: rest)
  | xs => xs

def bad := code.take 32 ++ changeString (code.drop 32)
theorem stringChanged :
    (bad != code && !DAG.accepts metadata.read witness cuts bad) = true := by decide +kernel
end Metadata

-- The same normalization also applies to an unwrapped plain_kernel entry.
open Tarn in
def plainTyped : Tx (List Nat) := tarn_do
  let input ← (liftM (Core.callWord 0 : Surface.Pure Nat) : View Nat)
  let credit ← Vault.amount.get
  Vault.amount.set credit
  return [input, credit.val]

plain_kernel plainTyped
/-- info: 'plainTyped.run_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms plainTyped.run_eq
