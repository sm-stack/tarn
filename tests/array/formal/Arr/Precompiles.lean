import Adder.Surface.Read

namespace Arr
open Adder

def power (cd : Call) (x e m : Nat) : May (List Nat) := kernel_do
  match modexpWord cd x e m with
  | none => throw []
  | some v => return [v]

def sha (cd : Call) (off n : Nat) : May (List Nat) := kernel_do
  match precompileWord cd .sha256 (dataBytes cd off (wand n 127)) with
  | none => throw []
  | some v => return [v]

plain_kernel power
plain_kernel sha

/-- info: 'Arr.power.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms power.outcome

/-- info: 'Arr.sha.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sha.outcome

end Arr
