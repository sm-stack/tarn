import Adder.Precompile
import Adder.Export

namespace Adder
open Kernel

example : opInstr 0x5a = none := by decide +kernel
example : opInstr 0xfa = some .staticcall := by decide +kernel

example (μ : Nat) (c : Ctx) (pc : Nat) (s : CState) (w : List Nat) :
    cexec μ c .staticcall pc s w = .fail := rfl

example (p : Precompile) : Precompile.ofAddr p.addr = some p := by
  cases p <;> decide +kernel

example (cd : Call) (g a : Nat) (h : g ≠ W - 1) :
    execI cd [] .staticcall 1 ⟨0,[g,a,0,0,0,32],fun _ => 0⟩ = .fail := by
  simp [execI,h]

example (cd : Call) (a : Nat) (h : Precompile.ofAddr a = none) (empty : cd.chain.codeAt a = []) :
    execI cd [] .staticcall 1 ⟨0,[W-1,a,0,0,0,32],fun _ => 0⟩ = .fail := by
  simp [execI,h,empty]

example : [0,18,255,257,W-1].all (fun a => (Precompile.ofAddr a).isNone) = true := by
  decide +kernel

example : (List.range 5).map (copyBytes [257,2] 1 3 (fun _ => 9)) = [9,1,2,9,9] := by
  decide +kernel

example : (List.range 5).map (copyBytes [257,2] 1 1 (fun _ => 9)) = [9,1,9,9,9] := by
  decide +kernel

/-- info: 'Adder.Kernel.PureCall.call_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PureCall.call_to
end Adder
