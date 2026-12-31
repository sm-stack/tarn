import Tarn.Proof.Frame

namespace Tarn.Kernel.Rom

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

def trace (c : Ctx) : List Instr → Nat → Option Nat
  | [], pc => some pc
  | i :: rest, pc =>
    match c.instr pc with
    | some (j,d) => if i = j then trace c rest (pc+d) else none
    | none => none

/-- Interpret a short block with the actual EVM instruction semantics. -/
inductive Block (cd : Call) (code : List Nat) :
    List Instr → List Nat → (Nat → Nat) → List Nat → (Nat → Nat) → Prop
  | nil {s m} : Block cd code [] s m s m
  | cons {i is s m t n u p}
      (step : ∀ pc d, execI cd code i (pc+d) ⟨pc,s,m⟩ = .next ⟨pc+d,t,n⟩)
      (tail : Block cd code is t n u p) : Block cd code (i::is) s m u p

theorem Block.append {code is js s m t n u p}
    (a : Block cd code is s m t n) (b : Block cd code js t n u p) :
    Block cd code (is ++ js) s m u p := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

def lost (dest w : Nat) : Seg := ⟨.gone dest,w,.any,0⟩

end Tarn.Kernel.Rom
