/- Replace the fourteen iterations inside handoff by an ArkLib claim.
   The transcript, work check and cap reads are left unchanged. -/
import Batch

open Airbender Whir Tarn.Surface
namespace AirBridge
open State (point valid seed cursor claim weight)
open Oracle (cap)

abbrev Registers := Array ℕ × ℕ × ℕ

def registers (s : Array ℕ) (r i : ℕ) : Registers :=
  ((prefixState s r i).1, accumulator s r i, (prefixState s r i).2)

def step (r i : ℕ) (regs : Registers) : Registers :=
  let t := regs.1.set! (Oracle.gamma i) regs.2.2
  (t, batchStep regs.2.1 regs.2.2 (columnValue t i), mul regs.2.2 r)

def wordLoop (s : Array ℕ) (r : ℕ) : Pure Registers :=
  StdDo.run (forIn [:14] (s, 0, 1) fun i regs => pure (.yield (step r i regs)))

theorem loop_eq (s : Array ℕ) (r : ℕ) :
    wordLoop s r = pure (registers s r 14) := by
  funext cd
  let f := fun left (regs : Registers) =>
    (Except.ok (ForInStep.yield (step r (0 + (14 - min left 14) * 1) regs)) : Tarn.May _)
  have aux (k i : ℕ) (h : i+k = 14) :
      Tarn.loopExc f k (registers s r i) = .ok (registers s r 14) := by
    induction k generalizing i with
    | zero => rw [show i = 14 by omega]; rfl
    | succ k ih =>
      rw [Tarn.loopExc]
      dsimp only [f]
      rw [show 14 - min (k+1) 14 = i by omega]
      rw [Nat.mul_one, Nat.zero_add]
      exact ih (i+1) (by omega)
  with_unfolding_all exact aux 14 0 rfl

section
open scoped Tarn.Surface.WordOps
def handoffLoop (batch : Array Nat → Nat → Pure Registers)
    (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let mut h := s[seed]
    for i in [0:3] do
      h ← Pure.keccakNat [h]
      s[point 22+i] := challenge h
    let (d, ok) ← work h (whirStart-8) 32
    s[valid] := s[valid] &&& ok
    h ← Pure.keccakNat [d]
    let pair ← batch s (challenge h)
    s := pair.1
    for i in [0:16] do
      s[cap i] := loadWord (285+25*i) &&& digestMask
    s[seed] := h
    s[cursor] := whirStart
    s[weight] := 1
    s[claim] := reduce pair.2.1
    return s
end

theorem handoff_loop : handoff = handoffLoop wordLoop := rfl

noncomputable def arkLoop {n : ℕ} (w : Fin 14 → EvaluableWeight F n)
    (s : Array ℕ) (r : ℕ) : Pure Registers :=
  pure ((prefixState s r 14).1, (LinearClaim.combine (powers r) (claims s r w)).value.val,
    (prefixState s r 14).2)

private theorem bind_pure {α β : Type} (x : α) (k : α → StdDo.Action β) :
    @Bind.bind StdDo.Action _ α β (pure x : Pure α) k = k x := by
  with_unfolding_all rfl

theorem handoff_eq {n : ℕ} (w : Fin 14 → EvaluableWeight F n) :
    handoff = handoffLoop (arkLoop w) := by
  have claim_eq (s : Array ℕ) (r : ℕ) :
      reduce (LinearClaim.combine (powers r) (claims s r w)).value.val =
        reduce (accumulator s r 14) := by
    rw [← handoff_combine, ZMod.val_natCast]
    change _ % p = _ % p
    simp only [show ∀ x, reduce x = x % p from fun _ => rfl, Nat.mod_mod]
  rw [handoff_loop]
  funext input
  simp only [handoffLoop, loop_eq, arkLoop, bind_pure, registers, claim_eq]

end AirBridge
