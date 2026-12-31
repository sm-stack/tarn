/- Bound a rounded count even if an intermediate difference can wrap.
   Carry a constant addend down to the subtraction before taking an upper
   bound. A branchless selection can take either arm, with the same addend. -/
import Tarn.Tx.Bounds
import Tarn.Tx.Twin

namespace Tarn.Tx.DAG
open Kernel

namespace Bounds

/-- Recognize x XOR (bit * (x XOR y)). The two copies of x may have
    different node numbers. -/
private def other (c : Ctx) (of : Nat → Bounds) (x m : Nat) : Option Nat :=
  match c.node m with
  | some (.op .mul [b,t]) =>
    match c.node t with
    | some (.op .xor [a,y]) =>
      cond (allBelowB m [b,t] && allBelowB t [a,y] && Nat.ble (of b).hi 1 && twin c 8 x a)
        (some y) none
    | _ => none
  | _ => none

private def biased (c : Ctx) (of : Nat → Bounds) : Nat → Nat → Nat → Nat
  | 0,n,d => (of n).hi + d
  | k+1,n,d =>
    let fallback := (of n).hi + d
    match c.node n with
    | some (.op .add [x,y]) =>
      cond (allBelowB n [x,y])
        (match c.node y with
         | some (.num a) => biased c of k x (a+d)
         | _ => (of x).hi + biased c of k y d) fallback
    | some (.op .sub [x,y]) =>
      cond (allBelowB n [x,y] && Nat.ble (of y).hi d) ((of x).hi + d) fallback
    | some (.op .xor [x,m]) =>
      cond (allBelowB n [x,m])
        (match other c of x m with
         | some y => max (biased c of k x d) (biased c of k y d)
         | none => fallback) fallback
    | _ => fallback

/-- The numerator alone bounds an unsigned quotient, including division by zero. -/
private def quotient (c : Ctx) (upper : Nat → Nat) (n : Nat) : Nat :=
  match c.node n with
  | some (.op .div [x,y]) => cond (allBelowB n [x,y]) (upper x) (upper n)
  | _ => upper n

variable {g : Nodes} {cd : TxCall} {e : Kernel.Env} {of : Nat → Bounds}
  (ok : ∀ i, (of i).Has (value g cd e i)) (lt : ∀ i, value g cd e i < W)
private theorem binary {n x y : Nat} {op : Op}
    (nd : (bare g).node n = some (.op op [x,y])) (l : allBelowB n [x,y] = true) :
    value g cd e n = op.eval [value g cd e x,value g cd e y] :=
  Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd) (allBelowB_sound _ l)

include ok lt

private theorem other_ok {x m y} (h : other (bare g) of x m = some y) :
    value g cd e x ^^^ value g cd e m = value g cd e x ∨
    value g cd e x ^^^ value g cd e m = value g cd e y := by
  unfold other at h
  split at h
  · rename_i b t hm
    split at h
    · rename_i a z ht
      cases test : allBelowB m [b,t] && allBelowB t [a,z] && Nat.ble (of b).hi 1 && twin (bare g) 8 x a <;> rw [test] at h
      · cases h
      cases h
      simp only [Bool.and_eq_true] at test
      obtain ⟨⟨⟨lm,lt'⟩,bit⟩,same⟩ := test
      have prod : value g cd e m = (value g cd e b * value g cd e t) % W :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) hm) (allBelowB_sound _ lm)
      have diff : value g cd e t = value g cd e a ^^^ value g cd e y :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) ht) (allBelowB_sound _ lt')
      have small := Nat.le_trans (ok b).2 (Nat.le_of_ble_eq_true bit)
      rcases show value g cd e b = 0 ∨ value g cd e b = 1 by omega with zero | one
      · left; simp [prod,zero]
      · right
        rw [prod,one,Nat.one_mul,Nat.mod_eq_of_lt (lt t),diff,← twin_ok (bare_ok g) e _ _ _ same,
          ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · contradiction
  · contradiction

private theorem biased_ok : ∀ k n d, (value g cd e n + d) % W ≤ biased (bare g) of k n d
  | 0,n,d => Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add_right (ok n).2 _)
  | k+1,n,d => by
    have fallback : (value g cd e n + d) % W ≤ (of n).hi + d :=
      Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add_right (ok n).2 _)
    rw [biased]
    split
    · rename_i x y nd
      cases l : allBelowB n [x,y]
      · exact fallback
      have sum : value g cd e n = (value g cd e x + value g cd e y) % W :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd) (allBelowB_sound _ l)
      rw [Bool.cond_true,sum,Nat.mod_add_mod,Nat.add_assoc]
      split
      · rename_i a num
        have eq : value g cd e y = a := Kernel.den_num P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) num)
        rw [eq]
        exact biased_ok k x (a+d)
      · rw [← Nat.add_mod_mod]
        exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add (ok x).2 (biased_ok k y d))
    · rename_i x y nd
      cases l : allBelowB n [x,y] && Nat.ble (of y).hi d
      · exact fallback
      obtain ⟨below,le⟩ := Bool.and_eq_true_iff.mp l
      have sub : value g cd e n = (value g cd e x + W - value g cd e y) % W :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd) (allBelowB_sound _ below)
      have hy := Nat.le_trans (ok y).2 (Nat.le_of_ble_eq_true le)
      have := lt y
      rw [Bool.cond_true,sub,Nat.mod_add_mod,
        show value g cd e x + W - value g cd e y + d = value g cd e x + (d - value g cd e y) + W by omega,
        Nat.add_mod_right]
      exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add (ok x).2 (Nat.sub_le ..))
    · rename_i x m nd
      cases l : allBelowB n [x,m]
      · exact fallback
      rw [Bool.cond_true]
      split
      · rename_i y h
        have sel : value g cd e n = value g cd e x ^^^ value g cd e m :=
          Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) nd) (allBelowB_sound _ l)
        rcases other_ok ok lt h with hx | hy
        · rw [sel,hx]; exact Nat.le_trans (biased_ok k x d) (Nat.le_max_left _ _)
        · rw [sel,hy]; exact Nat.le_trans (biased_ok k y d) (Nat.le_max_right _ _)
      · exact fallback
    · exact fallback

omit ok lt in
private theorem div_le (x y bound : Nat) (small : x < W) (h : (x + 0) % W ≤ bound) :
    Op.div.eval [x,y] ≤ bound := by
  rw [Nat.add_zero,Nat.mod_eq_of_lt small] at h
  show (if y = 0 then 0 else x / y) ≤ bound
  split
  · exact Nat.zero_le _
  · exact Nat.le_trans (Nat.div_le_self ..) h

omit ok in
private theorem quotient_ok (upper : Nat → Nat) (hu : ∀ x, (value g cd e x + 0) % W ≤ upper x)
    (n : Nat) : value g cd e n ≤ quotient (bare g) upper n := by
  have fallback := hu n
  rw [Nat.add_zero,Nat.mod_eq_of_lt (lt n)] at fallback
  unfold quotient
  split
  · rename_i x y nd
    cases h : allBelowB n [x,y]
    · exact fallback
    rw [Bool.cond_true, binary nd h]
    exact div_le _ _ _ (lt x) (hu x)
  · exact fallback

def rounded (c : Ctx) (of : Nat → Bounds) (depth n : Nat) : Nat :=
  quotient c (fun x => biased c of depth x 0) n

theorem rounded_ok (depth n : Nat) : value g cd e n ≤ rounded (bare g) of depth n :=
  quotient_ok lt (fun x => biased (bare g) of depth x 0) (fun x => biased_ok ok lt depth x 0) n

end Bounds
end Tarn.Tx.DAG
