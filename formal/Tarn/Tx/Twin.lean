/- Structural equality of graph nodes, shared by interval analysis and storage forwarding. -/
import Tarn.Tx.Narrow

namespace Tarn.Tx.DAG
open Kernel

private def all2 (p : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => p x y && all2 p xs ys
  | _,_ => false

/-- Two lists of operands, of nodes `x` and `y`, alike in every place. -/
private def alike (p : Nat → Nat → Bool) (x y : Nat) (xs ys : List Nat) : Bool :=
  allBelowB x xs && allBelowB y ys && all2 p xs ys

/-- Nodes `x` and `y` are one value by their form. -/
def twin (c : Ctx) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,x,y => Nat.beq x y || match c.node x,c.node y with
    | some (.num a),some (.num b) | some (.word a),some (.word b) => Nat.beq a b
    | some (.read a),some (.read b) => alike (twin c n) x y [a] [b]
    | some (.op o xs),some (.op o' ys) => decide (o = o') && alike (twin c n) x y xs ys
    | some (.keccak xs),some (.keccak ys) => alike (twin c n) x y xs ys
    | some (.hash xs cs),some (.hash ys ds) => decide (cs = ds) && alike (twin c n) x y xs ys
    | _,_ => false

variable {g : Nodes} {c : Ctx} {cd : TxCall}

private theorem all2_map {p : Nat → Nat → Bool} {f : Nat → Nat} (h : ∀ x y, p x y = true → f x = f y) :
    ∀ xs ys, all2 p xs ys = true → xs.map f = ys.map f
  | [],[],_ => rfl
  | x::xs,y::ys,e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [List.map_cons,List.map_cons,h x y a,all2_map h xs ys b]
  | [],_::_,e | _::_,[],e => by cases e

private theorem alike_ok {p : Nat → Nat → Bool} {f : Nat → Nat} (h : ∀ x y, p x y = true → f x = f y) {x y xs ys}
    (e : alike p x y xs ys = true) : allBelow x xs ∧ allBelow y ys ∧ xs.map f = ys.map f := by
  simp only [alike,Bool.and_eq_true] at e
  exact ⟨allBelowB_sound _ e.1.1,allBelowB_sound _ e.1.2,all2_map h xs ys e.2⟩

theorem twin_ok (hc : CtxOk g c) (e : Kernel.Env) : ∀ n x y, twin c n x y = true → value g cd e x = value g cd e y
  | 0,_,_,h => by cases h
  | n+1,x,y,h => by
    rw [twin,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]
    have ih := twin_ok hc e n
    unfold value at ih ⊢
    split at h
    · rename_i a b ha hb
      rw [Kernel.den_num _ _ _ _ _ (ctx_node hc ha),Kernel.den_num _ _ _ _ _ (ctx_node hc hb),Nat.eq_of_beq_eq_true h]
    · rename_i a b ha hb
      rw [Kernel.den_word _ _ _ _ _ (ctx_node hc ha),Kernel.den_word _ _ _ _ _ (ctx_node hc hb),Nat.eq_of_beq_eq_true h]
    · rename_i a b ha hb
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_read _ _ _ _ _ (ctx_node hc ha) la.1,Kernel.den_read _ _ _ _ _ (ctx_node hc hb) lb.1]
      exact congrArg _ (List.cons.inj eq).1
    · rename_i o xs o' ys ha hb
      obtain ⟨op,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_op _ _ _ _ _ (ctx_node hc ha) la,Kernel.den_op _ _ _ _ _ (ctx_node hc hb) lb,of_decide_eq_true op,eq]
    · rename_i xs ys ha hb
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_keccak _ _ _ _ _ (ctx_node hc ha) la,Kernel.den_keccak _ _ _ _ _ (ctx_node hc hb) lb,eq]
    · rename_i xs cs ys ds ha hb
      obtain ⟨cuts,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_hash _ _ _ _ _ (ctx_node hc ha) la,Kernel.den_hash _ _ _ _ _ (ctx_node hc hb) lb,of_decide_eq_true cuts,eq]
    · cases h

end Tarn.Tx.DAG
