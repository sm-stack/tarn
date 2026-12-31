import Tarn.Proof.Rom

namespace Tarn.Kernel.PureCall

theorem precompile_addr_lt {addr : Nat} {p : Precompile} (hp : Precompile.ofAddr addr = some p) :
    addr < 2^160 := by
  unfold Precompile.ofAddr at hp
  split at hp <;> first | decide | contradiction

theorem padded (mem : Nat → Nat) (d : Nat) (out : List Nat) :
    loadWord (copyBytes out d (min 32 out.length) (storeWord mem d 0)) d =
      beNat ((out.take 32).map (· % 256) ++ List.replicate (32 - out.length) 0) 0 := by
  let m := copyBytes out d (min 32 out.length) (storeWord mem d 0)
  let k := min 32 out.length
  have head : bytesAt m d k = (out.take 32).map (· % 256) := by
    have f := bytesAt_list (fun i => out.getD (i-d) 0) (out.take 32) d (fun i hi => by
      rw [List.length_take] at hi
      rw [Nat.add_sub_cancel_left,getD_of_lt out (by omega),getD_of_lt (out.take 32) (by simp; omega),
          List.getElem_take])
    rw [List.length_take] at f
    rw [← f]
    apply bytesAt_congr
    intro i hi
    unfold k at hi
    simp only [m,copyBytes,Nat.min_eq_left (Nat.min_le_right 32 out.length),
      ite_eq_left (And.intro (Nat.le_add_right d i) (Nat.add_lt_add_left hi d)),Nat.mod_mod]
  have tail : bytesAt m (d+k) (32-out.length) = List.replicate (32-out.length) 0 := by
    have zero : bytesOf 32 0 = List.replicate 32 0 := by decide
    have h : ∀ n o, bytesAt (fun _ => 0) o n = List.replicate n 0 := by
      intro n
      induction n with
      | zero => intro o; rfl
      | succ n ih => intro o; rw [bytesAt, ih, List.replicate_succ]
    rw [← h _ 0]
    apply bytesAt_congr
    intro i hi
    unfold k
    simp only [m,copyBytes,ite_eq_right (by omega : ¬(d ≤ d+min 32 out.length+i ∧
      d+min 32 out.length+i < d+min (min 32 out.length) out.length))]
    rw [storeWord_in _ _ _ (by omega) (by omega),zero]
    rw [getD_of_lt _ (by rw [List.length_replicate]; omega),List.getElem_replicate]
  change beNat (bytesAt m d 32) 0 = _
  rw [show bytesAt m d 32 = _ from (congrArg (bytesAt m d)
    (show 32 = k+(32-out.length) by unfold k; omega)).trans (bytesAt_add ..), head, tail]

end Tarn.Kernel.PureCall
