-- SPDX-License-Identifier: MIT
/- The bytes carried by the two loops, including the partial word at
   the end. No assumption about the high bytes of that word. -/
import Main

namespace Base64
open Tarn hiding dispatch
open Tarn.Tx

theorem sub_eq {a b : Nat} (lt : a < 2^256) (le : b ≤ a) : wsub a b = a - b := by
  unfold wsub
  omega

theorem mul_eq {a b : Nat} (lt : a * b < 2^256) : wmul a b = a * b := Nat.mod_eq_of_lt lt

theorem add_eq {a b : Nat} (lt : a + b < 2^256) : wadd a b = a + b := Nat.mod_eq_of_lt lt

theorem shr_bytes {n x : Nat} (h : n < 32) : wshr (8*n) x = x / 256^n := by
  rw [wshr, ite_eq_left (by omega), Nat.pow_mul]

private theorem congr_bytes {n x y : Nat} (h : x % 256^n = y % 256^n) :
    bytesOf n x = bytesOf n y := by
  have one (v : Nat) := Kernel.bytesOf_beNat _ (Kernel.bytesOf_lt n v)
  simp only [Kernel.bytesOf_length, Kernel.beNat_bytesOf] at one
  exact (one x).symm.trans ((congrArg (bytesOf n) h).trans (one y))

theorem pack_bytes {a b x y : Nat} (room : a + b ≤ 32) (few : b < 32) (fits : y < 256^b) :
    bytesOf (a+b) (wadd (wshl (8*b) x) y) = bytesOf a x ++ bytesOf b y := by
  have dvd : 256^(a+b) ∣ 2^256 := Nat.pow_dvd_pow 256 room
  have pos : 0 < 256^b := Nat.pow_pos (by decide)
  have eq : bytesOf (a+b) (wadd (wshl (8*b) x) y) = bytesOf (a+b) (256^b*x+y) := by
    apply congr_bytes
    rw [wadd, wshl, ite_eq_left (by omega), Nat.pow_mul, Nat.mod_add_mod, Nat.mod_mod_of_dvd _ dvd]
    rw [Nat.mul_comm x]
  rw [eq, Kernel.bytesOf_split, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.mul_add_div pos,
    Nat.div_eq_of_lt fits, Nat.add_zero]
  exact congrArg (bytesOf a x ++ ·) (congr_bytes (Nat.mul_add_mod _ _ _))

theorem pack_val {x : Nat} : (Word256.ofNat x : U256).val = x % 2^256 := rfl

theorem words_more (out : List Nat) (x : Nat) :
    wordsBytes (out ++ [x]) = wordsBytes out ++ bytesOf 32 x := by
  rw [← Kernel.flatMap_wordBytes, List.flatMap_append, Kernel.flatMap_wordBytes]
  simp [Kernel.wordBytes_eq]

theorem zero_bytes (n : Nat) : bytesOf n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.add_comm n 1, Kernel.bytesOf_split, ih, Nat.shiftRight_eq_div_pow, Nat.zero_div]
    rfl

def held (out : List Nat) (last : U256) (used : Nat) : List Nat :=
  wordsBytes out ++ bytesOf used last.val

theorem finished (size used : Nat) (out : List Nat) (last : U256) (cd : TxCall) (s : Own)
    (few : used < 32) :
    finish size used out last cd s =
      output (wordsBytes [32,size] ++ (held out last used ++ Tx.padding used)) s := by
  unfold finish held
  by_cases z : used = 0
  · subst used
    rw [ite_eq_left rfl]
    simp only [show bytesOf 0 last.val = [] from rfl, show Tx.padding 0 = [] from rfl, List.append_nil]
    rfl
  rw [ite_eq_right z]
  have pad : Tx.padding used = bytesOf (32-used) 0 := by
    rw [Tx.padding, Nat.mod_eq_of_lt few, Nat.mod_eq_of_lt (by omega), zero_bytes]
  have eq := pack_bytes (a := used) (b := 32-used) (x := last.val) (y := 0) (by omega)
    (by omega) (Nat.pow_pos (by decide))
  rw [show used + (32-used) = 32 by omega, wadd, Nat.add_zero, wshl, ite_eq_left (by omega), Nat.mod_mod] at eq
  rw [pad, sub_eq (by decide) (by omega), mul_eq (by omega), wshl, ite_eq_left (by omega), eq]
  simp only [List.append_assoc]
  rfl

theorem bind_ok {α β : Type} {x : Tx α} {k : α → Tx β} {a : α} {cd : TxCall} {s : Own}
    (h : x cd s = .pure a s) : (x >>= k) cd s = k a cd s := by
  show Run.bind (x cd s) _ = _
  rw [h]
  rfl

theorem req_ok {α : Type} {p : Prop} [Decidable p] {k : Tx α} {cd : TxCall} {s : Own} (h : p) :
    (Core.req (decide p) [] >>= fun _ => k : Tx α) cd s = k cd s := by
  unfold Core.req
  rw [decide_eq_true h]
  rfl

/-- A loop that appends one group to the answer at each turn. -/
theorem collect {n : Nat} {f : Nat → List Nat × U256 → Tx (ForInStep (List Nat × U256))}
    {cd : TxCall} {s : Own} (used : Nat → Nat) (group : Nat → List Nat) (start : used 0 = 0)
    (step : ∀ i, i < n → ∀ out last, ∃ b, f i (out,last) cd s = .pure (.yield b) s ∧
      held b.1 b.2 (used (i+1)) = held out last (used i) ++ group i) :
    ∃ b, (forIn (⟨0,n,1,Nat.zero_lt_one⟩ : Std.Legacy.Range) ([],0) f : Tx _) cd s = .pure b s ∧
      held b.1 b.2 (used n) = (List.range n).flatMap group := by
  have size : Std.Legacy.Range.size ⟨0,n,1,Nat.zero_lt_one⟩ = n := by simp [Std.Legacy.Range.size]
  show ∃ b, Core.forLoop (m := Tx) (Std.Legacy.Range.size ⟨0,n,1,Nat.zero_lt_one⟩) ([],0) _ cd s = _ ∧ _
  rw [size]
  unfold Core.forLoop
  suffices ∀ k, k ≤ n → ∀ a : List Nat × U256, held a.1 a.2 (used (n-k)) = (List.range (n-k)).flatMap group →
      ∃ b, turns _ k a cd s = .pure b s ∧ held b.1 b.2 (used n) = (List.range n).flatMap group from
    this n (Nat.le_refl _) ([],0) (by rw [Nat.sub_self, start]; rfl)
  intro k
  induction k with
  | zero => exact fun _ a h => ⟨a,rfl,h⟩
  | succ k ih =>
    rintro le ⟨out,last⟩ h
    have here : f (0 + (n - min (k+1) n) * 1) = f (n - (k+1)) := by
      rw [Nat.min_eq_left le, Nat.mul_one, Nat.zero_add]
    obtain ⟨b,run,more⟩ := step (n - (k+1)) (by omega) out last
    obtain ⟨c,rest,q⟩ := ih (by omega) b (by
      rw [show n - k = n - (k+1) + 1 by omega, more, h, List.range_succ, List.flatMap_append]
      simp)
    refine ⟨c,?_,q⟩
    show Run.bind (Run.bind (Run.bind (f (0 + (n - min (k+1) n) * 1) (out,last) cd s) _) _) _ = _
    rw [here, run]
    exact rest

end Base64
