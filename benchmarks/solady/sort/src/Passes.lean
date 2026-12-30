-- SPDX-License-Identifier: MIT
/- What puts an array in order: an insertion among the elements that are `gap`
   apart, and the passes of them that are the two sorts of Main.lean. -/
import Reads

namespace Sorted
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface SolidityABI

/-! ### Steps of a run -/

/-- What `x` does in the call is as `Post` says. -/
def At {α : Type} (x : Tx α) (cd : TxCall) (s : Own) (Post : RunWith α → Prop) : Prop := Post (x cd s)

theorem at_ok {α β : Type} {x : Tx α} {k : α → Tx β} {a : α} {cd : TxCall} {s : Own} {Post : RunWith β → Prop}
    (h : x cd s = .pure a s) (rest : At (k a) cd s Post) : At (x >>= k) cd s Post := by
  show Post _
  rw [bind_ok h]
  exact rest

/-- What a turn comes to: `P` for the next one, or `Q` after a `break`. -/
def Turn {σ : Type} (P Q : σ → Prop) (s : Own) (r : RunWith (ForInStep σ)) : Prop :=
  (∃ b, r = .pure (.yield b) s ∧ P b) ∨ ∃ b, r = .pure (.done b) s ∧ Q b

theorem at_loop {σ β : Type} {n : Nat} {init : σ} {f : Nat → σ → Tx (ForInStep σ)} {k : σ → Tx β} {cd : TxCall} {s : Own}
    {Post : RunWith β → Prop} (P : Nat → σ → Prop) (Q : σ → Prop) (start : P 0 init)
    (turn : ∀ i, i < n → ∀ a, P i a → At (f i a) cd s (Turn (P (i+1)) Q s)) (last : ∀ a, P n a → Q a)
    (rest : ∀ b, Q b → At (k b) cd s Post) :
    At ((forIn (⟨0,n,1,Nat.zero_lt_one⟩ : Std.Legacy.Range) init f : Tx σ) >>= k) cd s Post := by
  obtain ⟨b,run,q⟩ := loop P Q start turn last
  exact at_ok run (rest b q)

theorem get_ok {t : Array U256} {i : Nat} (h : i < t.size) (cd : TxCall) (s : Own) : (Checked.get t i : Tx U256) cd s = .pure t[i]! s := by
  unfold Checked.get
  rw [ite_eq_left h]
  rfl

theorem set_ok {t : Array U256} {i : Nat} (h : i < t.size) (x : U256) (cd : TxCall) (s : Own) :
    (Checked.set t i x : Tx (Array U256)) cd s = .pure (t.set! i x) s := by
  unfold Checked.set
  rw [ite_eq_left h]
  rfl

theorem of_val {n : Nat} (h : n < 2^256) : (Word256.ofNat n : U256).val = n := Nat.mod_eq_of_lt h

/-! ### Tables -/

theorem at_set (t : Array U256) (i j : Nat) (x : U256) (h : i < t.size) : (t.set! i x)[j]! = if j = i then x else t[j]! := by
  by_cases e : j = i
  · subst e
    rw [ite_eq_left rfl]
    simp [h]
  · rw [ite_eq_right e]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Ne.symm e]

theorem size_set (t : Array U256) (i : Nat) (x : U256) : (t.set! i x).size = t.size := by simp

theorem at_push (t : Array U256) (j : Nat) (x : U256) (h : j ≤ t.size) : (t.push x)[j]! = if j = t.size then x else t[j]! := by
  rw [getElem!_pos (t.push x) j (show j < (t.push x).size by rw [Array.size_push]; omega)]
  by_cases e : j = t.size
  · subst e
    rw [ite_eq_left rfl, Array.getElem_push_eq]
  · rw [ite_eq_right e, getElem!_pos t j (by omega), Array.getElem_push_lt (by omega)]

/-- An element that moves from `j` to `i`, with `x` where it was, is one of the
    same elements in another order. -/
theorem moved (t : Array U256) (i j : Nat) (x : U256) (hi : i < t.size) (hj : j < t.size) (ne : i ≠ j) :
    ((t.set! i t[j]!).set! j x).Perm (t.set! i x) := by
  have : (t.set! i t[j]!).set! j x = (t.set! i x).swap i j (by simpa using hi) (by simpa using hj) := by
    refine Array.ext (by simp) fun k h1 h2 => ?_
    have h : k < t.size := by simpa using h1
    rw [← getElem!_pos _ k h1, at_set _ _ _ _ (by simpa using hj), at_set _ _ _ _ hi, Array.getElem_swap]
    have a := at_set t i i x hi
    have b := at_set t i j x hi
    have c := at_set t i k x hi
    rw [getElem!_pos _ _ (by simpa using hi)] at a
    rw [getElem!_pos _ _ (by simpa using hj)] at b
    rw [getElem!_pos _ _ (by simpa using h)] at c
    rw [a, b, c]
    by_cases e1 : k = j <;> by_cases e2 : k = i <;> simp_all
  rw [this]
  exact Array.swap_perm _ _

/-- Elements that are `g` apart are in order, up to the one at `n`. -/
def Apart (g n : Nat) (t : Array U256) : Prop := ∀ j, g ≤ j → j < n → t[j-g]!.val ≤ t[j]!.val

/-! ### An insertion -/

theorem insert_ok (t : Array U256) (g p : Nat) (x : U256) (cd : TxCall) (s : Own) (pos : 0 < g) (inside : p < t.size)
    (small : t.size < 2^256) (order : Apart g p t) :
    ∃ r, insert t g p x cd s = .pure r s ∧ r.size = t.size ∧ r.Perm (t.set! p x) ∧ Apart g (p+1) r := by
  suffices At (insert t g p x) cd s fun o => ∃ r, o = .pure r s ∧ r.size = t.size ∧ r.Perm (t.set! p x) ∧ Apart g (p+1) r from this
  unfold insert
  have div : wdiv p g = p / g := by unfold wdiv; split <;> simp_all
  rw [div]
  refine at_loop
    (fun k r => r.2.val + k * g = p ∧ r.1.size = t.size ∧ (r.1.set! r.2.val x).Perm (t.set! p x) ∧
      (∀ j, g ≤ j → j ≤ p → j ≠ r.2.val → j ≠ r.2.val + g → r.1[j-g]!.val ≤ r.1[j]!.val) ∧
      (r.2.val + g ≤ p → x.val < r.1[r.2.val+g]!.val ∧ (g ≤ r.2.val → r.1[r.2.val-g]!.val ≤ r.1[r.2.val+g]!.val)))
    (fun r => r.2.val ≤ p ∧ r.1.size = t.size ∧ (r.1.set! r.2.val x).Perm (t.set! p x) ∧
      (∀ j, g ≤ j → j ≤ p → j ≠ r.2.val → j ≠ r.2.val + g → r.1[j-g]!.val ≤ r.1[j]!.val) ∧
      (r.2.val + g ≤ p → x.val < r.1[r.2.val+g]!.val) ∧ (g ≤ r.2.val → r.1[r.2.val-g]!.val ≤ x.val))
    ?_ ?_ ?_ ?_
  · have v : (Word256.ofNat p : U256).val = p := of_val (by omega)
    simp only [v]
    refine ⟨by omega,trivial,.refl _,fun j a b c _ => order j a (by omega),fun h => by omega⟩
  · rintro k lt ⟨u,h⟩ ⟨at_,size,perm,ord,near⟩
    simp only at at_ size perm ord near
    have room : (k+1) * g ≤ p := (Nat.le_div_iff_mul_le pos).mp lt
    rw [Nat.succ_mul] at room
    have bound := h.bound
    have below : wsub h.val g = h.val - g := sub_eq bound (by omega)
    dsimp only
    rw [below]
    refine at_ok (get_ok (by omega) cd s) ?_
    by_cases le : u[h.val-g]! ≤ x
    · rw [ite_eq_left le]
      exact .inr ⟨(u,h),rfl,by show h.val ≤ p; omega,size,perm,ord,fun h => (near h).1,fun _ => le⟩
    · rw [ite_eq_right le]
      have gt : x.val < u[h.val-g]!.val := Nat.lt_of_not_le le
      refine at_ok (set_ok (by omega) _ cd s) (.inl ⟨_,rfl,?_⟩)
      have v : (Word256.ofNat (h.val - g) : U256).val = h.val - g := of_val (by omega)
      simp only [v]
      have look (j : Nat) := at_set u h.val j u[h.val-g]! (by omega)
      refine ⟨by rw [Nat.succ_mul]; omega,(size_set ..).trans size,(moved u h.val (h.val-g) x (by omega) (by omega) (by omega)).trans perm,?_,?_⟩
      · intro j a b c d
        rw [look, look, ite_eq_right (show j ≠ h.val by omega)]
        by_cases e : j - g = h.val
        · rw [ite_eq_left e]
          have := (near (by omega)).2 (by omega)
          rw [show j = h.val + g by omega]
          exact this
        · rw [ite_eq_right e]
          exact ord j a b (by omega) (by omega)
      · intro _
        rw [show h.val - g + g = h.val by omega, look, look, ite_eq_left rfl]
        refine ⟨gt,fun a => ?_⟩
        rw [ite_eq_right (by omega)]
        exact ord (h.val - g) a (by omega) (by omega) (by omega)
  · rintro ⟨u,h⟩ ⟨at_,size,perm,ord,near⟩
    simp only at at_ size perm ord near ⊢
    have := Nat.div_add_mod p g
    have := Nat.mod_lt p pos
    rw [Nat.mul_comm] at at_
    exact ⟨by omega,size,perm,ord,fun h => (near h).1,fun _ => by omega⟩
  · rintro ⟨u,h⟩ ⟨le,size,perm,ord,above,low⟩
    simp only at le size perm ord above low ⊢
    refine ⟨_,set_ok (by omega) x cd s,(size_set ..).trans size,perm,?_⟩
    intro j a b
    rw [at_set _ _ _ _ (by omega), at_set _ _ _ _ (by omega)]
    by_cases e : j = h.val
    · subst e
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      exact low a
    · rw [ite_eq_right e]
      by_cases f : j = h.val + g
      · subst f
        rw [ite_eq_left (by omega)]
        exact Nat.le_of_lt (above (by omega))
      · rw [ite_eq_right (by omega)]
        exact ord j a (by omega) e f

/-! ### The two sorts -/

/-- The numbers in a table. -/
def numbers (t : Array U256) : List Nat := t.toList.map (·.val)

theorem numbers_ascend {t : Array U256} (h : Apart 1 t.size t) : Ascending (numbers t) := by
  have far (d : Nat) : ∀ i, i + d < t.size → t[i]!.val ≤ t[i+d]!.val := by
    induction d with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ d ih => exact fun i lt => Nat.le_trans (ih i (by omega)) (h (i+d+1) (by omega) lt)
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  have hi' : i < t.size := by simpa [numbers] using hi
  have hj' : j < t.size := by simpa [numbers] using hj
  have := far (j-i) i (by omega)
  rw [show i + (j - i) = j by omega, getElem!_pos t i hi', getElem!_pos t j hj'] at this
  simpa [numbers] using this

theorem numbers_perm {t u : Array U256} (h : t.Perm u) : (numbers t).Perm (numbers u) := h.toList.map _

theorem numbers_push (t : Array U256) (x : U256) : numbers (t.push x) = numbers t ++ [x.val] := by simp [numbers]

theorem number_mem {t : Array U256} {i : Nat} (h : i < t.size) : t[i]!.val ∈ numbers t := by
  rw [getElem!_pos t i h]
  exact List.mem_map_of_mem (Array.getElem_mem_toList h)

/-- The last element makes room for `x`, or `x` comes after it. -/
theorem swapped {t : Array U256} {n : Nat} {x last : U256} (size : t.size = n + 1) (h : t[n]! = last) :
    ((t.set! n x).push last).Perm (t.push x) := by
  have before : (t.push x)[n]! = last := by rw [at_push _ _ _ (by omega), ite_eq_right (by omega), h]
  have same : ((t.set! n x).push last) = ((t.push x).set! (n+1) (t.push x)[n]!).set! n x := by
    refine Array.ext (by simp) fun k h1 h2 => ?_
    have k1 : k ≤ n + 1 := by simp at h1; omega
    rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, before, at_push _ _ _ (by rw [size_set]; omega), at_set _ _ _ _ (by omega),
      at_set _ _ _ _ (by simp; omega), at_set _ _ _ _ (by simp; omega), at_push _ _ _ (by omega), size_set]
    by_cases a : k = n + 1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left a]
    · rw [ite_eq_right (show k ≠ t.size by omega)]
      by_cases b : k = n
      · rw [ite_eq_left b, ite_eq_left b]
      · rw [ite_eq_right b, ite_eq_right b, ite_eq_right a, ite_eq_right (show k ≠ t.size by omega)]
  have back : (t.push x).set! (n+1) x = t.push x := by
    refine Array.ext (by simp) fun k h1 h2 => ?_
    rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, at_set _ _ _ _ (by simp; omega)]
    split
    · rename_i e
      rw [e, at_push _ _ _ (by omega), ite_eq_left size.symm]
    · rfl
  rw [same]
  refine (moved (t.push x) (n+1) n x (by simp; omega) (by simp; omega) (by omega)).trans ?_
  rw [back]

/-- The elements of `xs` in order: what both sorts return. -/
def Sorts (xs out : List Nat) : Prop := Ascending out ∧ out.Perm xs

theorem insertionSort_ok (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^64) :
    ∃ t, insertionSort a cd s = returnBytes (encoded [.ofWords (numbers t)]) cd s ∧ Sorts xs (numbers t) := by
  suffices At (insertionSort a) cd s fun o => ∃ t, o = returnBytes (encoded [.ofWords (numbers t)]) cd s ∧ Sorts xs (numbers t) from this
  unfold insertionSort
  rw [lies.1]
  refine at_loop
    (fun i r => r.1.size = i ∧ (numbers r.1).Perm (xs.take i) ∧ Apart 1 i r.1 ∧ (∀ y ∈ numbers r.1, y ≤ r.2.val) ∧
      (0 < i → r.1[i-1]! = r.2) ∧ (i = 0 → r.2 = 0))
    (fun r => Sorts xs (numbers r.1)) ?_ ?_ ?_ ?_
  · exact ⟨rfl,.refl _,fun j a b => absurd b (Nat.not_lt_zero _),fun _ m => absurd m (List.not_mem_nil),fun h => absurd h (Nat.lt_irrefl _),fun _ => rfl⟩
  · rintro i lt ⟨t,last⟩ ⟨size,perm,ord,top,end_,zero⟩
    simp only at size perm ord top end_ zero
    obtain ⟨x,run,v⟩ := item lies lt s
    refine at_ok run ?_
    have grown : xs.take (i+1) = xs.take i ++ [x.val] := by rw [v, List.take_succ_eq_append_getElem lt]
    by_cases le : last ≤ x
    · rw [ite_eq_left le]
      have le : last.val ≤ x.val := le
      refine .inl ⟨(t.push x,x),rfl,by simp [size],?_,?_,?_,fun _ => ?_,fun h => by omega⟩
      · show (numbers (t.push x)).Perm _
        rw [numbers_push, grown]
        exact perm.append_right _
      · intro j a b
        show (t.push x)[j-1]!.val ≤ (t.push x)[j]!.val
        rw [at_push _ _ _ (by omega), at_push _ _ _ (by omega), ite_eq_right (by omega)]
        by_cases e : j = i
        · rw [ite_eq_left (by omega), e, end_ (by omega)]
          exact le
        · rw [ite_eq_right (by omega)]
          exact ord j a (by omega)
      · intro y m
        have m : y ∈ numbers (t.push x) := m
        rw [numbers_push] at m
        rcases List.mem_append.mp m with m | m
        · exact Nat.le_trans (top y m) le
        · exact Nat.le_of_eq (List.mem_singleton.mp m)
      · show (t.push x)[i+1-1]! = x
        rw [at_push _ _ _ (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right le]
      have gt : x.val < last.val := Nat.lt_of_not_le le
      have one : 0 < i := by
        rcases Nat.eq_zero_or_pos i with z | h
        · rw [zero z] at gt
          exact absurd gt (Nat.not_lt_zero _)
        · exact h
      rw [sub_eq (by omega) one]
      obtain ⟨r,ran,size',perm',ord'⟩ := insert_ok t 1 (i-1) x cd s (by decide) (by omega) (by omega) fun j a b => ord j a (by omega)
      have swap : (numbers r ++ [last.val]).Perm (numbers t ++ [x.val]) := by
        have := numbers_perm (swapped (x := x) (show t.size = i - 1 + 1 by omega) (end_ one))
        rw [numbers_push, numbers_push] at this
        exact ((numbers_perm perm').append_right _).trans this
      refine at_ok ran (.inl ⟨(r.push last,last),rfl,by simp [size, size'],?_,?_,?_,fun _ => ?_,fun h => by omega⟩)
      · show (numbers (r.push last)).Perm _
        rw [numbers_push, grown]
        exact swap.trans (perm.append_right _)
      · intro j a b
        show (r.push last)[j-1]!.val ≤ (r.push last)[j]!.val
        rw [at_push _ _ _ (by omega), at_push _ _ _ (by omega), ite_eq_right (by omega)]
        by_cases e : j = i
        · rw [ite_eq_left (by omega)]
          have m := swap.mem_iff.mp (List.mem_append_left _ (number_mem (t := r) (i := j-1) (by omega)))
          rcases List.mem_append.mp m with m | m
          · exact top _ m
          · rw [List.mem_singleton.mp m]
            exact Nat.le_of_lt gt
        · rw [ite_eq_right (by omega)]
          exact ord' j a (by omega)
      · intro y m
        have m : y ∈ numbers (r.push last) := m
        rw [numbers_push] at m
        rcases List.mem_append.mp (swap.mem_iff.mp m) with m | m
        · exact top y m
        · rw [List.mem_singleton.mp m]
          exact Nat.le_of_lt gt
      · show (r.push last)[i+1-1]! = last
        rw [at_push _ _ _ (by omega), ite_eq_left (by omega)]
  · rintro ⟨t,last⟩ ⟨size,perm,ord,_⟩
    simp only at size perm ord
    rw [List.take_length] at perm
    exact ⟨numbers_ascend (by rw [size]; exact ord),perm⟩
  · rintro ⟨t,last⟩ sorted
    exact ⟨t,rfl,sorted⟩

theorem shellSort_ok (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^64) :
    ∃ t, shellSort a cd s = returnBytes (encoded [.ofWords (numbers t)]) cd s ∧ Sorts xs (numbers t) := by
  suffices At (shellSort a) cd s fun o => ∃ t, o = returnBytes (encoded [.ofWords (numbers t)]) cd s ∧ Sorts xs (numbers t) from this
  unfold shellSort
  rw [lies.1]
  refine at_loop
    (fun i r => r.1.size = i ∧ numbers r.1 = xs.take i ∧ (0 < i → r.1[i-1]! = r.2.1) ∧ (i = 0 → r.2.1 = 0) ∧
      (if r.2.2 then Apart 1 i r.1 else 0 < i))
    (fun r => r.1.size = xs.length ∧ numbers r.1 = xs ∧ (if r.2.2 then Apart 1 xs.length r.1 else 0 < xs.length)) ?_ ?_ ?_ ?_
  · exact ⟨rfl,rfl,fun h => absurd h (Nat.lt_irrefl _),fun _ => rfl,fun j a b => absurd b (Nat.not_lt_zero _)⟩
  · rintro i lt ⟨t,last,ordered⟩ ⟨size,same,end_,zero,ord⟩
    simp only at size same end_ zero ord
    obtain ⟨x,run,v⟩ := item lies lt s
    refine at_ok run ?_
    have grown : numbers (t.push x) = xs.take (i+1) := by rw [numbers_push, same, v, List.take_succ_eq_append_getElem lt]
    have tail : 0 < i + 1 → (t.push x)[i+1-1]! = x := fun _ => by rw [at_push _ _ _ (by omega), ite_eq_left (by omega)]
    by_cases down : x < last
    · rw [ite_eq_left down]
      exact .inl ⟨(t.push x,x,false),rfl,by simp [size],grown,tail,fun h => by omega,Nat.succ_pos _⟩
    · rw [ite_eq_right down]
      refine .inl ⟨(t.push x,x,ordered),rfl,by simp [size],grown,tail,fun h => by omega,?_⟩
      cases ordered
      · exact Nat.succ_pos _
      · intro j a b
        have le : last.val ≤ x.val := Nat.le_of_not_lt down
        show (t.push x)[j-1]!.val ≤ (t.push x)[j]!.val
        rw [at_push _ _ _ (by omega), at_push _ _ _ (by omega), ite_eq_right (by omega)]
        by_cases e : j = i
        · rw [ite_eq_left (by omega), e, end_ (by omega)]
          exact le
        · rw [ite_eq_right (by omega)]
          exact ord j a (by omega)
  · rintro ⟨t,last,ordered⟩ ⟨size,same,_,_,ord⟩
    simp only at size same ord
    rw [List.take_length] at same
    exact ⟨size,same,ord⟩
  rintro ⟨t,last,ordered⟩ ⟨size,same,ord⟩
  simp only at size same ord
  refine at_loop
    (fun k r => r.1.size = xs.length ∧ (numbers r.1).Perm xs ∧ 0 < r.2.val ∧ r.2.val - 1 < 2^(64-k) ∧
      (r.2.val = 1 → Apart 1 xs.length r.1) ∧ (r.2.val ≠ 1 → r.2.val ≤ xs.length))
    (fun r => Sorts xs (numbers r.1)) ?_ ?_ ?_ ?_
  · refine ⟨size,by rw [same],?_⟩
    cases ordered
    · have v : (Word256.ofNat t.size : U256).val = xs.length := (of_val (by omega)).trans size
      have pos : 0 < xs.length := ord
      show 0 < (Word256.ofNat t.size : U256).val ∧ (Word256.ofNat t.size : U256).val - 1 < 2^64 ∧
        ((Word256.ofNat t.size : U256).val = 1 → _) ∧ ((Word256.ofNat t.size : U256).val ≠ 1 → (Word256.ofNat t.size : U256).val ≤ _)
      rw [v]
      exact ⟨pos,by omega,fun e j a b => by omega,fun _ => Nat.le_refl _⟩
    · exact ⟨Nat.one_pos,Nat.two_pow_pos 64,fun _ => ord,fun h => absurd rfl h⟩
  · rintro k lt ⟨u,gap⟩ ⟨size,perm,pos,width,done,room⟩
    simp only at size perm pos width done room
    dsimp only
    by_cases one : gap = 1
    · rw [ite_eq_left one]
      exact .inr ⟨(u,gap),rfl,numbers_ascend (by rw [size]; exact done (by rw [one]; rfl)),perm⟩
    rw [ite_eq_right one]
    have ne : gap.val ≠ 1 := fun h => one (word_eq h)
    replace room := room ne
    clear done
    have third : (Word256.ofNat (wadd (wdiv gap.val 3) 1) : U256).val = gap.val / 3 + 1 := by
      have : wdiv gap.val 3 = gap.val / 3 := rfl
      rw [this, add_eq (by omega), of_val (by omega)]
    generalize (Word256.ofNat (wadd (wdiv gap.val 3) 1) : U256) = g at third ⊢
    have half : 2^(64-k) = 2 * 2^(64-(k+1)) := by rw [show 64 - k = 64 - (k+1) + 1 by omega, Nat.pow_succ']
    rw [size, sub_eq (by omega) (by omega)]
    refine at_loop
      (fun i r => r.size = xs.length ∧ (numbers r).Perm xs ∧ Apart g.val (i + g.val) r)
      (fun r => r.size = xs.length ∧ (numbers r).Perm xs ∧ Apart g.val xs.length r) ?_ ?_ ?_ ?_
    · exact ⟨size,perm,fun j a b => by omega⟩
    · rintro i lt r ⟨size,perm,ord⟩
      rw [add_eq (by omega)]
      refine at_ok (get_ok (by omega) cd s) ?_
      obtain ⟨q,ran,size',perm',ord'⟩ := insert_ok r g.val (i + g.val) r[i+g.val]! cd s (by omega) (by omega) (by omega) ord
      refine at_ok ran (.inl ⟨q,rfl,size'.trans size,?_,by rw [show i + 1 + g.val = i + g.val + 1 by omega]; exact ord'⟩)
      have same : r.set! (i+g.val) r[i+g.val]! = r := by
        refine Array.ext (by simp) fun k h1 h2 => ?_
        rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, at_set _ _ _ _ (by omega)]
        split
        · rename_i e; rw [e]
        · rfl
      rw [same] at perm'
      exact (numbers_perm perm').trans perm
    · rintro r ⟨size,perm,ord⟩
      exact ⟨size,perm,by rw [show xs.length = xs.length - g.val + g.val by omega]; exact ord⟩
    · rintro r ⟨size,perm,ord⟩
      refine .inl ⟨(r,g),rfl,size,perm,by show 0 < g.val; omega,?_,fun e => ?_,fun _ => ?_⟩
      · show g.val - 1 < 2^(64-(k+1)); omega
      · have e : g.val = 1 := e
        rw [e] at ord
        exact ord
      · show g.val ≤ _; omega
  · rintro ⟨u,gap⟩ ⟨size,perm,pos,width,done,_⟩
    simp only [Nat.sub_self] at size perm pos width done
    exact ⟨numbers_ascend (by rw [size]; exact done (by omega)),perm⟩
  · rintro ⟨u,gap⟩ sorted
    exact ⟨u,rfl,sorted⟩

theorem sort_ok (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^64) :
    ∃ t, sort a cd s = returnBytes (encoded [.ofWords (numbers t)]) cd s ∧ Sorts xs (numbers t) := by
  unfold sort
  split
  · exact insertionSort_ok a xs cd s lies small
  · exact shellSort_ok a xs cd s lies small

end Sorted
