-- SPDX-License-Identifier: MIT
/- The hash table of `hasDuplicate`: from the slot of its hash on, an element is
   found before the first free slot. What the hash is does not matter. -/
import Passes

namespace Sorted
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface SolidityABI

/-- The slot of the hash of `x` among `m`. -/
def start (m x : Nat) : Nat := wmod (wmulmod x 0x100000000000000000000000000000051 (2^256 - 0xbd)) m

theorem start_lt {m : Nat} (h : 0 < m) (x : Nat) : start m x < m := by
  unfold start wmod
  split
  · exact h
  · exact Nat.mod_lt _ h

/-- The slot that is `d` after `h`, from the first again after the last. -/
def after (t : Array U256) (h d : Nat) : Nat := t[(h+d) % t.size]!.val

/-- The slots that are in use. -/
def used (t : Array U256) : Nat := (numbers t).countP (· != 0)

/-- The first `i` elements are in the table, and nothing else is. -/
structure Holds (xs : List Nat) (i : Nat) (t : Array U256) : Prop where
  known : ∀ k, k < t.size → t[k]!.val ≤ i
  there : ∀ j, (h : j < xs.length) → j < i → ∃ d, after t (start t.size xs[j]) d = j + 1 ∧ ∀ e, e < d → after t (start t.size xs[j]) e ≠ 0
  few : used t ≤ i

theorem blank_free (n : Nat) : (List.replicate n 0).countP (· != 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.countP_cons, ih]; rfl

/-- With all slots in use there is no free one to come to. -/
theorem all_used {t : Array U256} {h : Nat} (lt : h < t.size) (full : ∀ e, e < t.size → after t h e ≠ 0) : used t = t.size := by
  have : (numbers t).length = t.size := by simp [numbers]
  unfold used
  rw [← this, List.countP_eq_length]
  intro y m
  obtain ⟨k,hk,e⟩ := List.getElem_of_mem m
  have hk' : k < t.size := by omega
  have value : t[k]!.val = y := by
    rw [getElem!_pos t k hk', ← e]
    simp [numbers]
  have := full (if h ≤ k then k - h else k + t.size - h) (by split <;> omega)
  have back : (h + if h ≤ k then k - h else k + t.size - h) % t.size = k := by
    split
    · rw [show h + (k - h) = k by omega, Nat.mod_eq_of_lt hk']
    · rw [show h + (k + t.size - h) = k + t.size by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk']
  unfold after at this
  rw [back, value] at this
  simpa using this

theorem used_set {t : Array U256} {k : Nat} (h : k < t.size) (x : U256) : used (t.set! k x) ≤ used t + 1 := by
  have e : numbers (t.set! k x) = (numbers t).set k x.val := by simp [numbers, List.map_set]
  have hk : k < (numbers t).length := by simpa [numbers] using h
  unfold used
  rw [e, List.countP_set hk]
  split <;> split <;> omega

/-- An element that is not there goes to the first free slot. -/
theorem Holds.add {xs : List Nat} {i d : Nat} {t : Array U256} {v : U256} (hold : Holds xs i t) (lt : i < xs.length) (pos : 0 < t.size)
    (free : after t (start t.size xs[i]) d = 0) (path : ∀ e, e < d → after t (start t.size xs[i]) e ≠ 0) (new : v.val = i + 1) :
    Holds xs (i+1) (t.set! ((start t.size xs[i] + d) % t.size) v) := by
  have inside : (start t.size xs[i] + d) % t.size < t.size := Nat.mod_lt _ pos
  generalize slot : (start t.size xs[i] + d) % t.size = k at inside ⊢
  have empty : t[k]!.val = 0 := by rw [← slot]; exact free
  have look (h e : Nat) : after (t.set! k v) h e = if (h + e) % t.size = k then i + 1 else after t h e := by
    unfold after
    rw [size_set, at_set _ _ _ _ inside]
    split
    · exact new
    · rfl
  have stays {h e : Nat} (ne : after t h e ≠ 0) : after (t.set! k v) h e = after t h e := by
    rw [look, ite_eq_right]
    intro at_
    unfold after at ne
    rw [at_] at ne
    exact ne empty
  refine ⟨fun j hj => ?_,fun j hj le => ?_,Nat.le_trans (used_set inside v) (Nat.succ_le_succ hold.few)⟩
  · rw [size_set] at hj
    rw [at_set _ _ _ _ inside]
    split
    · exact Nat.le_of_eq new
    · exact Nat.le_succ_of_le (hold.known j hj)
  · rw [size_set]
    by_cases e : j = i
    · subst e
      refine ⟨d,by rw [look, ite_eq_left slot],fun e lt => ?_⟩
      rw [stays (path e lt)]
      exact path e lt
    · obtain ⟨d,found,path⟩ := hold.there j hj (by omega)
      refine ⟨d,by rw [stays (by omega), found],fun e lt => ?_⟩
      rw [stays (path e lt)]
      exact path e lt

theorem hasDuplicate_exact (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^63) :
    hasDuplicate a cd s = .pure (!decide xs.Nodup) s := by
  suffices At (hasDuplicate a) cd s fun o => o = .pure (!decide xs.Nodup) s from this
  unfold hasDuplicate
  have count : wadd (wmul 2 a.len) 1 = 2 * xs.length + 1 := by
    rw [lies.1, show wmul 2 xs.length = 2 * xs.length from Nat.mod_eq_of_lt (by omega), add_eq (by omega)]
  dsimp only
  rw [count, lies.1]
  have fits : (Core.req (decide (2 * xs.length + 1 < 2^64)) [] : Tx Unit) cd s = .pure () s := by
    unfold Core.req
    rw [decide_eq_true (by omega)]
    rfl
  refine at_ok fits ?_
  refine at_loop (fun i t => numbers t = List.replicate i 0) (fun t => numbers t = List.replicate (2 * xs.length + 1) 0) rfl
    (fun i _ t same => .inl ⟨t.push 0,rfl,by show numbers (t.push 0) = _; rw [numbers_push, same, List.replicate_succ']; rfl⟩) (fun _ h => h) ?_
  intro t blank
  have size : t.size = 2 * xs.length + 1 := by
    have := congrArg List.length blank
    rw [List.length_replicate] at this
    rw [← this]
    simp [numbers]
  refine at_loop
    (fun i r => r.2 = false ∧ r.1.size = 2 * xs.length + 1 ∧ Holds xs i r.1 ∧ (xs.take i).Nodup)
    (fun r => r.2 = !decide xs.Nodup) ?_ ?_ ?_ ?_
  · refine ⟨rfl,size,⟨fun k hk => ?_,fun j _ h => absurd h (Nat.not_lt_zero _),?_⟩,List.nodup_nil⟩
    · have := number_mem hk
      rw [blank] at this
      exact Nat.le_of_eq (List.eq_of_mem_replicate this)
    · unfold used
      rw [blank]
      exact Nat.le_of_eq (blank_free _)
  · rintro i lt ⟨t,found⟩ ⟨rfl,size,hold,once⟩
    simp only at size hold once
    obtain ⟨x,run,v⟩ := item lies lt s
    refine at_ok run ?_
    have pos : 0 < t.size := by omega
    have first : (Word256.ofNat (wmod (wmulmod x.val 0x100000000000000000000000000000051 (2^256 - 0xbd)) t.size) : U256).val =
        start t.size xs[i] := by rw [← v]; exact of_val (Nat.lt_trans (start_lt pos _) (by omega))
    have below := start_lt pos xs[i]
    refine at_loop
      (fun d r => r.1.val = (start t.size xs[i] + d) % t.size ∧ ∀ e, e < d →
        after t (start t.size xs[i]) e ≠ 0 ∧ xs[after t (start t.size xs[i]) e - 1]? ≠ some xs[i])
      (fun r => ∃ d, r.1.val = (start t.size xs[i] + d) % t.size ∧ r.2.val = after t (start t.size xs[i]) d ∧
        (∀ e, e < d → after t (start t.size xs[i]) e ≠ 0 ∧ xs[after t (start t.size xs[i]) e - 1]? ≠ some xs[i]) ∧
        (r.2.val ≠ 0 → xs[r.2.val - 1]? = some xs[i])) ?_ ?_ ?_ ?_
    · refine ⟨?_,fun e h => absurd h (Nat.not_lt_zero _)⟩
      rw [Nat.add_zero, Nat.mod_eq_of_lt below]
      exact first
    · rintro d turn ⟨slot,taken⟩ ⟨at_,path⟩
      simp only at at_ path
      have inside : slot.val < t.size := by rw [at_]; exact Nat.mod_lt _ pos
      have here : t[slot.val]!.val = after t (start t.size xs[i]) d := by rw [at_]; rfl
      dsimp only
      refine at_ok (get_ok inside cd s) ?_
      by_cases zero : t[slot.val]! = 0
      · rw [ite_eq_left zero]
        exact .inr ⟨(slot,_),rfl,d,at_,here,path,fun h => absurd (show t[slot.val]!.val = 0 by rw [zero]; rfl) h⟩
      have some_ : t[slot.val]!.val ≠ 0 := fun h => zero (word_eq h)
      have le := hold.known _ inside
      rw [ite_eq_right zero, sub_eq (Word256.bound _) (by omega)]
      obtain ⟨y,ran,w⟩ := item lies (i := t[slot.val]!.val - 1) (by omega) s
      refine at_ok ran ?_
      have value : xs[t[slot.val]!.val - 1]? = some y.val := by rw [w]; exact List.getElem?_eq_getElem _
      by_cases same : y = x
      · rw [ite_eq_left same]
        exact .inr ⟨(slot,_),rfl,d,at_,here,path,fun _ => by rw [← v, ← same]; exact value⟩
      · rw [ite_eq_right same]
        refine .inl ⟨(_,_),rfl,?_,fun e h => ?_⟩
        · show (Word256.ofNat (wmod (wadd slot.val 1) t.size) : U256).val = _
          have : wmod (slot.val + 1) t.size = (slot.val + 1) % t.size := by
            unfold wmod
            rw [ite_eq_right (by omega)]
          rw [add_eq (by omega), this, of_val (Nat.lt_trans (Nat.mod_lt _ pos) (by omega)), at_, Nat.mod_add_mod, Nat.add_assoc]
        · by_cases last : e = d
          · subst last
            rw [← here]
            refine ⟨some_,?_⟩
            rw [value, ← v]
            exact fun h => same (word_eq (Option.some.inj h))
          · exact path e (by omega)
    · rintro ⟨slot,taken⟩ ⟨_,path⟩
      have := all_used below fun e h => (path e (by omega)).1
      have := hold.few
      exact absurd this (by omega)
    rintro ⟨slot,taken⟩ ⟨d,at_,value,path,hit⟩
    simp only at at_ value path hit
    dsimp only
    by_cases zero : taken = 0
    · have empty : after t (start t.size xs[i]) d = 0 := by rw [← value, zero]; rfl
      have inside : slot.val < t.size := by rw [at_]; exact Nat.mod_lt _ pos
      rw [ite_eq_left zero]
      refine at_ok (set_ok inside _ cd s) (.inl ⟨(_,_),rfl,rfl,(size_set ..).trans size,?_,?_⟩)
      · have index : (Word256.ofNat i : U256).val = i := of_val (by omega)
        rw [at_]
        exact hold.add lt pos empty (fun e h => (path e h).1) (by rw [next_val (n := 2^64) (by omega) (by decide), index])
      · rw [List.take_succ_eq_append_getElem lt]
        refine List.nodup_append.mpr ⟨once,by simp,fun u m w n => ?_⟩
        rw [List.mem_singleton.mp n]
        rintro rfl
        obtain ⟨j,hj,e⟩ := List.getElem_of_mem m
        rw [List.getElem_take] at e
        have less : j < i := by rw [List.length_take] at hj; omega
        obtain ⟨c,found,before⟩ := hold.there j (by omega) less
        rw [e] at found before
        rcases Nat.lt_trichotomy c d with h | h | h
        · have := (path c h).2
          rw [found, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega), e] at this
          exact this rfl
        · rw [h, empty] at found
          omega
        · exact before d h empty
    · rw [ite_eq_right zero]
      refine .inr ⟨(_,_),rfl,?_⟩
      have some_ : taken.val ≠ 0 := fun h => zero (word_eq h)
      have le : taken.val ≤ i := by rw [value]; exact hold.known _ (Nat.mod_lt _ pos)
      have hit := hit some_
      rw [List.getElem?_eq_getElem (by omega)] at hit
      have twice : ¬ xs.Nodup := fun h =>
        List.pairwise_iff_getElem.mp h (taken.val - 1) i (by omega) lt (by omega) (Option.some.inj hit)
      show true = !decide xs.Nodup
      rw [decide_eq_false twice]
      rfl
  · rintro ⟨t,found⟩ ⟨rfl,_,_,once⟩
    simp only [List.take_length] at once
    show false = !decide xs.Nodup
    rw [decide_eq_true once]
    rfl
  · rintro ⟨t,found⟩ rfl
    rfl

end Sorted
