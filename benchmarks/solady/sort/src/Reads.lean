-- SPDX-License-Identifier: MIT
/- Loops over the arrays of a call, and the methods of Main.lean that read an
   array and return no new one. -/
import Main
import Tarn.Tx.External
import Tarn.Tx.PlaceProof
import Sets

namespace Sorted
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

/-- The numbers `xs` are the elements of the array `a`. -/
def Lies (cd : TxCall) (a : CallArray U256) (xs : List Nat) : Prop :=
  a.len = xs.length ∧ ∀ i, (h : i < xs.length) → cd.toCall.word (wadd a.off (wmul 32 i)) = xs[i]

/-! ### Loops -/

theorem bind_ok {α β : Type} {x : Tx α} {k : α → Tx β} {a : α} {cd : TxCall} {s : Own} (h : x cd s = .pure a s) :
    (x >>= k) cd s = k a cd s := by
  show Run.bind (x cd s) _ = _
  rw [h]
  rfl

/-- What holds before each turn and what after the last one or a `break`. -/
theorem loop {σ : Type} {n : Nat} {init : σ} {f : Nat → σ → Tx (ForInStep σ)} {cd : TxCall} {s : Own}
    (P : Nat → σ → Prop) (Q : σ → Prop) (start : P 0 init)
    (turn : ∀ i, i < n → ∀ a, P i a → (∃ b, f i a cd s = .pure (.yield b) s ∧ P (i+1) b) ∨ (∃ b, f i a cd s = .pure (.done b) s ∧ Q b))
    (last : ∀ a, P n a → Q a) :
    ∃ b, (forIn (⟨0,n,1,Nat.zero_lt_one⟩ : Std.Legacy.Range) init f : Tx σ) cd s = .pure b s ∧ Q b := by
  have size : Std.Legacy.Range.size ⟨0,n,1,Nat.zero_lt_one⟩ = n := by simp [Std.Legacy.Range.size]
  show ∃ b, Core.forLoop (m := Tx) (Std.Legacy.Range.size ⟨0,n,1,Nat.zero_lt_one⟩) init _ cd s = _ ∧ _
  rw [size]
  unfold Core.forLoop
  suffices ∀ k, k ≤ n → ∀ a, P (n - k) a → ∃ b, turns _ k a cd s = .pure b s ∧ Q b from
    this n (Nat.le_refl _) init (by rw [Nat.sub_self]; exact start)
  intro k
  induction k with
  | zero => exact fun _ a h => ⟨a,rfl,last a h⟩
  | succ k ih =>
    intro le a h
    have here : f (0 + (n - min (k+1) n) * 1) = f (n - (k+1)) := by rw [Nat.min_eq_left le, Nat.mul_one, Nat.zero_add]
    rcases turn (n - (k+1)) (by omega) a h with ⟨b,run,more⟩ | ⟨b,run,done⟩
    · obtain ⟨c,rest,q⟩ := ih (by omega) b (by rw [show n - k = n - (k+1) + 1 by omega]; exact more)
      refine ⟨c,?_,q⟩
      show Run.bind (Run.bind (Run.bind (f (0 + (n - min (k+1) n) * 1) a cd s) _) _) _ = _
      rw [here, run]
      exact rest
    · refine ⟨b,?_,done⟩
      show Run.bind (Run.bind (Run.bind (f (0 + (n - min (k+1) n) * 1) a cd s) _) _) _ = _
      rw [here, run]
      rfl

theorem item {cd : TxCall} {a : CallArray U256} {xs : List Nat} (lies : Lies cd a xs) {i : Nat} (h : i < xs.length) (s : Own) :
    ∃ r : U256, (liftM (a.item i) : Tx U256) cd s = .pure r s ∧ r.val = xs[i] := by
  refine ⟨⟨_,cd.toCall.word_lt _⟩,?_,lies.2 i h⟩
  show View.toTx (View.need (decide (i < a.len)) >>= _) cd s = _
  rw [lies.1, decide_eq_true h]
  rfl

theorem word_eq {x y : U256} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

theorem at_index (xs : List Nat) (d : Nat) {i : Nat} (h : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD, h]

theorem next_val {i : U256} {n : Nat} (h : i.val < n) (small : n < 2^256) : (next i).val = i.val + 1 := by
  show (i.val + 1) % 2^256 % 2^256 = _
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem add_eq {a b : Nat} (h : a + b < 2^256) : wadd a b = a + b := Nat.mod_eq_of_lt h
theorem sub_eq {a b : Nat} (h : a < 2^256) (le : b ≤ a) : wsub a b = a - b := by unfold wsub; omega

/-! ### In order or not -/

theorem isSorted_exact (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^256) :
    isSorted a cd s = .pure (ascends xs) s := by
  unfold isSorted
  by_cases short : a.len < 2
  · rw [ite_eq_left short]
    match xs, lies.1 ▸ short with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, h => exact absurd h (by simp only [List.length_cons]; omega)
  rw [ite_eq_right short]
  have len := lies.1
  obtain ⟨x0,r0,v0⟩ := item lies (i := 0) (by omega) s
  have count : wsub a.len 1 = xs.length - 1 := by rw [sub_eq (by omega) (by omega), len]
  refine (bind_ok r0).trans ?_
  rw [count]
  obtain ⟨b,run,q⟩ := loop (n := xs.length - 1) (init := (x0,true)) (cd := cd) (s := s)
    (f := fun i (__s : U256 × Bool) => do
      let x ← liftM (a.item (wadd i 1))
      if x < __s.1 then pure (ForInStep.done (__s.1,false)) else pure (ForInStep.yield (x,__s.2)))
    (fun i r => i < xs.length ∧ r.2 = true ∧ r.1.val = xs.getD i 0 ∧ ascends (xs.drop i) = ascends xs)
    (fun r => r.2 = ascends xs)
    ⟨by omega,rfl,by rw [v0, at_index _ _ (by omega)],rfl⟩ (by
      rintro i lt ⟨last,ok⟩ ⟨li,rfl,lv,same⟩
      obtain ⟨x,run,v⟩ := item lies (i := i+1) (by omega) s
      have e : wadd i 1 = i + 1 := add_eq (by omega)
      replace lv : last.val = xs[i] := lv.trans (at_index _ _ li)
      have cut : ascends xs = (decide (xs[i] ≤ xs[i+1]) && ascends (xs.drop (i+1))) := by
        rw [← same, List.drop_eq_getElem_cons li, List.drop_eq_getElem_cons (show i+1 < xs.length by omega)]
        rfl
      by_cases h : x < last
      · refine .inr ⟨(last,false),?_,?_⟩
        · rw [e]
          refine (bind_ok run).trans ?_
          rw [ite_eq_left h]
          rfl
        · have h' : x.val < last.val := h
          rw [cut, decide_eq_false (by omega)]
          rfl
      · refine .inl ⟨(x,true),?_,by omega,rfl,?_,?_⟩
        · rw [e]
          refine (bind_ok run).trans ?_
          rw [ite_eq_right h]
          rfl
        · rw [v, at_index]
        · have h' : ¬ x.val < last.val := h
          rw [cut, decide_eq_true (by omega)]
          rfl) (by
      rintro ⟨last,ok⟩ ⟨li,rfl,_,same⟩
      show true = _
      rw [← same, List.drop_eq_getElem_cons li, List.drop_eq_nil_of_le (by omega)]
      rfl)
  exact (bind_ok run).trans (congrArg (RunWith.pure · s) q)

theorem isSortedAndUniquified_exact (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^256) :
    isSortedAndUniquified a cd s = .pure (climbs xs) s := by
  unfold isSortedAndUniquified
  by_cases short : a.len < 2
  · rw [ite_eq_left short]
    match xs, lies.1 ▸ short with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, h => exact absurd h (by simp only [List.length_cons]; omega)
  rw [ite_eq_right short]
  have len := lies.1
  obtain ⟨x0,r0,v0⟩ := item lies (i := 0) (by omega) s
  have count : wsub a.len 1 = xs.length - 1 := by rw [sub_eq (by omega) (by omega), len]
  refine (bind_ok r0).trans ?_
  rw [count]
  obtain ⟨b,run,q⟩ := loop (n := xs.length - 1) (init := (x0,true)) (cd := cd) (s := s)
    (f := fun i (__s : U256 × Bool) => do
      let x ← liftM (a.item (wadd i 1))
      if x ≤ __s.1 then pure (ForInStep.done (__s.1,false)) else pure (ForInStep.yield (x,__s.2)))
    (fun i r => i < xs.length ∧ r.2 = true ∧ r.1.val = xs.getD i 0 ∧ climbs (xs.drop i) = climbs xs)
    (fun r => r.2 = climbs xs)
    ⟨by omega,rfl,by rw [v0, at_index _ _ (by omega)],rfl⟩ (by
      rintro i lt ⟨last,ok⟩ ⟨li,rfl,lv,same⟩
      obtain ⟨x,run,v⟩ := item lies (i := i+1) (by omega) s
      have e : wadd i 1 = i + 1 := add_eq (by omega)
      replace lv : last.val = xs[i] := lv.trans (at_index _ _ li)
      have cut : climbs xs = (decide (xs[i] < xs[i+1]) && climbs (xs.drop (i+1))) := by
        rw [← same, List.drop_eq_getElem_cons li, List.drop_eq_getElem_cons (show i+1 < xs.length by omega)]
        rfl
      by_cases h : x ≤ last
      · refine .inr ⟨(last,false),?_,?_⟩
        · rw [e]
          refine (bind_ok run).trans ?_
          rw [ite_eq_left h]
          rfl
        · have h' : x.val ≤ last.val := h
          rw [cut, decide_eq_false (by omega)]
          rfl
      · refine .inl ⟨(x,true),?_,by omega,rfl,?_,?_⟩
        · rw [e]
          refine (bind_ok run).trans ?_
          rw [ite_eq_right h]
          rfl
        · rw [v, at_index]
        · have h' : ¬ x.val ≤ last.val := h
          rw [cut, decide_eq_true (by omega)]
          rfl) (by
      rintro ⟨last,ok⟩ ⟨li,rfl,_,same⟩
      show true = _
      rw [← same, List.drop_eq_getElem_cons li, List.drop_eq_nil_of_le (by omega)]
      rfl)
  exact (bind_ok run).trans (congrArg (RunWith.pure · s) q)

/-! ### Where an element is -/

/-- `needle` is above the first `n` of the numbers and below the others. -/
def Between (xs : List Nat) (needle n : Nat) : Prop :=
  n ≤ xs.length ∧ (∀ i, (h : i < xs.length) → i < n → xs[i] < needle) ∧ ∀ i, (h : i < xs.length) → n ≤ i → needle < xs[i]

/-- What the search finds: an index of `needle`, or that it is not there, and
    then the index of the last number below it, or 0 where all are above. -/
def Found (xs : List Nat) (needle : Nat) (found : Bool) (index : Nat) : Prop :=
  if found then xs[index]? = some needle else needle ∉ xs ∧ ∃ n, Between xs needle n ∧ index = n - 1

theorem Found.iff {xs : List Nat} {needle index : Nat} {found : Bool} (h : Found xs needle found index) : found = true ↔ needle ∈ xs := by
  cases found
  · have h : needle ∉ xs ∧ _ := h
    exact ⟨fun e => absurd e (by decide),fun m => absurd m h.1⟩
  · exact ⟨fun _ => List.mem_of_getElem? h,fun _ => rfl⟩

theorem search_exact (a : CallArray U256) (needle : U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs)
    (small : xs.length < 2^255) (order : Ascending xs) :
    ∃ found index, search a needle cd s = .pure (found,index) s ∧ Found xs needle.val found index := by
  have le_of {i j : Nat} (hj : j < xs.length) (le : i ≤ j) : xs[i] ≤ xs[j] := by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact List.pairwise_iff_getElem.mp order i j (by omega) hj lt
    · exact Nat.le_refl _
  have len : (Word256.ofNat a.len : U256).val = xs.length := (Nat.mod_eq_of_lt (by rw [lies.1]; omega)).trans lies.1
  unfold search
  obtain ⟨b,run,q⟩ := loop (n := 256) (init := (false,(1 : U256),(Word256.ofNat a.len : U256))) (cd := cd) (s := s)
    (f := fun _ (r : Bool × U256 × U256) =>
      if r.2.2 < r.2.1 then pure (ForInStep.done (r.1,r.2.1,r.2.2))
      else do
        let x ← liftM (a.item (wsub (Word256.ofNat (wshr 1 (wadd r.2.1.val r.2.2.val)) : U256).val 1))
        if x = needle then pure (ForInStep.done (true,r.2.1,Word256.ofNat (wshr 1 (wadd r.2.1.val r.2.2.val))))
        else if x < needle then pure (ForInStep.yield (r.1,next (Word256.ofNat (wshr 1 (wadd r.2.1.val r.2.2.val))),r.2.2))
        else pure (ForInStep.yield (r.1,r.2.1,Word256.ofNat (wsub (Word256.ofNat (wshr 1 (wadd r.2.1.val r.2.2.val)) : U256).val 1))))
    (fun t r => r.1 = false ∧ 1 ≤ r.2.1.val ∧ r.2.1.val ≤ r.2.2.val + 1 ∧ r.2.2.val ≤ xs.length ∧
      r.2.2.val + 1 - r.2.1.val < 2^(256 - t) ∧ (∀ i, (h : i < xs.length) → i < r.2.1.val - 1 → xs[i] < needle.val) ∧
      ∀ i, (h : i < xs.length) → r.2.2.val ≤ i → needle.val < xs[i])
    (fun r => if r.1 then 1 ≤ r.2.2.val ∧ xs[r.2.2.val - 1]? = some needle.val else Between xs needle.val r.2.2.val)
    ⟨rfl,Nat.le_refl _,by show 1 ≤ _ + 1; omega,by rw [len]; exact Nat.le_refl _,by
      show (Word256.ofNat a.len : U256).val + 1 - 1 < _
      rw [len]; omega,fun i _ h => absurd h (Nat.not_lt_zero _),fun i h le => by rw [len] at le; omega⟩ (by
      rintro t lt ⟨found,l,h⟩ ⟨rfl,one,le,top,width,low,high⟩
      simp only at one le top width low high
      by_cases over : h < l
      · refine .inr ⟨(false,l,h),?_,top,fun i hi m => low i hi ?_,high⟩
        · rw [ite_eq_left over]
          rfl
        · have : h.val < l.val := over
          have m : i < h.val := m
          show i < l.val - 1
          omega
      have over' : ¬ h.val < l.val := over
      have half : 2^(256 - t) = 2 * 2^(256 - (t+1)) := by rw [show 256 - t = 256 - (t+1) + 1 by omega, Nat.pow_succ']
      have mid : (Word256.ofNat (wshr 1 (wadd l.val h.val)) : U256).val = (l.val + h.val) / 2 := by
        show wshr 1 (wadd l.val h.val) % 2^256 = _
        rw [add_eq (by omega)]
        unfold wshr
        rw [ite_eq_left (by decide)]
        omega
      generalize (Word256.ofNat (wshr 1 (wadd l.val h.val)) : U256) = m at mid ⊢
      have down : wsub m.val 1 = m.val - 1 := sub_eq m.bound (by omega)
      have down' : (Word256.ofNat (m.val - 1) : U256).val = m.val - 1 := Nat.mod_eq_of_lt (by have := m.bound; omega)
      have inside : m.val - 1 < xs.length := by omega
      obtain ⟨x,run,v⟩ := item lies inside s
      rw [ite_eq_right over, down]
      by_cases e : x = needle
      · refine .inr ⟨(true,l,m),(bind_ok run).trans ?_,?_⟩
        · rw [ite_eq_left e]
          rfl
        · refine (ite_eq_left rfl).mpr ⟨by show 1 ≤ m.val; omega,?_⟩
          rw [← e, v]
          exact List.getElem?_eq_getElem inside
      have e' : x.val ≠ needle.val := fun h => e (word_eq h)
      by_cases below : x < needle
      · have below' : x.val < needle.val := below
        have up : (next m).val = m.val + 1 := next_val (n := 2^255 + 1) (by omega) (by decide)
        refine .inl ⟨(false,next m,h),(bind_ok run).trans ?_,rfl,?_,?_,top,?_,?_,high⟩
        · rw [ite_eq_right e, ite_eq_left below]
          rfl
        · show 1 ≤ (next m).val; omega
        · show (next m).val ≤ h.val + 1; omega
        · show h.val + 1 - (next m).val < 2^(256 - (t+1)); omega
        · intro i hi lt
          have lt : i < (next m).val - 1 := lt
          have := le_of inside (show i ≤ m.val - 1 by omega)
          omega
      · have below' : ¬ x.val < needle.val := below
        refine .inl ⟨(false,l,Word256.ofNat (m.val - 1)),(bind_ok run).trans ?_,rfl,one,?_,?_,?_,low,?_⟩
        · rw [ite_eq_right e, ite_eq_right below]
          rfl
        · show l.val ≤ (Word256.ofNat (m.val - 1) : U256).val + 1; omega
        · show (Word256.ofNat (m.val - 1) : U256).val ≤ _; omega
        · show (Word256.ofNat (m.val - 1) : U256).val + 1 - l.val < 2^(256 - (t+1)); omega
        · intro i hi le
          have le : (Word256.ofNat (m.val - 1) : U256).val ≤ i := le
          have := le_of hi (show m.val - 1 ≤ i by omega)
          omega) (by
      rintro ⟨found,l,h⟩ ⟨rfl,one,le,top,width,low,high⟩
      simp only [Nat.sub_self] at one le top width low high
      refine ⟨top,fun i hi m => low i hi ?_,high⟩
      have m : i < h.val := m
      omega)
  obtain ⟨found,l,h⟩ := b
  have small' := h.bound
  refine ⟨found,if h.val = 0 then 0 else wsub h.val 1,(bind_ok run).trans rfl,?_⟩
  cases found
  · have q : Between xs needle.val h.val := q
    refine ⟨fun m => ?_,h.val,q,?_⟩
    · obtain ⟨i,hi,e⟩ := List.getElem_of_mem m
      rcases Nat.lt_or_ge i h.val with lt | ge
      · have := q.2.1 i hi lt
        omega
      · have := q.2.2 i hi ge
        omega
    · split
      · omega
      · exact sub_eq small' (by omega)
  · have q : 1 ≤ h.val ∧ xs[h.val - 1]? = some needle.val := q
    show xs[if h.val = 0 then 0 else wsub h.val 1]? = _
    rw [ite_eq_right (by omega), sub_eq small' q.1]
    exact q.2

end Sorted
