-- SPDX-License-Identifier: MIT
/- Lists of numbers in order: the functions that the loops of Main.lean run, one
   element after another, and what they give for lists that are in order. No
   word and no call is in this file. -/

namespace Sorted

/-- In order, where the same number may stand twice, and where it may not. -/
abbrev Ascending (xs : List Nat) : Prop := xs.Pairwise (· ≤ ·)
abbrev Strict (xs : List Nat) : Prop := xs.Pairwise (· < ·)

def ascends : List Nat → Bool
  | x :: y :: xs => decide (x ≤ y) && ascends (y :: xs)
  | _ => true

def climbs : List Nat → Bool
  | x :: y :: xs => decide (x < y) && climbs (y :: xs)
  | _ => true

/-- The numbers of `xs` that are not equal to the one before, which is `last` for
    the first. -/
def uniqueAfter (last : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = last then uniqueAfter last xs else x :: uniqueAfter x xs

def unique : List Nat → List Nat
  | [] => []
  | x :: xs => x :: uniqueAfter x xs

def minus : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, [] => x :: minus xs []
  | x :: xs, y :: ys =>
    if x = y then minus xs ys else if y < x then minus (x :: xs) ys else x :: minus xs (y :: ys)
termination_by xs ys => xs.length + ys.length

def both : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys =>
    if x = y then x :: both xs ys else if y < x then both (x :: xs) ys else both xs (y :: ys)
termination_by xs ys => xs.length + ys.length

def either : List Nat → List Nat → List Nat
  | [], [] => []
  | [], y :: ys => y :: either [] ys
  | x :: xs, [] => x :: either xs []
  | x :: xs, y :: ys =>
    if x = y then x :: either xs ys else if y < x then y :: either (x :: xs) ys else x :: either xs (y :: ys)
termination_by xs ys => xs.length + ys.length

/-! ### Order -/

theorem ascends_iff : ∀ xs, ascends xs = true ↔ Ascending xs
  | [] => by simp [ascends]
  | [x] => by simp [ascends]
  | x :: y :: xs => by
    have ih := ascends_iff (y :: xs)
    simp only [ascends, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨le,rest⟩
      refine List.pairwise_cons.mpr ⟨fun z m => ?_,rest⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact le
      · exact Nat.le_trans le ((List.pairwise_cons.mp rest).1 z m)
    · intro h
      exact ⟨(List.pairwise_cons.mp h).1 y (by simp),(List.pairwise_cons.mp h).2⟩

theorem climbs_iff : ∀ xs, climbs xs = true ↔ Strict xs
  | [] => by simp [climbs]
  | [x] => by simp [climbs]
  | x :: y :: xs => by
    have ih := climbs_iff (y :: xs)
    simp only [climbs, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨lt,rest⟩
      refine List.pairwise_cons.mpr ⟨fun z m => ?_,rest⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · exact Nat.lt_trans lt ((List.pairwise_cons.mp rest).1 z m)
    · intro h
      exact ⟨(List.pairwise_cons.mp h).1 y (by simp),(List.pairwise_cons.mp h).2⟩

/-! ### One of each -/

private theorem uniqueAfter_spec : ∀ (xs : List Nat) (last : Nat), (∀ x ∈ xs, last ≤ x) → Ascending xs →
    Strict (uniqueAfter last xs) ∧ ∀ x, x ∈ uniqueAfter last xs ↔ x ∈ xs ∧ x ≠ last
  | [], _, _, _ => ⟨.nil,by simp [uniqueAfter]⟩
  | y :: xs, last, low, order => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    unfold uniqueAfter
    by_cases h : y = last
    · obtain ⟨a,b⟩ := uniqueAfter_spec xs last (fun x m => low x (by simp [m])) rest
      rw [ite_eq_left h]
      refine ⟨a,fun x => ?_⟩
      rw [b]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨m,ne⟩
        exact ⟨.inr m,ne⟩
      · rintro ⟨rfl | m,ne⟩
        · exact absurd h ne
        · exact ⟨m,ne⟩
    · obtain ⟨a,b⟩ := uniqueAfter_spec xs y first rest
      have above : last < y := Nat.lt_of_le_of_ne (low y (by simp)) (Ne.symm h)
      rw [ite_eq_right h]
      refine ⟨List.pairwise_cons.mpr ⟨fun x m => ?_,a⟩,fun x => ?_⟩
      · have := (b x).mp m
        exact Nat.lt_of_le_of_ne (first x this.1) (Ne.symm this.2)
      · simp only [List.mem_cons, b]
        constructor
        · rintro (rfl | ⟨m,_⟩)
          · exact ⟨.inl rfl,h⟩
          · have := first x m
            exact ⟨.inr m,by omega⟩
        · rintro ⟨rfl | m,_⟩
          · exact .inl rfl
          · by_cases e : x = y
            · exact .inl e
            · exact .inr ⟨m,e⟩

/-- Of a list in order each number once, and in order. -/
theorem unique_spec {xs : List Nat} (order : Ascending xs) : Strict (unique xs) ∧ ∀ x, x ∈ unique xs ↔ x ∈ xs := by
  cases xs with
  | nil => exact ⟨.nil,fun _ => Iff.rfl⟩
  | cons y xs =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨a,b⟩ := uniqueAfter_spec xs y first rest
    refine ⟨List.pairwise_cons.mpr ⟨fun x m => ?_,a⟩,fun x => ?_⟩
    · have := (b x).mp m
      exact Nat.lt_of_le_of_ne (first x this.1) (Ne.symm this.2)
    · simp only [unique, List.mem_cons, b]
      by_cases e : x = y <;> simp [e]

/-! ### Two lists -/

private theorem above {x y : Nat} {ys : List Nat} (h : Strict (y :: ys)) (lt : x < y) : x ∉ y :: ys := by
  intro m
  rcases List.mem_cons.mp m with rfl | m
  · exact Nat.lt_irrefl _ lt
  · exact Nat.lt_irrefl _ (Nat.lt_trans lt ((List.pairwise_cons.mp h).1 x m))

private theorem apart {x : Nat} {xs : List Nat} (h : Strict (x :: xs)) {z : Nat} (m : z ∈ xs) : z ≠ x :=
  Nat.ne_of_gt ((List.pairwise_cons.mp h).1 z m)

/-- What is in the first list and not in the second, in order. -/
theorem minus_spec {xs ys : List Nat} (hx : Strict xs) (hy : Strict ys) :
    Strict (minus xs ys) ∧ ∀ z, z ∈ minus xs ys ↔ z ∈ xs ∧ z ∉ ys := by
  fun_induction minus xs ys with
  | case1 => simp
  | case2 x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hx
    obtain ⟨a,b⟩ := ih rest hy
    exact ⟨List.pairwise_cons.mpr ⟨fun z m => first z ((b z).mp m).1,a⟩,fun z => by simp [b]⟩
  | case3 x xs ys ih =>
    obtain ⟨a,b⟩ := ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
    refine ⟨a,fun z => ?_⟩
    rw [b, List.mem_cons, List.mem_cons]
    constructor
    · rintro ⟨m,no⟩
      exact ⟨.inr m,fun h => h.elim (apart hx m) no⟩
    · rintro ⟨rfl | m,no⟩
      · exact absurd (.inl rfl) no
      · exact ⟨m,fun h => no (.inr h)⟩
  | case4 x xs y ys ne lt ih =>
    obtain ⟨a,b⟩ := ih hx (List.pairwise_cons.mp hy).2
    refine ⟨a,fun z => ?_⟩
    rw [b, List.mem_cons (a := z) (b := y)]
    exact ⟨fun ⟨m,no⟩ => ⟨m,fun h => h.elim (fun e => above hx lt (e ▸ m)) no⟩,fun ⟨m,no⟩ => ⟨m,fun h => no (.inr h)⟩⟩
  | case5 x xs y ys ne ge ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hx
    obtain ⟨a,b⟩ := ih rest hy
    have lt : x < y := by omega
    refine ⟨List.pairwise_cons.mpr ⟨fun z m => first z ((b z).mp m).1,a⟩,fun z => ?_⟩
    rw [List.mem_cons, b, List.mem_cons (a := z) (b := x)]
    constructor
    · rintro (rfl | ⟨m,no⟩)
      · exact ⟨.inl rfl,above hy lt⟩
      · exact ⟨.inr m,no⟩
    · rintro ⟨rfl | m,no⟩
      · exact .inl rfl
      · exact .inr ⟨m,no⟩

/-- What is in both lists, in order. -/
theorem both_spec {xs ys : List Nat} (hx : Strict xs) (hy : Strict ys) :
    Strict (both xs ys) ∧ ∀ z, z ∈ both xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  fun_induction both xs ys with
  | case1 => simp
  | case2 => simp
  | case3 x xs ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hx
    obtain ⟨a,b⟩ := ih rest (List.pairwise_cons.mp hy).2
    refine ⟨List.pairwise_cons.mpr ⟨fun z m => first z ((b z).mp m).1,a⟩,fun z => ?_⟩
    simp only [List.mem_cons, b]
    constructor
    · rintro (rfl | ⟨m,n⟩)
      · exact ⟨.inl rfl,.inl rfl⟩
      · exact ⟨.inr m,.inr n⟩
    · rintro ⟨rfl | m,n⟩
      · exact .inl rfl
      · exact .inr ⟨m,n.resolve_left (apart hx m)⟩
  | case4 x xs y ys ne lt ih =>
    obtain ⟨a,b⟩ := ih hx (List.pairwise_cons.mp hy).2
    refine ⟨a,fun z => ?_⟩
    rw [b, List.mem_cons (a := z) (b := y)]
    exact ⟨fun ⟨m,n⟩ => ⟨m,.inr n⟩,fun ⟨m,n⟩ => ⟨m,n.resolve_left fun e => above hx lt (e ▸ m)⟩⟩
  | case5 x xs y ys ne ge ih =>
    obtain ⟨a,b⟩ := ih (List.pairwise_cons.mp hx).2 hy
    have lt : x < y := by omega
    refine ⟨a,fun z => ?_⟩
    rw [b, List.mem_cons (a := z) (b := x)]
    exact ⟨fun ⟨m,n⟩ => ⟨.inr m,n⟩,fun ⟨m,n⟩ => ⟨m.resolve_left fun e => above hy lt (e ▸ n),n⟩⟩

/-- What is in one of the lists or in both, once and in order. -/
theorem either_spec {xs ys : List Nat} (hx : Strict xs) (hy : Strict ys) :
    Strict (either xs ys) ∧ ∀ z, z ∈ either xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  fun_induction either xs ys with
  | case1 => simp
  | case2 y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hy
    obtain ⟨a,b⟩ := ih hx rest
    exact ⟨List.pairwise_cons.mpr ⟨fun z m => first z (by simpa using (b z).mp m),a⟩,fun z => by simp [b]⟩
  | case3 x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hx
    obtain ⟨a,b⟩ := ih rest hy
    exact ⟨List.pairwise_cons.mpr ⟨fun z m => first z (by simpa using (b z).mp m),a⟩,fun z => by simp [b]⟩
  | case4 x xs ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hx
    obtain ⟨first',rest'⟩ := List.pairwise_cons.mp hy
    obtain ⟨a,b⟩ := ih rest rest'
    refine ⟨List.pairwise_cons.mpr ⟨fun z m => ((b z).mp m).elim (first z) (first' z),a⟩,fun z => ?_⟩
    simp only [List.mem_cons, b]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    · rintro ((h | h) | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  | case5 x xs y ys ne lt ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hy
    obtain ⟨a,b⟩ := ih hx rest
    refine ⟨List.pairwise_cons.mpr ⟨fun z m => ?_,a⟩,fun z => ?_⟩
    · rcases (b z).mp m with m | m
      · rcases List.mem_cons.mp m with rfl | m
        · exact lt
        · exact Nat.lt_trans lt ((List.pairwise_cons.mp hx).1 z m)
      · exact first z m
    · rw [List.mem_cons, b, List.mem_cons (a := z) (b := y)]
      exact ⟨fun h => h.elim (fun e => .inr (.inl e)) fun h => h.elim .inl fun h => .inr (.inr h),
        fun h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h => .inr (.inr h)⟩
  | case6 x xs y ys ne ge ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hx
    obtain ⟨a,b⟩ := ih rest hy
    have lt : x < y := by omega
    refine ⟨List.pairwise_cons.mpr ⟨fun z m => ?_,a⟩,fun z => ?_⟩
    · rcases (b z).mp m with m | m
      · exact first z m
      · rcases List.mem_cons.mp m with rfl | m
        · exact lt
        · exact Nat.lt_trans lt ((List.pairwise_cons.mp hy).1 z m)
    · rw [List.mem_cons, b, List.mem_cons (a := z) (b := x), or_assoc]

theorem uniqueAfter_length : ∀ (last : Nat) (xs : List Nat), (uniqueAfter last xs).length ≤ xs.length
  | _, [] => Nat.le_refl _
  | last, x :: xs => by
    unfold uniqueAfter
    split
    · exact Nat.le_succ_of_le (uniqueAfter_length last xs)
    · exact Nat.succ_le_succ (uniqueAfter_length x xs)

theorem unique_length : ∀ xs : List Nat, (unique xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => Nat.succ_le_succ (uniqueAfter_length x xs)

theorem minus_length (xs ys : List Nat) : (minus xs ys).length ≤ xs.length := by
  fun_induction minus xs ys <;> simp only [List.length_cons, List.length_nil] at * <;> omega

theorem both_length (xs ys : List Nat) : (both xs ys).length ≤ xs.length := by
  fun_induction both xs ys <;> simp only [List.length_cons, List.length_nil] at * <;> omega

theorem either_length (xs ys : List Nat) : (either xs ys).length ≤ xs.length + ys.length := by
  fun_induction either xs ys <;> simp only [List.length_cons, List.length_nil] at * <;> omega

end Sorted
