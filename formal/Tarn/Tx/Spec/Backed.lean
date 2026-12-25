/- A total that is the sum of what accounts hold, for a Spec. The sum is over a
   finite set of accounts, which has to hold everyone that the calls at hand
   name: `ApartOn` says why it is not over all addresses. A method moves the
   total and one account at a time by the same amount, and `BackedOn.step`
   needs no more of it, so its two obligations are about words.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Tx.Tree

namespace Tarn.Tx

/-- `total` is the sum over `hs` of what `part` says that each holds. -/
def BackedOn (total : Own → Nat) (part : Own → Nat → Nat) (hs : List Nat) (s : Own) : Prop :=
  total s = (hs.map (part s)).sum

section
variable {f g : Nat → Nat}

theorem sum_same {hs : List Nat} (h : ∀ a ∈ hs, g a = f a) : (hs.map g).sum = (hs.map f).sum :=
  congrArg List.sum (List.map_congr_left h)

/-- Where one account alone holds another amount, the sum differs by as much. -/
theorem sum_step {k : Nat} : ∀ {hs : List Nat}, hs.Nodup → k ∈ hs → (∀ a ∈ hs, a ≠ k → g a = f a) →
    (hs.map g).sum + f k = (hs.map f).sum + g k
  | [], _, mem, _ => nomatch mem
  | c :: l, distinct, mem, others => by
    obtain ⟨here,more⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons, List.sum_cons]
    by_cases e : c = k
    · subst e
      rw [sum_same fun a m => others a (List.mem_cons_of_mem _ m) fun e => here (e ▸ m)]
      omega
    · have := sum_step more ((List.mem_cons.mp mem).resolve_left (Ne.symm e)) fun a m =>
        others a (List.mem_cons_of_mem _ m)
      rw [others c List.mem_cons_self e]
      omega

/-- What one account holds is part of the sum. -/
theorem part_le {k : Nat} : ∀ {hs : List Nat}, k ∈ hs → f k ≤ (hs.map f).sum
  | c :: l, mem => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := part_le mem
      omega
end

namespace BackedOn
variable {total : Own → Nat} {part : Own → Nat → Nat} {hs : List Nat} {s t : Own} {k : Nat}

/-- Nothing that the sum is made of changed. -/
theorem kept (h : BackedOn total part hs s) (same : total t = total s) (parts : ∀ a ∈ hs, part t a = part s a) :
    BackedOn total part hs t := by
  unfold BackedOn at *
  rw [same, h, sum_same parts]

/-- One account and the total moved by the same amount, up or down. -/
theorem step (h : BackedOn total part hs s) (distinct : hs.Nodup) (mem : k ∈ hs)
    (others : ∀ a ∈ hs, a ≠ k → part t a = part s a) (moved : total t + part s k = total s + part t k) :
    BackedOn total part hs t := by
  have := sum_step distinct mem others
  unfold BackedOn at *
  omega

/-- Nobody holds more than there is. -/
theorem le (h : BackedOn total part hs s) (mem : k ∈ hs) : part s k ≤ total s := by
  unfold BackedOn at h
  exact h ▸ part_le mem

/-- Before anybody holds something. -/
theorem empty (none : total s = 0) (all : ∀ a ∈ hs, part s a = 0) : BackedOn total part hs s := by
  unfold BackedOn
  rw [none, show hs.map (part s) = hs.map fun _ => 0 from List.map_congr_left all]
  clear all
  induction hs with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]
end BackedOn

end Tarn.Tx
