/- Proof rules for common shapes of storage invariants. Statements use
   ordinary predicates on words and the definitions in Tx.Invariants. -/
import Tarn.Tx.Spec.Sweep
import Tarn.Tx.Spec.Backed

namespace Tarn.Tx

variable {s t u : Own} {xs ys : List Span} {I : Own → Prop}
    {ok : TxCall → Prop} {entry : TxCall → Own → Run}

theorem ChangesOnly.same (h : Own.Same s t) : ChangesOnly xs s t :=
  fun q lt _ => h.slot q lt

theorem ChangesOnly.one {q : Nat} (small : q < W)
    (h : ∀ k, k < W → k ≠ q → t.slot k % W = s.slot k % W) :
    ChangesOnly [⟨q,1⟩] s t := by
  intro k lt off
  apply h k lt
  simpa only [first_slot small] using off ⟨q,1⟩ List.mem_cons_self 0 (Nat.zero_lt_succ _)

theorem ChangesOnly.step (h : ChangesOnly xs s t) (g : ChangesOnly ys t u) :
    ChangesOnly (xs ++ ys) s u := fun q lt off =>
  (g q lt fun a m => off a (List.mem_append_right _ m)).trans
    (h q lt fun a m => off a (List.mem_append_left _ m))

theorem ChangesOnly.frame [f : Framed I ys] (h : ChangesOnly xs s t)
    (apart : ∀ a ∈ ys, ∀ b ∈ xs, a.Apart b) : I s → I t :=
  f.same fun a ma i hi => h _ (Nat.mod_lt _ (by decide : W > 0))
    fun b mb => apart a ma b mb i hi

/-- A reader for a single storage word can have any predicate on its value. -/
instance wordFrame (q : Nat) (p : Nat → Prop) :
    Framed (fun s => p (s.slot (wadd q 0) % W)) [⟨q,1⟩] where
  same eq h := (eq ⟨q,1⟩ (by simp) 0 (Nat.zero_lt_succ _)).symm ▸ h

/-- The total and each part can be at unrelated mapping paths. -/
theorem BackedOn.framed {q : Nat} {key : Nat → Nat} {hs : List Nat}
    (lt : q < W) (small : ∀ a ∈ hs, key a < W) :
    Framed (BackedOn (fun s => s.slot q % W) (fun s a => s.slot (key a) % W) hs)
      (⟨q,1⟩ :: hs.map fun a => ⟨key a,1⟩) where
  same eq b := by
    refine b.kept ?_ fun a m => ?_
    · simpa only [first_slot lt] using eq ⟨q,1⟩ List.mem_cons_self 0 (Nat.zero_lt_succ _)
    · simpa only [first_slot (small a m)] using eq ⟨key a,1⟩
        (List.mem_cons_of_mem _ (List.mem_map_of_mem m)) 0 (Nat.zero_lt_succ _)

/-- Transfer an equality, lower bound or upper bound through a step. -/
theorem Framed.reader {f : Own → Nat} (p : Nat → Prop)
    (read : ∀ {s t : Own}, (∀ a ∈ xs, ∀ i, i < a.width →
      t.slot (wadd a.base i) % W = s.slot (wadd a.base i) % W) → f t = f s) :
    Framed (fun s => p (f s)) xs where
  same eq h := (read eq).symm ▸ h

theorem Framed.order {f g : Own → Nat}
    (read : ∀ {s t : Own}, (∀ a ∈ xs, ∀ i, i < a.width →
      t.slot (wadd a.base i) % W = s.slot (wadd a.base i) % W) → f t = f s ∧ g t = g s) :
    Framed (fun s => f s ≤ g s) xs where
  same eq h := by rw [(read eq).1, (read eq).2]; exact h

/-- Restrict ok to unauthorized callers for a protected word, or choose a
    lower bound as I to prove monotonicity across nested calls. -/
theorem Framed.upholds [Framed I xs]
    (plain : ∀ cd s, ok cd → (entry cd s).allAsks fun q _ => q.sharesStorage = false)
    (step : ∀ cd s, ok cd → I s → (entry cd s).wp (Preserves I) (Leaves I)) :
    Upholds ok I entry := ⟨Framed.transfer,plain,step⟩

theorem HoldsLock.kept {lock : Nat} (h : HoldsLock lock entry) (cd : TxCall)
    (on : s.temp lock % W = 1) (p : I s) : (entry cd s).wp (Locked lock) (Leaves I) :=
  (h cd s on).leaves fun _ e => e.symm ▸ p

end Tarn.Tx
