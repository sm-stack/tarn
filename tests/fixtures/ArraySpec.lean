import combinators.src.Main

namespace HighLevel
open Tarn

-- State the specifications outside the operator scope.
section
open Tarn.Prelude
def tab (n : Nat) (f : Nat → Nat) := Array.tabulate n f
def mapped (f : Nat → Nat) (xs : Array Nat) := Array.map f xs
def zipped (f : Nat → Nat → Nat) (xs ys : Array Nat) := Array.zipWith f xs ys
def reduce (f : Nat → Nat → Nat) (a : Nat) (xs : Array Nat) := Array.foldl f a xs
def every (xs : Array Nat) (p : Nat → Nat) := Array.all xs p
def someWord (xs : Array Nat) (p : Nat → Nat) := Array.any xs p
end

theorem tab_eq (n : Nat) (f : Nat → Nat) :
    tab n f = (List.ofFn (fun i : Fin n => f i)).toArray := by
  conv => lhs; unfold tab; tarn_normalize
  simp only [Core.rangePure, Read.runId, Read.idBind, Read.pureId]
  suffices ∀ k (xs : Array Nat), k ≤ n → xs.size = n →
      (∀ i, i < n - k → xs[i]! = f i) →
      loopId (fun r a => .yield (a.set! (n - min r n) (f (n - min r n)))) k xs =
        (List.ofFn (fun i : Fin n => f i)).toArray by
    apply this n _ (by omega) (by simp)
    simp
  intro k
  induction k with
  | zero =>
    intro xs _ hs done
    rw [loopId]
    apply Array.ext (by rw [hs, List.size_toArray, List.length_ofFn])
    intro i h _
    simp only [List.getElem_toArray, List.getElem_ofFn]
    rw [← getElem!_pos xs i h, done i (by omega)]
  | succ k ih =>
    intro xs hk hs done
    rw [loopId, Nat.min_eq_left hk]
    apply ih _ (by omega) (by simp [Array.set!, hs])
    intro i hi
    have h : i < xs.size := by omega
    rw [Array.set!, getElem!_pos _ _ (by simpa using h), Array.getElem_setIfInBounds h]
    split
    · congr 1
    · rw [← getElem!_pos xs i h, done i (by omega)]

theorem map_eq (f : Nat → Nat) (xs : Array Nat) : mapped f xs = xs.map f := by
  change tab xs.size (fun i => f xs[i]!) = _
  rw [tab_eq]
  apply Array.ext (by rw [List.size_toArray, List.length_ofFn, Array.size_map])
  intro i _ h
  rw [List.getElem_toArray, List.getElem_ofFn, Array.getElem_map, getElem!_pos _ _ (by simpa using h)]

theorem zip_eq (f : Nat → Nat → Nat) (xs ys : Array Nat) :
    zipped f xs ys = Array.zipWith f xs ys := by
  change tab (if wlt xs.size ys.size ≠ 0 then xs.size else ys.size)
    (fun i => f xs[i]! ys[i]!) = _
  rw [tab_eq]
  apply Array.ext
  · rw [List.size_toArray, List.length_ofFn, Array.size_zipWith]
    unfold wlt
    split <;> simp <;> omega
  intro i _ h
  rw [List.getElem_toArray, List.getElem_ofFn, Array.getElem_zipWith]
  rw [Array.size_zipWith] at h
  rw [getElem!_pos xs i (by omega), getElem!_pos ys i (by omega)]

theorem fold_eq (f : Nat → Nat → Nat) (a : Nat) (xs : Array Nat) :
    reduce f a xs = xs.toList.foldl f a := by
  have values : xs.toList = (List.range' 0 xs.size).map (fun i => xs[i]!) := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp [getElem!_pos xs i (by simpa using h)]
  conv => lhs; unfold reduce; tarn_normalize
  simp only [Core.rangePure, Read.runId, Read.idBind, Read.pureId]
  rw [values, List.foldl_map]
  suffices ∀ k acc, k ≤ xs.size →
      loopId (fun r s => .yield (f s xs[xs.size - min r xs.size]!)) k acc =
      (List.range' (xs.size - k) k).foldl (fun s i => f s xs[i]!) acc by
    simpa using this xs.size a (by omega)
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro acc h
    rw [loopId, Nat.min_eq_left h, List.range'_succ, List.foldl_cons,
        show xs.size - (k + 1) + 1 = xs.size - k by omega]
    exact ih _ (by omega)

theorem all_eq (xs : Array Nat) (p : Nat → Nat) :
    every xs p = (xs.all (fun x => decide (p x ≠ 0))).toNat := by
  change reduce (fun s x => wand s (wiszero (wiszero (p x)))) 1 xs = _
  rw [fold_eq, ← Array.all_toList]
  suffices ∀ (l : List Nat) (b : Bool),
      l.foldl (fun s x => wand s (wiszero (wiszero (p x)))) b.toNat =
      (b && l.all (fun x => decide (p x ≠ 0))).toNat by exact this _ true
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    intro b
    by_cases h : p x = 0
    · have e := ih false
      cases b <;> simpa [wiszero, h, wand] using e
    · have e := ih b
      cases b <;> simpa [wiszero, h, wand] using e

theorem any_eq (xs : Array Nat) (p : Nat → Nat) :
    someWord xs p = (xs.any (fun x => decide (p x ≠ 0))).toNat := by
  change reduce (fun s x => wor s (wiszero (wiszero (p x)))) 0 xs = _
  rw [fold_eq, ← Array.any_toList]
  suffices ∀ (l : List Nat) (b : Bool),
      l.foldl (fun s x => wor s (wiszero (wiszero (p x)))) b.toNat =
      (b || l.any (fun x => decide (p x ≠ 0))).toNat by exact this _ false
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    intro b
    by_cases h : p x = 0
    · have e := ih b
      cases b <;> simpa [wiszero, h, wor] using e
    · have e := ih true
      cases b <;> simpa [wiszero, h, wor] using e

-- The Core loops in the entry are total. Reuse the pure array laws by
-- identifying their successful turns with the corresponding Id folds.
private theorem coreTurns {α : Type} (n : Nat) (init : α) (f : Nat → α → α) :
    loopExc (ε := List Nat) (fun r x => .ok (.yield (f (n - min r n) x))) n init =
      .ok (loopId (fun r x => .yield (f (n - min r n) x)) n init) := by
  suffices ∀ m x, loopExc (ε := List Nat) (fun r a => .ok (.yield (f (n - min r n) a))) m x =
      .ok (loopId (fun r a => .yield (f (n - min r n) a)) m x) from this n init
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih => intro x; exact ih _

-- Connect the specialized comparison flags in the actual entry to the
-- generic nonzero-predicate laws above.
theorem combine_eq (seed : Nat) (cd : Call) :
    combine seed cd =
      (let xs := (List.ofFn (fun i : Fin 8 => wadd seed i)).toArray
       let ys := xs.map (fun x => wmul x 2)
       let zs := Array.zipWith wadd xs ys
       .ok (zs.toList.foldl wadd 0, (zs.all (· < 100)).toNat, (zs.any (fun x => decide (x = 12))).toNat)) := by
  have small (zs : Array Nat) :
      reduce (fun s x => wand s (wlt x 100)) 1 zs = (zs.all (· < 100)).toNat := by
    have eq := all_eq zs (fun x => wlt x 100)
    unfold every at eq
    have flag (x : Nat) : wiszero (wiszero (wlt x 100)) = wlt x 100 := by
      unfold wlt
      split <;> rfl
    simp only [flag] at eq
    refine eq.trans ?_
    simp [wlt]
  have found (zs : Array Nat) :
      reduce (fun s x => wor s (weq x 12)) 0 zs = (zs.any (fun x => decide (x = 12))).toNat := by
    have eq := any_eq zs (fun x => weq x 12)
    unfold someWord at eq
    have flag (x : Nat) : wiszero (wiszero (weq x 12)) = weq x 12 := by
      unfold weq
      split <;> rfl
    simp only [flag] at eq
    refine eq.trans ?_
    simp [weq]
  have tabulate_eq (n : Nat) (f : Nat → Nat) :
      tabulateWords n f cd = .ok (tab n f) := by
    unfold tab
    conv => lhs; arg 0; unfold tabulateWords; tarn_normalize
    conv => rhs; tarn_normalize
    simp only [Ap.coreSeq, Ap.coreLoop, Ap.coreRet, Ap.resumeOk, Core.rangePure, Read.runId, Read.idBind, Read.pureId]
    rw [coreTurns n (Array.replicate n 0) (fun i xs => xs.set! i (f i)), Ap.resumeOk]
  have reduce_eq (f : Nat → Nat → Nat) (a : Nat) (xs : Array Nat) :
      foldWords f a xs cd = .ok (reduce f a xs) := by
    unfold foldWords reduce
    conv => lhs; tarn_normalize
    conv => rhs; tarn_normalize
    simp only [Surface.StdDo.uncheckedRead, Ap.coreSeq, Ap.coreLoop, Ap.coreRet, Ap.resumeOk, Core.rangePure, Read.runId, Read.idBind, Read.pureId]
    rw [coreTurns xs.size a (fun i acc => f acc xs[i]!), Ap.resumeOk]
  conv => lhs; unfold combine; tarn_normalize
  simp only [Ap.coreSeq, tabulate_eq, reduce_eq, Ap.resumeOk, Ap.coreRet]
  change (let xs := tab 8 (wadd seed)
          let ys := mapped (fun x => wmul x 2) xs
          let zs := zipped wadd xs ys
          Except.ok (reduce wadd 0 zs, reduce (fun s x => wand s (wlt x 100)) 1 zs,
            reduce (fun s x => wor s (weq x 12)) 0 zs)) = _
  simp only [tab_eq, map_eq, zip_eq, small, found, fold_eq]

end HighLevel
