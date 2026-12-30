import Tarn.Tx.PureLift
import Tarn.Tx.Probe

namespace Tarn.Tx.Link
open Surface StdDo Kernel

structure AnswerWords where
  status : Nat
  word : Nat → Nat

def probe (p : Precompile) (ws : List Nat) (n : Nat) : Tx AnswerWords := fun cd s =>
  match precompileBytes cd.toCall p ((wordsBytes ws).take n) with
  | none => .pure ⟨0,DAG.lane []⟩ s
  | some bs => .pure ⟨1,DAG.lane bs⟩ s

theorem probed (cd : TxCall) (s : Own) (p : Precompile) (ws : List Nat) (n : Nat)
    (k : AnswerWords → Tx (List Nat)) {R : List Nat → Nat → Run}
    (hk : ∀ d a, k ⟨a,DAG.lane d⟩ cd s = R d a) :
    (probe p ws n >>= k) cd s = DAG.closedRun cd (.probe p n) ws R := by
  change Run.bind (probe p ws n cd s) (fun a => k a cd) = _
  simp only [probe,DAG.closedRun]
  cases precompileBytes cd.toCall p ((wordsBytes ws).take n) <;> exact hk _ _

private theorem first (bs : List Nat) : DAG.firstWord bs = DAG.lane bs 0 := by
  rw [show DAG.firstWord bs = _ from (PureCall.padded (fun _ => 0) 0 bs).symm,DAG.lane,
    Nat.mod_eq_of_lt (loadWord_lt _ _)]
  unfold loadWord
  apply congrArg (fun xs => beNat xs 0)
  apply bytesAt_congr
  intro i hi
  simp only [Nat.mul_zero,Nat.zero_add,copyBytes,Nat.sub_zero]
  by_cases h : i < bs.length
  · rw [ite_eq_left (by constructor <;> omega),Nat.mod_mod]
  rw [ite_eq_right (by omega),storeWord_in _ _ _ (by omega) (by omega),getD_of_ge bs (Nat.le_of_not_gt h),
    show bytesOf 32 0 = List.replicate 32 0 by decide,getD_of_lt _ (by rw [List.length_replicate]; omega),
    List.getElem_replicate]

def projected (p : Precompile) (ws : List Nat) (n i : Nat) : Tx (Option Nat) :=
  probe p ws n >>= fun r => pure (if r.status = 1 then some (r.word i) else none)

private theorem project (p : Precompile) (ws : List Nat) (n i : Nat) (cd : TxCall) (s : Own) :
    projected p ws n (i-1) cd s = .pure (preAt cd.toCall p ((wordsBytes ws).take n) i) s := by
  unfold projected
  change Run.bind (probe p ws n cd s) _ = _
  cases i with
  | zero =>
    simp only [probe,preAt,precompileWord]
    cases precompileBytes cd.toCall p ((wordsBytes ws).take n) with
    | none => rfl
    | some bs =>
      change RunWith.pure (some (DAG.lane bs 0)) s = RunWith.pure (some (DAG.firstWord bs)) s
      rw [first]
  | succ i =>
    simp only [probe,preAt]
    cases precompileBytes cd.toCall p ((wordsBytes ws).take n) with
    | none => rfl
    | some bs =>
      change RunWith.pure (some (DAG.lane bs i)) s = RunWith.pure (some (loadWord (fun k => bs.getD k 0) (32*i))) s
      rw [DAG.lane,Nat.mod_eq_of_lt (loadWord_lt _ _)]

theorem prefix_lift (p : Precompile) (a : Array Nat) (n i : Nat) :
    (liftM (run (Core.prePrefix p a n i)) : View (Option Nat)).toTx = projected p a.toList n (i-1) := by
  funext cd s
  rw [project,← flatMap_wordBytes]
  unfold Core.prePrefix
  rfl

theorem array_lift (p : Precompile) (a : Array Nat) (start count i : Nat) :
    (liftM (run (Core.preArray p a start count i)) : View (Option Nat)).toTx =
      projected p ((a.toList.drop start).take count) (32*((a.toList.drop start).take count).length) (i-1) := by
  funext cd s
  rw [project,← words_length,List.take_length,← flatMap_wordBytes]
  unfold Core.preArray
  have low : lowBytes 32 = wordBytes := by funext w; simp [lowBytes]
  change RunWith.pure (preAt _ _ (arrBytes _ _ _ _) _) _ = _
  rw [arrBytes,low]

theorem words_lift (p : Precompile) (ws : List Nat) :
    (liftM (run (Core.precompile p (ws.flatMap wordBytes))) : View (Option Nat)).toTx =
      projected p ws (32*ws.length) (0-1) := by
  funext cd s
  rw [project,← words_length,List.take_length,← flatMap_wordBytes]
  unfold Core.precompile
  rfl

theorem use_projected {α : Type} (p : Precompile) (ws : List Nat) (n i : Nat) (k : Option Nat → Tx α) :
    (projected p ws n i >>= k) =
      (probe p ws n >>= fun r => if r.status = 1 then k (some (r.word i)) else k none) := by
  rw [projected,Tx.bind_assoc]
  congr 1
  funext r
  rw [Tx.pure_bind]
  split <;> rfl

/-- Consecutive projections with the same input see the same result. -/
theorem probe_again {α : Type} (p : Precompile) (ws : List Nat) (n : Nat)
    (k : AnswerWords → AnswerWords → Tx α) (bad : AnswerWords → Tx α) :
    (probe p ws n >>= fun r => if r.status = 1 then (probe p ws n >>= k r) else bad r) =
    (probe p ws n >>= fun r => if r.status = 1 then k r r else bad r) := by
  funext cd s
  change Run.bind (probe p ws n cd s) _ = Run.bind (probe p ws n cd s) _
  simp only [probe]
  cases h : precompileBytes cd.toCall p ((wordsBytes ws).take n) with
  | none => rfl
  | some bs =>
    change Run.bind (probe p ws n cd s) (fun a => k ⟨1,DAG.lane bs⟩ a cd) = k _ _ cd s
    simp only [probe,h]; rfl

end Tarn.Tx.Link
