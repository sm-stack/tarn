import Tarn.Tx.Buffer

namespace Tarn.Tx.DAG

/-- Open buffers pass the current array through a procedure call. An
    exit names its size for the checker, with no new allocation or copy.
    Only complete steps can move. In particular a loop and its back edge
    stay together and an inner buffer must close before returning. -/
private def Grow.uncons : Grow → Option ((Grow → Grow) × Grow)
  | .read q j p => some (.read q j,p)
  | .look q j p => some (.look q j,p)
  | .said off j p => some (.said off j,p)
  | .require c data p => some (.require c data,p)
  | .put x stop p => some (.put x stop,p)
  | .write t x y p => some (.write t x y,p)
  | .peek d i n a j p => some (.peek d i n a j,p)
  | .poke d i n a x p => some (.poke d i n a x,p)
  | .under x stop p => some (.under x stop,p)
  | .bytes off len last stop p => some (.bytes off len last stop,p)
  | .raw off len stop p => some (.raw off len stop,p)
  | .part n x y stop p => some (.part n x y stop,p)
  | .reply full len last stop p => some (.reply full len last stop,p)
  | .loop h at_ pace turn p => some (.loop h at_ pace turn,p)
  | .built start room wide b f out p => some (.built start room wide b f out,p)
  | .take f len out p => some (.take f len out,p)
  | .clear stop p => some (.clear stop,p)
  | _ => none

/-- Split at a proposed procedure boundary. A fork has two distinct
    continuations, a turn exit has none. Neither can be cut through. -/
def Grow.splitAt (size : Nat) : Nat → Grow → Option (Grow × Grow)
  | 0,p => some (.done size,p)
  | n+1,p => do
    let (step,rest) ← p.uncons
    let (body,tail) ← rest.splitAt size n
    return (step body,tail)

private theorem Grow.uncons_run {p q : Grow} {f : Grow → Grow} (step : p.uncons = some (f,q))
    (v cd ex exit k) {a b : Grow} (safe : (f a).still || b.deaf)
    (quiet : ∀ (e : Extra) d, b.deaf = true → b.run v cd {e with ret := d} exit k = b.run v cd e exit k)
    (ih : ∀ ex, (a.still || b.deaf) = true → a.eval v cd ex (b.run v cd ex exit k) = q.run v cd ex exit k) :
    (f a).eval v cd ex (b.run v cd ex exit k) = p.run v cd ex exit k := by
  cases p <;> simp only [Grow.uncons,Option.some.injEq,Prod.mk.injEq] at step <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := step
  all_goals
    simp only [Grow.still,Bool.or_eq_true,Bool.and_eq_true] at safe
    have eq := ih ex (by
      simp only [Bool.or_eq_true]
      exact safe.imp_left (fun h => by first | exact h | exact h.2))
    unfold Grow.eval at eq ⊢
    simp only [Grow.run]
    try rw [eq]
  all_goals
    rename_i out rest
    unfold Out.eval
    cases out <;> dsimp only <;> try rw [eq]
    have diff (d : List Nat) :
        a.eval v cd {ex with ret := d} (b.run v cd ex exit k) =
          rest.run v cd {ex with ret := d} exit k := by
      have deaf : b.deaf = true := by
        simp only [Out.still, Bool.false_eq_true, and_false, false_and, false_or] at safe
        exact safe
      rw [← quiet ex d deaf]
      exact ih _ (by simp [deaf])
    unfold Grow.eval at diff
    simp only [diff]

theorem Grow.splitAt_run {p a b : Grow} {size n : Nat} (split : p.splitAt size n = some (a,b))
    (v cd ex exit k) (safe : (a.still || b.deaf) = true)
    (quiet : ∀ (e : Extra) d, b.deaf = true → b.run v cd {e with ret := d} exit k = b.run v cd e exit k) :
    a.eval v cd ex (b.run v cd ex exit k) = p.run v cd ex exit k := by
  induction n generalizing p a ex with
  | zero =>
    simp only [splitAt,Option.some.injEq,Prod.mk.injEq] at split
    obtain ⟨rfl,rfl⟩ := split
    rfl
  | succ n ih =>
    rw [splitAt] at split
    obtain ⟨⟨f,q⟩,step,h⟩ := Option.bind_eq_some_iff.mp split
    obtain ⟨⟨c,r⟩,sub,h⟩ := Option.bind_eq_some_iff.mp h
    change some (f c,r) = some (a,b) at h
    cases h
    exact uncons_run step v cd ex exit k safe quiet (fun e => ih sub e)

theorem Grow.splitAt_eval {p a b : Grow} {size n : Nat} (split : p.splitAt size n = some (a,b))
    (v cd ex k) (safe : (a.still || b.deaf) = true) :
    a.eval v cd ex (b.eval v cd ex k) = p.eval v cd ex k := by
  exact splitAt_run split v cd ex _ k safe (fun e d => Grow.deaf_eval v cd e d b k)

/-- Check just the procedure, then resume the caller with the live
    buffer, its cursor, and the facts established by the procedure.
    The caller still has to establish the exact exit expected by fin. -/
theorem Grow.checkProcedure {g w code base o fin cd} {ex : Extra} {p body rest : Grow} {size n : Nat}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (way : Way.Ok o g w base code cd) (fs) (stop : Nat) (B s) (z : Kernel.Env → Prop) (k)
    (split : p.splitAt size n = some (body,rest)) (safe : (body.still || rest.deaf) = true)
    (checked : Grow.check g w code base o body fin ⟨none,B,[]⟩ fs stop B s none = true)
    (fit : ∀ e, z e → Low g cd e fs ∧ base + (contents e).length < B)
    (last : ∀ d, (body.still = true → d = ex.ret) → ∀ fs (stop : Stop) size t z', fin fs stop size t = true →
      (∀ e, z' e → (Low g cd e fs ∧ Roomy g cd (.first base) stop 0 e) ∧ ReachB body.binds z e) →
      Going g w (.first base) stop code cd {ex with ret := d} t z'
        (rest.eval (value g cd) cd {ex with ret := d} k))
    (tail : ∀ n, o.suffix = some n → ex.image.length + ex.args.length = n := by intros; contradiction) :
    Going g w (.first base) stop code cd ex s z (p.eval (value g cd) cd ex k) := by
  rw [← Grow.splitAt_eval split _ _ _ _ safe]
  refine Grow.check_ok v gw lw way body fs stop B s z _ checked fit ?_ tail
  intro d same fs' end_ len t z' h seen
  have go := last d same fs' end_ len t z' h seen
  rcases Bool.or_eq_true_iff.mp safe with still | deaf
  · rw [same still] at go ⊢
    exact go
  · rw [Grow.deaf_eval _ _ _ _ _ _ deaf] at go
    exact go

end Tarn.Tx.DAG
