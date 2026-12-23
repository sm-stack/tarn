/- `Run.wp` with a ghost state that follows the answers along each path, for
   ties between answers that `Allowed` cannot express. The two trackers of
   gas are what an EthLib run gives every frame (`Bridge/Reentry.lean`). In
   this file alone they stay assumptions. No compiler proof uses this. -/
import Tarn.Tx.Answers

namespace Tarn.Tx
variable {σ τ : Type}

/-- Which answers may come after those that led to a ghost state, and the
    ghost state after one more. -/
structure Tracked (σ : Type) where
  allowed : σ → (q : Question) → Own → q.Answer → Prop
  next : σ → (q : Question) → q.Answer → σ

/-- `Run.wp`, where each answer moves the ghost state. -/
def Run.wpAlong (T : Tracked σ) (g : σ) (r : Run) (post : Resolved → Prop) : Prop :=
  match r with
  | .pure a s => post (.returns a s)
  | .raw d s => post (.raw d s)
  | .reverts d => post (.reverts d)
  | .halts => post .halts
  | .destroys to s => post (.destroys to s)
  | .ask q s k => ∀ a, T.allowed g q s a → wpAlong T (T.next g q a) (k a) post

/-- An assumption without a history. -/
def Tracked.of (allowed : Allowed) : Tracked Unit := ⟨fun _ => allowed,fun _ _ _ => ()⟩

/-- Both assumptions at once. -/
def Tracked.both (T : Tracked σ) (U : Tracked τ) : Tracked (σ × τ) :=
  ⟨fun g q s a => T.allowed g.1 q s a ∧ U.allowed g.2 q s a,fun g q a => (T.next g.1 q a,U.next g.2 q a)⟩

/-- Every reading of GAS is a word and none is above the first one, which the
    ghost state keeps. This holds on Osaka. On Glamsterdam state gas that
    spilled into `gasLeft` can come back to it, so there it holds if nothing
    had spilled when the first reading was made. -/
def GasBound : Tracked (Option Nat) where
  allowed g q _ a := match q, a with
    | .gas, a => a < W ∧ ∀ first, g = some first → a ≤ first
    | _, _ => True
  next g q a := match q, a with
    | .gas, a => some (g.getD a)
    | _, _ => g

/-- No reading of GAS is above the one before it. Osaka only: what never
    rises on Glamsterdam is the sum of `gasLeft` and the spilled state gas. -/
def GasFalls : Tracked (Option Nat) where
  allowed := GasBound.allowed
  next g q a := match q, a with
    | .gas, a => some a
    | _, _ => g

/-- A tracker that allows less, along related ghost states, keeps it. -/
theorem Run.wpAlong_mono {T : Tracked σ} {U : Tracked τ} {R : σ → τ → Prop} {r : Run}
    {post post' : Resolved → Prop} (step : ∀ g h q s a, R g h → U.allowed h q s a →
      T.allowed g q s a ∧ R (T.next g q a) (U.next h q a))
    (imp : ∀ x, post x → post' x) {g : σ} {h : τ} (rel : R g h) (w : r.wpAlong T g post) :
    r.wpAlong U h post' := by
  induction r generalizing g h with
  | ask q s k ih => exact fun a ok => ih a (step g h q s a rel ok).2 (w a (step g h q s a rel ok).1)
  | _ => exact imp _ w

theorem Run.wp_iff_wpAlong {allowed : Allowed} {r : Run} {post : Resolved → Prop} :
    r.wp allowed post ↔ r.wpAlong (.of allowed) () post := by
  induction r with
  | ask q s k ih => exact forall_congr' fun a => imp_congr_right fun _ => ih a
  | _ => exact Iff.rfl

/-- What each of two assumptions gives holds under both. -/
theorem Run.wpAlong_both {T : Tracked σ} {U : Tracked τ} {g : σ} {h : τ} {r : Run}
    {post post' : Resolved → Prop} (w : r.wpAlong T g post) (v : r.wpAlong U h post') :
    r.wpAlong (T.both U) (g,h) (fun x => post x ∧ post' x) := by
  induction r generalizing g h with
  | ask q s k ih => exact fun a ok => ih a (w a ok.1) (v a ok.2)
  | _ => exact ⟨w,v⟩

/-- One assumption alone, in the form that has both. -/
theorem Run.wpAlong_left {T : Tracked σ} {U : Tracked τ} {g : σ} {h : τ} {r : Run} {post : Resolved → Prop}
    (w : r.wpAlong T g post) : r.wpAlong (T.both U) (g,h) post :=
  wpAlong_mono (R := fun a b => a = b.1) (fun _ _ _ _ _ e ok => by cases e; exact ⟨ok.1,rfl⟩) (fun _ => id) rfl w

theorem Run.wpAlong_right {T : Tracked σ} {U : Tracked τ} {g : σ} {h : τ} {r : Run} {post : Resolved → Prop}
    (w : r.wpAlong U h post) : r.wpAlong (T.both U) (g,h) post :=
  wpAlong_mono (R := fun a b => a = b.2) (fun _ _ _ _ _ e ok => by cases e; exact ⟨ok.2,rfl⟩) (fun _ => id) rfl w

/-- What the bound gives, the descent gives too. -/
theorem Run.wpAlong_falls {r : Run} {post : Resolved → Prop} (w : r.wpAlong GasBound none post) :
    r.wpAlong GasFalls none post := by
  refine wpAlong_mono (R := fun g h => ∀ first, g = some first → ∃ last, h = some last ∧ last ≤ first)
    ?_ (fun _ => id) (by intro _ e; cases e) w
  intro g h q s a rel ok
  cases q
  case gas =>
    refine ⟨⟨ok.1,fun first e => ?_⟩,fun first e => ⟨a,rfl,?_⟩⟩
    · obtain ⟨last,e,le⟩ := rel first e
      exact Nat.le_trans (ok.2 last e) le
    · cases g with
      | none => cases e; exact Nat.le_refl _
      | some b =>
        cases e
        obtain ⟨last,e,le⟩ := rel _ rfl
        exact Nat.le_trans (ok.2 last e) le
  all_goals exact ⟨trivial,rel⟩

end Tarn.Tx
