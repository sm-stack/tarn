/- `Run.wp` with a ghost state that follows the answers along each path, for
   ties between answers that `Allowed` cannot express. The two trackers of
   gas are what an EthLib run gives every frame (`Bridge/Reentry.lean`). In
   this file alone they stay assumptions. No compiler proof uses this. The
   lemmas are in GhostProof. -/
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

end Tarn.Tx
