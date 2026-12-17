import Adder.Plain

namespace Adder

/-- A `for`'s turns: `f` on the turns left and the state, until none is
    left, the body breaks or it raises. -/
def loopExc {ε : Type} {σ : Type u} (f : Nat → σ → Except ε (ForInStep σ)) : Nat → σ → Except ε σ
  | 0, s => .ok s
  | r + 1, s =>
    match f (r + 1) s with
    | .error e => .error e
    | .ok (.done s') => .ok s'
    | .ok (.yield s') => loopExc f r s'


/-- Pure counterpart of loopExc. The count is also available to a turn
    whose index is used after an early exit test. -/
def loopId {σ : Type u} (f : Nat → σ → ForInStep σ) : Nat → σ → σ
  | 0, s => s
  | k+1, s => match f (k+1) s with
    | .done s' => s'
    | .yield s' => loopId f k s'

-- The low-level May and Id frontends have no implicit Call. Their Core
-- turns carry the same countdown as the View interpreter.
namespace Core

def rangeMay {σ : Type} (n : Nat) (init : σ) (step : Nat → σ → May (ForInStep σ)) : May σ :=
  loopExc step n init

def rangePure {σ : Type} (n : Nat) (init : σ) (step : Nat → σ → Id (ForInStep σ)) : Id σ :=
  loopId step n init

end Core

/-- A pure countdown inside an imperative function always yields. -/
theorem iterate_range {σ : Type} (n : Nat) (init : σ) (step : Nat → σ → σ) :
    iterate n init step = Core.rangePure n init (fun r s => .yield (step r s)) := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih => exact ih (step (n+1) init)

def encStep {σ τ : Type} (enc : σ → τ) : ForInStep σ → Except (List Nat) (ForInStep τ)
  | .done s => .ok (.done (enc s))
  | .yield s => .ok (.yield (enc s))

theorem loopId_link {σ τ : Type} (enc : σ → τ) (f : Nat → σ → ForInStep σ)
    (g : Nat → τ → Except (List Nat) (ForInStep τ))
    (h : ∀ r s, g r (enc s) = encStep enc (f r s)) :
    ∀ n s, loopExc g n (enc s) = .ok (enc (loopId f n s))
  | 0, s => rfl
  | n+1, s => by
    rw [loopExc, loopId, h]
    cases f (n+1) s with
    | done _ => rfl
    | yield s' => exact loopId_link enc f g h n s'

/-- Map a successful turn, leaving exceptions and the break bit unchanged. -/
def encTurn {σ τ : Type} (enc : σ → τ) : May (ForInStep σ) → May (ForInStep τ)
  | .ok step => encStep enc step
  | .error e => .error e

/-- Relate the encoded loop and its continuation at the source state.
    No inverse on arbitrary machine states is required. -/
theorem loopExc_link {σ τ β : Type} (enc : σ → τ) (f : Nat → σ → May (ForInStep σ))
    (g : Nat → τ → May (ForInStep τ))
    (h : ∀ r s, g r (enc s) = encTurn enc (f r s))
    (k : τ → May β) (l : σ → May β) (rest : ∀ s, k (enc s) = l s) :
    ∀ n s, Except.bind (loopExc g n (enc s)) k = Except.bind (loopExc f n s) l
  | 0, s => rest s
  | n+1, s => by
    rw [loopExc, loopExc, h]
    cases f (n+1) s with
    | error _ => rfl
    | ok step =>
      cases step with
      | done s' => exact rest s'
      | yield s' => exact loopExc_link enc f g h k l rest n s'

end Adder
