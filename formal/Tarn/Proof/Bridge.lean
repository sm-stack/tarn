/-
A kernel of `Lang.lean` sent into `Kernel.lean`'s language (`up`) has there
the outcome it has in `Lang.lean` (`outcome_old`), and each of its nodes
the word it is there (`den_old`): a body of today asks nothing and never
stops, so its loop always goes on and its function always returns.

This file is not trusted, and no final theorem is stated with a definition
of it: it is how a statement proved of `up k` becomes the statement about
`k` that `Lang.lean` words. It does not go the other way: a kernel that
uses what only `Kernel.lean` has is no kernel of `Lang.lean`.
-/
import Tarn.Kernel

namespace Tarn.Kernel

/-- A node of `Lang.lean` here: a loop and a call over words alone. -/
def upNode : Tarn.Node → Node
  | .input off => .input off
  | .const c => .const c
  | .add x y => .add x y
  | .mul x y => .mul x y
  | .ite c x y => .ite c x y
  | .neg x => .neg x
  | .word off => .word off
  | .read x => .read x
  | .size => .size
  | .value => .value
  | .keccak args => .keccak args
  | .hash args cuts => .hash args cuts
  | .num c => .num c
  | .ofWord x => .ofWord x
  | .op o args => .op o args
  | .var j => .var j
  | .pick table mask j => .pick table mask j
  | .loop b count init j => .loop b count init [] (.res j)
  | .wvar j => .wvar j
  | .wloop b count init j => .loop b count init [] (.word j)
  | .call f args j => .call f args [] (.res j)
  | .wcall f args j => .call f args [] (.word j)

def upEnv (env : Tarn.Env) : Env := { word := env, arr := fun _ => [] }

def upBody (B : Tarn.Body) : Body := ⟨B.nodes.map upNode, B.next, [], [], none⟩

/-- A kernel of `Lang.lean` as one of this language. -/
def up (k : Tarn.Compiled) : Compiled :=
  { nodes := k.nodes.map upNode, outs := k.outs, bodies := k.bodies.map upBody, requires := upReqs k.requires,
    modulus := k.modulus }

/-- These loops and calls give, on words alone, what `Lang.lean`'s give. -/
def Agree (L2 : Loops) (L : Tarn.Loops) : Prop :=
  (∀ b r σ, L2.turned b r ⟨σ, []⟩ = .done ⟨L.turned b r σ, []⟩) ∧
  (∀ f a, L2.called f ⟨a, []⟩ = .done ⟨L.called f a, []⟩)

variable {μ : Nat} {cd : Call} {L2 : Loops} {L : Tarn.Loops}

theorem evalNode_up (h : Agree L2 L) (env : Tarn.Env) (vals : List Nat) (avals : List (List Nat)) (n : Tarn.Node) :
    evalNode μ cd L2 (upEnv env) vals avals (upNode n) = (Tarn.evalNode μ cd L env vals n, []) := by
  cases n <;> simp [upNode, evalNode, Tarn.evalNode, stOf, outOf, h.1, h.2, Ended.words, upEnv]

theorem evalFrom_up (h : Agree L2 L) (env : Tarn.Env) :
    ∀ (ns : List Tarn.Node) (acc : List Nat) (aacc : List (List Nat)),
      evalFrom μ cd L2 (upEnv env) (ns.map upNode) acc aacc =
        (Tarn.evalFrom μ cd L env ns acc, aacc ++ List.replicate ns.length [])
  | [], acc, aacc => by simp [evalFrom, Tarn.evalFrom]
  | n :: ns, acc, aacc => by
      simp only [List.map, evalFrom, Tarn.evalFrom, evalNode_up h]
      rw [evalFrom_up h env ns]
      simp [List.replicate_succ]

theorem eval_up (h : Agree L2 L) (env : Tarn.Env) (g : List Tarn.Node) :
    eval μ cd L2 (upEnv env) (g.map upNode) = (Tarn.eval μ cd L env g, List.replicate g.length []) := by
  simp [eval, Tarn.eval, evalFrom_up h]

theorem den_up (h : Agree L2 L) (env : Tarn.Env) (g : List Tarn.Node) (i : Nat) :
    den μ cd L2 (upEnv env) (g.map upNode) i = Tarn.den μ cd L env g i := by
  simp [den, Tarn.den, eval_up h]

theorem firstFailure_up (g : List Node) (vals : List Nat) (avals : List (List Nat)) :
    ∀ reqs : List (Nat × List Nat),
      firstFailure L2 g vals avals (upReqs reqs) = (reqs.find? fun p => nth vals p.1 = 0).map (·.2)
  | [] => rfl
  | (r, d) :: reqs => by
      have ih := firstFailure_up g vals avals reqs
      by_cases hz : nth vals r = 0 <;> simp_all [upReqs, firstFailure, List.find?]

theorem outcomeOf_up (h : Agree L2 L) (env : Tarn.Env) (g : List Tarn.Node) (outs : List Nat) :
    ∀ reqs : List (Nat × List Nat),
      outcomeOf μ cd L2 (upEnv env) (g.map upNode) outs (upReqs reqs) = Tarn.outcomeOf μ cd L env g outs reqs := by
  intro reqs
  simp only [outcomeOf, eval_up h, firstFailure_up]
  induction reqs with
  | nil => simp [Tarn.outcomeOf, Tarn.den]
  | cons p reqs ih =>
      obtain ⟨r, d⟩ := p
      by_cases hz : nth (Tarn.eval μ cd L env g) r = 0
      · simp [Tarn.outcomeOf, Tarn.den, List.find?, hz]
      · simpa [Tarn.outcomeOf, Tarn.den, List.find?, hz] using ih

/-- A turn of today's body goes on, to today's next state. -/
theorem turn_up (h : Agree L2 L) (B : Tarn.Body) (r : Nat) (σ : List Nat) :
    turn μ cd L2 (upBody B) r ⟨σ, []⟩ = .go ⟨Tarn.turn μ cd L B.nodes B.next B.next.length r σ, []⟩ := by
  have henv : loopEnv B.next.length ⟨σ, []⟩ r = upEnv (Tarn.loopEnv B.next.length σ r) := rfl
  simp [turn, upBody, henv, eval_up h, firstFailure, Tarn.turn, Tarn.den]

/-- Today's loop is the one that never stops and never fails. -/
theorem turns_up (h : Agree L2 L) (B : Tarn.Body) :
    ∀ (r : Nat) (σ : List Nat),
      turns μ cd L2 (upBody B) r ⟨σ, []⟩ = .done ⟨Tarn.turns μ cd L B.nodes B.next B.next.length r σ, []⟩
  | 0, _ => rfl
  | r + 1, σ => by simp [turns, Tarn.turns, turn_up h, turns_up h B r]

/-- Today's call is the one that always returns. -/
theorem applied_up (h : Agree L2 L) (B : Tarn.Body) (args : List Nat) :
    applied μ cd L2 (upBody B) ⟨args, []⟩ = .done ⟨Tarn.applied μ cd L B.nodes B.next args, []⟩ := by
  have henv : callEnv ⟨args, []⟩ = upEnv (Tarn.callEnv args) := rfl
  simp [applied, upBody, henv, eval_up h, firstFailure, Tarn.applied, Tarn.den]

theorem bodyAt_up : ∀ (bodies : List Tarn.Body) (n : Nat),
    bodyAt (bodies.map upBody) n = (Tarn.bodyAt bodies n).map upBody
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simpa [bodyAt, Tarn.bodyAt] using bodyAt_up l n

theorem loopsBelow_up (μ : Nat) (cd : Call) (bodies : List Tarn.Body) :
    ∀ n, Agree (loopsBelow μ cd (bodies.map upBody) n) (Tarn.loopsBelow μ cd bodies n)
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  | n + 1 => by
      have ih := loopsBelow_up μ cd bodies n
      constructor
      · intro b r σ
        simp only [loopsBelow, Tarn.loopsBelow, bodyAt_up]
        by_cases hb : b = n
        · cases hB : Tarn.bodyAt bodies n <;> simp [hb, turns_up ih]
        · simp [hb, ih.1]
      · intro f a
        simp only [loopsBelow, Tarn.loopsBelow, bodyAt_up]
        by_cases hf : f = n
        · cases hB : Tarn.bodyAt bodies n <;> simp [hf, applied_up ih]
        · simp [hf, ih.2]

theorem loopsOf_up (μ : Nat) (cd : Call) (bodies : List Tarn.Body) :
    Agree (loopsOf μ cd (bodies.map upBody)) (Tarn.loopsOf μ cd bodies) := by
  simpa [loopsOf, Tarn.loopsOf] using loopsBelow_up μ cd bodies bodies.length

/-- Every kernel of `Lang.lean`: here, the outcome it has there. -/
theorem outcome_old (k : Tarn.Compiled) (cd : Call) :
    (up k).outcome cd =
      Tarn.outcomeOf k.modulus cd (Tarn.loopsOf k.modulus cd k.bodies) Tarn.noEnv k.nodes k.outs k.requires :=
  outcomeOf_up (loopsOf_up k.modulus cd k.bodies) Tarn.noEnv k.nodes k.outs k.requires

/-- And each of its nodes is here the word it is there. -/
theorem den_old (k : Tarn.Compiled) (cd : Call) (i : Nat) :
    den (up k).modulus cd (loopsOf (up k).modulus cd (up k).bodies) noEnv (up k).nodes i =
      Tarn.den k.modulus cd (Tarn.loopsOf k.modulus cd k.bodies) Tarn.noEnv k.nodes i :=
  den_up (loopsOf_up k.modulus cd k.bodies) Tarn.noEnv k.nodes i

/-- The words of a source kernel's nodes, in the shape a generated file
    states them: under a modulus named apart. -/
theorem den_src (μ : Nat) (cd : Call) (k : Tarn.Compiled) :
    den μ cd (loopsOf μ cd (k.bodies.map upBody)) noEnv (k.nodes.map upNode) =
      Tarn.den μ cd (Tarn.loopsOf μ cd k.bodies) Tarn.noEnv k.nodes :=
  funext (den_up (loopsOf_up μ cd k.bodies) Tarn.noEnv k.nodes)

/-- A source kernel's outcome, in the same shape. -/
theorem outcome_src (μ : Nat) (cd : Call) (k : Tarn.Compiled) :
    outcomeOf μ cd (loopsOf μ cd (k.bodies.map upBody)) noEnv (k.nodes.map upNode) k.outs (upReqs k.requires) =
      Tarn.outcomeOf μ cd (Tarn.loopsOf μ cd k.bodies) Tarn.noEnv k.nodes k.outs k.requires :=
  outcomeOf_up (loopsOf_up μ cd k.bodies) Tarn.noEnv k.nodes k.outs k.requires

/-- info: 'Tarn.Kernel.outcome_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outcome_old

/-- info: 'Tarn.Kernel.den_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms den_old

end Tarn.Kernel
