import Tarn.Tx.Parts

namespace Tarn.Tx.DAG
namespace BufferMatch

/-- Unprocessed tails of a stack of fixed buffers. Each close returns to
    the two continuations of its parent, with the same checked node map. -/
inductive Pending where
  | last (js : Goal) (pl : Plan) (p q : Flow)
  | more (p q : Grow) (parent : Pending)

def Pending.resume (m : Match) : Pending → Seen → Bool
  | .last js pl p q,st => follow m js p pl.next (m.visits pl.other.size pl.other.lo st) q
  | .more p q k,st => p.copies m.pairing (k.resume m) q none st

def agree (m : Match) (k : Pending) (p q : Grow) (st : Seen) :=
  p.copies m.pairing (k.resume m) q none st

def closing : Flow → Bool
  | .built _ _ _ ⟨none,[]⟩ .close _ => true
  | _ => false

def outer (js : Goal) (pl : Plan) (p q : Flow) : Pending := .last js pl (p.onto true) (q.onto true)

variable {m : Match} {k : Pending} {p q : Grow} {st u : Seen}

theorem start {a b : Flow} {js pl} (h : closing a && closing b = true)
    (body : agree m (outer js pl a b) a.fills b.fills (m.visits pl.size pl.lo st) = true) :
    follow m js a pl st b = true := by
  have ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  unfold closing at ha hb
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  exact body

def childOk : Grow → Grow → Bool
  | .built _ _ w _ l .close _, .built _ _ w' _ l' .close _ =>
    decide (l.lead = ⟨none,[]⟩ ∧ l'.lead = ⟨none,[]⟩) && l'.across == l.across && Bool.beq w'.isSome w.isSome
  | _,_ => false

theorem child (h : childOk p q = true)
    (body : agree m (.more p.afterChild q.afterChild k) p.child q.child st = true) :
    agree m k p q st = true := by
  unfold childOk at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [agree,Grow.copies]
  simp only [h.1.1.1,h.1.1.2,h.1.2,h.2,Bool.true_and]
  exact body

def ends : Grow → Grow → Bool
  | .done _,.done _ => true
  | _,_ => false

theorem done (h : ends p q = true)
    (tail : k.resume m st = true) : agree m k p q st = true := by
  unfold ends at h
  split at h <;> try contradiction
  exact tail

def enter (c : Pairing Seen) (st : Seen) : Grow → Grow → Option (Nat × Seen)
  | .loop h _ _ _ _,.loop h' _ _ _ _ =>
    let st := c.wants (h.count::h.xs) (h'.count::h'.xs) st
    let free := c.freed h.xs h'.xs st
    cond (decide (h'.count = c.at_ st h.count ∧ besides free h'.xs = (besides free h.xs).map (c.at_ st) ∧ h.js.Nodup ∧
        h'.js.Nodup ∧ h.js.length = h'.js.length) && c.has st h.count && (besides free h.xs).all (c.has st))
      (((c.both st h.i h'.i).bind (c.turns free h.js h'.js)).map (free,·)) none
  | _,_ => none

def ids : Grow → List Nat
  | .loop h .. => h.js
  | _ => []

def turn (m : Match) (k : Pending) (p q : Grow) (n : Nat) (u : Seen) :=
  p.inside.copies m.pairing (k.resume m) q.inside (some (n,ids p,ids q)) u

theorem loop {n} (h : enter m.pairing st p q = some (n,u))
    (body : turn m k p q n u = true)
    (rest : agree m k (p.onto true) (q.onto true) u = true) :
    agree m k p q st = true := by
  unfold enter at h
  split at h <;> try contradiction
  obtain ⟨pre,h⟩ := of_cond h
  obtain ⟨v,hv,h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [agree,Grow.copies]
  simp only [pre,hv,Option.any_some,Bool.true_and]
  exact Bool.and_eq_true_iff.mpr ⟨body,rest⟩

def step (c : Pairing Seen) (s : Seen) : Grow → Grow → Option Seen
  | .require i d _,.require i' d' _ =>
    let st := c.wants [i] [i'] s
    cond (decide (i' = c.at_ st i ∧ d' = d) && c.has st i) (some st) none
  | .poke d i n _ a _,.poke d' i' n' _ a' _ =>
    let st := c.wants [i,a,n] [i',a',n'] s
    cond (decide (d' = d ∧ i' = c.at_ st i ∧ a' = c.at_ st a ∧ n' = c.at_ st n) && c.has st i && c.has st a)
      (some st) none
  | _,_ => none

theorem step_ok (h : step m.pairing st p q = some u)
    (rest : agree m k (p.onto true) (q.onto true) u = true) : agree m k p q st = true := by
  unfold step at h
  split at h <;> try contradiction
  all_goals
    obtain ⟨pre,h⟩ := of_cond h
    cases h
    rw [agree,Grow.copies]
    exact Bool.and_eq_true_iff.mpr ⟨pre,rest⟩

theorem visits_join {i a b : Nat} {mid : Seen}
    (first : m.visits a i st = mid) (last : m.visits b (i+a) mid = u) :
    m.visits (a+b) i st = u := by
  subst mid
  induction a generalizing i st with
  | zero => simpa [Match.visits] using last
  | succ a ih =>
    rw [Nat.succ_add,Match.visits]
    rw [Match.visits,Nat.add_succ,← Nat.succ_add] at last
    exact ih last

theorem finish {js pl a b} (h : m.visits pl.other.size pl.other.lo st = u)
    (rest : follow m js a pl.next u b = true) : Pending.resume m (.last js pl a b) st = true := by
  rw [Pending.resume,h]
  exact rest

end BufferMatch
end Tarn.Tx.DAG
