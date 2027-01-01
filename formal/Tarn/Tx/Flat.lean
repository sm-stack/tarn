/- Restore the original buffer claims from lookups in the three
   certified graphs and the page tails of the very same code. -/
import Tarn.Tx.Parts
import Tarn.Tx.Cfg
import Tarn.Tx.BufferMatch
import Tarn.Tx.Follows

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock)

variable {g : Nodes} {w : Witness} {src low : Graph} {ids : Trie Nat} {l : Layout}
  {code : List Nat} {read : Suffix} {base : Nat} {fin : List Nat → Stop → Nat → CState → Bool}
  {up : Stand} {turn : Option Turn} {p : Grow} {x : Stage}

/-- State the span in the same form as the last checked jump. Reducing
    the projection of a concrete layout here would replay the path. -/
theorem Grow.endsBelow_ok {g w l code base fin up turn p x t}
    (step : Layout.below l w code base hops (Stage.s x) = some t)
    (end_ : Grow.endsAt g w code turn p x t = true) :
    grows g w l code base fin up turn p x = true :=
  Grow.endsAt_ok (l := l) (w := w) (code := code) (base := base) (turn := turn)
    (x := x) (p := p) (t := t) step end_

/-- A single equality covers the span, join and site tables, including
    duplicate keys and local overrides of the join table. -/
theorem blockOfLayout {raw info n b} (same : raw = l)
    (h : blockOk g w l code info n b = true) : blockOk g w raw code info n b = true := by
  rwa [same]

theorem Indexed.directPortion {u t} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : portionIn low read strideSize u = some t) :
    portionAt w.graph code strideSize u = some t := by
  rw [bytes, ← v.lower] at h
  exact h

theorem Indexed.directLast {u : Cursor} {t last} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : advanceIn low read u.1 ⟨last,u.2⟩ = some t) :
    DAG.series w.graph code last 0 u = some t := by
  rw [bytes, ← v.lower] at h
  exact h

/-- Keep the entire destination check on the original account. -/
private def jumpsIn (read : Suffix) (code : List Nat) (s : CState) (ok : List Tag → Bool) :
    Option (CState × CState) :=
  match s.tags with
  | .lit d :: ts =>
    if opcodeIn read s.pc = some (ofStock .jumpi,s.pc+1) ∧ isDest code d = true ∧ ok ts = true then
      some (⟨d,drop 1 ts,s.mem⟩, ⟨s.pc+1,drop 1 ts,s.mem⟩)
    else none
  | _ => none

def forkIn (n : Nat) (c : Ctx) (ids : Trie Nat) (read : Suffix) (code : List Nat)
    (s : CState) (i : Nat) : Option (CState × CState) :=
  let operand := fun ts => operandsIn n c ids ts [i] || (decide (i < n) && foldedWord c ts (mw ids i))
  match jumpsIn read code s operand with
  | some ways => some ways
  | none =>
    match zeroOf c s.tags (mw ids i) with
    | some r => (jumpsIn read code s fun ts => decide (i < n) && exactAll P c ts [r]).map Prod.swap
    | none => none

def Grow.waysIn (c : Ctx) (size : Nat) (low : Graph) (ids : Trie Nat) (l : Layout)
    (read : Suffix) (code : List Nat) (base : Nat) : Grow → Stage → Option (Stage × Stage)
  | .fork i _ _,x =>
    let learnAt := fun d => tested c 16 d i (learn c 16 d i x.fs)
    (l.belowIn low read code base hops x.s).bind fun t =>
      (forkIn size low.bare ids read code t i).map fun u =>
        ({x with fs := learnAt true, s := u.1},{x with fs := learnAt false, s := u.2})
  | _,_ => none

theorem Indexed.ways {y} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : p.waysIn src.bare src.size low ids l read code base x = some y) :
    p.ways g w l code base x = some y := by
  rw [bytes, ← v.source, ← v.size, ← v.lower, ← v.mapping] at h
  cases p <;> try cases h
  rw [Grow.waysIn, Layout.belowIn_graph] at h
  exact h

private def exitIn (read : Suffix) (code : List Nat) (pc : Nat) : Nat :=
  match opcodeIn read pc with
  | some (.push d,j) =>
    if opcodeIn read j = some (.jump,j+1) ∧ isDest code d = true then d else pc
  | _ => pc

def Grow.testAtIn (n : Nat) (c : Ctx) (ids : Trie Nat) (read : Suffix)
    (code : List Nat) (u : CState) : Grow → Option (CState × CState)
  | .loop h .. => (forkIn n c ids read code u h.test).map fun (a,b) => (a,{b with pc := exitIn read code b.pc})
  | _ => none

theorem Indexed.testAt {u y} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : Grow.testAtIn src.size low.bare ids read code u p = some y) :
    Grow.testAt g w code u p = some y := by
  rw [bytes, ← v.size, ← v.lower, ← v.mapping] at h
  cases p <;> exact h

theorem Indexed.roundState {j a b y} (v : Indexed g w src low ids)
    (h : Grow.roundStateIn src.bare ids g w up j a b p x = some y) :
    Grow.roundState g w up j a b p x = some y := by
  rw [← v.source, ← v.mapping] at h
  exact h

theorem Indexed.induction {s t} (v : Indexed g w src low ids)
    (h : (Grow.headChecksIn src.bare src.size g w s t p).induction = true) :
    (Grow.headChecks g w s t p).induction = true := by
  rw [← v.source, ← v.size] at h
  exact h

theorem Indexed.enter {y} (v : Indexed g w src low ids)
    (h : Grow.enterIn g src.bare up x p = some y) : Grow.enter g up x p = some y := by
  rw [← v.source] at h
  exact h

/-- The buffer checker and its continuations. These functions are used
    only under kernel reduction. Their public specification is the
    ordinary list checker, including the recursive calls in Grow.check. -/
structure Replay where
  whole : Nat → (List Nat → Stop → Nat → CState → Bool) → Stand → Option Turn → Grow → Stage → Bool
  step : Nat → (List Nat → Stop → Nat → CState → Bool) → Stand → Option Turn → Bool → Grow → Stage → Option Stage
  close : Flow → Option Spot → List Nat → Stop → Nat → CState → Bool
  resumeAt : Nat → Stage → Stage → Grow → List Nat → Stop → Nat → CState → Bool
  start : Flow → List Nat → CState → Stage → Bool

def Replay.original (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) : Replay :=
  ⟨grows g w l code, Grow.strides g w l code, Flow.closing g w code, Grow.resumeAt g w l code, opens g w⟩

def Replay.walk (r : Replay) (base : Nat) (fin : List Nat → Stop → Nat → CState → Bool)
    (up : Stand) (turn : Option Turn) : List Bool → Grow → Stage → Option Stage
  | [],_,x => some x
  | d::ds,p,x => (r.step base fin up turn d p x).bind (walk r base fin up turn ds (p.onto d))

theorem Replay.walk_eq {ds} :
    (original g w l code).walk base fin up turn ds = Grow.walks g w l code base fin up turn ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    funext p x
    rw [walk, ih]
    rfl

/-- The slot check uses the low trie and the source-to-low map. The
    original lists are still used for sequential liveness scans. -/
private def residueIn (size : Nat) (c : Ctx) (ids : Trie Nat) (p : Nat × Nat) : Tag → Tag → Bool
  | .val i bound, .val j limit =>
    decide (p.2 < size ∧ i = mw ids p.2 ∧ j = mw ids p.1 ∧ bound ≤ limit ∧
      c.node j = some (.wvar p.1))
  | _,_ => false

private def slotIn (size : Nat) (c : Ctx) (ids : Trie Nat) (n : Nat) (js ys : List Nat) (a b : Tag) :=
  (match a with
    | .lit _ | .word _ => decide (b = a)
    | .is r | .val r _ => decide (b = a) && Nat.blt r n
    | _ => false) ||
  (js.zip ys).any fun p => residueIn size c ids p a b || (decide (b = .is (mw ids p.1)) &&
    decide (c.node (mw ids p.1) = some (.wvar p.1)) && operandsIn size c ids [a] [p.2])

def slotsIn (size : Nat) (c : Ctx) (ids : Trie Nat) (n : Nat) (js ys : List Nat) : List Tag → List Tag → Bool
  | [], [] => true
  | a::as, b::bs => slotIn size c ids n js ys a b && slotsIn size c ids n js ys as bs
  | _, _ => false

private theorem slots_eq {n js ys} :
    slotsIn g.length w.graph.bare (index w.ids) n js ys = slots g w n js ys := by
  funext as bs
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => rw [slotsIn,slots,ih]; rfl

def Grow.stackIn (w : Witness) (size : Nat) (c : Ctx) (ids : Trie Nat)
    (s t : CState) : Grow → Bool
  | .loop h _ _ body _ =>
    let n := (w.low.takeWhile (avoids (h.ids ++ body.binds))).length
    slotsIn size c ids n h.ids (h.start :: h.xs) s.tags t.tags &&
      slotsIn size c ids n h.ids (h.up :: h.js) (turnedIn ids h t).tags t.tags
  | _ => false

theorem Indexed.stack {s t} (v : Indexed g w src low ids)
    (h : Grow.stackIn w src.size low.bare ids s t p = true) :
    (Grow.headChecks g w s t p).stack = true := by
  rw [← v.size, ← v.lower, ← v.mapping] at h
  cases p <;> try cases h
  rw [Grow.stackIn, slots_eq, slots_eq] at h
  exact h

private def comesIn (c : Ctx) (g : Nodes) (stop goal : Nat) (js ys : List Nat) : Bool :=
  (Nat.beq stop goal && (g.take (stop+1)).all (avoids js)) ||
    (paired js ys goal stop && decide (c.node goal = some (.wvar goal)))

-- The conditional back edge has an additional instruction pattern.
-- Delegate that case to the original checker, including its foot test.
private def backIn (w : Witness) (read : Suffix) (code : List Nat) (s t : CState) : Option (List Tag) :=
  match s.tags with
  | .lit d :: ts =>
    if opcodeIn read s.pc = some (ofStock .jump,s.pc+1) ∧ isDest code d = true ∧ t.pc = d then some ts
    else backStack w code s t
  | _ => none

private theorem back_eq {s t} :
    backIn w (suffixAt code) code s t = backStack w code s t := by
  unfold backIn
  split
  · rename_i d ts tags
    split
    · rename_i jump
      have h : opcode code s.pc = some (ofStock .jump,s.pc+1) ∧ isDest code d = true ∧ t.pc = d := jump
      rw [backStack,tags]; exact (ite_eq_left h).symm
    · rfl
  · rename_i tags
    rw [backStack]
    split
    · rename_i d ts ht; exact False.elim (tags d ts ht)
    · rfl

private def endsIn (g : Nodes) (w : Witness) (c : Ctx) (size : Nat) (low : Graph) (ids : Trie Nat)
    (read : Suffix) (code : List Nat) (stop goal : Stop) (s t : CState) (js ys : List Nat) :=
  (comesIn c g stop.top goal.top js ys && heirs (comesIn c g · · js ys) stop.low goal.low) &&
    decide (js.Nodup ∧ js.length = ys.length) && (backIn w read code s t).any fun ts =>
      g.all wordy && keeps (w.low.takeWhile (avoids js)).length t.mem s.mem &&
      slotsIn size low.bare ids (w.low.takeWhile (avoids js)).length js ys ts t.tags

def Grow.endsAtIn (g : Nodes) (w : Witness) (c : Ctx) (size : Nat) (low : Graph) (ids : Trie Nat)
    (read : Suffix) (code : List Nat) (turn : Option Turn) (p : Grow) (x : Stage) (t : CState) : Bool :=
  let finish := endsIn g w c size low ids read code x.stop
  match p with
  | .next js ys => turn.any fun q => Nat.ble x.most q.most && finish q.last t q.head js ys
  | .leave js ys => turn.any fun q => q.free && Nat.ble x.most q.most && finish q.at_ t q.past js ys
  | _ => false

theorem Indexed.endsAt {t} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : Grow.endsAtIn g w src.bare src.size low ids read code turn p x t = true) :
    Grow.endsAt g w code turn p x t = true := by
  rw [bytes, ← v.source, ← v.size, ← v.lower, ← v.mapping] at h
  cases p <;> try cases h
  all_goals
    simp only [Grow.endsAtIn, endsIn, back_eq, slots_eq, Bool.and_assoc] at h
    simp only [Grow.endsAt, endsB, ends, Bool.and_assoc]
    exact h

/-- A bounded batch of boolean claims shares one kernel reduction cache.
    A projection never needs to reduce the preceding tests. -/
def flatChecks : List Bool → Bool
  | [] => true
  | b :: bs => b && flatChecks bs

theorem flatHead {b bs} (h : flatChecks (b :: bs) = true) : b = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem flatTail {b bs} (h : flatChecks (b :: bs) = true) : flatChecks bs = true :=
  (Bool.and_eq_true_iff.mp h).2

end Tarn.Tx.DAG
