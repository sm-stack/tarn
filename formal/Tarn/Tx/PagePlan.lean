/- A proposed page is a finite set of checked instruction boundaries.
   The lookup trie is untrusted. Each edge must reach a numbered point
   whose two offsets and required stack depth match the outgoing state. -/
import Tarn.Tx.PageControl
import Tarn.Trie

namespace Tarn.Tx.PackedCall

inductive Rule where
  | plain (ops : List Instr)
  | word (v : Nat) (form : Literal)
  | size
  | load
  | value
  | store (off : Nat)
  | write (upper : Nat)
  | copy (upper amount : Nat)
  | fill (off : Nat)
  | rom (base start upper addr : Nat)
  | jump (target : Nat) (conditional : Bool)
  | finish (revert : Bool)
  | send

structure Line where
  point : Point
  next : Nat
  stop : Nat
  rule : Rule

structure Plan where
  count : Nat
  lines : Trie Line
  index : Trie Nat

/-- A join can forget the height only if its own proof makes no
    assumption about it. Shared revert blocks use this case. -/
def Point.accepts (p x : Point) : Prop :=
  p.pc = x.pc ∧ p.pos = x.pos ∧ (p.depth = none ∨ p.depth = x.depth)

instance (p x : Point) : Decidable (p.accepts x) := by unfold Point.accepts; infer_instance

def Plan.find (p : Plan) (pc : Nat) : Option Line := do
  let i ← p.index.get pc
  if i < p.count then p.lines.get i else none

def Plan.loc (p : Plan) (pc : Nat) : Option Nat := (p.find pc).map (·.point.pos)

def Plan.member (p : Plan) (x : Point) : Bool :=
  (p.find x.pc).any fun line => decide (line.point.accepts x)

def Plan.edge (p : Plan) (x : Point) (pc : Nat) (f : Nat → Nat) : Bool :=
  (p.loc pc).any fun pos => p.member (x.after pc pos f)

theorem Plan.edge_ok {p : Plan} {x pc f} (h : p.edge x pc f = true) :
    ∃ pos, p.loc pc = some pos ∧ p.member (x.after pc pos f) = true :=
  (Option.any_eq_true _ _).mp h

theorem Point.accepts_valid {a points x y} (ok : Point.accepts y x)
    (proof : Valid a points y) : Valid a points x := by
  intro n ih cd owner own st mem out input same len small within run
  rw [← ok.2.1]
  rw [← ok.1] at run
  refine proof n ih input same ?_ small within run
  rcases ok.2.2 with empty | equal
  · simp [empty]
  · rwa [equal]

/-- One segment of the coverage proof. Offsets are flat instruction
    offsets. Numbers in the interval are dense certificate indices. -/
def Plan.range (p : Plan) (test : Line → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (p.lines.get start).any test && p.range test (start+1) n

theorem Plan.range_add {p : Plan} {test i m n}
    (left : p.range test i m = true) (right : p.range test (i+m) n = true) :
    p.range test i (m+n) = true := by
  induction m generalizing i with
  | zero => simpa using right
  | succ m ih =>
    rw [Nat.succ_add,Plan.range,Bool.and_eq_true]
    rw [Plan.range,Bool.and_eq_true] at left
    exact ⟨left.1,ih left.2 (by rwa [show i+1+m = i+m.succ by omega])⟩

private theorem Plan.range_get {p : Plan} {test start n i line}
    (ok : p.range test start n = true) (lower : start ≤ i) (upper : i < start+n)
    (get : p.lines.get i = some line) : test line = true := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [Plan.range,Bool.and_eq_true] at ok
    by_cases e : start = i
    · subst start
      simpa only [get,Option.any_some] using ok.1
    exact ih ok.2 (by omega) (by omega)

theorem Plan.complete {a : Image} {p : Plan} {test x}
    (each : ∀ line, test line = true → Valid a (fun y => p.member y = true) line.point)
    (all : p.range test 0 p.count = true) (start : p.member x = true) :
    ∀ n, At a x n := by
  intro n
  refine checkedPoints (points := fun y => p.member y = true) ?_ n x start
  intro y h
  obtain ⟨line,found,accepts⟩ := (Option.any_eq_true _ _).mp h
  refine Point.accepts_valid (of_decide_eq_true accepts) (each line ?_)
  unfold Plan.find at found
  obtain ⟨i,_,found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  exact Plan.range_get all (Nat.zero_le i) (by omega) found

end Tarn.Tx.PackedCall
