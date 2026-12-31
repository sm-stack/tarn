/- Assertions on the stack of the flat witness. When an assertion would
   jump to an invalid destination, a terminating execution proves that
   it fell through. A packed account can then omit those instructions. -/
import Tarn.Tx.Piece

namespace Tarn.Tx.PackedCall
open EVM (From frame)

/-- Match a straight sequence starting at pc, returning the first PC after it. -/
def path (code : List Nat) (pc : Nat) : List Instr → Option Nat
  | [] => some pc
  | i :: is => do
    let (op,next) ← DAG.opcode code pc
    if op = EVM.ofStock i then path code next is else none

theorem cons {code pc i is stop} (h : path code pc (i::is) = some stop) :
    ∃ next, EVM.fetch code pc = some (EVM.ofStock i,next) ∧ path code next is = some stop := by
  rw [path,DAG.opcode_eq] at h
  obtain ⟨⟨op,next⟩,dec,h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h <;> try contradiction
  subst op
  exact ⟨next,dec,h⟩

/-- A dynamic address has an upper limit, while a table copy has a
    known length. Both facts must be proved by the ordered checker. -/
inductive Test where
  | ceiling | equal

def Test.holds (test : Test) (bound x : Nat) : Prop :=
  match test with
  | .ceiling => x ≤ bound
  | .equal => x = bound

def Test.op : Test → Instr
  | .ceiling => .lt
  | .equal => .xor

def Test.flag (test : Test) (bound x : Nat) : Nat :=
  match test with
  | .ceiling => if bound < x then 1 else 0
  | .equal => bound ^^^ x

theorem Test.zero {test : Test} {bound x} : test.flag bound x = 0 ↔ test.holds bound x := by
  cases test
  · simp [flag,holds]
  · change bound ^^^ x = 0 ↔ x = bound
    constructor
    · intro h
      have e := congrArg (bound ^^^ ·) h
      rwa [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at e
    · intro h
      rw [h,Nat.xor_self]

def Test.ops (test : Test) (slot bound : Nat) : List Instr :=
  [.dup slot,.push bound,test.op,.push 0,.jumpi]

private theorem testStep {cd code pc stop st mem own ret x bound} {test : Test}
    (dec : EVM.fetch code pc = some (EVM.ofStock test.op,stop)) :
    EVM.step cd code (frame ⟨pc,bound::x::st,mem⟩ own ret) =
      .next (frame ⟨stop,test.flag bound x::st,mem⟩ own ret) := by
  cases test
  · exact step_next (i := .lt) dec rfl
  · exact step_next (i := .xor) dec rfl

/-- The checker's bound suffices to insert an assertion in an ordered
    witness, even when the image or argument suffix has yet to be fixed. -/
theorem Test.insert {test : Test} {code pc stop slot bound x cd own ret mem out}
    {st : List Nat} (ex : Extra)
    (ok : path code pc (test.ops slot bound) = some stop)
    (atSlot : st[slot-1]? = some x) (fact : test.holds bound x)
    (k : From cd (ex.full code) (frame ⟨stop,st,mem⟩ own ret) out) :
    From cd (ex.full code) (frame ⟨pc,st,mem⟩ own ret) out := by
  obtain ⟨a,d,ok⟩ := cons ok
  obtain ⟨b,p,ok⟩ := cons ok
  obtain ⟨c,t,ok⟩ := cons ok
  obtain ⟨q,z,ok⟩ := cons ok
  obtain ⟨_,j,ok⟩ := cons ok
  cases ok
  refine onward (m' := frame ⟨a,x::st,mem⟩ own ret) ?_
    (onward (m' := frame ⟨b,bound::x::st,mem⟩ own ret) (step_next (i := .push _) (ex.fetch p) rfl)
      (onward (testStep (test := test) (ex.fetch t))
        (onward (m' := frame ⟨q,0::test.flag bound x::st,mem⟩ own ret)
          (step_next (i := .push _) (ex.fetch z) rfl) (onward ?_ k))))
  · simp only [EVM.step,frame,ex.fetch d,EVM.ofStock,EVM.execute,atSlot]
  · simp only [EVM.step,frame,ex.fetch j,EVM.ofStock,EVM.execute,Test.zero.mpr fact,ite_true]

/-- Skip an optional proof of an upper limit only if the region's own
    bound implies it. A missing or malformed guard leaves the PC alone. -/
def boundedPc (code : List Nat) (pc slot needed : Nat) : Nat :=
  match DAG.opcode code pc with
  | some (.dup _,p) =>
    match DAG.opcode code p with
    | some (.push bound,_) =>
      if needed ≤ bound then (path code pc (Test.ceiling.ops slot bound)).getD pc else pc
    | _ => pc
  | _ => pc

theorem boundedPc_ok {code pc slot needed x cd own ret mem out} {st : List Nat}
    (ex : Extra) (atSlot : st[slot-1]? = some x) (small : x ≤ needed)
    (k : From cd (ex.full code) (frame ⟨boundedPc code pc slot needed,st,mem⟩ own ret) out) :
    From cd (ex.full code) (frame ⟨pc,st,mem⟩ own ret) out := by
  unfold boundedPc at k
  split at k <;> try exact k
  split at k <;> try exact k
  rename_i bound _ _
  split at k <;> try exact k
  cases h : path code pc (Test.ceiling.ops slot bound) with
  | none => rw [h] at k; exact k
  | some q =>
    rw [h] at k
    exact Test.insert ex h atSlot (by change x ≤ bound; omega) k

theorem advance {cd code fuel m m' result}
    (step : EVM.step cd code m = .next m')
    (run : EVM.segment cd code fuel m = some (.done result)) :
    EVM.segment cd code (fuel-1) m' = some (.done result) := by
  cases fuel with
  | zero => contradiction
  | succ => rw [EVM.segment,step] at run; exact run

/-- Recover a checked bound at the corresponding instruction of a page.
    An invalid destination is essential. A live jump there would supply
    no information about the operand. -/
theorem Test.extract {test : Test} {code pc stop slot bound cd own ret mem fuel result}
    {st : List Nat} (invalid : EVM.isDest code 0 = false)
    (ok : path code pc (test.ops slot bound) = some stop)
    (run : EVM.segment cd code fuel (frame ⟨pc,st,mem⟩ own ret) = some (.done result)) :
    (∃ x, st[slot-1]? = some x ∧ test.holds bound x) ∧
    EVM.segment cd code (fuel-5) (frame ⟨stop,st,mem⟩ own ret) = some (.done result) := by
  obtain ⟨a,d,ok⟩ := cons ok
  obtain ⟨b,p,ok⟩ := cons ok
  obtain ⟨c,t,ok⟩ := cons ok
  obtain ⟨q,z,ok⟩ := cons ok
  obtain ⟨_,j,ok⟩ := cons ok
  cases ok
  cases atSlot : st[slot-1]? with
  | none =>
    cases fuel with
    | zero => contradiction
    | succ =>
      simp only [EVM.segment,EVM.step,frame,d,EVM.ofStock,EVM.execute,atSlot] at run
      contradiction
  | some x =>
    have dup : EVM.step cd code (frame ⟨pc,st,mem⟩ own ret) =
        .next (frame ⟨a,x::st,mem⟩ own ret) := by
      simp only [EVM.step,frame,d,EVM.ofStock,EVM.execute,atSlot]
    have r := advance dup run
    have r := advance (m' := frame ⟨b,bound::x::st,mem⟩ own ret) (step_next (i := .push _) p rfl) r
    have r := advance (testStep (test := test) t) r
    have r := advance (m' := frame ⟨q,0::test.flag bound x::st,mem⟩ own ret)
      (step_next (i := .push _) z rfl) r
    generalize left : fuel - 1 - 1 - 1 - 1 = n at r
    cases n with
    | zero => contradiction
    | succ n =>
      rw [show fuel-5 = n by omega]
      by_cases yes : test.flag bound x = 0
      · refine ⟨⟨x,rfl,Test.zero.mp yes⟩,?_⟩
        simpa only [EVM.segment,EVM.step,frame,j,EVM.ofStock,EVM.execute,ite_eq_left yes] using r
      · simp only [EVM.segment,EVM.step,frame,j,EVM.ofStock,EVM.execute,ite_eq_right yes,invalid,
          Bool.false_eq_true,ite_false] at r
        contradiction

end Tarn.Tx.PackedCall
