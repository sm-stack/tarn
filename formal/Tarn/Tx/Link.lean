/- Structural link steps. These lemmas are checked against Actions. -/
import Tarn.Tx.Query
import Tarn.Tx.Cfg
import Tarn.Tx.Immutable
import Tarn.Proof.CheckedNat

namespace Tarn.Tx
open Surface

namespace DAG
open Kernel

-- Keep the symbolic operand last so reduction never peels successors
-- from the 256-bit modulus or a power of two.
private def scalar : Tarn.Op → List Nat → Nat
  | .sub, [x,y] => wsub x y
  | .shl, [x,y] => wshl x y
  | .or, [x,y] => wor x y
  | .sar, [x,y] => sarW x y
  | o, xs => o.eval xs

private theorem scalar_eq (o : Tarn.Op) (xs : List Nat) : scalar o xs = o.eval xs := by
  unfold scalar
  split
  · simp [wsub,Op.eval,W,Nat.add_comm]
  · simp [wshl,Op.eval,W]
  · rfl
  · rfl
  · rfl

-- The parts of a hash when all of them are of words.
private def cutsOf : List Part → Option (List Nat × List (Nat × Nat))
  | [] => some ([],[])
  | .word x start len :: ps =>
    match cutsOf ps with
    | some (xs,cuts) => some (x::xs,(start,len)::cuts)
    | none => none
  | _ => none

-- For the reader equation reduce just the referenced nodes. Reducing
-- evalFrom at each bind would materialize every unrelated method too.
-- The kernel unfolds a taller word operation before it decides an `if`,
-- so the test on the operands is a match. A node comes from the trie `x`:
-- a walk of the list would make each method pay for all before it.
private def node? (x : Graph) (i : Nat) : Option Kernel.Node :=
  match Nat.blt i x.size with
  | true => x.nodes.get i
  | false => none

private theorem node?_at {g : Nodes} {x : Graph} (ok : x.Valid g) {i nd} (h : node? x i = some nd) :
    Kernel.nodeAt g i = some nd := by
  unfold node? at h
  split at h
  · exact Kernel.graph_node ok (Nat.blt_eq.mp ‹_›) h
  · contradiction

private def lookup (x : Graph) (g : Nodes) (cd : TxCall) (hash : List Nat → Nat) (e : Kernel.Env) : Nat → Nat → Nat
  | 0, i => value g cd e i
  | n+1, i =>
    match node? x i with
    | some (.num v) => v
    | some (.word v) => cd.toCall v
    | some .size => cd.size % W
    | some (.read j) =>
      match Nat.blt j i with
      | true => cd.toCall (lookup x g cd hash e n j)
      | false => value g cd e i
    -- Keep conditional selections on the same trie path as arithmetic.
    -- Falling back to den here forces the entire preceding graph.
    | some (.ite t a b) =>
      match allBelowB i [t,a,b] with
      | true => choose (lookup x g cd hash e n t) (lookup x g cd hash e n a) (lookup x g cd hash e n b)
      | false => value g cd e i
    | some (.hashOf ps) =>
      match cutsOf ps with
      | some (xs,cuts) =>
        match allBelowB i xs with
        | true => cd.toCall.hashParts (xs.map (lookup x g cd hash e n)) cuts
        | false => value g cd e i
      | none => value g cd e i
    | some (.hash xs cuts) =>
      match allBelowB i xs with
      | true => cd.toCall.hashParts (xs.map (lookup x g cd hash e n)) cuts
      | false => value g cd e i
    | some .value => cd.value % W
    | some (.wvar j) => e.word j
    | some (.keccak xs) =>
      match allBelowB i xs with
      | true => hash (xs.map (lookup x g cd hash e n))
      | false => value g cd e i
    | some (.op op xs) =>
      match allBelowB i xs with
      | true => scalar op (xs.map (lookup x g cd hash e n))
      | false => value g cd e i
    | _ => value g cd e i

/- A shared arithmetic node is computed once, even if it is reached with
    different amounts of fuel along different paths in the expression. -/
section
variable (x : Graph) (g : Nodes) (cd : TxCall) (hash : List Nat → Nat) (e : Kernel.Env)

def Computes (i a : Nat) := ∀ n, i < n → lookup x g cd hash e n i = a

theorem computedLeaf (i a : Nat) (h : ∀ n, lookup x g cd hash e (n+1) i = a) :
    Computes x g cd hash e i a := by
  intro n lt
  cases n with
  | zero => contradiction
  | succ n => exact h n

inductive Inputs : List Nat → List Nat → Prop where
  | nil : Inputs [] []
  | cons (i a : Nat) (is' vs : List Nat) : Computes x g cd hash e i a → Inputs is' vs → Inputs (i::is') (a::vs)

theorem computedOp (i : Nat) (o : Tarn.Op) (xs as' : List Nat)
    (ok : node? x i = some (.op o xs)) (lt : allBelowB i xs = true)
    (args : Inputs x g cd hash e xs as') :
    Computes x g cd hash e i (scalar o as') := by
  intro n hi
  cases n with
  | zero => contradiction
  | succ n =>
    rw [lookup,ok]
    have words : xs.map (lookup x g cd hash e n) = as' := by
      clear ok
      replace lt := allBelowB_sound _ lt
      induction args with
      | nil => rfl
      | cons j a js vs h _ ih =>
        rw [List.map_cons, h n (Nat.lt_of_lt_of_le lt.1 (Nat.le_of_lt_succ hi)), ih lt.2]
    simp only [lt,words]

theorem computedAt (i a : Nat) (lt : Nat.blt i x.size = true)
    (h : Computes x g cd hash e i a) : a = lookup x g cd hash e x.size i :=
  (h x.size (Nat.blt_eq.mp lt)).symm
end

private theorem den_read {g : Nodes} {cd : TxCall} {e i x} (h : Kernel.nodeAt g i = some (.read x)) (lt : x < i) :
    value g cd e i = cd.toCall (value g cd e x) := by
  show Kernel.den _ _ _ _ _ _ = _
  rw [Kernel.den_eq _ _ _ _ _ _ _ h lt]; rfl

private theorem den_parts {g : Nodes} {cd : TxCall} {e i ps xs cuts} (h : Kernel.nodeAt g i = some (.hashOf ps))
    (cut : cutsOf ps = some (xs,cuts)) (lt : allBelow i xs) :
    value g cd e i = cd.toCall.hashParts (xs.map (value g cd e)) cuts := by
  have both : ∀ {ps xs cuts}, cutsOf ps = some (xs,cuts) → allBelow i xs → partsBelow i ps ∧
      ∀ vals avals, ps.flatMap (partBytes cd.toCall vals avals) = cutBytes (xs.map (nth vals)) cuts := by
    intro ps
    induction ps with
    | nil => intro xs cuts cut _; cases cut; exact ⟨trivial,fun _ _ => rfl⟩
    | cons p ps ih =>
      intro xs cuts cut lt
      cases p <;> simp only [cutsOf] at cut <;> try contradiction
      split at cut <;> try contradiction
      rename_i eq
      cases cut
      obtain ⟨a,b⟩ := ih eq lt.2
      refine ⟨⟨lt.1,a⟩,fun vals avals => ?_⟩
      rw [List.flatMap_cons,b]
      rfl
  obtain ⟨below,bytes⟩ := both cut lt
  show Kernel.den _ _ _ _ _ _ = _
  rw [Kernel.den_eq _ _ _ _ _ _ _ h below]
  show cd.toCall.chain.hash _ % W = _
  rw [bytes]
  rfl

private theorem lookup_eq {x : Graph} {g : Nodes} (ok : x.Valid g) (cd : TxCall) (e : Kernel.Env) (n : Nat) :
    lookup x g cd cd.toCall.hashWords e n = value g cd e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [lookup]
    split <;> try rfl
    all_goals rename_i hn; replace hn := node?_at ok hn
    · exact (Kernel.den_num _ _ _ _ _ hn).symm
    · exact (Kernel.den_word _ _ _ _ _ hn).symm
    · exact (Kernel.den_size _ _ _ _ _ hn).symm
    · split
      · rename_i lt
        rw [ih]
        exact (den_read hn (Nat.blt_eq.mp lt)).symm
      · rfl
    · split
      · have lt := allBelowB_sound _ ‹_›
        rw [ih]
        exact (Kernel.den_ite _ _ _ _ _ hn lt.1 lt.2.1 lt.2.2.1).symm
      · rfl
    · split
      · rename_i cut
        split
        · rename_i below
          rw [ih]
          exact (den_parts hn cut (allBelowB_sound _ below)).symm
        · rfl
      · rfl
    · rw [ih]; split
      · exact (Kernel.den_hash _ _ _ _ _ hn (allBelowB_sound _ ‹_›)).symm
      · rfl
    · exact (Kernel.den_value _ _ _ _ _ hn).symm
    · exact (Kernel.den_wvar _ _ _ _ _ hn).symm
    · rw [ih]; split
      · exact (Kernel.den_keccak _ _ _ _ _ hn (allBelowB_sound _ ‹_›)).symm
      · rfl
    · rw [ih]; split
      · rw [scalar_eq]
        exact (Kernel.den_op _ _ _ _ _ hn (allBelowB_sound _ ‹_›)).symm
      · rfl

/-- A word body can be entered at an arbitrary caller environment. Inputs
    occupy the leading slots, including repeated and unused arguments. -/
def Program.enter (p : Program) (xs : List Nat) (e : Kernel.Env) (cd : TxCall) (s : Own) : Run :=
  evalFrom (value p.nodes cd) cd {} p.blocks (p.blocks.length-1) (fun _ _ => .halts)
    (assign e (List.range xs.length) xs) s

def resultsAt (x : Graph) (g : Nodes) (xs ys : List Nat) (e : Kernel.Env) (cd : TxCall) : List Nat :=
  ys.map (lookup x g cd cd.toCall.hashWords (assign e (List.range xs.length) xs) x.size)

/-- The procedure link is independent of the entry and of every caller.
    Only the local graph and the declared return slots occur in its check. -/
theorem linkedWords (x : Graph) (g : Nodes) (xs ys out : List Nat) (valid : x.Valid g)
    (h : ∀ e cd, out = resultsAt x g xs ys e cd) (e cd s) :
    (Program.mk g [⟨.finish ys,.stop⟩]).enter xs e cd s = .pure out s := by
  rw [h e cd]
  unfold resultsAt
  rw [lookup_eq valid]
  rfl

-- Surface mapping slots and the stock KECCAK node encode identical words.
theorem bytes_mod (x : Nat) : bytesOf 32 (x % W) = bytesOf 32 x := by
  have h := Kernel.bytesOf_beNat (bytesOf 32 x) (Kernel.bytesOf_lt 32 x)
  rw [Kernel.bytesOf_length,Kernel.beNat_bytesOf] at h
  exact h

private theorem pair (cd : TxCall) (x y : Nat) :
    hashPair cd x y = cd.toCall.hashWords [x,y] := by
  simp [hashPair, Call.hashWords, Kernel.wordBytes_eq, bytes_mod]

/-- The run of `a` as the reader's equation has it: node by node, from `x`. -/
def sourceRun (a : Entry) (x : Graph) (cd : TxCall) (hash : List Nat → Nat) (s : Own) (ex : Extra := {}) :=
  a.body.eval (fun e => lookup x a.nodes cd hash e x.size) cd ex (fun _ _ => .halts) Kernel.noEnv s

def Represents (cd : TxCall) (hash : List Nat → Nat) :=
  ∀ x y, hashPair cd x y = hash [x,y]

theorem linkedWith (a : Entry) {x : Graph} (ok : x.Valid a.nodes) (f : List Nat → List Nat → Tx (List Nat))
    (h : ∀ image args cd hash, Represents cd hash → ∀ s,
      f image args cd s = sourceRun a x cd hash s ⟨[],image,args⟩) (image args : List Nat) :
    f image args = a.runWith image args := by
  funext cd s
  rw [h image args cd cd.toCall.hashWords (pair cd)]
  unfold sourceRun Entry.runWith Flow.run
  rw [show (fun e => lookup x a.nodes cd cd.toCall.hashWords e x.size) = value a.nodes cd from
    funext fun e => lookup_eq ok _ e _]

theorem linked (a : Entry) {x : Graph} (ok : x.Valid a.nodes) (f : Tx (List Nat))
    (h : ∀ cd hash, Represents cd hash → ∀ s, f cd s = sourceRun a x cd hash s) : f = a.run := by
  funext cd s
  rw [h cd cd.toCall.hashWords (pair cd)]
  unfold sourceRun Entry.run Entry.runWith Flow.run
  rw [show (fun e => lookup x a.nodes cd cd.toCall.hashWords e x.size) = value a.nodes cd from
    funext fun e => lookup_eq ok _ e _]

/-- Interpret the same ordered graph under the procedure's parameter
    environment. Reads still use the caller's calldata and account. -/
def procedureRun (a : Entry) (x : Graph) (xs : List Nat) (e : Kernel.Env)
    (cd : TxCall) (hash : List Nat → Nat) (s : Own) :=
  a.body.eval (fun env => lookup x a.nodes cd hash env x.size) cd {} (fun _ _ => .halts)
    (assign e (List.range xs.length) xs) s

theorem linkedAction (a : Entry) {x : Graph} (ok : x.Valid a.nodes) (f : Tx (List Nat))
    (xs : List Nat)
    (h : ∀ e cd hash, Represents cd hash → ∀ s, f cd s = procedureRun a x xs e cd hash s)
    (e cd s) : a.program.enter xs e cd s = f cd s := by
  rw [h e cd cd.toCall.hashWords (pair cd)]
  unfold procedureRun
  rw [show (fun e => lookup x a.nodes cd cd.toCall.hashWords e x.size) = value a.nodes cd from
    funext fun e => lookup_eq ok _ e _]
  rfl

/-- The entry of an account whose code ends in `n` immutable words. -/
def Entry.runData (a : Entry) (n : Nat) : Tx (List Nat) := fun cd => a.runWith [] (ownData n cd) cd

theorem linkedData (a : Entry) {x : Graph} (ok : x.Valid a.nodes) (n : Nat) (f : Tx (List Nat))
    (h : ∀ cd hash, Represents cd hash → ∀ s, f cd s = sourceRun a x cd hash s ⟨[],[],ownData n cd⟩) :
    f = a.runData n := by
  funext cd s
  rw [h cd cd.toCall.hashWords (pair cd)]
  unfold sourceRun Entry.runData Entry.runWith Flow.run
  rw [show (fun e => lookup x a.nodes cd cd.toCall.hashWords e x.size) = value a.nodes cd from
    funext fun e => lookup_eq ok _ e _]

/-- Both: the image after the code, then the immutable words. -/
def Entry.runBoth (a : Entry) (image : List Nat) (n : Nat) : Tx (List Nat) := fun cd =>
  a.runWith image (ownData n cd) cd

theorem linkedBoth (a : Entry) {x : Graph} (ok : x.Valid a.nodes) (image : List Nat) (n : Nat) (f : Tx (List Nat))
    (h : ∀ cd hash, Represents cd hash → ∀ s, f cd s = sourceRun a x cd hash s ⟨[],image,ownData n cd⟩) :
    f = a.runBoth image n := by
  funext cd s
  rw [h cd cd.toCall.hashWords (pair cd)]
  unfold sourceRun Entry.runBoth Entry.runWith Flow.run
  rw [show (fun e => lookup x a.nodes cd cd.toCall.hashWords e x.size) = value a.nodes cd from
    funext fun e => lookup_eq ok _ e _]

open Lean Meta in
/-- The number of immutable words in the equation `eq` of an entry. -/
def runWords (eq : Name) : MetaM (Option Nat) := do
  let some (_,_,rhs) := (← getConstInfo eq).type.eq? | throwError "expected an equation {eq}"
  if rhs.isAppOf ``Entry.runData || rhs.isAppOf ``Entry.runBoth then getNatValue? rhs.appArg! else return none

/-- The entry of an account whose code ends in the image its creations run. -/
theorem linkedImage (a : Entry) {x : Graph} (ok : x.Valid a.nodes) (image : List Nat) (f : Tx (List Nat))
    (h : ∀ cd hash, Represents cd hash → ∀ s, f cd s = sourceRun a x cd hash s ⟨[],image,[]⟩) :
    f = a.runWith image [] := by
  funext cd s
  rw [h cd cd.toCall.hashWords (pair cd)]
  unfold sourceRun Entry.runWith Flow.run
  rw [show (fun e => lookup x a.nodes cd cd.toCall.hashWords e x.size) = value a.nodes cd from
    funext fun e => lookup_eq ok _ e _]

open Lean Meta in
/-- The image in the equation `eq` of an entry, a definition. -/
def runImage (eq : Name) : MetaM (Option Name) := do
  let some (_,_,rhs) := (← getConstInfo eq).type.eq? | throwError "expected an equation {eq}"
  if rhs.isAppOfArity ``Entry.runWith 3 || rhs.isAppOfArity ``Entry.runBoth 3 then
    return (rhs.getArg! 1).constName?
  return none

open Lean Meta in
def runOf (eq : Name) (read : Ident) : MetaM Term := do
  match ← runWords eq,← runImage eq with
  | none,none => `(($read).run)
  | some n,none => `(($read).runData $(quote n))
  | none,some c => `(($read).runWith $(mkIdent (`_root_ ++ c)) [])
  | some n,some c => `(($read).runBoth $(mkIdent (`_root_ ++ c)) $(quote n))

end DAG

-- What the reader puts for the reply of the last call, and for all the
-- calldata of a size. The equation it proves names none of these.
def DAG.latest : List Nat := []
def DAG.whole (_ : Nat) : List Nat := []
-- And for a selector and words with bytes of the calldata after them.
def DAG.packed (_ : Nat) (_ : List Nat) (_ _ : Nat) : List Nat := []

-- For a copy of code: the words it gives, and the read of word `i`.
def DAG.given (_ : List U256) (_ : Nat) : U256 := 0
def DAG.codeWord (_ : Nat) : Tx Nat := pure 0

namespace Link

/-- The source value of a procedure argument. Keep it opaque to the
    reader's closed tests, but transparent to the kernel. -/
@[irreducible] def held (_h _s _i x : Nat) : Nat := x

theorem held_eq (h s i x : Nat) : held h s i x = x := by unfold held; rfl

theorem held_lt (h s i x : Nat) (hx : x < W) : held h s i x < W := by
  rw [held_eq]
  exact hx

/-- Hold both symbolic naturals and words whose bound is already known.
    In either case the continuation gets precisely the argument. -/
def parameter {α : Type} (x : α) : Tx α := pure x

theorem parameter_bind {α β : Type} (x : α) (k : α → Tx β) :
    (parameter x >>= k) = k x := Tx.pure_bind x k

theorem held_val (h s i x : Nat) (b : held h s i x < W) :
    Word256.val (⟨held h s i x, b⟩ : U256) = x := held_eq h s i x

abbrev Entry := Tx (List Nat)

def test (p : Prop) [Decidable p] := if p then 1 else 0
def invert (x : Nat) := if x = 0 then 1 else 0

theorem mapping (cd : TxCall) (hash : List Nat → Nat) (eq : DAG.Represents cd hash) (s : Own) (keys : List Nat) (base : Nat)
    (k : Nat → Entry) {r : Run}
    (h : k (keys.foldl (fun acc key => hash [key,acc]) base) cd s = r) :
    (mappingSlot keys base >>= k) cd s = r := by
  change k (keys.foldl (fun acc key => hashPair cd key acc) base) cd s = r
  unfold DAG.Represents at eq
  simp only [eq]
  exact h

theorem key (cd : TxCall) (hash : List Nat → Nat) (eq : DAG.Represents cd hash) (s : Own) (x : Nat) (k : Nat → Entry) {r : Run}
    (h : k (hash [x,0]) cd s = r) : (mappingKey x >>= k) cd s = r := by
  rw [← eq] at h
  exact h

theorem logged (cd : TxCall) (s : Own) (ts : List Nat) (d : U256) (k : Unit → Entry)
    {r : Run} (h : k () cd (s.emit ⟨ts,wordsBytes [d.val]⟩) = r) :
    (logWord ts d >>= k) cd s = if cd.static then .halts else r := by
  simp only [wordsBytes,List.append_nil] at h
  unfold logWord
  rw [DAG.bytes_mod]
  change Run.bind (if cd.static then .halts else .pure () (s.emit ⟨ts,bytesOf 32 d.val⟩))
    (fun a => k a cd) = _
  split
  · rfl
  · exact h

theorem loggedWords (cd : TxCall) (s : Own) (ts ds : List Nat) (k : Unit → Entry)
    {r : Run} (h : k () cd (s.emit ⟨ts,wordsBytes ds⟩) = r) :
    (logWords ts ds >>= k) cd s = if cd.static then .halts else r := by
  change Run.bind (if cd.static then .halts else .pure () (s.emit ⟨ts,wordsBytes ds⟩))
    (fun a => k a cd) = _
  split
  · rfl
  · exact h

theorem sender (cd : TxCall) (s : Own) (k : Nat → Entry) {r : Run}
    (h : k (cd.sender % 2^160) cd s = r) : (caller >>= k) cd s = r := by
  unfold TxCall.sender at h
  rw [Nat.mod_mod] at h
  exact h

theorem branch (cd : TxCall) (s : Own) (x y : Nat) (a b : Entry) {r t : Run}
    (ha : a cd s = r) (hb : b cd s = t) :
    (if x = y then a else b) cd s = if test (x = y) = 0 then t else r := by
  by_cases h : x = y <;> simp [test, h, ha, hb]

theorem elseFail (cd : TxCall) (s : Own) (x y : Nat) (a : Entry) {r : Run}
    (ha : a cd s = r) :
    (if x = y then a else (throw [] : Entry)) cd s =
      if test (x = y) = 0 then .reverts [] else r := by
  by_cases h : x = y
  · simpa [h, test] using ha
  · simp [h, test]; rfl

theorem le (cd : TxCall) (s : Own) (x y : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x ≤ y)) [] >>= k) cd s =
      if invert (test (y < x)) = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x ≤ y
  · simpa [ok, invert, test, Nat.not_lt.mpr ok, Tx.pure_bind] using h
  · simp [ok, invert, test, Nat.lt_of_not_ge ok]; rfl

theorem lt (cd : TxCall) (s : Own) (x y : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x < y)) [] >>= k) cd s =
      if test (x < y) = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x < y
  · simpa [ok, test, Tx.pure_bind] using h
  · simp [ok, test]; rfl

theorem zero (cd : TxCall) (s : Own) (x : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x = 0)) [] >>= k) cd s =
      if invert x = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x = 0
  · simpa [ok, invert, Tx.pure_bind] using h
  · simp [ok, invert]; rfl

theorem eq (cd : TxCall) (s : Own) (x y : Nat) (k : Unit → Entry) {r : Run}
    (h : k () cd s = r) :
    (Core.req (decide (x = y)) [] >>= k) cd s =
      if test (x = y) = 0 then .reverts [] else r := by
  unfold Core.req
  by_cases ok : x = y
  · simpa [ok, test, Tx.pure_bind] using h
  · simp [ok, test]; rfl

/-! ### Tests

A test of two words, and tests joined by `¬`, `∨` and `∧`. `word` and `nword`
give the word that the exporter tests for it, as `Cnd.word` does. -/

inductive Test where
  | lt (x y : Nat)
  | le (x y : Nat)
  | eq (x y : Nat)
  | zero (x : Nat)
  | not (t : Test)
  | or (a b : Test)
  | and (a b : Test)

def Test.holds : Test → Prop
  | .lt x y => x < y
  | .le x y => x ≤ y
  | .eq x y => x = y
  | .zero x => x = 0
  | .not t => ¬ t.holds
  | .or a b => a.holds ∨ b.holds
  | .and a b => a.holds ∧ b.holds

mutual
def Test.word : Test → Nat
  | .lt x y => test (x < y)
  | .le x y => invert (test (y < x))
  | .eq x y => test (x = y)
  | .zero x => invert x
  | .not t => t.nword
  | .or a b => wor a.word b.word
  | .and a b => invert (wor a.nword b.nword)
def Test.nword : Test → Nat
  | .lt x y => invert (test (x < y))
  | .le x y => test (y < x)
  | .eq x y => invert (test (x = y))
  | .zero x => x
  | .not t => t.word
  | .or a b => invert (wor a.word b.word)
  | .and a b => wor a.nword b.nword
end

theorem Test.words (t : Test) : (t.word = 0 ↔ ¬ t.holds) ∧ (t.nword = 0 ↔ t.holds) := by
  have flip {n : Nat} {p : Prop} (h : n = 0 ↔ p) : invert n = 0 ↔ ¬ p := by
    rw [← h]; unfold invert; split <;> rename_i z <;> simp [z]
  have ors (m n : Nat) : wor m n = 0 ↔ m = 0 ∧ n = 0 := Nat.or_eq_zero_iff
  have tests (p : Prop) [Decidable p] : test p = 0 ↔ ¬ p := by unfold test; split <;> simp [*]
  have twice {p : Prop} (h : Decidable p) : ¬ ¬ p ↔ p := Decidable.not_not
  induction t with
  | lt x y => exact ⟨tests _,(flip (tests _)).trans (twice inferInstance)⟩
  | le x y => exact ⟨flip ((tests _).trans Nat.not_lt),(tests _).trans Nat.not_lt⟩
  | eq x y => exact ⟨tests _,(flip (tests _)).trans (twice inferInstance)⟩
  | zero x => exact ⟨flip Iff.rfl,Iff.rfl⟩
  | not t ih => exact ⟨ih.2.trans (twice (decidable_of_iff _ ih.2)).symm,ih.1⟩
  | or a b ha hb =>
    have key : wor a.word b.word = 0 ↔ ¬ (a.holds ∨ b.holds) := by rw [ors,ha.1,hb.1,not_or]
    have := decidable_of_iff _ ha.2
    have := decidable_of_iff _ hb.2
    exact ⟨key,(flip key).trans (twice inferInstance)⟩
  | and a b ha hb =>
    have key : wor a.nword b.nword = 0 ↔ a.holds ∧ b.holds := by rw [ors,ha.2,hb.2]
    exact ⟨flip key,key⟩

/-- A test and what follows where it holds, for the word the graph has. -/
theorem chosen (t : Test) (p : Prop) [Decidable p] (is : p ↔ t.holds) (a b : Run) :
    (if p then a else b) = if t.word = 0 then b else a := by
  have h := t.words.1
  by_cases ok : p
  · rw [ite_eq_left ok,ite_eq_right (fun z => h.mp z (is.mp ok))]
  · rw [ite_eq_right ok,ite_eq_left (h.mpr fun z => ok (is.mpr z))]

theorem required (cd : TxCall) (s : Own) (t : Test) (p : Prop) [Decidable p] (b : Bool) (same : b = decide p)
    (is : p ↔ t.holds) (k : Unit → Entry) {r : Run} (h : k () cd s = r) :
    (Core.req b [] >>= k) cd s = if t.word = 0 then .reverts [] else r := by
  subst same
  rw [← chosen t p is]
  unfold Core.req
  by_cases ok : p
  · simpa [ok, Tx.pure_bind] using h
  · simp [ok]; rfl

theorem split_on (cd : TxCall) (s : Own) (t : Test) (p : Prop) [Decidable p] (is : p ↔ t.holds)
    (a b : Entry) {r u : Run} (ha : a cd s = r) (hb : b cd s = u) :
    (if p then a else b) cd s = if t.word = 0 then u else r := by
  rw [← chosen t p is]
  split <;> assumption

theorem flag_not {b : Bool} {p : Prop} [Decidable p] (h : b = decide p) : (!b) = decide (¬ p) := by
  rw [h,decide_not]
theorem flag_or {a b : Bool} {p q : Prop} [Decidable p] [Decidable q] (h : a = decide p) (g : b = decide q) :
    (a || b) = decide (p ∨ q) := by rw [h,g,Bool.decide_or]
theorem flag_and {a b : Bool} {p q : Prop} [Decidable p] [Decidable q] (h : a = decide p) (g : b = decide q) :
    (a && b) = decide (p ∧ q) := by rw [h,g,Bool.decide_and]
theorem flag_is {b : Bool} {p : Prop} [Decidable p] (h : b = decide p) : b = true ↔ p := by simp [h]

theorem write (cd : TxCall) (s : Own) (f : Own → Own) (k : Unit → Entry) {r : Run}
    (h : k () cd (f s) = r) :
    (Tx.write f >>= k) cd s = if cd.static then .halts else r := by
  change Run.bind (if cd.static then .halts else .pure () (f s)) (fun a => k a cd) = _
  split
  · rfl
  · exact h

def debit (a b : U256) : U256 := ⟨wsub a.val b.val, Nat.mod_lt _ (by decide)⟩
def credit (a b : U256) : U256 := ⟨(a.val + b.val) % W, Nat.mod_lt _ (by decide)⟩

private theorem wordEq {x y : U256} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem packSub (a b : U256) : Checked.Operand.pack (wsub a.val b.val) = debit a b := by
  apply wordEq
  change ((W + a.val - b.val) % W + 0) % W = (W + a.val - b.val) % W
  rw [Nat.add_zero, Nat.mod_mod]

theorem packAdd (a b : U256) : Checked.Operand.pack (wadd a.val b.val) = credit a b := by
  apply wordEq
  change ((a.val + b.val) % W + 0) % W = (a.val + b.val) % W
  rw [Nat.add_zero, Nat.mod_mod]

theorem sub (cd : TxCall) (s : Own) (a b : U256) (k : U256 → Entry) {r : Run}
    (h : k (debit a b) cd s = r) :
    (Checked.sub a b >>= k) cd s =
      if invert (test (a.val < b.val)) = 0 then .reverts (panicPayload 0x11) else r := by
  unfold Checked.sub
  change ((if a.val < b.val then throw (panicPayload 0x11) else
    pure (Checked.Operand.pack (wsub a.val b.val))) >>= k) cd s = _
  rw [packSub]
  by_cases ok : a.val < b.val
  · simp [ok, invert, test]; rfl
  · simpa [ok, invert, test, Tx.pure_bind] using h

theorem add (cd : TxCall) (s : Own) (a b : U256) (k : U256 → Entry) {r : Run}
    (h : k (credit a b) cd s = r) :
    (Checked.add a b >>= k) cd s =
      if invert (test (wadd a.val b.val < a.val)) = 0 then .reverts (panicPayload 0x11) else r := by
  unfold Checked.add
  change ((if wadd a.val b.val < a.val then throw (panicPayload 0x11) else
    pure (Checked.Operand.pack (wadd a.val b.val))) >>= k) cd s = _
  rw [packAdd]
  by_cases ok : wadd a.val b.val < a.val
  · simp [invert, test, ok]; rfl
  · simpa [invert, test, ok, Tx.pure_bind] using h

/-! ### Calls of unknown code

`Ask.eval` with the identity for its nodes is the call on values. The
reader's normal form gives the continuation the status word and the reply
as two arguments, so nothing after a call takes a pair apart. -/

def asked (q : DAG.Ask) (input : List Nat) (k : Nat → List Nat → Entry) : Entry :=
  fun cd s => q.eval cd id s input fun d w s => k w d cd s

theorem wide (a : Nat) : wand (wand a (2^160-1)) (2^160-1) = wand a (2^160-1) := by
  show (a &&& _) &&& _ = _
  rw [Nat.and_assoc,Nat.and_self]
  rfl

private theorem low (a : Nat) : a % 2^160 = wand a (2^160-1) := (and_low 160 a).symm

theorem call_eq (a v g : Nat) (i : List Nat) (k : Bool × List Nat → Entry) :
    (Tx.call a v g i >>= k) = asked (.call (wand a (2^160-1)) v g) i fun w d => k (decide (w = 1),d) := by
  funext cd s
  rw [← low]
  unfold asked DAG.Ask.eval
  show Run.bind (Tx.call a v g i cd s) (fun a => k a cd) = _
  unfold Tx.call
  simp only [id]
  split
  · rfl
  · simp only [Run.bind]
    congr 1
    funext r
    cases r <;> rfl

theorem callcode_eq (a v g : Nat) (i : List Nat) (k : Bool × List Nat → Entry) :
    (Tx.callcode a v g i >>= k) = asked (.callcode (wand a (2^160-1)) v g) i fun w d => k (decide (w = 1),d) := by
  funext cd s
  rw [← low]
  show RunWith.ask _ _ _ = RunWith.ask _ _ _
  congr 1
  funext r
  cases r <;> rfl

theorem delegate_eq (a g : Nat) (i : List Nat) (k : Bool × List Nat → Entry) :
    (Tx.delegate a g i >>= k) = asked (.delegate (wand a (2^160-1)) g) i fun w d => k (decide (w = 1),d) := by
  funext cd s
  rw [← low]
  show RunWith.ask _ _ _ = RunWith.ask _ _ _
  congr 1
  funext r
  cases r <;> rfl

theorem static_eq (a g : Nat) (i : List Nat) (k : Bool × List Nat → Entry) :
    (Tx.static a g i >>= k) = asked (.static (wand a (2^160-1)) g) i fun w d => k (decide (w = 1),d) := by
  funext cd s
  rw [← low]
  show RunWith.ask _ _ _ = RunWith.ask _ _ _
  congr 1
  funext r
  obtain ⟨ok,d⟩ := r
  cases ok <;> rfl

theorem succeed_eq (r : Bool × List Nat) (k : Unit → Entry) :
    (Tx.succeed r >>= k) = (if r.1 = true then k () else Tx.bubble r.2 : Tx (List Nat)) := by
  unfold Tx.succeed
  split <;> rfl

/-- A revert with an `error!`: the selector and its words. -/
def abort {α : Type} (sel : Nat) (args : List Nat) : Tx α := throw (callData sel args)

theorem abort_eq {α : Type} (sel : Nat) (xs : List Nat) : (throw (callData sel xs) : Tx α) = abort sel xs := rfl
theorem abort_bind {α β : Type} (sel : Nat) (xs : List Nat) (k : α → Tx β) :
    (abort sel xs >>= k) = abort sel xs := rfl
theorem abort_req {β : Type} (b : Bool) (sel : Nat) (xs : List Nat) (k : Unit → Tx β) :
    (Core.req b (callData sel xs) >>= k) = if b then k () else abort sel xs := by
  unfold Core.req
  cases b <;> rfl

theorem bubble_eq {α : Type} (d : List Nat) (k : α → Entry) : (Tx.bubble d >>= k) = Tx.bubble d := rfl

theorem asks (cd : TxCall) (s : Own) (q : DAG.Ask) (i : List Nat) (k : Nat → List Nat → Entry)
    {R : List Nat → Nat → Own → Run} (h : ∀ d w s, k w d cd s = R d w s) :
    asked q i k cd s = q.eval cd id s i R := by
  unfold asked
  congr 1
  funext d w s
  exact h d w s

/-- A creation, with the address and the return buffer as two arguments of
    what follows. -/
def made (value : Nat) (salt : Option Nat) (init : List Nat) (k : Nat → List Nat → Entry) : Entry :=
  fun cd s => DAG.creates cd s value salt init fun d a s => k a d cd s

theorem create_eq (v : Nat) (salt : Option Nat) (i : List Nat) (k : Nat × List Nat → Entry) :
    (Tx.create v salt i >>= k) = made v salt i fun a d => k (a,d) := by
  funext cd s
  show Run.bind (Tx.create v salt i cd s) (fun a => k a cd) = _
  unfold Tx.create made DAG.creates EVM.initLimit
  split
  · rfl
  · simp only [Run.bind]
    congr 1
    funext r
    cases r <;> rfl

theorem installed_eq (r : Nat × List Nat) (k : Nat → Entry) :
    (Tx.installed r >>= k) = (if r.1 = 0 then Tx.bubble r.2 else k r.1 : Tx (List Nat)) := by
  unfold Tx.installed
  split <;> rfl

theorem makes (cd : TxCall) (s : Own) (v : Nat) (salt : Option Nat) (i : List Nat)
    (k : Nat → List Nat → Entry) {R : List Nat → Nat → Own → Run} (h : ∀ d w s, k w d cd s = R d w s) :
    made v salt i k cd s = DAG.creates cd s v salt i R := by
  unfold made
  congr 1
  funext d w s
  exact h d w s

/-- The action behind a question about one word. -/
def look : DAG.Look → Tx Nat
  | .gas => Tx.gas
  | .balance a => Tx.balance a
  | .codeSize a => Tx.codeSize a
  | .codeHash a => Tx.codeHash a

theorem looked (cd : TxCall) (s : Own) (q : DAG.Look) (k : Nat → Entry) {R : Nat → Run}
    (h : ∀ n, k n cd s = R n) : (look q >>= k) cd s = q.eval id s R := by
  cases q <;>
  · show RunWith.ask _ _ _ = RunWith.ask _ _ _
    congr 1
    funext n
    exact h _

/-- A read that gives `a`. Without a rule of its own the kernel would compare
    it with the step after it, and evaluate that one: the test of a checked
    sum with a literal takes a turn for each unit of the literal. -/
theorem passed {α : Type} (cd : TxCall) (s : Own) (x : Tx α) (a : α) (k : α → Entry) (is : x cd s = .pure a s)
    {r : Run} (h : k a cd s = r) : (x >>= k) cd s = r := by
  show Run.bind (x cd s) (fun a => k a cd) = r
  rw [is]
  exact h

theorem coded (cd : TxCall) (s : Own) (a off n : Nat) (k : (Nat → U256) → Entry) {R : (Nat → U256) → Run}
    (h : ∀ f, k f cd s = R f) :
    (Tx.codeWords a off n >>= k) cd s = withCode cd a s fun bs =>
      R fun i => if i < n then ⟨codeWord bs off i,codeWord_lt _ _ _⟩ else 0 := by
  show Run.bind (Tx.codeWords a off n cd s) (fun a => k a cd) = _
  unfold Tx.codeWords withCode
  split
  · simp only [Run.bind,h]
  · exact h _

theorem destroy_eq {α : Type} (a : Nat) (k : α → Entry) : (Tx.destroy a >>= k) = Tx.destroy a := by
  funext cd s
  show Run.bind (Tx.destroy a cd s) (fun a => k a cd) = _
  unfold Tx.destroy
  split <;> rfl

theorem replied (cd : TxCall) (s : Own) (d : List Nat) (off : Nat) (k : U256 → Entry) {r : Run}
    (h : k ⟨replyAt d off,replyAt_lt _ _⟩ cd s = r) :
    (Tx.replyWord d off >>= k) cd s = if off + 32 ≤ d.length then r else .halts := by
  show Run.bind (Tx.replyWord d off cd s) (fun a => k a cd) = _
  unfold Tx.replyWord
  split
  · exact h
  · rfl

/-! ### Checked arithmetic

It comes through `May`, the arithmetic of ordinary functions, in a `Tx`, a
`View` or a `Query`. The three lift it alike, and so they do with an ordinary
function in `May` that does several steps.

A sum and a difference have a rule of their own. The reader takes `*`, `/` and
`%` as a test, the wrapping word where it holds and Solidity's panic where it
does not. The panic is an error of one word like those of `error!`, so nothing
below the reader knows of it. -/

theorem may_viewed {α : Type} (x : May α) : (liftM x : View α).toTx = (liftM x : Tx α) := rfl
theorem may_asked {α : Type} (x : May α) : (liftM x : Query α).toTx = (liftM x : Tx α) := by
  cases x <;> rfl
theorem may_bind {α β : Type} (x : May α) (k : α → May β) :
    (liftM (x >>= k) : Tx β) = liftM x >>= fun a => liftM (k a) := by
  cases x <;> rfl
theorem may_pure {α : Type} (a : α) : (liftM (pure a : May α) : Tx α) = pure a := rfl
theorem may_throw {α : Type} (e : List Nat) : (liftM (throw e : May α) : Tx α) = throw e := rfl
theorem may_split {α : Type} (p : Prop) [Decidable p] (a b : May α) :
    (liftM (if p then a else b) : Tx α) = if p then liftM a else liftM b := by split <;> rfl

/-- A word that the reader binds, so that what follows names it once. A chain
    of products would else be written out in full at each use. -/
def named (x : U256) : Tx U256 := pure x

theorem add_checked (a b : U256) : (liftM (a + b : May U256) : Tx U256) = Checked.add a b := by
  rw [show (a + b : May U256) = _ from Checked.add_eq a b,Checked.add_eq]; split <;> rfl
theorem sub_checked (a b : U256) : (liftM (a - b : May U256) : Tx U256) = Checked.sub a b := by
  rw [show (a - b : May U256) = _ from Checked.sub_eq a b,Checked.sub_eq]; split <;> rfl

/-- The same of an entry that is read as it is written, where the operator is
    still that of ordinary functions. -/
theorem sub_lifted (cd : TxCall) (s : Own) (a b : U256) (k : U256 → Entry) {r : Run} (h : k (debit a b) cd s = r) :
    ((liftM (a - b : May U256) : Tx U256) >>= k) cd s =
      if invert (test (a.val < b.val)) = 0 then .reverts (panicPayload 0x11) else r := by
  rw [sub_checked]; exact sub cd s a b k h

theorem add_lifted (cd : TxCall) (s : Own) (a b : U256) (k : U256 → Entry) {r : Run} (h : k (credit a b) cd s = r) :
    ((liftM (a + b : May U256) : Tx U256) >>= k) cd s =
      if invert (test (wadd a.val b.val < a.val)) = 0 then .reverts (panicPayload 0x11) else r := by
  rw [add_checked]; exact add cd s a b k h

theorem mul_checked (a b : U256) : (liftM (a * b : May U256) : Tx U256) = Checked.mul a b := by
  rw [show (a * b : May U256) = _ from Checked.mul_eq a b,Checked.mul_eq]; split <;> rfl
theorem div_checked (a b : U256) : (liftM (a / b : May U256) : Tx U256) = Checked.div a b := by
  rw [show (a / b : May U256) = _ from Checked.div_eq a b,Checked.div_eq]; split <;> rfl
theorem mod_checked (a b : U256) : (liftM (a % b : May U256) : Tx U256) = Checked.mod a b := by
  rw [show (a % b : May U256) = _ from Checked.mod_eq a b,Checked.mod_eq]; split <;> rfl

def product (a b : U256) : U256 := ⟨wmul a.val b.val,Nat.mod_lt _ (by decide)⟩
def quotient (a b : U256) : U256 := ⟨wdiv a.val b.val,by
  unfold wdiv
  split
  · decide
  · exact Checked.div_lt a b⟩
def remainder (a b : U256) : U256 := ⟨wmod a.val b.val,by
  unfold wmod
  split
  · decide
  · exact Checked.mod_lt a b⟩

/-- `Panic(code)` as an error of one word. -/
theorem panic_eq {α : Type} (code : Nat) : (throw (panicPayload code) : Tx α) = abort 0x4e487b71 [code] := by
  unfold abort
  congr 1
  simp [panicPayload,errorPayload,callData,wordsBytes,Kernel.wordBytes_eq]
  rfl

private theorem fits {x y : Nat} (nz : x ≠ 0) : wdiv (wmul x y) x = y ↔ x * y < 2^256 := by
  unfold wdiv wmul
  rw [ite_eq_right nz]
  constructor
  · intro eq
    have le := Nat.div_mul_le_self (x * y % 2^256) x
    rw [eq,Nat.mul_comm y] at le
    exact Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide))
  · intro h
    rw [Nat.mod_eq_of_lt h,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero nz)]

private theorem mul_if (a b : U256) {p : Prop} [Decidable p] (h : p ↔ a.val * b.val < 2^256) :
    (Checked.mul a b : Tx U256) = named (product a b) >>= fun c => if p then pure c else abort 0x4e487b71 [0x11] := by
  show _ = if p then pure (product a b) else _
  rw [Checked.mul_eq]
  by_cases ok : a.val * b.val < 2^256
  · rw [dite_eq_left ok,ite_eq_left (h.mpr ok)]
    congr 2
    exact (Nat.mod_eq_of_lt ok).symm
  · rw [dite_eq_right ok,ite_eq_right (mt h.mp ok),panic_eq]

theorem mul (a b : U256) : (Checked.mul a b : Tx U256) = named (product a b) >>= fun c =>
    if a.val = 0 ∨ wdiv c.val a.val = b.val then pure c else abort 0x4e487b71 [0x11] := by
  show _ = if a.val = 0 ∨ wdiv (wmul a.val b.val) a.val = b.val then pure (product a b) else _
  apply mul_if
  by_cases z : a.val = 0
  · simp [z]
  · simp [z,fits z]

/-- One operand is known not to be zero, so it is the one to divide by. -/
theorem mul_left (a b : U256) (nz : a.val ≠ 0) : (Checked.mul a b : Tx U256) = named (product a b) >>= fun c =>
    if wdiv c.val a.val = b.val then pure c else abort 0x4e487b71 [0x11] :=
  mul_if a b (fits nz)

theorem mul_right (a b : U256) (nz : b.val ≠ 0) : (Checked.mul a b : Tx U256) = named (product a b) >>= fun c =>
    if wdiv c.val b.val = a.val then pure c else abort 0x4e487b71 [0x11] := by
  show _ = if wdiv (wmul a.val b.val) b.val = a.val then pure (product a b) else _
  apply mul_if
  rw [show wmul a.val b.val = wmul b.val a.val by unfold wmul; rw [Nat.mul_comm],fits nz,Nat.mul_comm]

/-- A division by a word that is known not to be zero has no test. -/
theorem div_known (a b : U256) (nz : b.val ≠ 0) : (Checked.div a b : Tx U256) = named (quotient a b) := by
  unfold named
  rw [Checked.div_eq,ite_eq_right nz]
  congr 2
  exact (ite_eq_right nz).symm

theorem div (a b : U256) : (Checked.div a b : Tx U256) =
    if b.val ≠ 0 then named (quotient a b) else abort 0x4e487b71 [0x12] := by
  by_cases z : b.val = 0
  · rw [ite_eq_right (not_not_intro z),Checked.div_eq,ite_eq_left z,panic_eq]
  · rw [ite_eq_left z,div_known a b z]

theorem mod_known (a b : U256) (nz : b.val ≠ 0) : (Checked.mod a b : Tx U256) = named (remainder a b) := by
  unfold named
  rw [Checked.mod_eq,ite_eq_right nz]
  congr 2
  exact (ite_eq_right nz).symm

theorem mod (a b : U256) : (Checked.mod a b : Tx U256) =
    if b.val ≠ 0 then named (remainder a b) else abort 0x4e487b71 [0x12] := by
  by_cases z : b.val = 0
  · rw [ite_eq_right (not_not_intro z),Checked.mod_eq,ite_eq_left z,panic_eq]
  · rw [ite_eq_left z,mod_known a b z]

/-! Two literals are the literal that comes out. The optimizer folds no word
that a guard has tested, and a method can return this one. -/

theorem add_lits (a b c : U256) (h : a.val + b.val = c.val) : (Checked.add a b : Tx U256) = pure c := by
  rw [Checked.add_eq,dite_eq_left (h ▸ c.bound)]
  exact congrArg pure ((Word256.eqVal _ _).mpr h)
theorem sub_lits (a b c : U256) (h : b.val ≤ a.val ∧ a.val - b.val = c.val) : (Checked.sub a b : Tx U256) = pure c := by
  rw [Checked.sub_eq,ite_eq_left h.1]
  exact congrArg pure ((Word256.eqVal _ _).mpr h.2)
theorem mul_lits (a b c : U256) (h : a.val * b.val = c.val) : (Checked.mul a b : Tx U256) = pure c := by
  rw [Checked.mul_eq,dite_eq_left (h ▸ c.bound)]
  exact congrArg pure ((Word256.eqVal _ _).mpr h)
theorem div_lits (a b c : U256) (h : b.val ≠ 0 ∧ a.val / b.val = c.val) : (Checked.div a b : Tx U256) = pure c := by
  rw [Checked.div_eq,ite_eq_right h.1]
  exact congrArg pure ((Word256.eqVal _ _).mpr h.2)
theorem mod_lits (a b c : U256) (h : b.val ≠ 0 ∧ a.val % b.val = c.val) : (Checked.mod a b : Tx U256) = pure c := by
  rw [Checked.mod_eq,ite_eq_right h.1]
  exact congrArg pure ((Word256.eqVal _ _).mpr h.2)

/-! ### An `if` in a View or a Query -/

theorem view_split {α : Type} (p : Prop) [Decidable p] (a b : View α) :
    (if p then a else b).toTx = if p then a.toTx else b.toTx := by split <;> rfl
theorem query_split {α : Type} (p : Prop) [Decidable p] (a b : Query α) :
    (if p then a else b).toTx = if p then a.toTx else b.toTx := by split <;> rfl

/-! ### Words compared as they are

`old < limit` is `old.val < limit.val`, which the reader takes. -/

variable {d : Domain}
theorem word_lt (a b : Word256 d) : (a < b) = (a.val < b.val) := rfl
theorem word_le (a b : Word256 d) : (a ≤ b) = (a.val ≤ b.val) := rfl
theorem word_eq (a b : Word256 d) : (a = b) = (a.val = b.val) := propext (Word256.eqVal a b)
theorem word_ne (a b : Word256 d) : (a ≠ b) = (a.val ≠ b.val) := congrArg Not (word_eq a b)
theorem word_beq (a b : Word256 d) : (a == b) = decide (a.val = b.val) := rfl
theorem word_bne (a b : Word256 d) : (a != b) = !decide (a.val = b.val) := rfl
-- The operators of a word as a number with its bound, which every place for a
-- word takes. A literal operand stays a word, and no number modulo 2^256.
theorem word_and (a b : Word256 d) : a &&& b = ⟨wand a.val b.val,(a &&& b).bound⟩ := rfl
theorem word_or (a b : Word256 d) : a ||| b = ⟨wor a.val b.val,(a ||| b).bound⟩ := rfl
theorem word_xor (a b : Word256 d) : a ^^^ b = ⟨wxor a.val b.val,(a ^^^ b).bound⟩ := rfl
theorem word_shl (a b : Word256 d) : a <<< b = ⟨wshl b.val a.val,(a <<< b).bound⟩ := rfl
theorem word_shr (a b : Word256 d) : a >>> b = ⟨wshr b.val a.val,(a >>> b).bound⟩ := rfl
theorem word_shl_nat (a : Word256 d) (n : Nat) : a <<< n = a <<< (Word256.ofNat n : Word256 d) := rfl
theorem word_shr_nat (a : Word256 d) (n : Nat) : a >>> n = a >>> (Word256.ofNat n : Word256 d) := rfl
private theorem addressEq (a b : Address) : (a = b) ↔ (a.val = b.val) := by cases a; cases b; simp
theorem addr_lt (a b : Address) : (a < b) = (a.val < b.val) := rfl
theorem addr_le (a b : Address) : (a ≤ b) = (a.val ≤ b.val) := rfl
theorem addr_eq (a b : Address) : (a = b) = (a.val = b.val) := propext (addressEq a b)
theorem addr_ne (a b : Address) : (a ≠ b) = (a.val ≠ b.val) := congrArg Not (addr_eq a b)
theorem addr_beq (a b : Address) : (a == b) = decide (a.val = b.val) := rfl
theorem addr_bne (a b : Address) : (a != b) = !decide (a.val = b.val) := rfl
/-- For `sender == owner.val`. -/
theorem nat_beq (a b : Nat) : (a == b) = decide (a = b) := rfl
theorem nat_bne (a b : Nat) : (a != b) = !decide (a = b) := rfl

end Link

/-- A successful view returns exactly the input store and log prefix.
    A failed view can only revert, including in a static frame. -/
theorem View.preserves (x : View α) (cd : TxCall) (pre : Own) :
    (∃ a, x.toTx cd pre = .pure a pre) ∨ (∃ data, x.toTx cd pre = .reverts data) := by
  unfold View.toTx
  cases x cd pre <;> simp

theorem View.bind_eq (x : View α) (k : α → View β) :
    (x >>= k).toTx = (x.toTx >>= fun a => (k a).toTx) := by
  funext cd s
  change (match (x cd s).bind (fun a => k a cd s) with
    | .ok a => RunWith.pure a s | .error b => .reverts b) =
      Run.bind (x.toTx cd s) (fun a => (k a).toTx cd)
  unfold View.toTx
  cases x cd s <;> rfl

theorem View.pure_eq (a : α) : (pure a : View α).toTx = pure a := rfl
theorem View.lift_eq (x : View α) : (liftM x : Tx α) = x.toTx := rfl
theorem View.lift_pure (a : α) :
    (liftM (pure a : Surface.Pure α) : View α) = pure a := rfl

theorem View.lift_bind (x : Surface.Pure α) (k : α → Surface.Pure β) :
    (liftM (x >>= k) : View β) = (liftM x >>= fun a => liftM (k a)) := rfl

theorem View.lift_word (off : Nat) :
    (liftM (Core.callWord off : Surface.Pure Nat) : View Nat).toTx = Core.callWord off := by
  unfold Core.callWord
  rfl

theorem View.lift_size :
    (liftM (Core.callSize : Surface.Pure Nat) : View Nat).toTx = Core.callSize := by
  unfold Core.callSize
  rfl

theorem View.lift_value :
    (liftM (Core.callValue : Surface.Pure Nat) : View Nat).toTx = Core.callValue := by
  unfold Core.callValue
  rfl

theorem View.need_eq (b : Bool) : (View.need b).toTx = Core.req b [] := by
  unfold View.need Core.req; cases b <;> rfl
theorem View.slot_eq (key : Nat) : (View.readSlot key).toTx = Tx.readSlot key := rfl
theorem View.arg_eq (i : Nat) : (View.argument i).toTx = Tx.argument i := rfl
theorem View.caller_eq : View.caller.toTx = Tx.caller := rfl
theorem View.address_eq : View.address.toTx = Tx.address := rfl
theorem View.map_eq (ks base) : (View.mappingSlot ks base).toTx = Tx.mappingSlot ks base := rfl
theorem View.origin_eq : (View.origin).toTx = Tx.origin := rfl
theorem View.gasprice_eq : (View.gasprice).toTx = Tx.gasprice := rfl
theorem View.blockhash_eq (i : Nat) : (View.blockhash i).toTx = Tx.blockhash i := rfl
theorem View.coinbase_eq : (View.coinbase).toTx = Tx.coinbase := rfl
theorem View.timestamp_eq : (View.timestamp).toTx = Tx.timestamp := rfl
theorem View.number_eq : (View.number).toTx = Tx.number := rfl
theorem View.prevrandao_eq : (View.prevrandao).toTx = Tx.prevrandao := rfl
theorem View.gaslimit_eq : (View.gaslimit).toTx = Tx.gaslimit := rfl
theorem View.chainid_eq : (View.chainid).toTx = Tx.chainid := rfl
theorem View.selfbalance_eq : (View.selfbalance).toTx = Tx.selfbalance := rfl
theorem View.basefee_eq : (View.basefee).toTx = Tx.basefee := rfl
theorem View.blobhash_eq (i : Nat) : (View.blobhash i).toTx = Tx.blobhash i := rfl
theorem View.blobbasefee_eq : (View.blobbasefee).toTx = Tx.blobbasefee := rfl

/-! ### Queries -/

/-- Every question a query asks leaves the account as it is, and the query
    ends with the account it began with or reverts. -/
def Reads {α : Type} (pre : Own) : RunWith α → Prop
  | .pure _ s => s = pre
  | .ask q s f => s = pre ∧ q.reads = true ∧ ∀ r, Reads pre (f r)
  | .reverts _ | .halts => True
  | .raw .. | .destroys .. => False

theorem Query.preserves (x : Query α) (cd : TxCall) (pre : Own) : Reads pre (x.toTx cd pre) := by
  unfold Query.toTx
  induction x cd pre with
  | ok | error | halts => simp [Asking.run,Reads]
  | ask q h f ih => exact ⟨rfl,h,ih⟩

theorem Query.bind_eq (x : Query α) (k : α → Query β) :
    (x >>= k).toTx = (x.toTx >>= fun a => (k a).toTx) := by
  funext cd s
  show ((x cd s).bind fun a => k a cd s).run s = Run.bind ((x cd s).run s) fun a s => (k a cd s).run s
  induction x cd s with
  | ok | error | halts => rfl
  | ask q h f ih => simp only [Asking.bind,Asking.run,Run.bind,ih]

/-- A query's handler is a transaction's. -/
theorem Query.catch_eq (x : Query α) (k : List Nat → Query α) :
    (tryCatch x k : Query α).toTx = tryCatch x.toTx fun e => (k e).toTx := by
  funext cd s
  show ((x cd s).recover fun e => k e cd s).run s = Run.recover ((x cd s).run s) fun e => (k e cd s).run s
  induction x cd s with
  | ok | error | halts => rfl
  | ask q h f ih => simp only [Asking.recover,Asking.run,Run.recover,ih]

theorem Query.pure_eq (a : α) : (pure a : Query α).toTx = pure a := rfl
theorem Query.lift_eq (x : Query α) : (liftM x : Tx α) = x.toTx := rfl
theorem Query.req_eq (b : Bool) (e : List Nat) : (Core.req b e : Query Unit).toTx = Core.req b e := by
  unfold Core.req
  cases b <;> rfl
theorem Query.word_eq (off : Nat) : (Core.callWord off : Query Nat).toTx = Core.callWord off := by
  unfold Core.callWord; rfl
theorem Query.size_eq : (Core.callSize : Query Nat).toTx = Core.callSize := by unfold Core.callSize; rfl
theorem Query.value_eq : (Core.callValue : Query Nat).toTx = Core.callValue := by unfold Core.callValue; rfl
theorem Query.hash_eq (ps : List (Nat × Nat × Nat)) :
    (Core.hashPacked ps : Query Nat).toTx = Core.hashPacked ps := by unfold Core.hashPacked; rfl
theorem Query.table_eq (t : Array Nat) (i : Nat) : (Core.tableGet t i : Query Nat).toTx = Core.tableGet t i := by
  unfold Core.tableGet Surface.Checked.get
  split <;> rfl
theorem Query.throw_eq (e : List Nat) : (throw e : Query α).toTx = throw e := rfl
theorem Query.view_eq (x : View α) : (liftM x : Query α).toTx = x.toTx := by
  funext cd s
  show (View.toQuery x cd s).run s = _
  unfold View.toQuery View.toTx
  cases x cd s <;> rfl
theorem Query.static_eq (a g : Nat) (i : List Nat) : (Query.static a g i).toTx = Tx.static a g i := rfl
theorem Query.gas_eq : Query.gas.toTx = Tx.gas := rfl
theorem Query.balance_eq (a : Nat) : (Query.balance a).toTx = Tx.balance a := rfl
theorem Query.codeHash_eq (a : Nat) : (Query.codeHash a).toTx = Tx.codeHash a := rfl
theorem Query.codeWords_eq (a off n : Nat) : (Query.codeWords a off n).toTx = Tx.codeWords a off n := by
  funext cd s
  unfold Query.toTx Query.codeWords Tx.codeWords withCode
  dsimp only
  split <;> rfl
theorem Query.codeSize_eq (a : Nat) : (Query.codeSize a).toTx = Tx.codeSize a := rfl
theorem Query.replySize_eq (d : List Nat) : (Query.replySize d).toTx = Tx.replySize d := rfl
theorem Query.replyWord_eq (d : List Nat) (off : Nat) : (Query.replyWord d off).toTx = Tx.replyWord d off := by
  funext cd s
  unfold Query.toTx Query.replyWord Tx.replyWord
  split <;> rfl
theorem Query.bubble_eq (d : List Nat) : (Query.bubble d : Query α).toTx = Tx.bubble d := rfl
theorem Query.succeed_eq (r : Bool × List Nat) : (Query.succeed r).toTx = Tx.succeed r := by
  unfold Query.succeed Tx.succeed
  split <;> rfl

end Tarn.Tx
