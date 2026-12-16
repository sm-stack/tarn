/-
The upper check: a kernel of words stands for a source kernel.

Before code is laid out, the optimizer lowers a kernel to one whose nodes are
calldata words, numbers and the EVM's own instructions (`op`): a field
product becomes a MULMOD by p, a sum whose operands leave room becomes a
plain ADD, and so on. The lower check (`Check.lean`, `Sound.lean`) then says
the bytecode computes that kernel of words exactly. This file says the kernel
of words computes the source kernel, and no bytecode appears in it.

The certificate is a numbered list of facts. A fact says how one node of the
lowered kernel stands for the source: its tag, read over the source kernel's
nodes, describes that node's value, as a tag describes a word on the stack.
Each fact names the earlier facts it rests on and must follow from them by
one local rule, so the facts are checked one by one, in any number of pieces.

A branch and a requirement keep their place: an `ite` of the lowered kernel
stands for an `ite` of the source, and the requirements are paired like the
outputs.

A loop keeps its place too. The lowered kernel carries the state as words
(`wvar`, `wloop`) where the source carries residues (`var`, `loop`) or
words of its own, and the certificate gives a bound for each component, or
marks it as a word (`CompRel`). A body's facts start from "a component is
congruent to the source's and within its bound, or the same word" and must
end there for the next state (`bodyOk`); then the same holds after any
number of turns (`turns_rel`), which is the fact about a `wloop` node. The
count of a loop, the turns left, the call's size and value and a calldata
word read at a computed offset are exactly the source's.

Not here yet: rules that fold constants or share work; a source side that is
more than one node.
-/
import Adder.Proof.Sound

namespace Adder.Kernel

variable {μ : Nat}

/-! ### Refining a branch on a zero test

Only the choice is reversed. Its operand need not be a Boolean. -/

def negatedTest (c : Ctx) (z : Nat) : Option Nat :=
  match c.node z with
  | some (.op .iszero [x]) => if x < z then some x else none
  | _ => none

theorem negatedTest_chosen {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {z x : Nat} (h : negatedTest c z = some x) {nz : Bool}
    (hx : Chosen (den μ cd L env g x) nz) : Chosen (den μ cd L env g z) (!nz) := by
  unfold negatedTest at h
  split at h <;> try contradiction
  rename_i a hn
  split at h <;> try contradiction
  rename_i ha
  cases h
  have e := den_op μ cd L env g (ctx_node hc hn) (⟨ha,trivial⟩ : allBelow z [x])
  cases nz <;> simp [Chosen] at hx <;> simp [Chosen,e,Op.eval,hx]

def reversedFork (μ : Nat) (c : Ctx) (z : Nat) (s : CState) : Option (CState × CState) :=
  match negatedTest c z with
  | some x => (cforkVal μ c x s).map Prod.swap
  | none => none

def reversedForkOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (z : Nat) (t f : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s => decide (reversedFork μ c z s = some (t,f))
  | _ => false

theorem reversedFork_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {n z : Nat} {a t f : CState} {w : List Nat}
    (h : reversedForkOk μ c n a z t f w = true) {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (kT : Chosen (den μ cd L env g z) true → ∀ m', StateOk μ cd L env g t m' → Reaches cd c.code m' out)
    (kF : Chosen (den μ cd L env g z) false → ∀ m', StateOk μ cd L env g f m' → Reaches cd c.code m' out) :
    Reaches cd c.code m out := by
  unfold reversedForkOk at h
  split at h <;> try contradiction
  rename_i s hr
  unfold reversedFork at h
  split at h <;> try contradiction
  rename_i x hx
  have hf : cforkVal μ c x s = some (f,t) := by
    cases he : cforkVal μ c x s with
    | none => simp [he] at h
    | some pair =>
      rcases pair with ⟨u,v⟩
      simp [he] at h
      rw [h.1,h.2]
  exact forkVal_sound hc (n := n) (w := w) (x := x) (taken := f) (fall := t)
    (by simp [forkValOk,hr,hf]) hm
    (fun e => kF (negatedTest_chosen hc hx e)) (fun e => kT (negatedTest_chosen hc hx e))

/-- Two consecutive zero requirements. The failure continuations
    retain their source order, even when both would fail. -/
def bothZero (μ : Nat) (c : Ctx) (x y : Nat) (s : CState) : Option (CState × CState) :=
  match c.instr s.pc, s.tags, negatedTest c x, negatedTest c y with
  | some (.or,n), b :: a :: ts, some u, some v =>
    match c.instr (s.pc+n) with
    | some (.push d,p) =>
      match c.instr (s.pc+n+p) with
      | some (.jumpi,q) =>
        if exactIs μ c a u = true ∧ exactIs μ c b v = true ∧ c.dest d = true then
          some (⟨s.pc+n+p+q,ts,s.mem⟩,⟨d,ts,s.mem⟩)
        else none
      | _ => none
    | _ => none
  | _, _, _, _ => none

theorem bothZero_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {x y : Nat} {s t f : CState}
    (h : decide (bothZero μ c x y s = some (t,f)) = true)
    {m : Machine} (hm : StateOk μ cd L env g s m) {out : Outcome}
    (ok : Chosen (den μ cd L env g x) true → Chosen (den μ cd L env g y) true →
      ∀ m', StateOk μ cd L env g t m' → Reaches cd c.code m' out)
    (first : Chosen (den μ cd L env g x) false →
      ∀ m', StateOk μ cd L env g f m' → Reaches cd c.code m' out)
    (second : Chosen (den μ cd L env g x) true → Chosen (den μ cd L env g y) false →
      ∀ m', StateOk μ cd L env g f m' → Reaches cd c.code m' out) :
    Reaches cd c.code m out := by
  replace h := of_decide_eq_true h
  unfold bothZero at h
  split at h <;> try contradiction
  rename_i n b a ts u v hi ht hx hy
  split at h <;> try contradiction
  rename_i d p hp
  split at h <;> try contradiction
  rename_i q hq
  split at h <;> try contradiction
  rename_i e
  obtain ⟨ex,ey,hd⟩ := e
  cases h
  obtain ⟨pc,hs,mem⟩ := hm
  rw [ht] at hs
  obtain ⟨r,sl,hr,hb,hs⟩ := rel_cons hs
  obtain ⟨l,tl,hl,ha,rest⟩ := rel_cons hs
  have el := (exactIs_sound hc ha ex).1
  have er := (exactIs_sound hc hb ey).1
  refine reaches_next (m' := ⟨s.pc+n, (r ||| l) :: tl, m.mem⟩)
    (by simp [step,pc,instr_decode hc hi,execI,hr,hl]) ?_
  refine reaches_next (m' := ⟨s.pc+n+p, d :: (r ||| l) :: tl, m.mem⟩)
    (by simp [step,instr_decode hc hp,execI]) ?_
  by_cases hz : r ||| l = 0
  · obtain ⟨h1,h2⟩ := Nat.or_eq_zero_iff.mp hz
    exact reaches_next (m' := ⟨s.pc+n+p+q,tl,m.mem⟩) (by simp [step,instr_decode hc hq,execI,hz])
      (ok (negatedTest_chosen hc hx (nz := false) (el.symm.trans h2))
        (negatedTest_chosen hc hy (nz := false) (er.symm.trans h1)) _ ⟨rfl,rest,mem⟩)
  · refine reaches_next (m' := ⟨d,tl,m.mem⟩) (by simp [step,instr_decode hc hq,execI,hz,dest_sound hc hd]) ?_
    by_cases h0 : l = 0
    · have hn : r ≠ 0 := fun he => hz (Nat.or_eq_zero_iff.mpr ⟨he,h0⟩)
      exact second (negatedTest_chosen hc hx (nz := false) (el.symm.trans h0))
        (negatedTest_chosen hc hy (nz := true) (er ▸ hn)) _ ⟨rfl,rest,mem⟩
    · exact first (negatedTest_chosen hc hx (nz := true) (el ▸ h0)) _ ⟨rfl,rest,mem⟩

/-! ### A word that stands for a field element -/

/-- Node `x` is some word read as a field element, and the tagged word is exactly that word. -/
def viaWord (μ : Nat) (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match c.node x with
  | some (.ofWord y) => decide (y < x) && exactIs μ c t y
  | _ => false

/-- The tagged word stands for node `x` as a field element: it is congruent
    to it. A literal stands for a constant of the source with the same
    residue: the source's need not be below the modulus, and the kernel of
    words holds what it is reduced to. -/
def tagIs (μ : Nat) (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match t with
  | .val i _ => i == x || viaWord μ c t x
  | .lit k =>
    match c.node x with
    | some (.const k') => k' % μ == k % μ
    | some (.ofWord y) => decide (y < x) && exactIs μ c t y
    | _ => false
  | .word o =>
    match c.node x with
    | some (.input o') => o' == o
    | some (.ofWord y) => decide (y < x) && exactIs μ c t y
    | _ => false
  | .is _ => viaWord μ c t x
  | _ => false

def okPair (μ : Nat) (c : Ctx) (a b : Tag) (x y : Nat) : Bool :=
  (tagIs μ c a x && tagIs μ c b y) || (tagIs μ c a y && tagIs μ c b x)

theorem viaWord_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {t : Tag} {v x : Nat} (ht : TagOk μ cd L env g t v) (h : viaWord μ c t x = true) :
    v % μ = den μ cd L env g x := by
  unfold viaWord at h
  split at h
  · rename_i y hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hy, hex⟩ := h
    rw [den_ofWord μ cd L env g (ctx_node hc hn) hy, (exactIs_sound hc ht hex).1]
  · cases h

theorem tagIs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {t : Tag} {v x : Nat} (ht : TagOk μ cd L env g t v) (h : tagIs μ c t x = true) :
    v % μ = den μ cd L env g x ∧ v ≤ bnd t := by
  refine ⟨?_, tag_bound ht⟩
  cases t with
  | val i b =>
    simp only [tagIs, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ht.1
    · exact viaWord_sound hc ht h
  | lit k =>
    have hv : v = k := ht
    simp only [tagIs] at h
    split at h
    · rename_i k' hk
      have : k' % μ = k % μ := by simpa using h
      rw [den_const μ cd L env g (ctx_node hc hk), hv, this]
    · rename_i y hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [den_ofWord μ cd L env g (ctx_node hc hn) h.1, (exactIs_sound hc ht h.2).1]
    · cases h
  | word o =>
    have hv : v = cd o := ht
    simp only [tagIs] at h
    split at h
    · rename_i o' ho
      have : o' = o := by simpa using h
      subst this
      rw [den_input μ cd L env g (ctx_node hc ho), hv]
    · rename_i y hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [den_ofWord μ cd L env g (ctx_node hc hn) h.1, (exactIs_sound hc ht h.2).1]
    · cases h
  | is i => exact viaWord_sound hc ht (by simpa [tagIs] using h)
  | exact k => simp [tagIs] at h
  | pos k => simp [tagIs] at h
  | pred k => simp [tagIs] at h
  | slot k mask scale base => simp [tagIs] at h
  | base k off lo hi => simp [tagIs] at h
  | way s ds => simp [tagIs] at h
  | addr j => simp [tagIs] at h
  | len a => simp [tagIs] at h
  | off x => simp [tagIs] at h
  | size a => simp [tagIs] at h
  | entry j x => simp [tagIs] at h
  | inside x a t => simp [tagIs] at h
  | guarded j x a t => simp [tagIs] at h
  | masked x a t y => simp [tagIs] at h
  | arr a => simp [tagIs] at h
  | any => simp [tagIs] at h
  | kept i => simp [tagIs] at h

/-- Both operands stand for the two nodes read, in one order or the other. -/
theorem okPair_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {a b : Tag} {va vb x y : Nat}
   
    (ha : TagOk μ cd L env g a va) (hb : TagOk μ cd L env g b vb) (h : okPair μ c a b x y = true) :
    va ≤ bnd a ∧ vb ≤ bnd b ∧
      ((va % μ = den μ cd L env g x ∧ vb % μ = den μ cd L env g y) ∨ (va % μ = den μ cd L env g y ∧ vb % μ = den μ cd L env g x)) := by
  simp only [okPair, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ⟨e1, b1⟩ := tagIs_sound hc ha h1
    have ⟨e2, b2⟩ := tagIs_sound hc hb h2
    exact ⟨b1, b2, Or.inl ⟨e1, e2⟩⟩
  · have ⟨e1, b1⟩ := tagIs_sound hc ha h1
    have ⟨e2, b2⟩ := tagIs_sound hc hb h2
    exact ⟨b1, b2, Or.inr ⟨e1, e2⟩⟩

/-- p - y is the field element -y, while y is at most p. -/
theorem neg_ok [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {r y vb : Nat}
    (hden : den μ cd L env g r = (μ - den μ cd L env g y % μ) % μ)
    (hval : vb % μ = den μ cd L env g y) (hvb : vb ≤ μ) :
    TagOk μ cd L env g (.val r μ) ((μ + W - vb) % W) := by
  have hW := (Modulus.lt (μ := μ))
  have e : μ + W - vb = (μ - vb) + W := by omega
  have hsub : (μ + W - vb) % W = μ - vb := by
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [hsub]; omega⟩
  rw [hsub, hden, ← hval, Nat.mod_mod]
  rcases Nat.lt_or_eq_of_le hvb with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
  · subst heq
    simp

/-- Node `w` of the lowered kernel is described by `tag`, a tag over the
    source kernel's nodes, by the facts numbered `pre`. -/
structure Fact where
  w : Nat
  tag : Tag
  pre : List Nat
  deriving DecidableEq

/-- A sum of source nodes, each with a coefficient, and a constant: what a
    word may stand for when no one source node is it. Read modulo p. -/
structure Form where
  c0 : Nat
  terms : List (Nat × Nat)
  deriving DecidableEq

/-- A sum of source nodes that is zero modulo p, by what the source says of
    node `r`: its definition as a sum, a negation or a word read as a field
    element; a constant computed from constants; a product with such a
    constant. -/
inductive Eqn where
  | defn (r : Nat)
  | const (r : Nat)
  | mulc (r : Nat)
  deriving DecidableEq

/-- Node `w` of the lowered kernel stands for the sum `form` and is at most
    `bound`. It follows from the entries `pre`, each read as a sum, or as the
    source node named with it: from the entries about the words its
    instruction takes, or (`same`) from one about `w` itself. `eqs` are
    equations of the source added to that, each times a number: they change
    how the sum is written and not what it is. -/
structure Lin where
  w : Nat
  form : Form
  bound : Nat
  same : Bool
  pre : List (Nat × Nat)
  eqs : List (Nat × Eqn)
  deriving DecidableEq

/-- An entry of the certificate: a fact about one source node, or a sum. -/
inductive Entry where
  | node (f : Fact)
  | lin (l : Lin)
  deriving DecidableEq

/-- Fact number `i`, if it comes before entry `k` and is about one node. -/
def prem (T : Trie Entry) (k i : Nat) : Option Fact :=
  if i < k then
    match T.get i with
    | some (.node f) => some f
    | _ => none
  else none

/-- The facts `pre` say the lowered nodes `xs` are exactly the source nodes
    `ss`, one for one. -/
def exactArgs (μ : Nat) (src : Ctx) (T : Trie Entry) (k : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | x :: xs, s :: ss, i :: pre =>
    (match prem T k i with
      | some f => f.w == x && exactIs μ src f.tag s
      | none => false) && exactArgs μ src T k xs ss pre
  | _, _, _ => false

/-- What the rules about a loop are checked against: where the facts are
    about a loop's body, the bound of each component of its state (2^256
    for one kept as a word: `CompRel`), and where
    they are about a kernel, for each of its loop bodies those bounds and the
    number of the source's body it stands for. Two bodies of the kernel of
    words may stand for one of the source: a loop is lowered for the bounds
    it starts from. -/
structure Frame where
  inv : List Nat
  invs : List (List Nat × Nat)
  /-- For each body of the kernel of words that is a function, by its
      number: the bounds of its arguments, the bounds of its results, and
      the number of the source's body it stands for. -/
  fns : List (Nat × List Nat × List Nat × Nat)

/-- The facts `pre` say the lowered nodes `xs` stand for the source nodes `ss`,
    one for one, each within its bound of `inv`, or exactly, where the
    bound marks a word. -/
def initsOk (μ : Nat) (src : Ctx) (T : Trie Entry) (k : Nat) : List Nat → List Nat → List Nat → List Nat → Bool
  | [], [], [], [] => true
  | b :: inv, x :: xs, s :: ss, i :: pre =>
    (match prem T k i with
      | some f => f.w == x &&
        (if b = W then exactIs μ src f.tag s else tagIs μ src f.tag s && decide (bnd f.tag ≤ b))
      | none => false) && initsOk μ src T k inv xs ss pre
  | _, _, _, _ => false

/-- A source node as a node and a number added to it, as words: where node
    `r` is an ADD of a node and a number, or a SUB of a number from a node,
    what that node is so, and the number more or 2^256 less; any other node
    is itself and 0. `fuel` bounds the steps followed. -/
def peel (src : Ctx) : Nat → Nat → Nat × Nat
  | 0, r => (r, 0)
  | fuel + 1, r =>
    match src.node r with
    | some (.op .add [a, b]) =>
      if a < r ∧ b < r then
        match src.node b with
        | some (.num c) =>
          match peel src fuel a with
          | (root, c') => (root, (c' + c) % W)
        | _ =>
          match src.node a with
          | some (.num c) =>
            match peel src fuel b with
            | (root, c') => (root, (c' + c) % W)
          | _ => (r, 0)
      else (r, 0)
    | some (.op .sub [a, b]) =>
      if a < r ∧ b < r then
        match src.node b with
        | some (.num c) =>
          if c ≤ W then
            match peel src fuel a with
            | (root, c') => (root, (c' + (W - c)) % W)
          else (r, 0)
        | _ => (r, 0)
      else (r, 0)
    | _ => (r, 0)

/-- An ADD of a word and a number, or a SUB of a number from a word, is the
    source's node `r`, an ADD or a SUB too, where the source adds numbers
    to a node and takes numbers from it in several steps to make `r`
    (`peel`), the word is exactly that node, and the number is what those
    steps come to: added, their sum, in either order; subtracted, what
    with their sum makes 2^256 or 0. The number stands for no source node. -/
def foldOk (μ : Nat) (src : Ctx) (T : Trie Entry) (k : Nat) (o : Op) (args : List Nat) (r : Nat) (pre : List Nat) : Bool :=
  match args, pre, src.node r with
  | [x, y], [i, j], some (.op so [a, b]) =>
    match prem T k i, prem T k j, peel src r r with
    | some fx, some fy, (root, c) =>
      fx.w == x && fy.w == y && decide (a < r ∧ b < r) && decide (so = .add ∨ so = .sub) &&
        (match o with
          | .add =>
            (exactIs μ src fx.tag root && decide (fy.tag = .lit c)) ||
              (exactIs μ src fy.tag root && decide (fx.tag = .lit c))
          | .sub =>
            exactIs μ src fx.tag root &&
              (match fy.tag with
                | .lit d => decide (d ≤ W) && (c + d) % W == 0
                | _ => false)
          | _ => false)
    | _, _, _ => false
  | _, _, _ => false

/-- The fact about lowered node `nd` follows from the facts it names. `src` is
    the context of the source kernel. A calldata word and a number are what
    they are. An ADD stands for a field sum if its operands stand for the
    summands and their bounds leave room below 2^256, and a MUL for a field
    product in the same way, where the product of the bounds does; an
    ADDMOD or a MULMOD by p stands for the sum or the product, reduced; a MOD by p stands for
    what its operand stands for, reduced; p minus a word that is at most p
    stands for a negation. An instruction on exact words stands for the same
    instruction of the source, or for numbers the source adds to a node one
    after another (`foldOk`). An `ite` stands for an `ite` whose condition
    it has exactly: as a residue if its arms are residues, exactly if they
    are exact. In a loop's body, a component of the state stands for the
    source's within the frame's bound, and an entry of a table read by the
    turns left is the source's entry. In a kernel, a component of the state
    a loop ends in stands for the source's, within the bound, if the values
    the loop starts from stand for the source's within theirs and its count
    is exactly the source's: the first fact named is about the count. A
    component kept as a word, and the turns left, are exactly the source's.
    The call's size and value are what they are, and a calldata word read
    at an offset that is exactly the source's is the source's; so is the
    hash of words that are exactly the source's. -/
def ruleOk (μ : Nat) (F : Frame) (src : Ctx) (T : Trie Entry) (k : Nat) (f : Fact) (nd : Node) : Bool :=
  match nd, f.tag, f.pre with
  | .word o, .word o', [] => o == o'
  | .num v, .lit v', [] => v == v'
  | .op .add [x, y], .val r b, [i, j] =>
    match prem T k i, prem T k j, src.node r with
    | some fx, some fy, some (.add sx sy) =>
      fx.w == x && fy.w == y && okPair μ src fx.tag fy.tag sx sy && decide (sx < r ∧ sy < r) &&
        decide (bnd fx.tag + bnd fy.tag < W) && b == bnd fx.tag + bnd fy.tag
    | _, _, _ => false
  | .op .addmod [x, y, p], .val r b, [i, j, q] =>
    match prem T k i, prem T k j, prem T k q, src.node r with
    | some fx, some fy, some fp, some (.add sx sy) =>
      fx.w == x && fy.w == y && fp.w == p && decide (fp.tag = .lit μ) && okPair μ src fx.tag fy.tag sx sy &&
        decide (sx < r ∧ sy < r) && b == μ - 1
    | _, _, _, _ => false
  | .op .mulmod [x, y, p], .val r b, [i, j, q] =>
    match prem T k i, prem T k j, prem T k q, src.node r with
    | some fx, some fy, some fp, some (.mul sx sy) =>
      fx.w == x && fy.w == y && fp.w == p && decide (fp.tag = .lit μ) && okPair μ src fx.tag fy.tag sx sy &&
        decide (sx < r ∧ sy < r) && b == μ - 1
    | _, _, _, _ => false
  | .op .mod [x, p], .val r b, [i, q] =>
    match prem T k i, prem T k q with
    | some fx, some fp =>
      fx.w == x && fp.w == p && decide (fp.tag = .lit μ) && tagIs μ src fx.tag r && b == μ - 1
    | _, _ => false
  | .op .sub [p, x], .val r b, [q, i] =>
    match prem T k q, prem T k i, src.node r with
    | some fp, some fx, some (.neg sy) =>
      fp.w == p && fx.w == x && decide (fp.tag = .lit μ) && tagIs μ src fx.tag sy && decide (sy < r) &&
        decide (bnd fx.tag ≤ μ) && b == μ
    | _, _, _ => false
  | .op o args, .is r, pre =>
    (match src.node r with
    | some (.op o' sargs) =>
      decide (o = o') && exactArgs μ src T k args sargs pre && allBelowB r sargs && decide (sargs.length = o.arity)
    | _ => false) || foldOk μ src T k o args r pre
  | .ite c x y, .val r b, [ic, ix, iy] =>
    match prem T k ic, prem T k ix, prem T k iy, src.node r with
    | some fc, some fx, some fy, some (.ite sc sx sy) =>
      fc.w == c && fx.w == x && fy.w == y && exactIs μ src fc.tag sc && tagIs μ src fx.tag sx &&
        tagIs μ src fy.tag sy && decide (sc < r ∧ sx < r ∧ sy < r) && decide (bnd fx.tag ≤ b ∧ bnd fy.tag ≤ b)
    | _, _, _, _ => false
  | .ite c x y, .is r, [ic, ix, iy] =>
    match prem T k ic, prem T k ix, prem T k iy, src.node r with
    | some fc, some fx, some fy, some (.ite sc sx sy) =>
      fc.w == c && fx.w == x && fy.w == y && exactIs μ src fc.tag sc && exactIs μ src fx.tag sx &&
        exactIs μ src fy.tag sy && decide (sc < r ∧ sx < r ∧ sy < r)
    | _, _, _, _ => false
  | .wvar j, .val r b, [] =>
    match src.node r with
    | some (.var j') => j == j' && decide (nth? F.inv j = some b)
    | _ => false
  | .pick table mask j, .val r b, [] =>
    match src.node r with
    | some (.pick table' mask' j') =>
      decide (table = table') && mask == mask' && j == j' && j == F.inv.length && b == μ - 1
    | _ => false
  | .loop lb count init [] (.word j), .val r b, ic :: pre =>
    match src.node r, nth? F.invs lb, prem T k ic with
    | some (.loop lb' count' sinit [] (.res j')), some (inv, sb), some fc =>
      sb == lb' && fc.w == count && exactIs μ src fc.tag count' && decide (count' < r) && j == j' &&
        initsOk μ src T k inv init sinit pre && allBelowB r sinit && decide (nth? inv j = some b)
    | _, _, _ => false
  | .size, .is r, [] =>
    match src.node r with
    | some .size => true
    | _ => false
  | .value, .is r, [] =>
    match src.node r with
    | some .value => true
    | _ => false
  | .read x, .is r, [i] =>
    match prem T k i, src.node r with
    | some fx, some (.read sx) => fx.w == x && exactIs μ src fx.tag sx && decide (sx < r)
    | _, _ => false
  | .wvar j, .is r, [] =>
    match src.node r with
    | some (.wvar j') => j == j' && (decide (nth? F.inv j = some W) || j == F.inv.length)
    | _ => false
  | .loop lb count init [] (.word j), .is r, ic :: pre =>
    match src.node r, nth? F.invs lb, prem T k ic with
    | some (.loop lb' count' sinit [] (.word j')), some (inv, sb), some fc =>
      sb == lb' && fc.w == count && exactIs μ src fc.tag count' && decide (count' < r) && j == j' &&
        initsOk μ src T k inv init sinit pre && allBelowB r sinit && decide (nth? inv j = some W)
    | _, _, _ => false
  | .op .mul [x, y], .val r b, [i, j] =>
    match prem T k i, prem T k j, src.node r with
    | some fx, some fy, some (.mul sx sy) =>
      fx.w == x && fy.w == y && okPair μ src fx.tag fy.tag sx sy && decide (sx < r ∧ sy < r) &&
        decide (bnd fx.tag * bnd fy.tag < W) && b == bnd fx.tag * bnd fy.tag
    | _, _, _ => false
  | .keccak args, .is r, pre =>
    match src.node r with
    | some (.keccak sargs) => exactArgs μ src T k args sargs pre && allBelowB r sargs
    | _ => false
  | .hash args cuts, .is r, pre =>
    match src.node r with
    | some (.hash sargs scuts) => decide (scuts = cuts) && exactArgs μ src T k args sargs pre && allBelowB r sargs
    | _ => false
  | .call lf args [] (.word j), .val r b, pre =>
    match src.node r, lookup F.fns lf with
    | some (.call lf' sargs [] (.res j')), some (inv, out, sb) =>
      sb == lf' && j == j' && initsOk μ src T k inv args sargs pre && allBelowB r sargs && decide (nth? out j = some b)
    | _, _ => false
  | .call lf args [] (.word j), .is r, pre =>
    match src.node r, lookup F.fns lf with
    | some (.call lf' sargs [] (.word j')), some (inv, out, sb) =>
      sb == lf' && j == j' && initsOk μ src T k inv args sargs pre && allBelowB r sargs && decide (nth? out j = some W)
    | _, _ => false
  | _, _, _ => false

/-! ### Sums of source nodes

The optimizer may compute a field element another way than the source does:
regroup a sum, fold constants, multiply by a constant where the source adds.
Then a word of the lowered kernel stands for no one source node, and its
entry says what sum of them it is. Sums are added and scaled as sorted lists;
where two lists are not sorted the result is still their sum, only not in
the form another would have, so nothing here depends on the order. -/

/-- The sum of two term lists, merging on the node. `fuel` is their length. -/
def mergeT (μ : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (a, ca) :: xs, (b, cb) :: ys =>
    if a < b then (a, ca) :: mergeT μ f xs ((b, cb) :: ys)
    else if b < a then (b, cb) :: mergeT μ f ((a, ca) :: xs) ys
    else if (ca + cb) % μ = 0 then mergeT μ f xs ys
    else (a, (ca + cb) % μ) :: mergeT μ f xs ys

/-- A term list times `k`. -/
def scaleT (μ : Nat) (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (r, c) :: ts => if (k * c) % μ = 0 then scaleT μ k ts else (r, (k * c) % μ) :: scaleT μ k ts

def Form.add (μ : Nat) (F G : Form) : Form :=
  ⟨(F.c0 + G.c0) % μ, mergeT μ (F.terms.length + G.terms.length) F.terms G.terms⟩

def Form.scale (μ : Nat) (k : Nat) (F : Form) : Form :=
  ⟨(k * F.c0) % μ, scaleT μ k F.terms⟩

/-- Source node `r`, `c` times. -/
def Form.single (r c : Nat) : Form := ⟨0, [(r, c)]⟩

/-- The value of source node `r` if it is computed from constants alone. -/
def srcConst (μ : Nat) (src : Ctx) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, r =>
    match src.node r with
    | some (.const c) => some (c % μ)
    | some (.add x y) =>
      match srcConst μ src fuel x, srcConst μ src fuel y with
      | some a, some b => if x < r ∧ y < r then some ((a + b) % μ) else none
      | _, _ => none
    | some (.mul x y) =>
      match srcConst μ src fuel x, srcConst μ src fuel y with
      | some a, some b => if x < r ∧ y < r then some ((a * b) % μ) else none
      | _, _ => none
    | some (.neg x) =>
      match srcConst μ src fuel x with
      | some a => if x < r then some ((μ - a) % μ) else none
      | none => none
    | _ => none

/-- The sum an equation says is zero. -/
def eqForm (μ : Nat) (src : Ctx) : Eqn → Option Form
  | .defn r =>
    match src.node r with
    | some (.add x y) =>
      if x < r ∧ y < r then
        some (((Form.single r 1).add μ (Form.single x (μ - 1))).add μ (Form.single y (μ - 1)))
      else none
    | some (.neg x) => if x < r then some ((Form.single r 1).add μ (Form.single x 1)) else none
    | some (.ofWord x) => if x < r then some ((Form.single r 1).add μ (Form.single x (μ - 1))) else none
    | _ => none
  | .const r =>
    match srcConst μ src (r + 1) r with
    | some c => some ⟨(μ - c) % μ, [(r, 1)]⟩
    | none => none
  | .mulc r =>
    match src.node r with
    | some (.mul x y) =>
      if x < r ∧ y < r then
        match srcConst μ src (x + 1) x, srcConst μ src (y + 1) y with
        | some c, _ => some ((Form.single r 1).add μ ((Form.single y 1).scale μ ((μ - c) % μ)))
        | none, some c => some ((Form.single r 1).add μ ((Form.single x 1).scale μ ((μ - c) % μ)))
        | none, none => none
      else none
    | _ => none

/-- A sum with equations added, each times its number. -/
def addEqs (μ : Nat) (src : Ctx) : List (Nat × Eqn) → Form → Option Form
  | [], F => some F
  | (m, e) :: rest, F =>
    match eqForm μ src e with
    | some E => addEqs μ src rest (F.add μ (E.scale μ m))
    | none => none

/-- Entry `i`, before entry `k`, read as a sum: a sum as it is, a literal as
    its number, any other word as the source node `s` it stands for. With it
    the lowered node the entry is about, and its bound. -/
def premForm (μ : Nat) (src : Ctx) (T : Trie Entry) (k i s : Nat) : Option (Nat × Form × Nat) :=
  if i < k then
    match T.get i with
    | some (.lin l) => some (l.w, l.form, l.bound)
    | some (.node f) =>
      match f.tag with
      | .lit c => some (f.w, ⟨c % μ, []⟩, c)
      | t => if tagIs μ src t s = true then some (f.w, Form.single s 1, bnd t) else none
    | none => none
  else none

/-- Fact `q` says lowered node `p` is the literal p. -/
def isP (μ : Nat) (T : Trie Entry) (k q p : Nat) : Bool :=
  match prem T k q with
  | some fp => fp.w == p && decide (fp.tag = .lit μ)
  | none => false

/-- The sum a lowered node stands for by its instruction, and its bound,
    before any equation: an ADD of two sums that leave room below 2^256 is
    their sum, and so is an ADDMOD by p, reduced; a MULMOD by p of a constant
    and a sum is the sum times the constant; a MOD by p is the same sum,
    reduced; p minus a sum that is at most p is the sum times -1. -/
def linBase (μ : Nat) (src : Ctx) (T : Trie Entry) (k : Nat) (l : Lin) (nd : Node) : Option (Form × Nat) :=
  if l.same = true then
    match l.pre with
    | [(i, s)] =>
      match premForm μ src T k i s with
      | some (x, F, b) => if x = l.w then some (F, b) else none
      | none => none
    | _ => none
  else
    match nd, l.pre with
    | .op .add [x, y], [(i, si), (j, sj)] =>
      match premForm μ src T k i si, premForm μ src T k j sj with
      | some (x', Fx, bx), some (y', Fy, by') =>
        if x' = x ∧ y' = y ∧ bx + by' < W then some (Fx.add μ Fy, bx + by') else none
      | _, _ => none
    | .op .addmod [x, y, p], [(i, si), (j, sj), (q, _)] =>
      match premForm μ src T k i si, premForm μ src T k j sj with
      | some (x', Fx, _), some (y', Fy, _) =>
        if x' = x ∧ y' = y ∧ isP μ T k q p = true then some (Fx.add μ Fy, μ - 1) else none
      | _, _ => none
    | .op .mulmod [x, y, p], [(i, si), (j, sj), (q, _)] =>
      match premForm μ src T k i si, premForm μ src T k j sj with
      | some (x', Fx, _), some (y', Fy, _) =>
        if ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧ isP μ T k q p = true ∧ Fx.terms = [] then
          some (Fy.scale μ Fx.c0, μ - 1)
        else none
      | _, _ => none
    | .op .mod [x, p], [(i, si), (q, _)] =>
      match premForm μ src T k i si with
      | some (x', Fx, _) => if x' = x ∧ isP μ T k q p = true then some (Fx, μ - 1) else none
      | none => none
    | .op .sub [p, x], [(q, _), (i, si)] =>
      match premForm μ src T k i si with
      | some (x', Fx, bx) => if x' = x ∧ isP μ T k q p = true ∧ bx ≤ μ then some (Fx.scale μ (μ - 1), μ) else none
      | none => none
    | _, _ => none

/-- The sum and the bound the entry's premises and equations give. -/
def linForm (μ : Nat) (src : Ctx) (T : Trie Entry) (k : Nat) (l : Lin) (nd : Node) : Option (Form × Nat) :=
  match linBase μ src T k l nd with
  | some (F, b) =>
    match addEqs μ src l.eqs F with
    | some F' => some (F', b)
    | none => none
  | none => none

/-- The entry says what its premises and equations give. -/
def linOk (μ : Nat) (src : Ctx) (T : Trie Entry) (k : Nat) (l : Lin) (nd : Node) : Bool :=
  decide (linForm μ src T k l nd = some (l.form, l.bound))

/-- A node whose value is a residue, below p. -/
def fieldNode (src : Ctx) (r : Nat) : Bool :=
  match src.node r with
  | some (.add x y) => decide (x < r ∧ y < r)
  | some (.mul x y) => decide (x < r ∧ y < r)
  | some (.neg x) => decide (x < r)
  | some (.const _) => true
  | some (.input _) => true
  | _ => false

/-- A word that stands for the sum that is source node `r` alone stands for
    `r`: entry `i` is that sum, about the same word. -/
def convOk (src : Ctx) (T : Trie Entry) (k : Nat) (f : Fact) : Bool :=
  match f.tag, f.pre with
  | .val r b, [i] =>
    if i < k then
      match T.get i with
      | some (.lin l) =>
        l.w == f.w && decide (l.form = Form.single r 1) && decide (l.bound ≤ b) && fieldNode src r
      | _ => false
    else false
  | _, _ => false

/-- The nodes an `op`, an `ite` or a `wloop` reads come before it. -/
def readsOk (w : Nat) : Node → Bool
  | .op _ args => allBelowB w args
  | .ite c x y => decide (c < w ∧ x < w ∧ y < w)
  | .loop _ count init [] (.word _) => decide (count < w) && allBelowB w init
  | .read x => decide (x < w)
  | .keccak args => allBelowB w args
  | .hash args _ => allBelowB w args
  | .call _ args [] (.res _) => allBelowB w args
  | .call _ args [] (.word _) => allBelowB w args
  | _ => true

/-- MASK. An ADD of a word `x` and the product of `y - x` with the ISZERO
    of a word `c` is the source's `ite` on `c` between the two, where the
    three are exactly the source's: `x` where `c` is not zero and `y` where
    it is. A choice computed with no branch. -/
def maskOk (μ : Nat) (src ir : Ctx) (T : Trie Entry) (k : Nat) (f : Fact) : Bool :=
  match ir.node f.w, f.tag, f.pre with
  | some (.op .add [x, m]), .is r, [ic, ix, iy] =>
    match ir.node m with
    | some (.op .mul [d, z]) =>
      match ir.node d, ir.node z with
      | some (.op .sub [y, x']), some (.op .iszero [c]) =>
        match prem T k ic, prem T k ix, prem T k iy, src.node r with
        | some fc, some fx, some fy, some (.ite sc sx sy) =>
          decide (x' = x) && decide (x < f.w ∧ m < f.w ∧ d < m ∧ z < m ∧ y < d ∧ x < d ∧ c < z) &&
            fc.w == c && fx.w == x && fy.w == y && exactIs μ src fc.tag sc && exactIs μ src fx.tag sx &&
            exactIs μ src fy.tag sy && decide (sc < r ∧ sx < r ∧ sy < r)
        | _, _, _, _ => false
      | _, _ => false
    | _ => false
  | _, _, _ => false

/-- `f`, taken as fact number `k`, is about a node of the lowered kernel `ir`
    and follows from the facts before it. -/
def factAt (μ : Nat) (F : Frame) (src ir : Ctx) (T : Trie Entry) (k : Nat) (f : Fact) : Bool :=
  match ir.node f.w with
  | some nd => readsOk f.w nd && (ruleOk μ F src T k f nd || convOk src T k f || maskOk μ src ir T k f)
  | none => false

/-- The same for a sum. -/
def linAt (μ : Nat) (src ir : Ctx) (T : Trie Entry) (k : Nat) (l : Lin) : Bool :=
  match ir.node l.w with
  | some nd => readsOk l.w nd && linOk μ src T k l nd
  | none => false

/-- Entry `k` is there and passes. -/
def factOk (μ : Nat) (F : Frame) (src ir : Ctx) (T : Trie Entry) (k : Nat) : Bool :=
  match T.get k with
  | some (.node f) => factAt μ F src ir T k f
  | some (.lin l) => linAt μ src ir T k l
  | none => false

/-- The same for the `n` facts from number `lo`. -/
def factsOk (μ : Nat) (F : Frame) (src ir : Ctx) (T : Trie Entry) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => factOk μ F src ir T (lo + n) && factsOk μ F src ir T lo n

/-- Every fact from `lo` up to `hi` is checked. -/
def Covered (μ : Nat) (F : Frame) (src ir : Ctx) (T : Trie Entry) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → factOk μ F src ir T k = true

theorem covered_of {F : Frame} {src ir : Ctx} {T : Trie Entry} {lo : Nat} :
    ∀ {n : Nat}, factsOk μ F src ir T lo n = true → Covered μ F src ir T lo (lo + n)
  | 0, _ => fun k h1 h2 => absurd h2 (by omega)
  | n + 1, h => by
      simp only [factsOk, Bool.and_eq_true] at h
      intro k h1 h2
      by_cases hk : k = lo + n
      · rw [hk]; exact h.1
      · exact covered_of h.2 k h1 (by omega)

theorem Covered.append {F : Frame} {src ir : Ctx} {T : Trie Entry} {a b c : Nat}
    (h1 : Covered μ F src ir T a b) (h2 : Covered μ F src ir T b c) : Covered μ F src ir T a c := by
  intro k hk1 hk2
  by_cases hb : k < b
  · exact h1 k hk1 hb
  · exact h2 k (by omega) hk2

/-- What a fact says: its tag, over the source kernel `g` with its loops and
    parameters, describes the value of its node in the lowered kernel `ir`
    with its own. -/
def Fact.Holds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (Li : Loops) (envi : Env)
    (ir : List Node) (f : Fact) : Prop :=
  TagOk μ cd L env g f.tag (den μ cd Li envi ir f.w)

/-- The value of a term list: each node's value times its coefficient. -/
def termsVal (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List (Nat × Nat) → Nat
  | [] => 0
  | (r, c) :: ts => c * den μ cd L env g r + termsVal μ cd L env g ts

def Form.val (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (F : Form) : Nat :=
  F.c0 + termsVal μ cd L env g F.terms

/-- What a sum says: the node's value is congruent to it, and within the bound. -/
def Lin.Holds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (Li : Loops) (envi : Env)
    (ir : List Node) (l : Lin) : Prop :=
  den μ cd Li envi ir l.w % μ = l.form.val μ cd L env g % μ ∧ den μ cd Li envi ir l.w ≤ l.bound

def Entry.Holds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (Li : Loops) (envi : Env)
    (ir : List Node) : Entry → Prop
  | .node f => f.Holds μ cd L env g Li envi ir
  | .lin l => l.Holds μ cd L env g Li envi ir

/-- A component of a loop's state in the two kernels, `vi` in the lowered
    and `vs` in the source, under the certificate's bound `b`: congruent,
    and the lowered within the bound. A bound of 2^256, which no word
    reaches, marks a component kept as a word: there the two are the same
    word. -/
def CompRel (μ b vi vs : Nat) : Prop :=
  vi % μ = vs % μ ∧ vi ≤ b ∧ (b = W → vi = vs ∧ vi < W)

/-- Two states of a loop, the lowered kernel's and the source's: each
    component as `CompRel` says for its bound. -/
def StateRel (μ : Nat) (inv σi σs : List Nat) : Prop :=
  ∀ j b, nth? inv j = some b → CompRel μ b (nth σi j) (nth σs j)

/-- The parameters of a body in the two kernels: the state as in `StateRel`,
    and the same number of turns left, a word. -/
def EnvRel (μ : Nat) (inv : List Nat) (envi envs : Env) : Prop :=
  (∀ j b, nth? inv j = some b → CompRel μ b (envi j) (envs j)) ∧ envi inv.length = envs inv.length ∧
    envi inv.length < W

/-- The loops of the two kernels: from related states, any number of turns
    that is a word, of body `b` and of the source's body it stands for, end
    in related states, or fail with the same bytes: that, of a body that
    has bounds, which one that nothing is said of has not (`invsSeen`). -/
def LoopsRel (μ : Nat) (invs : List (List Nat × Nat)) (fns : List (Nat × List Nat × List Nat × Nat))
    (Li Ls : Loops) : Prop :=
  (∀ b inv sb, nth? invs b = some (inv, sb) →
    ∀ r σi σs, r < W → StateRel μ inv σi σs → StateRel μ inv (Li b r σi) (Ls sb r σs) ∧
      (inv ≠ [] → (Li.turned b r ⟨σi, []⟩).failure = (Ls.turned sb r ⟨σs, []⟩).failure)) ∧
  -- And the functions: on related arguments, as many as the function takes, related results.
  ∀ f inv out sb, lookup fns f = some (inv, out, sb) →
    ∀ ai as, ai.length = inv.length → as.length = inv.length → StateRel μ inv ai as →
      StateRel μ out (Li.wcalled f ai) (Ls.wcalled sb as)

/-- A kernel has no parameters. -/
theorem EnvRel.none : EnvRel μ [] noEnv noEnv :=
  ⟨fun j b h => by simp [nth?] at h, rfl, by show (0 : Nat) < W; decide⟩

/-- A kernel with no loop. -/
theorem LoopsRel.nil (Li Ls : Loops) : LoopsRel μ [] [] Li Ls :=
  ⟨fun b inv sb h => by simp [nth?] at h, fun f inv out sb h => by simp [lookup] at h⟩

theorem exactArgs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src : Ctx}
    (hg : CtxOk g src) {T : Trie Entry} {k : Nat}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir) :
    ∀ (xs ss pre : List Nat), exactArgs μ src T k xs ss pre = true →
      xs.map (den μ cd Li envi ir) = ss.map (den μ cd L env g) ∧
        ∀ v, v ∈ ss.map (den μ cd L env g) → v < W
  | [], [], [], _ => ⟨rfl, fun v hv => by simp at hv⟩
  | x :: xs, s :: ss, i :: pre, h => by
      simp only [exactArgs, Bool.and_eq_true] at h
      obtain ⟨hone, hrest⟩ := h
      obtain ⟨ih, hlt⟩ := exactArgs_sound hg hpre xs ss pre hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        have hh := hpre i f hf
        simp only [Fact.Holds] at hh
        rw [hone.1] at hh
        obtain ⟨e, l⟩ := exactIs_sound hg hh hone.2
        refine ⟨by simp only [List.map, e, ih], ?_⟩
        intro v hv
        simp only [List.map, List.mem_cons] at hv
        rcases hv with rfl | hv
        · rw [← e]; exact l
        · exact hlt v hv
      · cases hone
  | [], _ :: _, _, h => by simp [exactArgs] at h
  | [], [], _ :: _, h => by simp [exactArgs] at h
  | _ :: _, [], _, h => by simp [exactArgs] at h
  | _ :: _, _ :: _, [], h => by simp [exactArgs] at h

theorem initsOk_len {src : Ctx} {T : Trie Entry} {k : Nat} :
    ∀ (inv xs ss pre : List Nat), initsOk μ src T k inv xs ss pre = true →
      xs.length = inv.length ∧ ss.length = inv.length
  | [], [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: inv, _ :: xs, _ :: ss, _ :: pre, h => by
      simp only [initsOk, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := initsOk_len inv xs ss pre h.2
      simp [h1, h2]
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | [], [], [], _ :: _, h => by simp [initsOk] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h | _ :: _, _ :: _, _ :: _, [], h => by simp [initsOk] at h

theorem initsOk_sound [Modulus μ]
 {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) {T : Trie Entry} {k : Nat}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir) :
    ∀ (inv xs ss pre : List Nat), initsOk μ src T k inv xs ss pre = true →
      StateRel μ inv (xs.map (den μ cd Li envi ir)) (ss.map (den μ cd L env g))
  | [], [], [], [], _ => fun j b hj => by simp [nth?] at hj
  | b0 :: inv, x :: xs, s :: ss, i :: pre, h => by
      simp only [initsOk, Bool.and_eq_true] at h
      obtain ⟨hone, hrest⟩ := h
      have ih := initsOk_sound hg hpre inv xs ss pre hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        obtain ⟨hw, hstands⟩ := hone
        have hh := hpre i f hf
        simp only [Fact.Holds] at hh
        rw [hw] at hh
        intro j b hj
        cases j with
        | zero =>
          have hb : b0 = b := by simpa [nth?] using hj
          subst hb
          simp only [List.map, nth]
          split at hstands
          · rename_i hW
            obtain ⟨e, l⟩ := exactIs_sound hg hh hstands
            exact ⟨by rw [e], by omega, fun _ => ⟨e, l⟩⟩
          · rename_i hW
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hstands
            obtain ⟨e, l⟩ := tagIs_sound hg hh hstands.1
            exact ⟨by rw [← e, Nat.mod_mod], Nat.le_trans l hstands.2, fun h => absurd h hW⟩
        | succ j =>
          have hj' : nth? inv j = some b := by simpa [nth?] using hj
          simpa [nth] using ih j b hj'
      · cases hone
  | [], _ :: _, _, _, h => by simp [initsOk] at h
  | [], [], _ :: _, _, h => by simp [initsOk] at h
  | [], [], [], _ :: _, h => by simp [initsOk] at h
  | _ :: _, [], _, _, h => by simp [initsOk] at h
  | _ :: _, _ :: _, [], _, h => by simp [initsOk] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [initsOk] at h

/-- A node is the node `peel` gives and the number, as a word. -/
theorem peel_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {src : Ctx} (hg : CtxOk g src) :
    ∀ (fuel r : Nat), den μ cd L env g r % W =
      (den μ cd L env g (peel src fuel r).1 + (peel src fuel r).2) % W
  | 0, r => by simp [peel]
  | fuel + 1, r => by
      unfold peel
      split
      · rename_i a b hn
        split
        · rename_i hlt
          have hr : den μ cd L env g r = (den μ cd L env g a + den μ cd L env g b) % W := by
            rw [den_op μ cd L env g (ctx_node hg hn) ⟨hlt.1, hlt.2, trivial⟩]; rfl
          split
          · rename_i c hb
            have ih := peel_sound (cd := cd) (L := L) (env := env) hg fuel a
            split
            rename_i root c' hp
            rw [hp] at ih
            simp only at ih ⊢
            rw [hr, den_num μ cd L env g (ctx_node hg hb), Nat.mod_mod, ← Nat.mod_add_mod, ih, Nat.mod_add_mod,
              Nat.add_mod_mod, Nat.add_assoc]
          · split
            · rename_i c ha
              have ih := peel_sound (cd := cd) (L := L) (env := env) hg fuel b
              split
              rename_i root c' hp
              rw [hp] at ih
              simp only at ih ⊢
              rw [hr, den_num μ cd L env g (ctx_node hg ha), Nat.mod_mod, Nat.add_comm, ← Nat.mod_add_mod, ih,
                Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
            · simp
        · simp
      · rename_i a b hn
        split
        · rename_i hlt
          split
          · rename_i c hb
            split
            · rename_i hc
              have hr : den μ cd L env g r = (den μ cd L env g a + (W - c)) % W := by
                rw [den_op μ cd L env g (ctx_node hg hn) ⟨hlt.1, hlt.2, trivial⟩]
                show (den μ cd L env g a + W - den μ cd L env g b) % W = _
                rw [den_num μ cd L env g (ctx_node hg hb), Nat.add_sub_assoc hc]
              have ih := peel_sound (cd := cd) (L := L) (env := env) hg fuel a
              split
              rename_i root c' hp
              rw [hp] at ih
              simp only at ih ⊢
              rw [hr, Nat.mod_mod, ← Nat.mod_add_mod, ih, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
            · simp
          · simp
        · simp
      · simp

/-- Taking `d` from a word is adding `c` to it, where the two make 2^256
    or nothing. -/
theorem sub_as_add {v c d : Nat} (hd : d ≤ W) (h : (c + d) % W = 0) : (v + W - d) % W = (v + c) % W := by
  have e : v + W - d + (c + d) = v + c + W := by omega
  have h1 : (v + W - d + (c + d)) % W = (v + W - d) % W := by
    rw [Nat.add_mod, h, Nat.add_zero, Nat.mod_mod]
  rw [← h1, e, Nat.add_mod_right]

/-- The ADD or SUB `foldOk` accepts leaves the source node's word. -/
theorem foldOk_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src : Ctx}
    (hg : CtxOk g src) {T : Trie Entry} {k : Nat}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir)
    {o : Op} {args : List Nat} {r : Nat} {pre : List Nat} (h : foldOk μ src T k o args r pre = true) :
    o.eval (args.map (den μ cd Li envi ir)) = den μ cd L env g r ∧ den μ cd L env g r < W := by
  unfold foldOk at h
  split at h
  · rename_i x y i j so a b hn
    split at h
    · rename_i fx fy root c hfx hfy hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hx, hy⟩, hlt⟩, hso⟩, hor⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      simp only [Fact.Holds] at hax hay
      rw [hx] at hax
      rw [hy] at hay
      have hW : den μ cd L env g r < W := by
        rw [den_op μ cd L env g (ctx_node hg hn) ⟨hlt.1, hlt.2, trivial⟩]
        rcases hso with rfl | rfl <;> exact Nat.mod_lt _ (by decide)
      have hpeel := peel_sound (μ := μ) (cd := cd) (L := L) (env := env) hg r r
      rw [hp, Nat.mod_eq_of_lt hW] at hpeel
      refine ⟨?_, hW⟩
      split at hor
      · show (den μ cd Li envi ir x + den μ cd Li envi ir y) % W = _
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hor
        rcases hor with ⟨hroot, hlit⟩ | ⟨hroot, hlit⟩
        · rw [hlit] at hay
          have hc : den μ cd Li envi ir y = c := hay
          rw [(exactIs_sound hg hax hroot).1, hc, hpeel]
        · rw [hlit] at hax
          have hc : den μ cd Li envi ir x = c := hax
          rw [(exactIs_sound hg hay hroot).1, hc, hpeel, Nat.add_comm]
      · show (den μ cd Li envi ir x + W - den μ cd Li envi ir y) % W = _
        simp only [Bool.and_eq_true] at hor
        obtain ⟨hroot, hnum⟩ := hor
        split at hnum
        · rename_i d hlit
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnum
          rw [hlit] at hay
          have hc : den μ cd Li envi ir y = d := hay
          rw [(exactIs_sound hg hax hroot).1, hc, hpeel]
          exact sub_as_add hnum.1 hnum.2
        · cases hnum
      · cases hor
    · cases h
  · cases h

/-- One rule: a fact that follows from facts that hold, holds. -/
theorem rule_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src : Ctx}
    (hg : CtxOk g src) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {k : Nat} {f : Fact} {nd : Node}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir)
    (hnd : nodeAt ir f.w = some nd) (hreads : readsOk f.w nd = true) (h : ruleOk μ F src T k f nd = true) :
    f.Holds μ cd L env g Li envi ir := by
  obtain ⟨w, tag, pre⟩ := f
  have hP : μ ≠ 0 := Nat.pos_iff_ne_zero.mp (Modulus.pos (μ := μ))
  simp only [Fact.Holds]
  simp only at hnd hreads
  unfold ruleOk at h
  simp only at h
  split at h
  -- A calldata word.
  · rename_i o o'
    have ho : o = o' := by simpa using h
    subst ho
    exact den_word μ cd Li envi ir hnd
  -- A number.
  · rename_i v v'
    have hv : v = v' := by simpa using h
    subst hv
    exact den_num μ cd Li envi ir hnd
  -- ADD.
  · rename_i x y r b i j
    split at h
    · rename_i fx fy sx sy hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hx, hy⟩, hok⟩, hlt⟩, hroom⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      simp only [Fact.Holds] at hax hay
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨la, lb, hor⟩ := okPair_sound hg hax hay hok
      have hv : den μ cd Li envi ir w =
          (den μ cd Li envi ir x + den μ cd Li envi ir y) % W := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]; rfl
      have hsum : den μ cd Li envi ir x + den μ cd Li envi ir y < W := by omega
      rw [hv, Nat.mod_eq_of_lt hsum]
      refine ⟨?_, by omega⟩
      rw [den_add μ cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.add_mod]
      rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, Nat.add_comm]
    · cases h
  -- ADDMOD by p.
  · rename_i x y p r b i j q
    split at h
    · rename_i fx fy fp sx sy hfx hfy hfp hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hp⟩, hlit⟩, hok⟩, hlt⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      have hap := hpre q fp hfp
      simp only [Fact.Holds] at hax hay hap
      rw [hx] at hax
      rw [hy] at hay
      rw [hp, hlit] at hap
      have hpv : den μ cd Li envi ir p = μ := hap
      obtain ⟨_, _, hor⟩ := okPair_sound hg hax hay hok
      have hv : den μ cd Li envi ir w =
          (den μ cd Li envi ir x + den μ cd Li envi ir y) % μ := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod, den_add μ cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.add_mod]
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, Nat.add_comm]
      · have := Nat.mod_lt (den μ cd Li envi ir x + den μ cd Li envi ir y) (Modulus.pos (μ := μ))
        omega
    · cases h
  -- MULMOD by p.
  · rename_i x y p r b i j q
    split at h
    · rename_i fx fy fp sx sy hfx hfy hfp hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hp⟩, hlit⟩, hok⟩, hlt⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      have hap := hpre q fp hfp
      simp only [Fact.Holds] at hax hay hap
      rw [hx] at hax
      rw [hy] at hay
      rw [hp, hlit] at hap
      have hpv : den μ cd Li envi ir p = μ := hap
      obtain ⟨_, _, hor⟩ := okPair_sound hg hax hay hok
      have hv : den μ cd Li envi ir w =
          (den μ cd Li envi ir x * den μ cd Li envi ir y) % μ := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod, den_mul μ cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.mul_mod]
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, Nat.mul_comm]
      · have := Nat.mod_lt (den μ cd Li envi ir x * den μ cd Li envi ir y) (Modulus.pos (μ := μ))
        omega
    · cases h
  -- MOD by p.
  · rename_i x p r b i q
    split at h
    · rename_i fx fp hfx hfp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hx, hp⟩, hlit⟩, hstands⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hap := hpre q fp hfp
      simp only [Fact.Holds] at hax hap
      rw [hx] at hax
      rw [hp, hlit] at hap
      have hpv : den μ cd Li envi ir p = μ := hap
      obtain ⟨hval, _⟩ := tagIs_sound hg hax hstands
      have hv : den μ cd Li envi ir w = den μ cd Li envi ir x % μ := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨by rw [Nat.mod_mod]; exact hval, ?_⟩
      have := Nat.mod_lt (den μ cd Li envi ir x) (Modulus.pos (μ := μ))
      omega
    · cases h
  -- p minus a word: a negation.
  · rename_i p x r b q i
    split at h
    · rename_i fp fx sy hfp hfx hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hp, hx⟩, hlit⟩, hstands⟩, hlt⟩, hle⟩, hb⟩ := h
      have hap := hpre q fp hfp
      have hax := hpre i fx hfx
      simp only [Fact.Holds] at hap hax
      rw [hx] at hax
      rw [hp, hlit] at hap
      have hpv : den μ cd Li envi ir p = μ := hap
      obtain ⟨hval, hbound⟩ := tagIs_sound hg hax hstands
      have hv : den μ cd Li envi ir w = (μ + W - den μ cd Li envi ir x) % W := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv]
      rw [hv, hb]
      exact neg_ok (den_neg μ cd L env g (ctx_node hg hn) hlt) hval (Nat.le_trans hbound hle)
    · cases h
  -- An instruction on exact words.
  · rename_i _ o args r
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i o' sargs hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨ho, hargs⟩, hbelow⟩, hlen⟩ := h
        subst ho
        obtain ⟨hmap, hlt⟩ := exactArgs_sound hg hpre args sargs pre hargs
        have hv : den μ cd Li envi ir w = den μ cd L env g r := by
          rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads),
            den_op μ cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow), hmap]
        refine ⟨hv, ?_⟩
        rw [hv, den_op μ cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)]
        exact Op.eval_lt o (by simpa using hlen) hlt
      · cases h
    -- A number added that the source adds in steps.
    · obtain ⟨e, l⟩ := foldOk_sound hg hpre h
      have hv : den μ cd Li envi ir w = den μ cd L env g r := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]; exact e
      exact ⟨hv, by rw [hv]; exact l⟩
  -- An `ite` of residues.
  · rename_i c x y r b ic ix iy
    split at h
    · rename_i fc fx fy sc sx sy hfc hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hc, hx⟩, hy⟩, hcond⟩, hsx⟩, hsy⟩, hlt⟩, hb⟩ := h
      have hac := hpre ic fc hfc
      have hax := hpre ix fx hfx
      have hay := hpre iy fy hfy
      simp only [Fact.Holds] at hac hax hay
      rw [hc] at hac
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨ec, _⟩ := exactIs_sound hg hac hcond
      obtain ⟨vx, lx⟩ := tagIs_sound hg hax hsx
      obtain ⟨vy, ly⟩ := tagIs_sound hg hay hsy
      simp only [readsOk, decide_eq_true_eq] at hreads
      have hs := den_ite μ cd L env g (ctx_node hg hn) hlt.1 hlt.2.1 hlt.2.2
      rw [den_ite μ cd Li envi ir hnd hreads.1 hreads.2.1 hreads.2.2, ec]
      by_cases hz : den μ cd L env g sc = 0
      · rw [ite_eq_left hz]
        rw [ite_eq_left hz] at hs
        exact ⟨by rw [hs]; exact vy, Nat.le_trans ly hb.2⟩
      · rw [ite_eq_right hz]
        rw [ite_eq_right hz] at hs
        exact ⟨by rw [hs]; exact vx, Nat.le_trans lx hb.1⟩
    · cases h
  -- An `ite` of exact words.
  · rename_i c x y r ic ix iy
    split at h
    · rename_i fc fx fy sc sx sy hfc hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hc, hx⟩, hy⟩, hcond⟩, hsx⟩, hsy⟩, hlt⟩ := h
      have hac := hpre ic fc hfc
      have hax := hpre ix fx hfx
      have hay := hpre iy fy hfy
      simp only [Fact.Holds] at hac hax hay
      rw [hc] at hac
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨ec, _⟩ := exactIs_sound hg hac hcond
      obtain ⟨ex, lx⟩ := exactIs_sound hg hax hsx
      obtain ⟨ey, ly⟩ := exactIs_sound hg hay hsy
      simp only [readsOk, decide_eq_true_eq] at hreads
      have hs := den_ite μ cd L env g (ctx_node hg hn) hlt.1 hlt.2.1 hlt.2.2
      rw [den_ite μ cd Li envi ir hnd hreads.1 hreads.2.1 hreads.2.2, ec]
      by_cases hz : den μ cd L env g sc = 0
      · rw [ite_eq_left hz]
        rw [ite_eq_left hz] at hs
        exact ⟨by rw [hs]; exact ey, ly⟩
      · rw [ite_eq_right hz]
        rw [ite_eq_right hz] at hs
        exact ⟨by rw [hs]; exact ex, lx⟩
    · cases h
  -- A component of a loop's state, in its body.
  · rename_i j r b
    split at h
    · rename_i j' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hj, hb⟩ := h
      subst hj
      rw [den_wvar μ cd Li envi ir hnd]
      obtain ⟨e, l, _⟩ := hE.1 j b hb
      exact ⟨by rw [den_var μ cd L env g (ctx_node hg hn)]; exact e, l⟩
    · cases h
  -- An entry of a table, read by the turns left.
  · rename_i table mask j r b
    split at h
    · rename_i table' mask' j' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ht, hm⟩, hj⟩, hsize⟩, hb⟩ := h
      subst ht hm hj
      have hctr : envi j = env j := by rw [hsize]; exact hE.2.1
      rw [den_pick μ cd Li envi ir hnd, hb, hctr]
      refine ⟨by rw [Nat.mod_mod, den_pick μ cd L env g (ctx_node hg hn)], ?_⟩
      have := Nat.mod_lt (nth table (Nat.land (env j) mask)) (Modulus.pos (μ := μ))
      omega
    · cases h
  -- A component of the state a loop ends in.
  · rename_i lb count init j r b ic pre
    split at h
    · rename_i lb' count' sinit j' inv sb fc hn hinv hfc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hb', hc⟩, hcx⟩, hclt⟩, hj⟩, hinit⟩, hbelow⟩, hbound⟩ := h
      subst hb' hj
      have hac := hpre ic fc hfc
      simp only [Fact.Holds] at hac
      rw [hc] at hac
      obtain ⟨ec, lc⟩ := exactIs_sound hg hac hcx
      have hrel := initsOk_sound hg (fun i f hf => hpre i f hf) inv init sinit pre hinit
      simp only [readsOk, Bool.and_eq_true, decide_eq_true_eq] at hreads
      obtain ⟨e, l, _⟩ := (hL.1 lb inv sb hinv (den μ cd L env g count') _ _ (by rw [← ec]; exact lc) hrel).1 j b hbound
      rw [den_wloop μ cd Li envi ir hnd hreads.1 (allBelowB_sound _ hreads.2), ec]
      exact ⟨by rw [den_loop μ cd L env g (ctx_node hg hn) hclt (allBelowB_sound _ hbelow)]; exact e, l⟩
    · cases h
  -- The call's size.
  · rename_i r
    split at h
    · rename_i hn
      rw [den_size μ cd Li envi ir hnd]
      exact ⟨(den_size μ cd L env g (ctx_node hg hn)).symm, Nat.mod_lt _ (by decide)⟩
    · cases h
  -- The value sent with it.
  · rename_i r
    split at h
    · rename_i hn
      rw [den_value μ cd Li envi ir hnd]
      exact ⟨(den_value μ cd L env g (ctx_node hg hn)).symm, Nat.mod_lt _ (by decide)⟩
    · cases h
  -- A calldata word at a computed offset.
  · rename_i x r i
    split at h
    · rename_i fx sx hfx hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hx, hex⟩, hlt⟩ := h
      have hax := hpre i fx hfx
      simp only [Fact.Holds] at hax
      rw [hx] at hax
      obtain ⟨e, _⟩ := exactIs_sound hg hax hex
      simp only [readsOk, decide_eq_true_eq] at hreads
      rw [den_read μ cd Li envi ir hnd hreads, e]
      exact ⟨(den_read μ cd L env g (ctx_node hg hn) hlt).symm, Call.word_lt cd _⟩
    · cases h
  -- A component kept as a word, or the turns left, in a loop's body.
  · rename_i j r
    split at h
    · rename_i j' hn
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hj, hk⟩ := h
      subst hj
      rw [den_wvar μ cd Li envi ir hnd]
      show envi j = den μ cd L env g r ∧ envi j < W
      rw [den_wvar μ cd L env g (ctx_node hg hn)]
      rcases hk with hk | hk
      · obtain ⟨_, _, hw⟩ := hE.1 j W hk
        exact hw rfl
      · rw [hk]
        exact ⟨hE.2.1, hE.2.2⟩
    · cases h
  -- A component, kept as a word, of the state a loop ends in.
  · rename_i lb count init j r ic pre
    split at h
    · rename_i lb' count' sinit j' inv sb fc hn hinv hfc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hb', hc⟩, hcx⟩, hclt⟩, hj⟩, hinit⟩, hbelow⟩, hbound⟩ := h
      subst hb' hj
      have hac := hpre ic fc hfc
      simp only [Fact.Holds] at hac
      rw [hc] at hac
      obtain ⟨ec, lc⟩ := exactIs_sound hg hac hcx
      have hrel := initsOk_sound hg (fun i f hf => hpre i f hf) inv init sinit pre hinit
      simp only [readsOk, Bool.and_eq_true, decide_eq_true_eq] at hreads
      obtain ⟨_, _, hw⟩ := (hL.1 lb inv sb hinv (den μ cd L env g count') _ _ (by rw [← ec]; exact lc) hrel).1 j W hbound
      rw [den_wloop μ cd Li envi ir hnd hreads.1 (allBelowB_sound _ hreads.2), ec]
      refine ⟨?_, (hw rfl).2⟩
      rw [den_wloop μ cd L env g (ctx_node hg hn) hclt (allBelowB_sound _ hbelow)]
      exact (hw rfl).1
    · cases h
  -- MUL: a product left unreduced.
  · rename_i x y r b i j
    split at h
    · rename_i fx fy sx sy hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hx, hy⟩, hok⟩, hlt⟩, hroom⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      simp only [Fact.Holds] at hax hay
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨la, lb, hor⟩ := okPair_sound hg hax hay hok
      have hv : den μ cd Li envi ir w =
          (den μ cd Li envi ir x * den μ cd Li envi ir y) % W := by
        rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]; rfl
      have hle : den μ cd Li envi ir x * den μ cd Li envi ir y ≤ bnd fx.tag * bnd fy.tag := Nat.mul_le_mul la lb
      rw [hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hroom), hb]
      refine ⟨?_, hle⟩
      rw [den_mul μ cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.mul_mod]
      rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, Nat.mul_comm]
    · cases h
  -- The hash of exact words.
  · rename_i _ args r
    split at h
    · rename_i sargs hn
      simp only [Bool.and_eq_true] at h
      obtain ⟨hargs, hbelow⟩ := h
      obtain ⟨hmap, _⟩ := exactArgs_sound hg hpre args sargs pre hargs
      rw [den_keccak μ cd Li envi ir hnd (allBelowB_sound _ hreads), hmap]
      exact ⟨(den_keccak μ cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)).symm, Nat.mod_lt _ (by decide)⟩
    · cases h
  -- The hash of bytes of exact words.
  · rename_i _ args cuts r
    split at h
    · rename_i sargs scuts hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hcuts, hargs⟩, hbelow⟩ := h
      subst hcuts
      obtain ⟨hmap, _⟩ := exactArgs_sound hg hpre args sargs pre hargs
      rw [den_hash μ cd Li envi ir hnd (allBelowB_sound _ hreads), hmap]
      exact ⟨(den_hash μ cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)).symm, Nat.mod_lt _ (by decide)⟩
    · cases h
  -- A result of a function, a residue.
  · rename_i lf args j r b
    split at h
    · rename_i lf' sargs j' inv out sb hn hfn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hsb, hj⟩, hinit⟩, hbelow⟩, hbound⟩ := h
      subst hsb hj
      have hrel := initsOk_sound hg (fun i f hf => hpre i f hf) inv args sargs pre hinit
      obtain ⟨hl1, hl2⟩ := initsOk_len inv args sargs pre hinit
      obtain ⟨e, l, _⟩ := hL.2 lf inv out sb hfn _ _ (by simp [hl1]) (by simp [hl2]) hrel j b hbound
      simp only [readsOk] at hreads
      rw [den_wcall μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
      exact ⟨by rw [den_call μ cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)]; exact e, l⟩
    · cases h
  -- A result of a function, kept as a word.
  · rename_i lf args j r
    split at h
    · rename_i lf' sargs j' inv out sb hn hfn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hsb, hj⟩, hinit⟩, hbelow⟩, hbound⟩ := h
      subst hsb hj
      have hrel := initsOk_sound hg (fun i f hf => hpre i f hf) inv args sargs pre hinit
      obtain ⟨hl1, hl2⟩ := initsOk_len inv args sargs pre hinit
      obtain ⟨_, _, hw⟩ := hL.2 lf inv out sb hfn _ _ (by simp [hl1]) (by simp [hl2]) hrel j W hbound
      simp only [readsOk] at hreads
      rw [den_wcall μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
      refine ⟨?_, (hw rfl).2⟩
      rw [den_wcall μ cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)]
      exact (hw rfl).1
    · cases h
  · cases h

/-! ### Sums are sound -/

theorem add_congr {a a' b b' : Nat} (h1 : a % μ = a' % μ) (h2 : b % μ = b' % μ) :
    (a + b) % μ = (a' + b') % μ := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem mul_congr {a a' b b' : Nat} (h1 : a % μ = a' % μ) (h2 : b % μ = b' % μ) :
    (a * b) % μ = (a' * b') % μ := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

theorem mul_zero_mod {a : Nat} (b : Nat) (h : a % μ = 0) : (a * b) % μ = 0 := by
  rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]

theorem add_zero_mod {a b : Nat} (h : a % μ = 0) : (a + b) % μ = b % μ := by
  rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]

/-- a and (p - 1) a sum to a multiple of p. -/
theorem inv_add [Modulus μ] (a : Nat) : (a + (μ - 1) * a) % μ = 0 := by
  have hP : μ - 1 + 1 = μ := by have := Modulus.pos (μ := μ); omega
  have e : a + (μ - 1) * a = μ * a := by
    rw [Nat.add_comm, ← Nat.succ_mul]
    show (μ - 1 + 1) * a = μ * a
    rw [hP]
  rw [e, Nat.mul_mod_right]

/-- Two numbers that each cancel `a` are congruent. -/
theorem neg_unique {a x y : Nat} (hx : (a + x) % μ = 0) (hy : (a + y) % μ = 0) : x % μ = y % μ := by
  have e : (a + y) + x = (a + x) + y := by omega
  rw [← add_zero_mod (b := x) hy, e, add_zero_mod hx]

theorem rearr1 (u x v y : Nat) : u + x + (v + y) = v + (u + x + y) := by omega

theorem rearr2 (ca cb d x y : Nat) : ca * d + x + (cb * d + y) = (ca + cb) * d + (x + y) := by
  rw [Nat.add_mul]; omega

theorem termsVal_append (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) :
    ∀ (xs ys : List (Nat × Nat)),
      termsVal μ cd L env g (xs ++ ys) = termsVal μ cd L env g xs + termsVal μ cd L env g ys
  | [], ys => by simp [termsVal]
  | (r, c) :: xs, ys => by simp [termsVal, termsVal_append μ cd L env g xs ys, Nat.add_assoc]

theorem mergeT_sound (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) :
    ∀ (f : Nat) (xs ys : List (Nat × Nat)),
      termsVal μ cd L env g (mergeT μ f xs ys) % μ = (termsVal μ cd L env g xs + termsVal μ cd L env g ys) % μ
  | 0, xs, ys => by simp [mergeT, termsVal_append]
  | f + 1, [], ys => by simp [mergeT, termsVal]
  | f + 1, (a, ca) :: xs, [] => by simp [mergeT, termsVal]
  | f + 1, (a, ca) :: xs, (b, cb) :: ys => by
      simp only [mergeT]
      split
      · simp only [termsVal]
        rw [Nat.add_assoc]
        exact add_congr rfl (mergeT_sound μ cd L env g f xs ((b, cb) :: ys))
      · split
        · have ih := mergeT_sound μ cd L env g f ((a, ca) :: xs) ys
          simp only [termsVal] at ih ⊢
          rw [rearr1]
          exact add_congr rfl ih
        · rename_i h1 h2
          have hab : a = b := by omega
          subst hab
          have ih := mergeT_sound μ cd L env g f xs ys
          split
          · rename_i hz
            simp only [termsVal]
            rw [rearr2, add_zero_mod (mul_zero_mod _ hz)]
            exact ih
          · simp only [termsVal]
            rw [rearr2]
            exact add_congr (mul_congr (Nat.mod_mod _ _) rfl) ih

theorem scaleT_sound (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (k : Nat) :
    ∀ (ts : List (Nat × Nat)), termsVal μ cd L env g (scaleT μ k ts) % μ = (k * termsVal μ cd L env g ts) % μ
  | [] => by simp [scaleT, termsVal]
  | (r, c) :: ts => by
      have ih := scaleT_sound μ cd L env g k ts
      have e : k * (c * den μ cd L env g r + termsVal μ cd L env g ts) =
          k * c * den μ cd L env g r + k * termsVal μ cd L env g ts := by
        rw [Nat.mul_add, Nat.mul_assoc]
      simp only [scaleT]
      split
      · rename_i hz
        simp only [termsVal]
        rw [e, add_zero_mod (mul_zero_mod _ hz)]
        exact ih
      · simp only [termsVal]
        rw [e]
        exact add_congr (mul_congr (Nat.mod_mod _ _) rfl) ih

theorem Form.add_val (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (F G : Form) :
    (F.add μ G).val μ cd L env g % μ = (F.val μ cd L env g + G.val μ cd L env g) % μ := by
  simp only [Form.add, Form.val]
  have e : F.c0 + termsVal μ cd L env g F.terms + (G.c0 + termsVal μ cd L env g G.terms) =
      F.c0 + G.c0 + (termsVal μ cd L env g F.terms + termsVal μ cd L env g G.terms) := by omega
  rw [e]
  exact add_congr (Nat.mod_mod _ _) (mergeT_sound μ cd L env g _ _ _)

theorem Form.scale_val (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (k : Nat) (F : Form) :
    (F.scale μ k).val μ cd L env g % μ = (k * F.val μ cd L env g) % μ := by
  simp only [Form.scale, Form.val]
  rw [Nat.mul_add]
  exact add_congr (Nat.mod_mod _ _) (scaleT_sound μ cd L env g k _)

theorem Form.single_val (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (r c : Nat) :
    (Form.single r c).val μ cd L env g = c * den μ cd L env g r := by
  simp [Form.single, Form.val, termsVal]

theorem srcConst_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {src : Ctx} (hg : CtxOk g src) :
    ∀ (fuel r c : Nat), srcConst μ src fuel r = some c → den μ cd L env g r = c ∧ c < μ
  | 0, _, _, h => by simp [srcConst] at h
  | fuel + 1, r, c, h => by
      simp only [srcConst] at h
      split at h
      · rename_i c' hn
        cases h
        exact ⟨den_const μ cd L env g (ctx_node hg hn), Nat.mod_lt _ (Modulus.pos (μ := μ))⟩
      · rename_i x y hn
        split at h
        · rename_i a b ha hb
          split at h
          · rename_i hlt
            cases h
            obtain ⟨ea, _⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg fuel x a ha
            obtain ⟨eb, _⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg fuel y b hb
            exact ⟨by rw [den_add μ cd L env g (ctx_node hg hn) hlt.1 hlt.2, ea, eb], Nat.mod_lt _ (Modulus.pos (μ := μ))⟩
          · cases h
        · cases h
      · rename_i x y hn
        split at h
        · rename_i a b ha hb
          split at h
          · rename_i hlt
            cases h
            obtain ⟨ea, _⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg fuel x a ha
            obtain ⟨eb, _⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg fuel y b hb
            exact ⟨by rw [den_mul μ cd L env g (ctx_node hg hn) hlt.1 hlt.2, ea, eb], Nat.mod_lt _ (Modulus.pos (μ := μ))⟩
          · cases h
        · cases h
      · rename_i x hn
        split at h
        · rename_i a ha
          split at h
          · rename_i hlt
            cases h
            obtain ⟨ea, la⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg fuel x a ha
            exact ⟨by rw [den_neg μ cd L env g (ctx_node hg hn) hlt, ea, Nat.mod_eq_of_lt la], Nat.mod_lt _ (Modulus.pos (μ := μ))⟩
          · cases h
        · cases h
      · cases h

/-- An equation's sum is zero modulo p. -/
theorem eqForm_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {src : Ctx} (hg : CtxOk g src)
    {e : Eqn} {F : Form} (h : eqForm μ src e = some F) : F.val μ cd L env g % μ = 0 := by
  cases e with
  | defn r =>
    simp only [eqForm] at h
    split at h
    · rename_i x y hn
      split at h
      · rename_i hlt
        cases h
        have hd := den_add μ cd L env g (ctx_node hg hn) hlt.1 hlt.2
        rw [Form.add_val, add_congr (Form.add_val μ cd L env g _ _) rfl]
        simp only [Form.single_val, Nat.one_mul]
        have e2 : den μ cd L env g r + (μ - 1) * den μ cd L env g x + (μ - 1) * den μ cd L env g y =
            den μ cd L env g r + (μ - 1) * (den μ cd L env g x + den μ cd L env g y) := by
          rw [Nat.mul_add]; omega
        rw [e2, add_congr (a' := den μ cd L env g x + den μ cd L env g y) (by rw [hd, Nat.mod_mod]) rfl]
        exact inv_add _
      · cases h
    · rename_i x hn
      split at h
      · rename_i hlt
        cases h
        have hd := den_neg μ cd L env g (ctx_node hg hn) hlt
        rw [Form.add_val]
        simp only [Form.single_val, Nat.one_mul]
        have hlt' := Nat.mod_lt (den μ cd L env g x) (Modulus.pos (μ := μ))
        rw [add_congr (a' := μ - den μ cd L env g x % μ) (b' := den μ cd L env g x % μ) (by rw [hd, Nat.mod_mod])
          (Nat.mod_mod _ _).symm]
        have e2 : μ - den μ cd L env g x % μ + den μ cd L env g x % μ = μ := by omega
        rw [e2, Nat.mod_self]
      · cases h
    · rename_i x hn
      split at h
      · rename_i hlt
        cases h
        have hd := den_ofWord μ cd L env g (ctx_node hg hn) hlt
        rw [Form.add_val]
        simp only [Form.single_val, Nat.one_mul]
        rw [add_congr (a' := den μ cd L env g x) (by rw [hd, Nat.mod_mod]) rfl]
        exact inv_add _
      · cases h
    · cases h
  | const r =>
    simp only [eqForm] at h
    split at h
    · rename_i c hc
      cases h
      obtain ⟨ec, lc⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg _ _ _ hc
      simp only [Form.val, termsVal, Nat.one_mul, Nat.add_zero]
      rw [ec, add_congr (Nat.mod_mod _ _) rfl]
      have e2 : μ - c + c = μ := by omega
      rw [e2, Nat.mod_self]
    · cases h
  | mulc r =>
    simp only [eqForm] at h
    split at h
    · rename_i x y hn
      split at h
      · rename_i hlt
        have hd := den_mul μ cd L env g (ctx_node hg hn) hlt.1 hlt.2
        split at h
        · rename_i c hc
          cases h
          obtain ⟨ec, lc⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg _ _ _ hc
          rw [Form.add_val, add_congr rfl (Form.scale_val μ cd L env g _ _)]
          simp only [Form.single_val, Nat.one_mul]
          rw [add_congr (a' := c * den μ cd L env g y) (b' := (μ - c) * den μ cd L env g y) (by rw [hd, ec, Nat.mod_mod])
            (mul_congr (Nat.mod_mod _ _) rfl), ← Nat.add_mul]
          have e2 : c + (μ - c) = μ := by omega
          rw [e2, Nat.mul_mod_right]
        · rename_i c _ hc
          cases h
          obtain ⟨ec, lc⟩ := srcConst_sound (cd := cd) (L := L) (env := env) hg _ _ _ hc
          rw [Form.add_val, add_congr rfl (Form.scale_val μ cd L env g _ _)]
          simp only [Form.single_val, Nat.one_mul]
          rw [add_congr (a' := c * den μ cd L env g x) (b' := (μ - c) * den μ cd L env g x)
            (by rw [hd, ec, Nat.mod_mod, Nat.mul_comm]) (mul_congr (Nat.mod_mod _ _) rfl), ← Nat.add_mul]
          have e2 : c + (μ - c) = μ := by omega
          rw [e2, Nat.mul_mod_right]
        · cases h
      · cases h
    · cases h

/-- Adding equations does not change what a sum is. -/
theorem addEqs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {src : Ctx} (hg : CtxOk g src) :
    ∀ (eqs : List (Nat × Eqn)) (F F' : Form), addEqs μ src eqs F = some F' →
      F'.val μ cd L env g % μ = F.val μ cd L env g % μ
  | [], F, F', h => by
      have : F = F' := by simpa [addEqs] using h
      rw [this]
  | (m, e) :: rest, F, F', h => by
      simp only [addEqs] at h
      split at h
      · rename_i E hE
        have hz : (E.scale μ m).val μ cd L env g % μ = 0 := by
          rw [Form.scale_val, Nat.mul_mod, eqForm_sound hg hE, Nat.mul_zero, Nat.zero_mod]
        rw [addEqs_sound hg rest _ F' h, Form.add_val, Nat.add_comm, add_zero_mod hz]
      · cases h

/-- A premise read as a sum is that sum. -/
theorem premForm_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) {T : Trie Entry} {k : Nat}
    (hent : ∀ i e, i < k → T.get i = some e → e.Holds μ cd L env g Li envi ir)
    {i s x : Nat} {F : Form} {b : Nat} (h : premForm μ src T k i s = some (x, F, b)) :
    den μ cd Li envi ir x % μ = F.val μ cd L env g % μ ∧ den μ cd Li envi ir x ≤ b := by
  unfold premForm at h
  split at h
  · rename_i hik
    split at h
    · rename_i l hl
      cases h
      exact hent i _ hik hl
    · rename_i f hf
      have hh := hent i _ hik hf
      simp only [Entry.Holds, Fact.Holds] at hh
      split at h
      · rename_i c htag
        cases h
        rw [htag] at hh
        have hv : den μ cd Li envi ir f.w = b := hh
        exact ⟨by rw [hv]; simp [Form.val, termsVal], Nat.le_of_eq hv⟩
      · split at h
        · rename_i hstands
          cases h
          obtain ⟨e, l⟩ := tagIs_sound hg hh hstands
          exact ⟨by rw [Form.single_val, Nat.one_mul, ← e, Nat.mod_mod], l⟩
        · cases h
    · cases h
  · cases h

theorem isP_sound {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {T : Trie Entry} {k q p : Nat} (hprem : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir)
    (h : isP μ T k q p = true) : den μ cd Li envi ir p = μ := by
  unfold isP at h
  split at h
  · rename_i fp hfp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hh := hprem q fp hfp
    simp only [Fact.Holds] at hh
    rw [h.1, h.2] at hh
    exact hh
  · cases h

/-- What an instruction makes of sums is the sum the rule says. -/
theorem linBase_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) {T : Trie Entry} {k : Nat} {l : Lin} {nd : Node}
    (hent : ∀ i e, i < k → T.get i = some e → e.Holds μ cd L env g Li envi ir)
    (hprem : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir)
    (hnd : nodeAt ir l.w = some nd) (hreads : readsOk l.w nd = true)
    {F : Form} {b : Nat} (h : linBase μ src T k l nd = some (F, b)) :
    den μ cd Li envi ir l.w % μ = F.val μ cd L env g % μ ∧ den μ cd Li envi ir l.w ≤ b := by
  have hP : μ ≠ 0 := Nat.pos_iff_ne_zero.mp (Modulus.pos (μ := μ))
  unfold linBase at h
  split at h
  · split at h
    · rename_i i s
      split at h
      · rename_i x F' b' hp
        split at h
        · rename_i hx
          cases h
          have hh := premForm_sound hg hent hp
          rw [hx] at hh
          exact hh
        · cases h
      · cases h
    · cases h
  · split at h
    -- ADD.
    · rename_i _ _ x y i si j sj _
      split at h
      · rename_i x' Fx bx y' Fy by' hpx hpy
        split at h
        · rename_i hc
          obtain ⟨hx, hy, hroom⟩ := hc
          cases h
          obtain ⟨ex, lx⟩ := premForm_sound hg hent hpx
          obtain ⟨ey, ly⟩ := premForm_sound hg hent hpy
          rw [hx] at ex lx
          rw [hy] at ey ly
          have hv : den μ cd Li envi ir l.w = (den μ cd Li envi ir x + den μ cd Li envi ir y) % W := by
            rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]; rfl
          have hsum : den μ cd Li envi ir x + den μ cd Li envi ir y < W := by omega
          rw [hv, Nat.mod_eq_of_lt hsum]
          exact ⟨by rw [Form.add_val]; exact add_congr ex ey, by omega⟩
        · cases h
      · cases h
    -- ADDMOD by p.
    · rename_i _ _ x y p i si j sj q _ _
      split at h
      · rename_i x' Fx _ y' Fy _ hpx hpy
        split at h
        · rename_i hc
          obtain ⟨hx, hy, hp⟩ := hc
          cases h
          obtain ⟨ex, _⟩ := premForm_sound hg hent hpx
          obtain ⟨ey, _⟩ := premForm_sound hg hent hpy
          rw [hx] at ex
          rw [hy] at ey
          have hpv := isP_sound hprem hp
          have hv : den μ cd Li envi ir l.w = (den μ cd Li envi ir x + den μ cd Li envi ir y) % μ := by
            rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
            simp [Op.eval, hpv, hP]
          rw [hv]
          refine ⟨by rw [Nat.mod_mod, Form.add_val]; exact add_congr ex ey, ?_⟩
          have := Nat.mod_lt (den μ cd Li envi ir x + den μ cd Li envi ir y) (Modulus.pos (μ := μ))
          omega
        · cases h
      · cases h
    -- MULMOD by p, of a constant.
    · rename_i _ _ x y p i si j sj q _ _
      split at h
      · rename_i x' Fx _ y' Fy _ hpx hpy
        split at h
        · rename_i hc
          obtain ⟨hor, hp, hterms⟩ := hc
          cases h
          obtain ⟨ex, _⟩ := premForm_sound hg hent hpx
          obtain ⟨ey, _⟩ := premForm_sound hg hent hpy
          have hFx : Fx.val μ cd L env g = Fx.c0 := by simp [Form.val, hterms, termsVal]
          rw [hFx] at ex
          have hpv := isP_sound hprem hp
          have hv : den μ cd Li envi ir l.w = (den μ cd Li envi ir x * den μ cd Li envi ir y) % μ := by
            rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
            simp [Op.eval, hpv, hP]
          rw [hv]
          refine ⟨?_, ?_⟩
          · rw [Nat.mod_mod, Form.scale_val]
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1] at ex
              rw [h2] at ey
              exact mul_congr ex ey
            · rw [h1] at ex
              rw [h2] at ey
              rw [Nat.mul_comm (den μ cd Li envi ir x)]
              exact mul_congr ex ey
          · have := Nat.mod_lt (den μ cd Li envi ir x * den μ cd Li envi ir y) (Modulus.pos (μ := μ))
            omega
        · cases h
      · cases h
    -- MOD by p.
    · rename_i _ _ x p i si q _ _
      split at h
      · rename_i x' Fx _ hpx
        split at h
        · rename_i hc
          obtain ⟨hx, hp⟩ := hc
          cases h
          obtain ⟨ex, _⟩ := premForm_sound hg hent hpx
          rw [hx] at ex
          have hpv := isP_sound hprem hp
          have hv : den μ cd Li envi ir l.w = den μ cd Li envi ir x % μ := by
            rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
            simp [Op.eval, hpv, hP]
          rw [hv]
          refine ⟨by rw [Nat.mod_mod]; exact ex, ?_⟩
          have := Nat.mod_lt (den μ cd Li envi ir x) (Modulus.pos (μ := μ))
          omega
        · cases h
      · cases h
    -- p minus a sum.
    · rename_i _ _ p x q _ i si _
      split at h
      · rename_i x' Fx bx hpx
        split at h
        · rename_i hc
          obtain ⟨hx, hp, hle⟩ := hc
          cases h
          obtain ⟨ex, lx⟩ := premForm_sound hg hent hpx
          rw [hx] at ex lx
          have hpv := isP_sound hprem hp
          have hW := (Modulus.lt (μ := μ))
          have hv : den μ cd Li envi ir l.w = (μ + W - den μ cd Li envi ir x) % W := by
            rw [den_op μ cd Li envi ir hnd (allBelowB_sound _ hreads)]
            simp [Op.eval, hpv]
          have e : μ + W - den μ cd Li envi ir x = (μ - den μ cd Li envi ir x) + W := by omega
          have hsub : (μ + W - den μ cd Li envi ir x) % W = μ - den μ cd Li envi ir x := by
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hv, hsub]
          refine ⟨?_, by omega⟩
          rw [Form.scale_val, ← mul_congr (a := μ - 1) rfl ex]
          have h1 : (den μ cd Li envi ir x + (μ - den μ cd Li envi ir x)) % μ = 0 := by
            have e2 : den μ cd Li envi ir x + (μ - den μ cd Li envi ir x) = μ := by omega
            rw [e2, Nat.mod_self]
          exact neg_unique h1 (inv_add _)
        · cases h
      · cases h
    · cases h

/-- SUM. An entry that says what its premises and equations give, holds. -/
theorem lin_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) {T : Trie Entry} {k : Nat} {l : Lin} {nd : Node}
    (hent : ∀ i e, i < k → T.get i = some e → e.Holds μ cd L env g Li envi ir)
    (hprem : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir)
    (hnd : nodeAt ir l.w = some nd) (hreads : readsOk l.w nd = true) (h : linOk μ src T k l nd = true) :
    l.Holds μ cd L env g Li envi ir := by
  unfold linOk linForm at h
  have h := of_decide_eq_true h
  cases hb : linBase μ src T k l nd with
  | none =>
    rw [hb] at h
    cases h
  | some Fb =>
    obtain ⟨F, b⟩ := Fb
    rw [hb] at h
    simp only at h
    cases hF' : addEqs μ src l.eqs F with
    | none =>
      rw [hF'] at h
      cases h
    | some F' =>
      rw [hF'] at h
      have h' := Option.some.inj h
      have h1 : F' = l.form := congrArg Prod.fst h'
      have h2 : b = l.bound := congrArg Prod.snd h'
      obtain ⟨e, le⟩ := linBase_sound hg hent hprem hnd hreads hb
      unfold Lin.Holds
      rw [← h1, ← h2]
      exact ⟨by rw [addEqs_sound hg _ _ _ hF']; exact e, le⟩

theorem fieldNode_lt [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {src : Ctx} (hg : CtxOk g src)
    {r : Nat} (h : fieldNode src r = true) : den μ cd L env g r < μ := by
  unfold fieldNode at h
  split at h
  · rename_i x y hn
    simp only [decide_eq_true_eq] at h
    rw [den_add μ cd L env g (ctx_node hg hn) h.1 h.2]
    exact Nat.mod_lt _ (Modulus.pos (μ := μ))
  · rename_i x y hn
    simp only [decide_eq_true_eq] at h
    rw [den_mul μ cd L env g (ctx_node hg hn) h.1 h.2]
    exact Nat.mod_lt _ (Modulus.pos (μ := μ))
  · rename_i x hn
    simp only [decide_eq_true_eq] at h
    rw [den_neg μ cd L env g (ctx_node hg hn) h]
    exact Nat.mod_lt _ (Modulus.pos (μ := μ))
  · rename_i c hn
    rw [den_const μ cd L env g (ctx_node hg hn)]
    exact Nat.mod_lt _ (Modulus.pos (μ := μ))
  · rename_i o hn
    rw [den_input μ cd L env g (ctx_node hg hn)]
    exact Nat.mod_lt _ (Modulus.pos (μ := μ))
  · cases h

/-- A word that stands for the sum that is one node stands for the node. -/
theorem conv_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) {T : Trie Entry} {k : Nat} {f : Fact}
    (hent : ∀ i e, i < k → T.get i = some e → e.Holds μ cd L env g Li envi ir)
    (h : convOk src T k f = true) : f.Holds μ cd L env g Li envi ir := by
  obtain ⟨w, tag, pre⟩ := f
  unfold convOk at h
  simp only at h
  split at h
  · rename_i r b i
    split at h
    · rename_i hik
      split at h
      · rename_i l hl
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hw, hform⟩, hb⟩, hfield⟩ := h
        have hh := hent i _ hik hl
        simp only [Entry.Holds, Lin.Holds] at hh
        rw [hw, hform, Form.single_val, Nat.one_mul] at hh
        simp only [Fact.Holds]
        exact ⟨by rw [hh.1]; exact Nat.mod_eq_of_lt (fieldNode_lt hg hfield), Nat.le_trans hh.2 hb⟩
      · cases h
    · cases h
  · cases h

/-- The arithmetic of a mask: on words it is the choice. -/
theorem sel_word {a b : Nat} (c : Nat) (ha : a < W) (hb : b < W) :
    (a + ((b + W - a) % W * (if c = 0 then 1 else 0)) % W) % W = if c = 0 then b else a := by
  by_cases hc : c = 0
  · rw [ite_eq_left hc, ite_eq_left hc, Nat.mul_one, Nat.mod_mod]
    rcases Nat.lt_or_ge b a with hlt | hge
    · have h1 : b + W - a < W := by omega
      have h2 : a + (b + W - a) = b + W := by omega
      rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · have h1 : b + W - a = (b - a) + W := by omega
      have h2 : a + (b - a) = b := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb), h2, Nat.mod_eq_of_lt hb]
  · rw [ite_eq_right hc, ite_eq_right hc, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt ha]

theorem mask_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src ic : Ctx} (hg : CtxOk g src) (hi : CtxOk ir ic) {T : Trie Entry} {k : Nat} {f : Fact}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir)
    (h : maskOk μ src ic T k f = true) : f.Holds μ cd L env g Li envi ir := by
  obtain ⟨w, tag, pre⟩ := f
  simp only [Fact.Holds]
  unfold maskOk at h
  simp only at h
  split at h
  · rename_i x m r jc jx jy hn
    split at h
    · rename_i d z hm
      split at h
      · rename_i y x' c hd hz
        split at h
        · rename_i fc fx fy sc sx sy hfc hfx hfy hs
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hxx, hlt⟩, hcw⟩, hxw⟩, hyw⟩, hec⟩, hex⟩, hey⟩, hsl⟩ := h
          subst hxx
          have hc' := hpre _ fc hfc
          have hx' := hpre _ fx hfx
          have hy' := hpre _ fy hfy
          simp only [Fact.Holds] at hc' hx' hy'
          rw [hcw] at hc'
          rw [hxw] at hx'
          rw [hyw] at hy'
          obtain ⟨ec, _⟩ := exactIs_sound hg hc' hec
          obtain ⟨ex, lx⟩ := exactIs_sound hg hx' hex
          obtain ⟨ey, ly⟩ := exactIs_sound hg hy' hey
          have hw : den μ cd Li envi ir w =
              if den μ cd Li envi ir c = 0 then den μ cd Li envi ir y else den μ cd Li envi ir x' := by
            rw [den_op μ cd Li envi ir (ctx_node hi hn) ⟨hlt.1, hlt.2.1, trivial⟩]
            show (den μ cd Li envi ir x' + den μ cd Li envi ir m) % W = _
            rw [den_op μ cd Li envi ir (ctx_node hi hm) ⟨hlt.2.2.1, hlt.2.2.2.1, trivial⟩]
            show (den μ cd Li envi ir x' + (den μ cd Li envi ir d * den μ cd Li envi ir z) % W) % W = _
            rw [den_op μ cd Li envi ir (ctx_node hi hd) ⟨hlt.2.2.2.2.1, hlt.2.2.2.2.2.1, trivial⟩,
              den_op μ cd Li envi ir (ctx_node hi hz) ⟨hlt.2.2.2.2.2.2, trivial⟩]
            exact sel_word _ lx ly
          refine ⟨?_, ?_⟩
          · rw [hw, den_ite μ cd L env g (ctx_node hg hs) hsl.1 hsl.2.1 hsl.2.2, ← ec, ← ex, ← ey]
          · rw [hw]
            split
            · exact ly
            · exact lx
        · cases h
      · cases h
    · cases h
  · cases h

/-- Checked entries hold: each by the rule it passed, from those before it. -/
theorem entries_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) :
    ∀ (k : Nat), k < n → ∀ e, T.get k = some e → e.Holds μ cd L env g Li envi ir := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk e he
    have hent : ∀ i e', i < k → T.get i = some e' → e'.Holds μ cd L env g Li envi ir :=
      fun i e' hik hi' => ih i hik (by omega) e' hi'
    have hprem : ∀ i f', prem T k i = some f' → f'.Holds μ cd L env g Li envi ir := by
      intro i f' hp
      unfold prem at hp
      split at hp
      · rename_i hik
        split at hp
        · rename_i f'' hf''
          cases hp
          exact hent i _ hik hf''
        · cases hp
      · cases hp
    have hok := h k (Nat.zero_le k) hk
    unfold factOk at hok
    rw [he] at hok
    cases e with
    | node f =>
      simp only [factAt] at hok
      split at hok
      · rename_i nd hnd
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
        rcases hok.2 with (hr | hc) | hmk
        · exact rule_sound hg hE hL hprem (ctx_node hi hnd) hok.1 hr
        · exact conv_sound hg hent hc
        · exact mask_sound hg hi hprem hmk
      · cases hok
    | lin l =>
      simp only [linAt] at hok
      split at hok
      · rename_i nd hnd
        simp only [Bool.and_eq_true] at hok
        exact lin_sound hg hent hprem (ctx_node hi hnd) hok.1 hok.2
      · cases hok

/-- A fact among the checked entries holds. -/
theorem prem_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) {i : Nat} {f : Fact} (hp : prem T n i = some f) :
    f.Holds μ cd L env g Li envi ir := by
  unfold prem at hp
  split at hp
  · rename_i hin
    split at hp
    · rename_i f' hf'
      cases hp
      exact entries_sound hg hi hE hL h i hin _ hf'
    · cases hp
  · cases hp

/-! ### A loop

A body is checked once, like the kernel: its facts start from the frame's
bounds on the state and `bodyOk` says the next state is within them again. -/

/-- The two bodies carry a state of as many components as there are bounds,
    and facts `ks` say each next value of the lowered body stands for the
    source's, within its bound. -/
def bodyOk (μ : Nat) (src : Ctx) (T : Trie Entry) (n : Nat) (inv snext inext ks : List Nat) : Bool :=
  decide (inext.length = inv.length) && decide (snext.length = inv.length) && initsOk μ src T n inv inext snext ks

theorem nth?_lt {α : Type} : ∀ (l : List α) (j : Nat) (b : α), nth? l j = some b → j < l.length
  | [], _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, j + 1, b, h => by
      have h' : nth? l j = some b := by simpa [nth?] using h
      have := nth?_lt l j b h'
      simp only [List.length_cons]
      omega

/-- Related states are related parameters of the body, with the same turns left. -/
theorem envRel_loop {inv σi σs : List Nat} (h : StateRel μ inv σi σs) {r : Nat} (hr : r < W) :
    EnvRel μ inv (wloopEnv inv.length σi r) (wloopEnv inv.length σs r) := by
  refine ⟨fun j b hj => ?_, by simp [wloopEnv_apply], by simpa [wloopEnv_apply] using hr⟩
  have hne : j ≠ inv.length := Nat.ne_of_lt (nth?_lt inv j b hj)
  simp only [wloopEnv_apply, hne, ite_false]
  exact h j b hj

/-- One turn keeps the states related, where the loops the two bodies see
    are related as the body's own bounds say. -/
theorem turn_rel [Modulus μ] {cd : Call} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    {F : Frame} {Li Ls : Loops} (hin : LoopsRel μ F.invs F.fns Li Ls) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk μ src T n F.inv snext inext ks = true) {r : Nat} (hr : r < W)
    {σi σs : List Nat} (hσ : StateRel μ F.inv σi σs) :
    StateRel μ F.inv (wturn μ cd Li ib inext inext.length r σi) (wturn μ cd Ls sb snext snext.length r σs) := by
  simp only [bodyOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hli, hls⟩, hnext⟩ := hb
  rw [hli, hls]
  unfold wturn
  exact initsOk_sound hg
    (fun i f' hp => prem_sound hg hi (envRel_loop hσ hr) hin h hp) F.inv inext snext ks hnext

/-- LOOP, in the upper check: any number of turns keeps the states related. -/
theorem turns_rel [Modulus μ] {cd : Call} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    {F : Frame} {Li Ls : Loops} (hin : LoopsRel μ F.invs F.fns Li Ls) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk μ src T n F.inv snext inext ks = true) :
    ∀ (r : Nat) (σi σs : List Nat), r < W → StateRel μ F.inv σi σs →
      StateRel μ F.inv (wturns μ cd Li ib inext inext.length r σi) (wturns μ cd Ls sb snext snext.length r σs)
  | 0, _, _, _, hσ => hσ
  | r + 1, _, _, hr, hσ => by
      simp only [wturns]
      exact turns_rel hg hi hin h hb r _ _ (by omega) (turn_rel hg hi hin h hb hr hσ)

/-- What a checked body gives: its loop in the lowered kernel against the
    source's, each body seeing the loops given for it. From related states
    the two end in related states, or fail with the same bytes. -/
def BodyRel (μ : Nat) (cd : Call) (Li Ls : Loops) (inv : List Nat) (BI BS : Body) : Prop :=
  ∀ r σi σs, r < W → StateRel μ inv σi σs →
    StateRel μ inv (turns μ cd Li BI r ⟨σi, []⟩).words (turns μ cd Ls BS r ⟨σs, []⟩).words ∧
      (turns μ cd Li BI r ⟨σi, []⟩).failure = (turns μ cd Ls BS r ⟨σs, []⟩).failure

theorem body_rel [Modulus μ] {cd : Call} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    {F : Frame} {Li Ls : Loops} (hin : LoopsRel μ F.invs F.fns Li Ls) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk μ src T n F.inv snext inext ks = true) :
    BodyRel μ cd Li Ls F.inv (.plain ib inext) (.plain sb snext) := by
  intro r σi σs hr hσ
  rw [turns_plain, turns_plain]
  exact ⟨turns_rel hg hi hin h hb r σi σs hr hσ, rfl⟩

/-- Each requirement of the lowered kernel is exactly the source requirement
    it is paired with, and reverts with the same data. -/
def reqsOk (μ : Nat) (src : Ctx) (T : Trie Entry) (n : Nat) :
    List (Nat × List Nat) → List (Nat × List Nat) → List Nat → Bool
  | [], [], [] => true
  | (r, d) :: rs, (w, d') :: ws, k :: ks =>
    decide (d = d') &&
      (match prem T n k with
        | some f => f.w == w && exactIs μ src f.tag r
        | none => false) && reqsOk μ src T n rs ws ks
  | _, _, _ => false

/-! ### A body that asks and stops

Its requirements are paired with the source's like a kernel's, each node
exactly the source's with the same bytes, and so are the nodes that stop
the two. Then a turn of one fails, stops or goes on as the other's does. -/

/-- The requirements of the two bodies are paired, and so are the nodes
    that stop them: fact `ss` says the lowered body's is exactly the
    source's. -/
def endsOk (μ : Nat) (src : Ctx) (T : Trie Entry) (n : Nat) (sreqs ireqs : List (Nat × List Nat)) (js : List Nat)
    (sstop istop : Option Nat) (ss : List Nat) : Bool :=
  reqsOk μ src T n sreqs ireqs js &&
    match sstop, istop, ss with
    | none, none, [] => true
    | some s, some i, [k] =>
      (match prem T n k with
        | some f => f.w == i && exactIs μ src f.tag s
        | none => false)
    | _, _, _ => false

/-- Paired requirements fail alike. -/
theorem reqs_same [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) {T : Trie Entry} {n : Nat}
    (hpre : ∀ i f', prem T n i = some f' → f'.Holds μ cd L env g Li envi ir) :
    ∀ (reqs irReqs : List (Nat × List Nat)) (js : List Nat), reqsOk μ src T n reqs irReqs js = true →
      wfails μ cd Li envi ir irReqs = wfails μ cd L env g reqs
  | [], [], [], _ => rfl
  | (r, d) :: rs, (w, d') :: ws, k :: js, hr => by
      simp only [reqsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hd, hone⟩, hrest⟩ := hr
      have ih := reqs_same hg hpre rs ws js hrest
      subst hd
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        have hholds := hpre k f hf
        simp only [Fact.Holds] at hholds
        rw [hone.1] at hholds
        obtain ⟨e, _⟩ := exactIs_sound hg hholds hone.2
        simp only [wfails, e, ih]
      · cases hone
  | [], _ :: _, _, hr => by simp [reqsOk] at hr
  | [], [], _ :: _, hr => by simp [reqsOk] at hr
  | _ :: _, [], _, hr => by simp [reqsOk] at hr
  | (_, _) :: _, (_, _) :: _, [], hr => by simp [reqsOk] at hr

/-- How a turn of the lowered body ends against how the source's does. -/
def StepRel (μ : Nat) (inv : List Nat) : Step → Step → Prop
  | .go a, .go b => ∃ σi σs, a = ⟨σi, []⟩ ∧ b = ⟨σs, []⟩ ∧ StateRel μ inv σi σs
  | .stop a, .stop b => ∃ σi σs, a = ⟨σi, []⟩ ∧ b = ⟨σs, []⟩ ∧ StateRel μ inv σi σs
  | .fail d, .fail d' => d = d'
  | _, _ => False

theorem stateRel_nil (inv : List Nat) : StateRel μ inv [] [] :=
  fun _ _ _ => ⟨rfl, Nat.zero_le _, fun _ => ⟨rfl, Nat.two_pow_pos 256⟩⟩

/-- One turn of a body that asks and stops, against the source's. -/
theorem turn_ends_rel [Modulus μ] {cd : Call} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    {F : Frame} {Li Ls : Loops} (hin : LoopsRel μ F.invs F.fns Li Ls) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk μ src T n F.inv snext inext ks = true)
    {sreqs ireqs : List (Nat × List Nat)} {js : List Nat} {sstop istop : Option Nat} {ss : List Nat}
    (he : endsOk μ src T n sreqs ireqs js sstop istop ss = true) {r : Nat} (hr : r < W)
    {σi σs : List Nat} (hσ : StateRel μ F.inv σi σs) :
    StepRel μ F.inv (turn μ cd Li (.ends ib inext ireqs istop) r ⟨σi, []⟩)
      (turn μ cd Ls (.ends sb snext sreqs sstop) r ⟨σs, []⟩) := by
  have hnext := turn_rel (cd := cd) hg hi hin h hb hr hσ
  have hb' := hb
  simp only [bodyOk, Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨hli, hls⟩, _⟩ := hb'
  simp only [endsOk, Bool.and_eq_true] at he
  obtain ⟨hreqs, hstop⟩ := he
  have hpre : ∀ i f', prem T n i = some f' →
      f'.Holds μ cd Ls (wloopEnv F.inv.length σs r) sb Li (wloopEnv F.inv.length σi r) ib :=
    fun i f' hp => prem_sound hg hi (envRel_loop hσ hr) hin h hp
  have hf := reqs_same hg hpre sreqs ireqs js hreqs
  rw [turn_ends, turn_ends, hli, hls, hf]
  rw [hli, hls] at hnext
  cases wfails μ cd Ls (wloopEnv F.inv.length σs r) sb sreqs with
  | some d => rfl
  | none =>
    split at hstop
    · exact ⟨_, _, rfl, rfl, hnext⟩
    · rename_i s i k
      split at hstop
      · rename_i f hfk
        simp only [Bool.and_eq_true, beq_iff_eq] at hstop
        have hholds := hpre k f hfk
        simp only [Fact.Holds] at hholds
        rw [hstop.1] at hholds
        obtain ⟨e, _⟩ := exactIs_sound hg hholds hstop.2
        simp only [e]
        split
        · exact ⟨_, _, rfl, rfl, hnext⟩
        · exact ⟨_, _, rfl, rfl, hnext⟩
      · cases hstop
    · cases hstop

/-- LOOP, in the upper check, of a body that asks and stops: any number of
    turns ends in related states, or fails with the same bytes. -/
theorem body_ends [Modulus μ] {cd : Call} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    {F : Frame} {Li Ls : Loops} (hin : LoopsRel μ F.invs F.fns Li Ls) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk μ src T n F.inv snext inext ks = true)
    {sreqs ireqs : List (Nat × List Nat)} {js : List Nat} {sstop istop : Option Nat} {ss : List Nat}
    (he : endsOk μ src T n sreqs ireqs js sstop istop ss = true) :
    BodyRel μ cd Li Ls F.inv (.ends ib inext ireqs istop) (.ends sb snext sreqs sstop) := by
  intro r
  induction r with
  | zero => exact fun σi σs _ hσ => ⟨hσ, rfl⟩
  | succ r ih =>
    intro σi σs hr hσ
    have ht := turn_ends_rel (cd := cd) hg hi hin h hb he hr hσ
    simp only [turns]
    generalize turn μ cd Li (.ends ib inext ireqs istop) (r + 1) ⟨σi, []⟩ = ti at ht
    generalize turn μ cd Ls (.ends sb snext sreqs sstop) (r + 1) ⟨σs, []⟩ = ts at ht
    cases ti <;> cases ts <;> simp only [StepRel] at ht
    · obtain ⟨σi', σs', rfl, rfl, hrel⟩ := ht
      exact ih σi' σs' (by omega) hrel
    · obtain ⟨σi', σs', rfl, rfl, hrel⟩ := ht
      exact ⟨hrel, rfl⟩
    · subst ht
      exact ⟨stateRel_nil _, rfl⟩

/-- What a checked function body gives: on related arguments, as many as
    its bounds, the results in the lowered kernel against the source's. -/
def FnRel (μ : Nat) (cd : Call) (Li Ls : Loops) (inv out : List Nat) (BI BS : Body) : Prop :=
  ∀ ai as, ai.length = inv.length → as.length = inv.length → StateRel μ inv ai as →
    StateRel μ out (wapplied μ cd Li BI.nodes BI.next ai) (wapplied μ cd Ls BS.nodes BS.next as)

/-- The results of a function body are within their bounds: the facts `ks`
    say so of its nodes `inext` and the source's `snext`. -/
def fnOk (μ : Nat) (src : Ctx) (T : Trie Entry) (n : Nat) (out snext inext ks : List Nat) : Bool :=
  decide (inext.length = out.length) && decide (snext.length = out.length) && initsOk μ src T n out inext snext ks

theorem nth_at_length : ∀ (l : List Nat) (i : Nat), l.length ≤ i → nth l i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: l, i + 1, h => by
      simp only [nth]
      exact nth_at_length l i (by simpa using h)

/-- Related arguments are related parameters of the function's body. -/
theorem envRel_call {inv ai as : List Nat} (h : StateRel μ inv ai as) (hi : ai.length = inv.length)
    (hs : as.length = inv.length) : EnvRel μ inv (wcallEnv ai) (wcallEnv as) := by
  refine ⟨fun j b hj => h j b hj, ?_, ?_⟩
  · show nth ai inv.length = nth as inv.length
    rw [nth_at_length ai _ (by omega), nth_at_length as _ (by omega)]
  · show nth ai inv.length < W
    rw [nth_at_length ai _ (by omega)]
    decide

/-- CALL, in the upper check: a function's results on related arguments. -/
theorem fn_rel [Modulus μ] {cd : Call} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    {F : Frame} {Li Ls : Loops} (hin : LoopsRel μ F.invs F.fns Li Ls) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n)
    {out snext inext ks : List Nat} (hb : fnOk μ src T n out snext inext ks = true) :
    FnRel μ cd Li Ls F.inv out (.plain ib inext) (.plain sb snext) := by
  intro ai as hai has hσ
  simp only [fnOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  unfold wapplied
  exact initsOk_sound hg
    (fun i f' hp => prem_sound hg hi (envRel_call hσ hai has) hin h hp) out inext snext ks hb.2

/-- Body `b` of the kernel of words is checked against the body of the
    source, among `Bs`, that the bounds name for it: as a loop, and, where
    it is a function, as one. Each of the two sees the bodies before it. -/
def EntryRel (μ : Nat) (cd : Call) (Bs Ba : List Body) (invs : List (List Nat × Nat))
    (fns : List (Nat × List Nat × List Nat × Nat)) (b : Nat) : Prop :=
  (∀ inv sb, nth? invs b = some (inv, sb) → ∃ BI BS, bodyAt Ba b = some BI ∧ bodyAt Bs sb = some BS ∧
    BodyRel μ cd (loopsBelow μ cd Ba b) (loopsBelow μ cd Bs sb) inv BI BS) ∧
  ∀ inv out sb, lookup fns b = some (inv, out, sb) → ∃ ni xi ns xs, bodyAt Ba b = some (.plain ni xi) ∧
    bodyAt Bs sb = some (.plain ns xs) ∧
    FnRel μ cd (loopsBelow μ cd Ba b) (loopsBelow μ cd Bs sb) inv out (.plain ni xi) (.plain ns xs)

/-- The first `n` bodies are checked. -/
def Rels (μ : Nat) (cd : Call) (Bs Ba : List Body) (invs : List (List Nat × Nat))
    (fns : List (Nat × List Nat × List Nat × Nat)) (n : Nat) : Prop :=
  ∀ b, b < n → EntryRel μ cd Bs Ba invs fns b

theorem Rels.zero (μ : Nat) (cd : Call) (Bs Ba : List Body) (invs : List (List Nat × Nat))
    (fns : List (Nat × List Nat × List Nat × Nat)) : Rels μ cd Bs Ba invs fns 0 :=
  fun b hb => absurd hb (Nat.not_lt_zero b)

theorem Rels.succ {cd : Call} {Bs Ba : List Body} {invs : List (List Nat × Nat)}
    {fns : List (Nat × List Nat × List Nat × Nat)} {n : Nat} (h : Rels μ cd Bs Ba invs fns n)
    (he : EntryRel μ cd Bs Ba invs fns n) : Rels μ cd Bs Ba invs fns (n + 1) := by
  intro b hb
  rcases Nat.lt_or_ge b n with h' | h'
  · exact h b h'
  · have : b = n := by omega
    subst this
    exact he

/-- A loop body, checked. -/
theorem EntryRel.loop {cd : Call} {Bs Ba : List Body} {invs : List (List Nat × Nat)}
    {fns : List (Nat × List Nat × List Nat × Nat)} {b : Nat} {inv : List Nat} {sb : Nat} {BI BS : Body}
    (hinv : nth? invs b = some (inv, sb)) (hfn : lookup fns b = none)
    (hBI : bodyAt Ba b = some BI) (hBS : bodyAt Bs sb = some BS)
    (h : BodyRel μ cd (loopsBelow μ cd Ba b) (loopsBelow μ cd Bs sb) inv BI BS) :
    EntryRel μ cd Bs Ba invs fns b := by
  refine ⟨fun inv' sb' h' => ?_, fun inv' out' sb' h' => by rw [hfn] at h'; cases h'⟩
  rw [hinv] at h'
  cases h'
  exact ⟨_, _, hBI, hBS, h⟩

/-- A function body, checked. As a loop it has no state to keep. -/
theorem EntryRel.fn {cd : Call} {Bs Ba : List Body} {invs : List (List Nat × Nat)}
    {fns : List (Nat × List Nat × List Nat × Nat)} {b : Nat} {inv out : List Nat} {sb : Nat} {ni ns : List Node} {xi xs : List Nat}
    (hinv : nth? invs b = some ([], sb)) (hfn : lookup fns b = some (inv, out, sb))
    (hBI : bodyAt Ba b = some (.plain ni xi)) (hBS : bodyAt Bs sb = some (.plain ns xs))
    (h : FnRel μ cd (loopsBelow μ cd Ba b) (loopsBelow μ cd Bs sb) inv out (.plain ni xi) (.plain ns xs)) :
    EntryRel μ cd Bs Ba invs fns b := by
  refine ⟨fun inv' sb' h' => ?_, fun inv' out' sb' h' => ?_⟩
  · rw [hinv] at h'
    cases h'
    refine ⟨_, _, hBI, hBS, fun r σi σs _ _ => ?_⟩
    rw [turns_plain, turns_plain]
    exact ⟨fun j b hj => by simp [nth?] at hj, rfl⟩
  · rw [hfn] at h'
    cases h'
    exact ⟨ni, xi, ns, xs, hBI, hBS, h⟩

/-- The functions among the first `n` bodies. -/
def fnsBelow (n : Nat) : List (Nat × List Nat × List Nat × Nat) → List (Nat × List Nat × List Nat × Nat)
  | [] => []
  | (f, x) :: l => if f < n then (f, x) :: fnsBelow n l else fnsBelow n l

theorem lookup_below {n : Nat} : ∀ (fns : List (Nat × List Nat × List Nat × Nat)) (f : Nat)
    (x : List Nat × List Nat × Nat), lookup (fnsBelow n fns) f = some x → f < n ∧ lookup fns f = some x
  | [], _, _, h => by simp [fnsBelow, lookup] at h
  | (f0, x0) :: l, f, x, h => by
      simp only [fnsBelow] at h
      split at h
      · rename_i hlt
        simp only [lookup] at h ⊢
        split at h
        · rename_i hf
          subst hf
          exact ⟨hlt, by simpa using h⟩
        · rename_i hf
          obtain ⟨h1, h2⟩ := lookup_below l f x h
          exact ⟨h1, by rw [ite_eq_right hf]; exact h2⟩
      · rename_i hge
        obtain ⟨h1, h2⟩ := lookup_below l f x h
        refine ⟨h1, ?_⟩
        simp only [lookup]
        rw [ite_eq_right (fun e => hge (by rw [e]; exact h1))]
        exact h2

theorem nth?_take {α : Type} : ∀ (l : List α) (n b : Nat) (x : α), nth? (l.take n) b = some x →
    b < n ∧ nth? l b = some x
  | [], _, _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, _, h => by simp [nth?] at h
  | a :: l, n + 1, 0, x, h => by
      simp only [List.take_succ_cons, nth?] at h ⊢
      exact ⟨by omega, h⟩
  | a :: l, n + 1, b + 1, x, h => by
      simp only [List.take_succ_cons, nth?] at h ⊢
      obtain ⟨h1, h2⟩ := nth?_take l n b x h
      exact ⟨by omega, h2⟩

/-- The source's bodies that the first `n` stand for are all below `s`. -/
def sourcesBelow (invs : List (List Nat × Nat)) (fns : List (Nat × List Nat × List Nat × Nat)) (s : Nat) : Bool :=
  invs.all (fun p => decide (p.2 < s)) && fns.all (fun p => decide (p.2.2.2 < s))

theorem nth?_mem {α : Type} : ∀ (l : List α) (b : Nat) (x : α), nth? l b = some x → x ∈ l
  | [], _, _, h => by simp [nth?] at h
  | a :: _, 0, x, h => by
      have : a = x := by simpa [nth?] using h
      simp [this]
  | _ :: l, b + 1, x, h => by
      have := nth?_mem l b x (by simpa [nth?] using h)
      simp [this]

theorem lookup_mem : ∀ (fns : List (Nat × List Nat × List Nat × Nat)) (f : Nat) (x : List Nat × List Nat × Nat),
    lookup fns f = some x → (f, x) ∈ fns
  | [], _, _, h => by simp [lookup] at h
  | (f0, x0) :: l, f, x, h => by
      simp only [lookup] at h
      split at h
      · rename_i hf
        have : x0 = x := by simpa using h
        simp [hf, this]
      · have := lookup_mem l f x h
        simp [this]

/-- With the first `n` bodies checked, what the first `n` bodies of the two
    kernels compute is related: their loops and their functions. A body
    after them sees exactly those, so this is what its own check starts
    from. -/
theorem below_rel {cd : Call} {Bs Ba : List Body} {invs : List (List Nat × Nat)}
    {fns : List (Nat × List Nat × List Nat × Nat)} {n s : Nat} (h : Rels μ cd Bs Ba invs fns n)
    (hs : sourcesBelow (invs.take n) (fnsBelow n fns) s = true) :
    LoopsRel μ (invs.take n) (fnsBelow n fns) (loopsBelow μ cd Ba n) (loopsBelow μ cd Bs s) := by
  simp only [sourcesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  constructor
  · intro b inv sb hb r σi σs hr hσ
    have hlt := hs.1 _ (nth?_mem _ b _ hb)
    obtain ⟨hbn, hb'⟩ := nth?_take invs n b _ hb
    obtain ⟨BI, BS, hBI, hBS, hrel⟩ := (h b hbn).1 inv sb hb'
    show StateRel μ inv ((loopsBelow μ cd Ba n).turned b r ⟨σi, []⟩).words ((loopsBelow μ cd Bs s).turned sb r ⟨σs, []⟩).words ∧ _
    rw [turnedBelow_at μ cd hBI n hbn, turnedBelow_at μ cd hBS s hlt]
    exact ⟨(hrel r σi σs hr hσ).1, fun _ => (hrel r σi σs hr hσ).2⟩
  · intro f inv out sb hf ai as hai has hσ
    have hlt := hs.2 _ (lookup_mem _ f _ hf)
    obtain ⟨hfn, hf'⟩ := lookup_below fns f _ hf
    obtain ⟨ni, xi, ns, xs, hBI, hBS, hrel⟩ := (h f hfn).2 inv out sb hf'
    rw [calledBelow_at μ cd hBI n hfn, calledBelow_at μ cd hBS s hlt]
    exact hrel ai as hai has hσ

/-- The bounds a body starts from where it stands for body `s` of the
    source: those of the bodies that stand for a body of the source before
    `s`, which are the ones that body may name. Any other keeps its place
    and loses its bounds, so that nothing is said of it. -/
def invsSeen (s : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | (inv, sb) :: l => (if sb < s then (inv, sb) else ([], sb)) :: invsSeen s l

/-- The same for the functions: one that stands for a body of the source
    not before `s` keeps no bound on its results. -/
def fnsSeen (s : Nat) : List (Nat × List Nat × List Nat × Nat) → List (Nat × List Nat × List Nat × Nat)
  | [] => []
  | (f, inv, out, sb) :: l => (if sb < s then (f, inv, out, sb) else (f, inv, [], sb)) :: fnsSeen s l

theorem nth?_seen {s : Nat} : ∀ (l : List (List Nat × Nat)) (b : Nat) (inv : List Nat) (sb : Nat),
    nth? (invsSeen s l) b = some (inv, sb) → (nth? l b = some (inv, sb) ∧ sb < s) ∨ inv = []
  | [], _, _, _, h => by simp [invsSeen, nth?] at h
  | (inv0, sb0) :: l, 0, inv, sb, h => by
      simp only [invsSeen, nth?] at h
      rcases Nat.lt_or_ge sb0 s with hlt | hge
      · rw [ite_eq_left hlt] at h
        cases h
        exact Or.inl ⟨rfl, hlt⟩
      · rw [ite_eq_right (Nat.not_lt.mpr hge)] at h
        cases h
        exact Or.inr rfl
  | (inv0, sb0) :: l, b + 1, inv, sb, h => by
      simp only [invsSeen, nth?] at h ⊢
      exact nth?_seen l b inv sb h

theorem lookup_seen {s : Nat} : ∀ (l : List (Nat × List Nat × List Nat × Nat)) (f : Nat) (inv out : List Nat) (sb : Nat),
    lookup (fnsSeen s l) f = some (inv, out, sb) → (lookup l f = some (inv, out, sb) ∧ sb < s) ∨ out = []
  | [], _, _, _, _, h => by simp [fnsSeen, lookup] at h
  | (f0, inv0, out0, sb0) :: l, f, inv, out, sb, h => by
      simp only [fnsSeen] at h
      rcases Nat.lt_or_ge sb0 s with hlt | hge
      · rw [ite_eq_left hlt] at h
        simp only [lookup] at h ⊢
        split at h
        · rename_i hf
          cases h
          exact Or.inl ⟨by rw [ite_eq_left hf], hlt⟩
        · rename_i hf
          rw [ite_eq_right hf]
          exact lookup_seen l f inv out sb h
      · rw [ite_eq_right (Nat.not_lt.mpr hge)] at h
        simp only [lookup] at h ⊢
        split at h
        · cases h
          exact Or.inr rfl
        · rename_i hf
          rw [ite_eq_right hf]
          exact lookup_seen l f inv out sb h

/-- With the first `n` bodies checked, what they compute is related to
    what the bodies of the source before `s` compute, for each of them
    that stands for one of those. This is what the check of body `n`
    starts from, where it stands for body `s`: bodies that stand for a
    later one are not its to name. -/
theorem seen_rel {cd : Call} {Bs Ba : List Body} {invs : List (List Nat × Nat)}
    {fns : List (Nat × List Nat × List Nat × Nat)} {n : Nat} (s : Nat) (h : Rels μ cd Bs Ba invs fns n) :
    LoopsRel μ (invsSeen s (invs.take n)) (fnsSeen s (fnsBelow n fns)) (loopsBelow μ cd Ba n) (loopsBelow μ cd Bs s) := by
  constructor
  · intro b inv sb hb r σi σs hr hσ
    rcases nth?_seen _ b inv sb hb with ⟨hb, hlt⟩ | rfl
    · obtain ⟨hbn, hb'⟩ := nth?_take invs n b _ hb
      obtain ⟨BI, BS, hBI, hBS, hrel⟩ := (h b hbn).1 inv sb hb'
      show StateRel μ inv ((loopsBelow μ cd Ba n).turned b r ⟨σi, []⟩).words ((loopsBelow μ cd Bs s).turned sb r ⟨σs, []⟩).words ∧ _
      rw [turnedBelow_at μ cd hBI n hbn, turnedBelow_at μ cd hBS s hlt]
      exact ⟨(hrel r σi σs hr hσ).1, fun _ => (hrel r σi σs hr hσ).2⟩
    · exact ⟨fun j b' hj => by simp [nth?] at hj, fun hne => absurd rfl hne⟩
  · intro f inv out sb hf ai as hai has hσ
    rcases lookup_seen _ f inv out sb hf with ⟨hf, hlt⟩ | rfl
    · obtain ⟨hfn, hf'⟩ := lookup_below fns f _ hf
      obtain ⟨ni, xi, ns, xs, hBI, hBS, hrel⟩ := (h f hfn).2 inv out sb hf'
      rw [calledBelow_at μ cd hBI n hfn, calledBelow_at μ cd hBS s hlt]
      exact hrel ai as hai has hσ
    · intro j b' hj
      simp [nth?] at hj

/-- With every body checked, the two kernels' loops and functions are related. -/
theorem loops_rel {cd : Call} {Bs Ba : List Body} {invs : List (List Nat × Nat)}
    {fns : List (Nat × List Nat × List Nat × Nat)} (h : Rels μ cd Bs Ba invs fns Ba.length)
    (hi : invs.take Ba.length = invs) (hf : fnsBelow Ba.length fns = fns)
    (hs : sourcesBelow invs fns Bs.length = true) :
    LoopsRel μ invs fns (loopsOf μ cd Ba) (loopsOf μ cd Bs) := by
  have := below_rel (s := Bs.length) h (by rw [hi, hf]; exact hs)
  rwa [hi, hf] at this

/-- Each output of the lowered kernel is exactly the source output it is
    paired with: fact `k` of the pair says so. -/
def outsOk (μ : Nat) (src : Ctx) (T : Trie Entry) (n : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | o :: os, w :: ws, k :: ks =>
    (match prem T n k with
      | some f => f.w == w && exactIs μ src f.tag o
      | none => false) && outsOk μ src T n os ws ks
  | _, _, _ => false

/-- REFINEMENT, for a kernel in a straight line: with every fact checked and
    the outputs paired, the lowered kernel returns what the source kernel
    returns. -/
theorem refine_outs [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) :
    ∀ (outs irOuts ks : List Nat), outsOk μ src T n outs irOuts ks = true →
      irOuts.map (den μ cd Li envi ir) = outs.map (den μ cd L env g)
  | [], [], [], _ => rfl
  | o :: os, w :: ws, k :: ks, ho => by
      simp only [outsOk, Bool.and_eq_true] at ho
      obtain ⟨hone, hrest⟩ := ho
      have ih := refine_outs (cd := cd) hg hi hE hL h os ws ks hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        have hholds := prem_sound (cd := cd) hg hi hE hL h hf
        simp only [Fact.Holds] at hholds
        rw [hone.1] at hholds
        obtain ⟨e, _⟩ := exactIs_sound hg hholds hone.2
        simp only [List.map, e, ih]
      · cases hone
  | [], _ :: _, _, ho => by simp [outsOk] at ho
  | [], [], _ :: _, ho => by simp [outsOk] at ho
  | _ :: _, [], _, ho => by simp [outsOk] at ho
  | _ :: _, _ :: _, [], ho => by simp [outsOk] at ho

/-- REFINEMENT, with requirements: the lowered kernel reverts where the source
    does, with the same data, and returns what it returns where it does not. -/
theorem refine_outcome [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) {outs irOuts ks : List Nat} (ho : outsOk μ src T n outs irOuts ks = true) :
    ∀ (reqs irReqs : List (Nat × List Nat)) (js : List Nat), reqsOk μ src T n reqs irReqs js = true →
      outcomeOf μ cd Li envi ir irOuts (upReqs irReqs) = outcomeOf μ cd L env g outs (upReqs reqs)
  | [], [], [], _ => by
      rw [outcomeOf_nil, outcomeOf_nil, refine_outs hg hi hE hL h outs irOuts ks ho]
  | (r, d) :: rs, (w, d') :: ws, k :: js, hr => by
      simp only [reqsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hd, hone⟩, hrest⟩ := hr
      have ih := refine_outcome (cd := cd) hg hi hE hL h ho rs ws js hrest
      subst hd
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        have hholds := prem_sound (cd := cd) hg hi hE hL h hf
        simp only [Fact.Holds] at hholds
        rw [hone.1] at hholds
        obtain ⟨e, _⟩ := exactIs_sound hg hholds hone.2
        rw [outcomeOf_cons, outcomeOf_cons, e, ih]
      · cases hone
  | [], _ :: _, _, hr => by simp [reqsOk] at hr
  | [], [], _ :: _, hr => by simp [reqsOk] at hr
  | _ :: _, [], _, hr => by simp [reqsOk] at hr
  | (_, _) :: _, (_, _) :: _, [], hr => by simp [reqsOk] at hr

/-! ### A kernel that asks of a loop that it did not fail -/

/-- Loop node `w` of the lowered kernel and loop node `r` of the source:
    the lowered body stands for the source's, fact `kc` says the count is
    exactly the source's, and facts `pre` that what the loop starts from
    stands for what the source's starts from, within the body's bounds. -/
def ranOk (μ : Nat) (F : Frame) (src ic : Ctx) (T : Trie Entry) (n : Nat) (r w : Nat) : List Nat → Bool
  | kc :: pre =>
    match ic.node w, src.node r, prem T n kc with
    | some (.loop lb count init [] _), some (.loop lb' count' sinit [] _), some fc =>
      (match nth? F.invs lb with
        | some (inv, sb) =>
          sb == lb' && fc.w == count && exactIs μ src fc.tag count' && initsOk μ src T n inv init sinit pre &&
            !inv.isEmpty
        | none => false)
    | _, _, _ => false
  | [] => false

/-- One thing the lowered kernel asks is what the source asks: a node
    exactly the source's, with the same bytes; a loop that stands for the
    source's; a loop asked under a node exactly the source's. -/
def askOk (μ : Nat) (F : Frame) (src ic : Ctx) (T : Trie Entry) (n : Nat) : Req → Req → List Nat → Bool
  | .nonzero r d [], .nonzero w d' [], [k] =>
    decide (d = d') &&
      (match prem T n k with
        | some f => f.w == w && exactIs μ src f.tag r
        | none => false)
  | .ran r, .ran w, k => ranOk μ F src ic T n r w k
  | .ranIf c r, .ranIf ci w, kc :: k =>
    (match prem T n kc with
      | some f => f.w == ci && exactIs μ src f.tag c
      | none => false) && ranOk μ F src ic T n r w k
  | _, _, _ => false

/-- Each thing the lowered kernel asks is what the source asks at the same
    place. -/
def asksOk (μ : Nat) (F : Frame) (src ic : Ctx) (T : Trie Entry) (n : Nat) : List Req → List Req → List (List Nat) → Bool
  | [], [], [] => true
  | q :: rs, qi :: ws, k :: ks => askOk μ F src ic T n q qi k && asksOk μ F src ic T n rs ws ks
  | _, _, _ => false

/-- Such loops fail alike. -/
theorem ranOk_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) {r w : Nat} {ks : List Nat} (hr : ranOk μ F src ic T n r w ks = true) :
    (nodeAt ir w).bind (failureAt Li (eval μ cd Li envi ir).1 (eval μ cd Li envi ir).2) =
      (nodeAt g r).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) := by
  unfold ranOk at hr
  split at hr
  · rename_i kc pre
    split at hr
    · rename_i lb count init _ lb' count' sinit _ fc hnw hnr hfc
      split at hr
      · rename_i inv sb hinv
        simp only [Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨⟨⟨⟨hb', hc⟩, hcx⟩, hinit⟩, hne⟩ := hr
        subst hb'
        have hac := prem_sound (cd := cd) hg hi hE hL h hfc
        simp only [Fact.Holds] at hac
        rw [hc] at hac
        obtain ⟨ec, lc⟩ := exactIs_sound hg hac hcx
        have hrel := initsOk_sound hg (fun i f' hp => prem_sound (cd := cd) hg hi hE hL h hp) inv init sinit pre hinit
        rw [failure_loop μ cd Li envi ir (ctx_node hi hnw), failure_loop μ cd L env g (ctx_node hg hnr), ec]
        exact (hL.1 lb inv sb hinv (den μ cd L env g count') _ _ (by rw [← ec]; exact lc) hrel).2
          (fun he => by rw [he] at hne; cases hne)
      · cases hr
    · cases hr
  · cases hr

theorem ask_same [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) {q qi : Req} {k : List Nat} (hq : askOk μ F src ic T n q qi k = true)
    {rs ws : List Req}
    (ih : firstFailure Li ir (eval μ cd Li envi ir).1 (eval μ cd Li envi ir).2 ws =
      firstFailure L g (eval μ cd L env g).1 (eval μ cd L env g).2 rs) :
    firstFailure Li ir (eval μ cd Li envi ir).1 (eval μ cd Li envi ir).2 (qi :: ws) =
      firstFailure L g (eval μ cd L env g).1 (eval μ cd L env g).2 (q :: rs) := by
  unfold askOk at hq
  split at hq
  · rename_i r d w d' k'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨hd, hone⟩ := hq
    subst hd
    split at hone
    · rename_i f hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hone
      have hholds := prem_sound (cd := cd) hg hi hE hL h hf
      simp only [Fact.Holds] at hholds
      rw [hone.1] at hholds
      obtain ⟨e, _⟩ := exactIs_sound hg hholds hone.2
      have e' : nth (eval μ cd Li envi ir).1 w = nth (eval μ cd L env g).1 r := e
      simp only [firstFailure, e', ih, List.flatMap_nil]
    · cases hone
  · simp only [firstFailure, ranOk_sound (cd := cd) hg hi hE hL h hq, ih]
  · rename_i c r ci w kc k'
    simp only [Bool.and_eq_true] at hq
    obtain ⟨hone, hran⟩ := hq
    split at hone
    · rename_i f hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hone
      have hholds := prem_sound (cd := cd) hg hi hE hL h hf
      simp only [Fact.Holds] at hholds
      rw [hone.1] at hholds
      obtain ⟨e, _⟩ := exactIs_sound hg hholds hone.2
      have e' : nth (eval μ cd Li envi ir).1 ci = nth (eval μ cd L env g).1 c := e
      simp only [firstFailure, e', ranOk_sound (cd := cd) hg hi hE hL h hran, ih]
    · cases hone
  · cases hq

theorem asks_same [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) :
    ∀ (reqs irReqs : List Req) (js : List (List Nat)), asksOk μ F src ic T n reqs irReqs js = true →
      firstFailure Li ir (eval μ cd Li envi ir).1 (eval μ cd Li envi ir).2 irReqs =
        firstFailure L g (eval μ cd L env g).1 (eval μ cd L env g).2 reqs
  | [], [], [], _ => rfl
  | q :: rs, qi :: ws, k :: ks, hr => by
      simp only [asksOk, Bool.and_eq_true] at hr
      exact ask_same hg hi hE hL h hr.1 (asks_same hg hi hE hL h rs ws ks hr.2)
  | [], _ :: _, _, hr => by simp [asksOk] at hr
  | [], [], _ :: _, hr => by simp [asksOk] at hr
  | _ :: _, [], _, hr => by simp [asksOk] at hr
  | _ :: _, _ :: _, [], hr => by simp [asksOk] at hr

/-- REFINEMENT, of a kernel that asks of its loops that they did not fail:
    the lowered kernel reverts where the source does, with the same bytes,
    a loop's own among them, and returns what it returns where it does not. -/
theorem refine_asked [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) {F : Frame} (hE : EnvRel μ F.inv envi env)
    (hL : LoopsRel μ F.invs F.fns Li L) {T : Trie Entry} {n : Nat}
    (h : Covered μ F src ic T 0 n) {outs irOuts ks : List Nat} (ho : outsOk μ src T n outs irOuts ks = true)
    {reqs irReqs : List Req} {js : List (List Nat)} (hr : asksOk μ F src ic T n reqs irReqs js = true) :
    outcomeOf μ cd Li envi ir irOuts irReqs = outcomeOf μ cd L env g outs reqs := by
  have ho' : irOuts.map (nth (eval μ cd Li envi ir).1) = outs.map (nth (eval μ cd L env g).1) :=
    refine_outs (cd := cd) hg hi hE hL h outs irOuts ks ho
  unfold outcomeOf
  simp only [asks_same (cd := cd) hg hi hE hL h reqs irReqs js hr, ho']

end Adder.Kernel

/-- info: 'Adder.Kernel.refine_outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.refine_outcome

/-- info: 'Adder.Kernel.body_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.body_rel

/-- info: 'Adder.Kernel.loops_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.loops_rel

/-- info: 'Adder.Kernel.refine_asked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.refine_asked

/-- info: 'Adder.Kernel.body_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.body_ends
