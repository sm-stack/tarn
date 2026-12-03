/-
A kernel written as an ordinary Lean function, on its way to a node list.

`Read.lean` reads the function as a body (`Prog`): bindings of expressions
(`E`) and requirements, then what it returns. A variable is the number of
the binding that bound it, counted from the first. The body's meaning
(`den`, `out`) keeps what the variables are in a trie, so that reading one
costs the same however long ago it was bound, and is the function again by
unfolding alone. `comp` writes the body as nodes, and `denote_plain` and
`outcome_plain` say the kernel of those nodes computes the body. That is
proved once, here, for every body whose nodes read only earlier nodes
(`inOrder`), which Lean's kernel computes for each function.

Nothing here is read to understand a final theorem: it states the function,
and `Plain.lean` is what the function is written with.

Not here: loops.
-/
import Adder.Build
import Adder.Plain
import Adder.Trie

namespace Adder

/-! ### The operations of `Plain.lean` are the instructions of `Lang.lean` -/

def un : Op → Nat → Nat
  | .iszero, a => wiszero a
  | .not, a => wnot a
  | _, _ => 0

def bin : Op → Nat → Nat → Nat
  | .add, a, b => wadd a b
  | .mul, a, b => wmul a b
  | .sub, a, b => wsub a b
  | .div, a, b => wdiv a b
  | .mod, a, b => wmod a b
  | .exp, a, b => wexp a b
  | .lt, a, b => wlt a b
  | .eq, a, b => weq a b
  | .and, a, b => wand a b
  | .or, a, b => wor a b
  | .xor, a, b => wxor a b
  | .shl, a, b => wshl a b
  | .shr, a, b => wshr a b
  | .sdiv, a, b => sdivW a b
  | .smod, a, b => smodW a b
  | .slt, a, b => sltW a b
  | .sar, a, b => sarW a b
  | _, _, _ => 0

def ter : Op → Nat → Nat → Nat → Nat
  | .addmod, a, b, n => waddmod a b n
  | .mulmod, a, b, n => wmulmod a b n
  | _, _, _, _ => 0

theorem un_eval (o : Op) (a : Nat) : un o a = o.eval [a] := by cases o <;> rfl

theorem bin_eval (o : Op) (a b : Nat) : bin o a b = o.eval [a, b] := by cases o <;> rfl

theorem ter_eval (o : Op) (a b n : Nat) : ter o a b n = o.eval [a, b, n] := by cases o <;> rfl

/-! ### What the variables are

A trie from the number of a binding to what it bound. `put` stores at one
position; `fuel` bounds the depth and `i + 1` is always enough. -/

namespace Trie

def put {α : Type} : Nat → Trie α → Nat → α → Trie α
  | 0, t, _, _ => t
  | fuel + 1, nil, i, a =>
    cond (Nat.beq i 0) (node (some a) nil nil)
      (cond (Nat.beq (i % 2) 1) (node none (put fuel nil (i / 2) a) nil)
        (node none nil (put fuel nil (i / 2 - 1) a)))
  | fuel + 1, node v l r, i, a =>
    cond (Nat.beq i 0) (node (some a) l r)
      (cond (Nat.beq (i % 2) 1) (node v (put fuel l (i / 2) a) r) (node v l (put fuel r (i / 2 - 1) a)))

theorem nbeq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · simp [Nat.ne_of_beq_eq_false h]
  · simp [Nat.eq_of_beq_eq_true h]

theorem get_put_same {α : Type} (a : α) :
    ∀ (fuel : Nat) (t : Trie α) (i : Nat), i < fuel → (put fuel t i a).get i = some a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, t, i, h => by
      by_cases h0 : i = 0
      · subst h0
        cases t <;> rfl
      · by_cases h1 : i % 2 = 1
        · have ih := fun t => get_put_same a fuel t (i / 2) (by omega)
          cases t <;> simp [put, get, nbeq, h0, h1, ih]
        · have ih := fun t => get_put_same a fuel t (i / 2 - 1) (by omega)
          cases t <;> simp [put, get, nbeq, h0, h1, ih]

theorem get_put_other {α : Type} (a : α) :
    ∀ (fuel : Nat) (t : Trie α) (i j : Nat), j ≠ i → (put fuel t i a).get j = t.get j
  | 0, _, _, _, _ => rfl
  | fuel + 1, t, i, j, h => by
      by_cases h0 : i = 0
      · subst h0
        have hj : j ≠ 0 := h
        cases t <;> simp [put, get, nbeq, hj]
      · by_cases h1 : i % 2 = 1
        · by_cases hj0 : j = 0
          · subst hj0
            cases t <;> simp [put, get, nbeq, h0, h1]
          · by_cases hj1 : j % 2 = 1
            · have ih := fun t => get_put_other a fuel t (i / 2) (j / 2) (by omega)
              cases t <;> simp [put, get, nbeq, h0, h1, hj0, hj1, ih]
            · cases t <;> simp [put, get, nbeq, h0, h1, hj0, hj1]
        · by_cases hj0 : j = 0
          · subst hj0
            cases t <;> simp [put, get, nbeq, h0, h1]
          · by_cases hj1 : j % 2 = 1
            · cases t <;> simp [put, get, nbeq, h0, h1, hj0, hj1]
            · have ih := fun t => get_put_other a fuel t (i / 2 - 1) (j / 2 - 1) (by omega)
              cases t <;> simp [put, get, nbeq, h0, h1, hj0, hj1, ih]

end Trie

/-! ### Expressions -/

/-- An expression. A variable is the number of its binding: the first of
    the body binds 0. A field operation says of each operand whether it is
    a word still to be read as a field element (`true`) or a field element
    already; that changes the nodes and not the meaning. -/
inductive E where
  | var (n : Nat)
  /-- The calldata word at this byte offset. -/
  | arg (off : Nat)
  | num (c : Nat)
  | op1 (o : Op) (a : E)
  | op2 (o : Op) (a b : E)
  | op3 (o : Op) (a b c : E)
  | fadd (wa wb : Bool) (a b : E)
  | fmul (wa wb : Bool) (a b : E)
  | fneg (wa : Bool) (a : E)
  | ite (c x y : E)

/-- A function's body: bindings and requirements, then the values it
    returns. A requirement reverts with `data` where `c` is zero. -/
inductive Prog where
  | ret (outs : List E)
  | let_ (a : E) (b : Prog)
  | req (c : E) (data : List Nat) (b : Prog)

/-- What an expression is, under `d` bindings whose values are `ctx`. A
    variable no binding names is 0. -/
def E.den (cd : Calldata) : E → Trie Nat → Nat → Nat
  | .var n, ctx, _ =>
    match ctx.get n with
    | some v => v
    | none => 0
  | .arg o, _, _ => cd o
  | .num c, _, _ => c
  | .op1 o a, ctx, d => un o (a.den cd ctx d)
  | .op2 o a b, ctx, d => bin o (a.den cd ctx d) (b.den cd ctx d)
  | .op3 o a b c, ctx, d => ter o (a.den cd ctx d) (b.den cd ctx d) (c.den cd ctx d)
  | .fadd _ _ a b, ctx, d => Adder.fadd (a.den cd ctx d) (b.den cd ctx d)
  | .fmul _ _ a b, ctx, d => Adder.fmul (a.den cd ctx d) (b.den cd ctx d)
  | .fneg _ a, ctx, d => Adder.fneg (a.den cd ctx d)
  | .ite c x y, ctx, d => choose (c.den cd ctx d) (x.den cd ctx d) (y.den cd ctx d)

def denOuts (cd : Calldata) : List E → Trie Nat → Nat → List Nat
  | [], _, _ => []
  | e :: es, ctx, d => e.den cd ctx d :: denOuts cd es ctx d

/-- What a body returns where no requirement fails. -/
def Prog.den (cd : Calldata) : Prog → Trie Nat → Nat → List Nat
  | .ret outs, ctx, d => denOuts cd outs ctx d
  | .let_ a b, ctx, d => b.den cd (ctx.put (d + 1) d (a.den cd ctx d)) (d + 1)
  | .req _ _ b, ctx, d => b.den cd ctx d

/-- What a call of a body does. -/
def Prog.out (cd : Calldata) : Prog → Trie Nat → Nat → Outcome
  | .ret outs, ctx, d => .returns (denOuts cd outs ctx d)
  | .let_ a b, ctx, d => b.out cd (ctx.put (d + 1) d (a.den cd ctx d)) (d + 1)
  | .req c data b, ctx, d => .require (c.den cd ctx d) data (b.out cd ctx d)

/-! ### As nodes -/

/-- The operand of a field operation as a node read as a field element. `r`
    is the operand compiled as it is, from node `n` on: an argument or a
    number becomes the field's own node, and any other word is read
    through `ofWord`. -/
def lift (w : Bool) (a : E) (n : Nat) (r : Nat × List Node) : Nat × List Node :=
  match w, a with
  | true, .arg o => (n, [.input o])
  | true, .num c => (n, [.const c])
  | true, _ => (n + r.2.length, r.2 ++ [.ofWord r.1])
  | false, _ => r

/-- An expression as nodes, the first of them node `n`, under `d` bindings
    whose nodes are `ctx`: the node that is its value, and the nodes. -/
def comp : E → Trie Nat → Nat → Nat → Nat × List Node
  | .var k, ctx, _, n =>
    match ctx.get k with
    | some i => (i, [])
    | none => (n, [.num 0])
  | .arg o, _, _, n => (n, [.word o])
  | .num c, _, _, n => (n, [.num c])
  | .op1 o a, ctx, d, n =>
    let ra := comp a ctx d n
    (n + ra.2.length, ra.2 ++ [.op o [ra.1]])
  | .op2 o a b, ctx, d, n =>
    let ra := comp a ctx d n
    let rb := comp b ctx d (n + ra.2.length)
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.op o [ra.1, rb.1]]))
  | .op3 o a b c, ctx, d, n =>
    let ra := comp a ctx d n
    let rb := comp b ctx d (n + ra.2.length)
    let rc := comp c ctx d (n + ra.2.length + rb.2.length)
    (n + ra.2.length + rb.2.length + rc.2.length, ra.2 ++ (rb.2 ++ (rc.2 ++ [.op o [ra.1, rb.1, rc.1]])))
  | .fadd wa wb a b, ctx, d, n =>
    let ra := lift wa a n (comp a ctx d n)
    let rb := lift wb b (n + ra.2.length) (comp b ctx d (n + ra.2.length))
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.add ra.1 rb.1]))
  | .fmul wa wb a b, ctx, d, n =>
    let ra := lift wa a n (comp a ctx d n)
    let rb := lift wb b (n + ra.2.length) (comp b ctx d (n + ra.2.length))
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.mul ra.1 rb.1]))
  | .fneg wa a, ctx, d, n =>
    let ra := lift wa a n (comp a ctx d n)
    (n + ra.2.length, ra.2 ++ [.neg ra.1])
  | .ite c x y, ctx, d, n =>
    let rc := comp c ctx d n
    let rx := comp x ctx d (n + rc.2.length)
    let ry := comp y ctx d (n + rc.2.length + rx.2.length)
    (n + rc.2.length + rx.2.length + ry.2.length, rc.2 ++ (rx.2 ++ (ry.2 ++ [.ite rc.1 rx.1 ry.1])))

def compOuts : List E → Trie Nat → Nat → Nat → List Nat × List Node
  | [], _, _, _ => ([], [])
  | e :: es, ctx, d, n =>
    let r := comp e ctx d n
    let rs := compOuts es ctx d (n + r.2.length)
    (r.1 :: rs.1, r.2 ++ rs.2)

/-- A body as nodes: the nodes, those it returns, and those it requires to
    be nonzero, each with the data to revert with, the first asked first. -/
structure Flat where
  nodes : List Node
  outs : List Nat
  requires : List (Nat × List Nat)

def Prog.comp : Prog → Trie Nat → Nat → Nat → Flat
  | .ret outs, ctx, d, n =>
    let r := compOuts outs ctx d n
    ⟨r.2, r.1, []⟩
  | .let_ a b, ctx, d, n =>
    let ra := Adder.comp a ctx d n
    let rb := b.comp (ctx.put (d + 1) d ra.1) (d + 1) (n + ra.2.length)
    ⟨ra.2 ++ rb.nodes, rb.outs, rb.requires⟩
  | .req c data b, ctx, d, n =>
    let rc := Adder.comp c ctx d n
    let rb := b.comp ctx d (n + rc.2.length)
    ⟨rc.2 ++ rb.nodes, rb.outs, (rc.1, data) :: rb.requires⟩

/-! ### Nodes that read only earlier nodes -/

def belowB (k : Nat) : List Nat → Bool
  | [] => true
  | x :: l => decide (x < k) && belowB k l

theorem belowB_sound {k : Nat} : ∀ (l : List Nat), belowB k l = true → allBelow k l
  | [], _ => trivial
  | x :: l, h => by
      simp only [belowB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, belowB_sound l h.2⟩

/-- Node `n`, at position `k`, reads only nodes before it. Only the nodes
    `comp` writes pass. -/
def readsB (k : Nat) : Node → Bool
  | .input _ => true
  | .const _ => true
  | .word _ => true
  | .num _ => true
  | .add x y => decide (x < k) && decide (y < k)
  | .mul x y => decide (x < k) && decide (y < k)
  | .neg x => decide (x < k)
  | .ofWord x => decide (x < k)
  | .ite c x y => decide (c < k) && decide (x < k) && decide (y < k)
  | .op _ args => belowB k args
  | _ => false

/-- Every node of the list, the first being node `k`, reads only earlier ones. -/
def inOrder : Nat → List Node → Bool
  | _, [] => true
  | k, n :: ns => readsB k n && inOrder (k + 1) ns

theorem inOrder_at : ∀ (ns : List Node) (k i : Nat) (n : Node),
    inOrder k ns = true → nodeAt ns i = some n → readsB (k + i) n = true
  | [], _, _, _, _, h => by simp [nodeAt] at h
  | m :: _, k, 0, n, hs, h => by
      simp only [inOrder, Bool.and_eq_true] at hs
      have : m = n := by simpa [nodeAt] using h
      rw [← this]
      exact hs.1
  | _ :: ns, k, i + 1, n, hs, h => by
      simp only [inOrder, Bool.and_eq_true] at hs
      have h' : nodeAt ns i = some n := by simpa [nodeAt] using h
      have := inOrder_at ns (k + 1) i n hs.2 h'
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact this

theorem nodeAt_append : ∀ (xs : List Node) (n : Node) (ys : List Node), nodeAt (xs ++ n :: ys) xs.length = some n
  | [], _, _ => rfl
  | _ :: xs, n, ys => by simpa [nodeAt] using nodeAt_append xs n ys

/-- A node of `G` after `pre` and `mid`: it is there, it reads only earlier
    nodes, and it is a node of `G`. -/
theorem node_at {G pre mid rest : List Node} {n : Node} (hs : inOrder 0 G = true)
    (hG : G = pre ++ (mid ++ n :: rest)) :
    nodeAt G (pre.length + mid.length) = some n ∧ readsB (pre.length + mid.length) n = true ∧
      pre.length + mid.length < G.length := by
  have hat : nodeAt G (pre.length + mid.length) = some n := by
    rw [hG, ← List.append_assoc, ← List.length_append]
    exact nodeAt_append _ _ _
  refine ⟨hat, ?_, ?_⟩
  · have := inOrder_at G 0 _ n hs hat
    rwa [Nat.zero_add] at this
  · rw [hG]
    simp only [List.length_append, List.length_cons]
    omega

/-- The same after two runs of nodes. -/
theorem node_at2 {G pre m1 m2 rest : List Node} {n : Node} (hs : inOrder 0 G = true)
    (hG : G = pre ++ (m1 ++ (m2 ++ n :: rest))) :
    nodeAt G (pre.length + m1.length + m2.length) = some n ∧
      readsB (pre.length + m1.length + m2.length) n = true ∧ pre.length + m1.length + m2.length < G.length := by
  have := node_at (pre := pre) (mid := m1 ++ m2) hs (by rw [List.append_assoc]; exact hG)
  rwa [List.length_append, ← Nat.add_assoc] at this

/-- The same after three. -/
theorem node_at3 {G pre m1 m2 m3 rest : List Node} {n : Node} (hs : inOrder 0 G = true)
    (hG : G = pre ++ (m1 ++ (m2 ++ (m3 ++ n :: rest)))) :
    nodeAt G (pre.length + m1.length + m2.length + m3.length) = some n ∧
      readsB (pre.length + m1.length + m2.length + m3.length) n = true ∧
      pre.length + m1.length + m2.length + m3.length < G.length := by
  have := node_at2 (pre := pre) (m1 := m1 ++ m2) (m2 := m3) hs (by rw [List.append_assoc]; exact hG)
  rwa [List.length_append, ← Nat.add_assoc] at this

/-! ### The nodes compute the expression -/

section
variable {cd : Calldata} {L : Loops} {env : Env} {G : List Node}

/-- What a binding's node is to its value: one of `G`, with that value. -/
abbrev Bound (cd : Calldata) (L : Loops) (env : Env) (G : List Node) (v i : Nat) : Prop :=
  i < G.length ∧ den cd L env G i = v

def tied (R : Nat → Nat → Prop) : Option Nat → Option Nat → Prop
  | some v, some i => R v i
  | none, none => True
  | _, _ => False

/-- The values of the bindings and their nodes: bound at the same numbers,
    each node to its value. -/
def Tied (R : Nat → Nat → Prop) (cv ci : Trie Nat) : Prop :=
  ∀ k, tied R (cv.get k) (ci.get k)

theorem Tied.nil (R : Nat → Nat → Prop) : Tied R .nil .nil := fun _ => trivial

theorem Tied.put {R : Nat → Nat → Prop} {cv ci : Trie Nat} (h : Tied R cv ci) (d : Nat) {v i : Nat}
    (hr : R v i) : Tied R (cv.put (d + 1) d v) (ci.put (d + 1) d i) := by
  intro k
  by_cases hk : k = d
  · subst hk
    rw [Trie.get_put_same v _ _ _ (Nat.lt_succ_self _), Trie.get_put_same i _ _ _ (Nat.lt_succ_self _)]
    exact hr
  · rw [Trie.get_put_other v _ _ _ _ hk, Trie.get_put_other i _ _ _ _ hk]
    exact h k

/-- The operand of a field operation: its node, read as a field element, is
    the operand's residue. `ih` is what `comp_ok` says of the operand. -/
theorem lift_ok (hs : inOrder 0 G = true) (a : E) (cv ci : Trie Nat) (d : Nat)
    (ih : ∀ (pre rest : List Node), G = pre ++ ((comp a ci d pre.length).2 ++ rest) →
      (comp a ci d pre.length).1 < G.length ∧ den cd L env G (comp a ci d pre.length).1 = a.den cd cv d)
    (w : Bool) (pre rest : List Node)
    (hG : G = pre ++ ((lift w a pre.length (comp a ci d pre.length)).2 ++ rest)) :
    (lift w a pre.length (comp a ci d pre.length)).1 < G.length ∧
      den cd L env G (lift w a pre.length (comp a ci d pre.length)).1 % P = a.den cd cv d % P := by
  cases w with
  | false =>
    have e : lift false a pre.length (comp a ci d pre.length) = comp a ci d pre.length := by cases a <;> rfl
    rw [e] at hG ⊢
    obtain ⟨l, v⟩ := ih pre rest hG
    exact ⟨l, by rw [v]⟩
  | true =>
    -- Any word but an argument or a number: read through `ofWord`.
    have wrap : lift true a pre.length (comp a ci d pre.length) =
        (pre.length + (comp a ci d pre.length).2.length,
          (comp a ci d pre.length).2 ++ [.ofWord (comp a ci d pre.length).1]) →
        (lift true a pre.length (comp a ci d pre.length)).1 < G.length ∧
          den cd L env G (lift true a pre.length (comp a ci d pre.length)).1 % P = a.den cd cv d % P := by
      intro e
      rw [e] at hG ⊢
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hG
      obtain ⟨_, v⟩ := ih pre _ hG
      obtain ⟨hat, hr, hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr
      refine ⟨hlt, ?_⟩
      rw [den_ofWord cd L env G hat hr, v, Nat.mod_mod]
    cases a <;> first | exact wrap rfl | skip
    · simp only [lift, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, by rw [den_input cd L env G hat]; simp [E.den]⟩
    · simp only [lift, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, by rw [den_const cd L env G hat]; simp [E.den]⟩

/-- COMPILE. Where the nodes of an expression are part of `G`, and each
    binding's node has its value, the node the expression ends in has the
    expression's. -/
theorem comp_ok (hs : inOrder 0 G = true) :
    ∀ (e : E) (cv ci : Trie Nat) (d : Nat), Tied (Bound cd L env G) cv ci →
      ∀ (pre rest : List Node), G = pre ++ ((comp e ci d pre.length).2 ++ rest) →
        (comp e ci d pre.length).1 < G.length ∧ den cd L env G (comp e ci d pre.length).1 = e.den cd cv d
  | .var k, cv, ci, d, ht, pre, rest, hG => by
      have hk := ht k
      simp only [comp, E.den] at hG ⊢
      cases hv : cv.get k <;> cases hi : ci.get k <;> simp only [hv, hi, tied] at hk hG ⊢
      · obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
        simp only [List.length_nil, Nat.add_zero] at hat hlt
        exact ⟨hlt, den_num cd L env G hat⟩
      · exact hk
  | .arg o, cv, ci, d, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, den_word cd L env G hat⟩
  | .num c, cv, ci, d, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, den_num cd L env G hat⟩
  | .op1 o a, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs a cv ci d ht pre _ hG
      obtain ⟨hat, hr, hlt⟩ := node_at hs hG
      refine ⟨hlt, ?_⟩
      rw [den_op cd L env G hat (belowB_sound _ hr)]
      simp only [List.map, E.den, va, un_eval]
  | .op2 o a b, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs a cv ci d ht pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs b cv ci d ht (pre ++ (comp a ci d pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr, hlt⟩ := node_at2 hs hG
      refine ⟨hlt, ?_⟩
      rw [den_op cd L env G hat (belowB_sound _ hr)]
      simp only [List.map, E.den, va, vb, bin_eval]
  | .op3 o a b c, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs a cv ci d ht pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs b cv ci d ht (pre ++ (comp a ci d pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨_, vc⟩ := comp_ok hs c cv ci d ht
        (pre ++ ((comp a ci d pre.length).2 ++ (comp b ci d (pre.length + (comp a ci d pre.length).2.length)).2)) _
        (by rw [List.length_append, List.length_append, ← Nat.add_assoc]; simp only [List.append_assoc]; exact hG)
      rw [List.length_append, List.length_append, ← Nat.add_assoc] at vc
      obtain ⟨hat, hr, hlt⟩ := node_at3 hs hG
      refine ⟨hlt, ?_⟩
      rw [den_op cd L env G hat (belowB_sound _ hr)]
      simp only [List.map, E.den, va, vb, vc, ter_eval]
  | .fadd wa wb a b, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := lift_ok hs a cv ci d (comp_ok hs a cv ci d ht) wa pre _ hG
      obtain ⟨_, vb⟩ := lift_ok hs b cv ci d (comp_ok hs b cv ci d ht) wb
        (pre ++ (lift wa a pre.length (comp a ci d pre.length)).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr, hlt⟩ := node_at2 hs hG
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hr
      refine ⟨hlt, ?_⟩
      rw [den_add cd L env G hat hr.1 hr.2]
      simp only [E.den, Adder.fadd]
      rw [Nat.add_mod, va, vb, ← Nat.add_mod]
  | .fmul wa wb a b, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := lift_ok hs a cv ci d (comp_ok hs a cv ci d ht) wa pre _ hG
      obtain ⟨_, vb⟩ := lift_ok hs b cv ci d (comp_ok hs b cv ci d ht) wb
        (pre ++ (lift wa a pre.length (comp a ci d pre.length)).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr, hlt⟩ := node_at2 hs hG
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hr
      refine ⟨hlt, ?_⟩
      rw [den_mul cd L env G hat hr.1 hr.2]
      simp only [E.den, Adder.fmul]
      rw [Nat.mul_mod, va, vb, ← Nat.mul_mod]
  | .fneg wa a, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := lift_ok hs a cv ci d (comp_ok hs a cv ci d ht) wa pre _ hG
      obtain ⟨hat, hr, hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr
      refine ⟨hlt, ?_⟩
      rw [den_neg cd L env G hat hr, va]
      simp only [E.den, Adder.fneg]
  | .ite c x y, cv, ci, d, ht, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs c cv ci d ht pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs x cv ci d ht (pre ++ (comp c ci d pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨_, vc⟩ := comp_ok hs y cv ci d ht
        (pre ++ ((comp c ci d pre.length).2 ++ (comp x ci d (pre.length + (comp c ci d pre.length).2.length)).2)) _
        (by rw [List.length_append, List.length_append, ← Nat.add_assoc]; simp only [List.append_assoc]; exact hG)
      rw [List.length_append, List.length_append, ← Nat.add_assoc] at vc
      obtain ⟨hat, hr, hlt⟩ := node_at3 hs hG
      refine ⟨hlt, ?_⟩
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [den_ite cd L env G hat hr.1.1 hr.1.2 hr.2]
      simp only [E.den, va, vb, vc, choose]

theorem compOuts_ok (hs : inOrder 0 G = true) {cv ci : Trie Nat} (d : Nat) (ht : Tied (Bound cd L env G) cv ci) :
    ∀ (es : List E) (pre rest : List Node), G = pre ++ ((compOuts es ci d pre.length).2 ++ rest) →
      (compOuts es ci d pre.length).1.map (den cd L env G) = denOuts cd es cv d
  | [], _, _, _ => rfl
  | e :: es, pre, rest, hG => by
      simp only [compOuts, List.append_assoc] at hG ⊢
      obtain ⟨_, v⟩ := comp_ok hs e cv ci d ht pre _ hG
      have hrest := compOuts_ok hs d ht es (pre ++ (comp e ci d pre.length).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hrest
      simp only [List.map, denOuts, v, hrest]

theorem Prog.comp_ok (hs : inOrder 0 G = true) :
    ∀ (p : Prog) (cv ci : Trie Nat) (d : Nat), Tied (Bound cd L env G) cv ci →
      ∀ (pre rest : List Node), G = pre ++ ((p.comp ci d pre.length).nodes ++ rest) →
        (p.comp ci d pre.length).outs.map (Adder.den cd L env G) = p.den cd cv d
  | .ret outs, cv, ci, d, ht, pre, rest, hG => by
      simp only [Prog.comp, Prog.den] at hG ⊢
      exact compOuts_ok hs d ht outs pre rest hG
  | .let_ a b, cv, ci, d, ht, pre, rest, hG => by
      simp only [Prog.comp, Prog.den, List.append_assoc] at hG ⊢
      obtain ⟨la, va⟩ := Adder.comp_ok hs a cv ci d ht pre _ hG
      have hb := Prog.comp_ok hs b _ _ (d + 1) (ht.put d (v := a.den cd cv d) ⟨la, va⟩)
        (pre ++ (Adder.comp a ci d pre.length).2) rest (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hb
      exact hb
  | .req c data b, cv, ci, d, ht, pre, rest, hG => by
      simp only [Prog.comp, Prog.den, List.append_assoc] at hG ⊢
      have hb := Prog.comp_ok hs b cv ci d ht (pre ++ (Adder.comp c ci d pre.length).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hb
      exact hb

/-- The same for what a call does: the requirements are asked in the order
    the body asks them. -/
theorem Prog.out_ok (hs : inOrder 0 G = true) :
    ∀ (p : Prog) (cv ci : Trie Nat) (d : Nat), Tied (Bound cd L env G) cv ci →
      ∀ (pre rest : List Node), G = pre ++ ((p.comp ci d pre.length).nodes ++ rest) →
        outcomeOf cd L env G (p.comp ci d pre.length).outs (p.comp ci d pre.length).requires = p.out cd cv d
  | .ret outs, cv, ci, d, ht, pre, rest, hG => by
      simp only [Prog.comp, Prog.out] at hG ⊢
      rw [outcomeOf, compOuts_ok hs d ht outs pre rest hG]
  | .let_ a b, cv, ci, d, ht, pre, rest, hG => by
      simp only [Prog.comp, Prog.out, List.append_assoc] at hG ⊢
      obtain ⟨la, va⟩ := Adder.comp_ok hs a cv ci d ht pre _ hG
      have hb := Prog.out_ok hs b _ _ (d + 1) (ht.put d (v := a.den cd cv d) ⟨la, va⟩)
        (pre ++ (Adder.comp a ci d pre.length).2) rest (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hb
      exact hb
  | .req c data b, cv, ci, d, ht, pre, rest, hG => by
      simp only [Prog.comp, Prog.out, List.append_assoc] at hG ⊢
      obtain ⟨_, vc⟩ := Adder.comp_ok hs c cv ci d ht pre _ hG
      have hb := Prog.out_ok hs b cv ci d ht (pre ++ (Adder.comp c ci d pre.length).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hb
      simp only [outcomeOf, vc, hb, Outcome.require]

end

/-! ### The kernel of a function -/

/-- A kernel that is these nodes, with these outputs and requirements. -/
def kernelOf (f : Flat) : K (List V) := fun s =>
  (f.outs.map V.mk,
    { s with rev := f.nodes.reverse ++ s.rev, count := s.count + f.nodes.length,
             requires := f.requires.reverse ++ s.requires })

theorem compile_kernelOf (f : Flat) : compile (kernelOf f) = ⟨f.nodes, f.outs, [], f.requires⟩ := by
  simp [compile, kernelOf, List.map_map, Function.comp_def]

/-- The kernel a function's body compiles to. -/
def Prog.kernel (p : Prog) : K (List V) := kernelOf (p.comp .nil 0 0)

/-- PLAIN. The kernel of a function's body computes the body: what its
    theorem about bytecode says of the kernel, it says of the function. -/
theorem denote_plain (cd : Calldata) (p : Prog) (hs : inOrder 0 (p.comp .nil 0 0).nodes = true) :
    denote p.kernel cd = p.den cd .nil 0 := by
  unfold denote Prog.kernel
  rw [compile_kernelOf]
  exact Prog.comp_ok (G := (p.comp .nil 0 0).nodes) hs p .nil .nil 0 (Tied.nil _) [] [] (by simp)

/-- The same for a body that may revert: a call of its kernel does what a
    call of the body does. -/
theorem outcome_plain (cd : Calldata) (p : Prog) (hs : inOrder 0 (p.comp .nil 0 0).nodes = true) :
    outcome p.kernel cd = p.out cd .nil 0 := by
  unfold outcome Prog.kernel
  rw [compile_kernelOf]
  exact Prog.out_ok (G := (p.comp .nil 0 0).nodes) hs p .nil .nil 0 (Tied.nil _) [] [] (by simp)

end Adder

/-- info: 'Adder.denote_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.denote_plain

/-- info: 'Adder.outcome_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.outcome_plain
