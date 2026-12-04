/-
A kernel written as an ordinary Lean function, on its way to a node list.

`Read.lean` reads the function as a body (`Prog`): bindings of expressions
(`E`), requirements and loops, then what it returns. A variable is the
number of the binding that bound it, counted from the first. The body's
meaning (`den`, `out`) keeps what the variables are in a trie, so that
reading one costs the same however long ago it was bound, and is the
function again by unfolding alone: a loop is `iterate` there as it is in the
function, on a state that is the function's tuple (`Tup`). `comp` writes the
body as nodes, and `denote_plain` and `outcome_plain` say the kernel of
those nodes computes the body. That is proved once, here, for every body
that passes a check Lean's kernel computes for each function (`checked`).

A loop of the kernel language keeps its state as residues and its body sees
nothing else, where `iterate` runs any step on any state. `turns_ok` joins
them, and the check says when: the state starts as field elements and each
step leaves field elements, and what the step reads from outside the loop,
which is carried in the kernel's state as a residue, it reads only as an
operand of field arithmetic.

Nothing here is read to understand a final theorem: it states the function,
and `Plain.lean` is what the function is written with.
-/
import Adder.Build
import Adder.Plain
import Adder.Sound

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

theorem nth_mod_getD : ∀ (l : List Nat) (i : Nat), nth (l.map (· % μ)) i % μ = l.getD i 0 % μ
  | [], _ => rfl
  | _ :: _, 0 => by simp [nth]
  | _ :: l, i + 1 => by simpa [nth] using nth_mod_getD l i

/-- `Mod.entry` is what the `pick` node `Build` writes for a table leaves. -/
theorem entry_eval (table : List Nat) (r : Nat) :
    nth (0 :: table.map (· % μ)) (Nat.land r (maskFor table.length)) % μ = Mod.entry μ table r := by
  unfold Mod.entry
  generalize Nat.land r (maskFor table.length) = x
  cases x with
  | zero => rfl
  | succ i => exact nth_mod_getD table i

/-! ### Lists by position -/

theorem nth_ge : ∀ (l : List Nat) (i : Nat), l.length ≤ i → nth l i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: l, i + 1, h => nth_ge l i (by simpa using h)

theorem nth_append_right : ∀ (l r : List Nat) (i : Nat), nth (l ++ r) (l.length + i) = nth r i
  | [], _, _ => by simp
  | _ :: l, r, i => by
      rw [List.cons_append, List.length_cons, show l.length + 1 + i = l.length + i + 1 by omega]
      exact nth_append_right l r i

theorem nth_mod (l : List Nat) : ∀ (i : Nat), nth (l.map (· % μ)) i = nth l i % μ := by
  induction l with
  | nil => intro _; rfl
  | cons a l ih => intro i; cases i with
    | zero => rfl
    | succ i => exact ih i

theorem nth_range' : ∀ (n lo j : Nat), j < n → nth (List.range' lo n) j = lo + j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, lo, j + 1, h => by
      rw [List.range'_succ, nth, nth_range' n (lo + 1) j (by omega)]
      omega

/-- A list is what a function is on a run of positions, where its entries are. -/
theorem map_range' (g : Nat → Nat) : ∀ (l : List Nat) (lo : Nat),
    (∀ j, j < l.length → g (lo + j) = nth l j) → (List.range' lo l.length).map g = l
  | [], _, _ => rfl
  | a :: l, lo, h => by
      have h0 : g lo = a := h 0 (by simp)
      have ih := map_range' g l (lo + 1) fun j hj => by
        have := h (j + 1) (by simpa using hj)
        rwa [show lo + (j + 1) = lo + 1 + j by omega] at this
      rw [List.length_cons, List.range'_succ, List.map_cons, ih, h0]

theorem nodeAt_append : ∀ (xs : List Node) (n : Node) (ys : List Node), nodeAt (xs ++ n :: ys) xs.length = some n
  | [], _, _ => rfl
  | _ :: xs, n, ys => by simpa [nodeAt] using nodeAt_append xs n ys

theorem nodeAt_within : ∀ (g : List Node) (i : Nat) (n : Node), nodeAt g i = some n → i < g.length
  | [], _, _, h => by simp [nodeAt] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: g, i + 1, n, h => by
      have := nodeAt_within g i n (by simpa [nodeAt] using h)
      simpa using this

/-- The nodes of a run written by position, after `A`. -/
theorem block_at (f : Nat → Node) : ∀ (K lo : Nat) (A C : List Node) (j : Nat), j < K →
    nodeAt (A ++ ((List.range' lo K).map f ++ C)) (A.length + j) = some (f (lo + j))
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, lo, A, C, 0, _ => by
      rw [List.range'_succ, List.map_cons, List.cons_append]
      exact nodeAt_append A (f lo) _
  | K + 1, lo, A, C, j + 1, h => by
      have := block_at f K (lo + 1) (A ++ [f lo]) C j (by omega)
      rw [List.range'_succ, List.map_cons, List.cons_append]
      rw [List.append_assoc, List.length_append, List.length_singleton] at this
      rwa [show A.length + (j + 1) = A.length + 1 + j by omega, show lo + (j + 1) = lo + 1 + j by omega]

theorem bodyAt_append : ∀ (xs : List Body) (b : Body) (ys : List Body), bodyAt (xs ++ b :: ys) xs.length = some b
  | [], _, _ => rfl
  | _ :: xs, b, ys => by simpa [bodyAt] using bodyAt_append xs b ys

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

/-- A run of values stored from position `d` on. -/
def puts (t : Trie Nat) : Nat → List Nat → Trie Nat
  | _, [] => t
  | d, v :: vs => puts (t.put (d + 1) d v) (d + 1) vs

theorem get_puts : ∀ (vs : List Nat) (t : Trie Nat) (d j : Nat),
    (puts t d vs).get j = if d ≤ j ∧ j < d + vs.length then some (nth vs (j - d)) else t.get j
  | [], t, d, j => by rw [if_neg fun h => by simp only [List.length_nil] at h; omega]; rfl
  | v :: vs, t, d, j => by
      rw [puts, get_puts vs _ (d + 1) j, List.length_cons]
      by_cases hj : j = d
      · subst hj
        rw [if_neg fun h => by omega, Trie.get_put_same v _ _ _ (Nat.lt_succ_self _),
          if_pos ⟨Nat.le_refl _, by omega⟩, Nat.sub_self]
        rfl
      · rw [Trie.get_put_other v _ _ _ _ hj]
        -- `omega` is kept away from a conjunction denied: that takes choice.
        by_cases h1 : d + 1 ≤ j
        · by_cases h2 : j < d + 1 + vs.length
          · rw [if_pos ⟨h1, h2⟩, if_pos ⟨by omega, by omega⟩, show j - d = j - (d + 1) + 1 by omega]
            rfl
          · rw [if_neg fun h => h2 h.2, if_neg fun h => by omega]
        · rw [if_neg fun h => h1 h.1, if_neg fun h => by omega]

/-! ### Expressions and bodies -/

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
  /-- A word read as a field element. -/
  | felt (a : E)
  /-- The entry of a table for the turn a loop's body is in. -/
  | pick (table : List Nat)
  | ite (c x y : E)

/-- A function's body: bindings, requirements and loops, then the values it
    returns. A requirement reverts with `data` where `c` is zero. A loop
    runs as many turns as the word `count` says, from the state `init`. Its `body` is a body of its own, which returns
    the next state: there the state is variables 0 up to `init.length` and
    the values of `carried`, taken from outside, the variables after them.
    The state the loop ends in is bound for `rest`. -/
inductive Prog where
  | ret (outs : List E)
  | let_ (a : E) (b : Prog)
  | req (c : E) (data : List Nat) (b : Prog)
  | loop (count : E) (init carried : List E) (body rest : Prog)

/-- What an expression is, where the variables' values are `ctx` and, in a
    loop's body, `r` turns are left. A variable no binding names is 0. -/
def E.den (μ : Nat) (cd : Calldata) : E → Trie Nat → Nat → Nat
  | .var n, ctx, _ =>
    match ctx.get n with
    | some v => v
    | none => 0
  | .arg o, _, _ => cd o
  | .num c, _, _ => c
  | .op1 o a, ctx, r => un o (a.den μ cd ctx r)
  | .op2 o a b, ctx, r => bin o (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .op3 o a b c, ctx, r => ter o (a.den μ cd ctx r) (b.den μ cd ctx r) (c.den μ cd ctx r)
  | .fadd _ _ a b, ctx, r => Mod.add μ (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .fmul _ _ a b, ctx, r => Mod.mul μ (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .fneg _ a, ctx, r => Mod.neg μ (a.den μ cd ctx r)
  | .felt a, ctx, r => Mod.of μ (a.den μ cd ctx r)
  | .pick table, _, r => Mod.entry μ table r
  | .ite c x y, ctx, r => choose (c.den μ cd ctx r) (x.den μ cd ctx r) (y.den μ cd ctx r)

def denOuts (μ : Nat) (cd : Calldata) : List E → Trie Nat → Nat → List Nat
  | [], _, _ => []
  | e :: es, ctx, r => e.den μ cd ctx r :: denOuts μ cd es ctx r

/-- A loop's state as the function has it: a number, or a tuple of them. -/
def Tup : Nat → Type
  | 0 => Unit
  | 1 => Nat
  | k + 2 => Nat × Tup (k + 1)

def tup : (k : Nat) → List Nat → Tup k
  | 0, _ => ()
  | 1, l => nth l 0
  | k + 2, l => (nth l 0, tup (k + 1) (l.drop 1))

def untup : (k : Nat) → Tup k → List Nat
  | 0, _ => []
  | 1, a => [a]
  | k + 2, s => s.1 :: untup (k + 1) s.2

/-- The state a loop ends in after `n` turns from `start`. `step` is what a
    turn returns from the variables of the body and the turns left; `κ` is
    what the body carries. -/
def loopEnd (k n : Nat) (start κ : List Nat) (step : Trie Nat → Nat → List Nat) : List Nat :=
  untup k (iterate n (tup k start) fun t s => tup k (step (puts .nil 0 (untup k s ++ κ)) t))

/-- What a body returns where no requirement fails; `d` bindings are around it. -/
def Prog.den (μ : Nat) (cd : Calldata) : Prog → Trie Nat → Nat → Nat → List Nat
  | .ret outs, ctx, _, r => denOuts μ cd outs ctx r
  | .let_ a b, ctx, d, r => b.den μ cd (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .req _ _ b, ctx, d, r => b.den μ cd ctx d r
  | .loop count init carried body rest, ctx, d, r =>
    rest.den μ cd (puts ctx d (loopEnd init.length (count.den μ cd ctx r) (denOuts μ cd init ctx r) (denOuts μ cd carried ctx r)
      fun c t => body.den μ cd c (init.length + carried.length) t)) (d + init.length) r

/-- What a call of a body does. -/
def Prog.out (μ : Nat) (cd : Calldata) : Prog → Trie Nat → Nat → Nat → Outcome
  | .ret outs, ctx, _, r => .returns (denOuts μ cd outs ctx r)
  | .let_ a b, ctx, d, r => b.out μ cd (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .req c data b, ctx, d, r => .require (c.den μ cd ctx r) data (b.out μ cd ctx d r)
  | .loop count init carried body rest, ctx, d, r =>
    rest.out μ cd (puts ctx d (loopEnd init.length (count.den μ cd ctx r) (denOuts μ cd init ctx r) (denOuts μ cd carried ctx r)
      fun c t => body.den μ cd c (init.length + carried.length) t)) (d + init.length) r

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

/-- An expression as nodes, the first of them node `n`, where the
    variables' nodes are `ctx`: the node that is its value, and the nodes.
    `sz` is the parameter of a loop's body that holds the turns left. -/
def comp (μ : Nat) : E → Trie Nat → Nat → Nat → Nat × List Node
  | .var k, ctx, _, n =>
    match ctx.get k with
    | some i => (i, [])
    | none => (n, [.num 0])
  | .arg o, _, _, n => (n, [.word o])
  | .num c, _, _, n => (n, [.num c])
  | .op1 o a, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    (n + ra.2.length, ra.2 ++ [.op o [ra.1]])
  | .op2 o a b, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    let rb := comp μ b ctx sz (n + ra.2.length)
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.op o [ra.1, rb.1]]))
  | .op3 o a b c, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    let rb := comp μ b ctx sz (n + ra.2.length)
    let rc := comp μ c ctx sz (n + ra.2.length + rb.2.length)
    (n + ra.2.length + rb.2.length + rc.2.length, ra.2 ++ (rb.2 ++ (rc.2 ++ [.op o [ra.1, rb.1, rc.1]])))
  | .fadd wa wb a b, ctx, sz, n =>
    let ra := lift wa a n (comp μ a ctx sz n)
    let rb := lift wb b (n + ra.2.length) (comp μ b ctx sz (n + ra.2.length))
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.add ra.1 rb.1]))
  | .fmul wa wb a b, ctx, sz, n =>
    let ra := lift wa a n (comp μ a ctx sz n)
    let rb := lift wb b (n + ra.2.length) (comp μ b ctx sz (n + ra.2.length))
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.mul ra.1 rb.1]))
  | .fneg wa a, ctx, sz, n =>
    let ra := lift wa a n (comp μ a ctx sz n)
    (n + ra.2.length, ra.2 ++ [.neg ra.1])
  | .felt a, ctx, sz, n => lift true a n (comp μ a ctx sz n)
  | .pick table, _, sz, n => (n, [.pick (0 :: table.map (· % μ)) (maskFor table.length) sz])
  | .ite c x y, ctx, sz, n =>
    let rc := comp μ c ctx sz n
    let rx := comp μ x ctx sz (n + rc.2.length)
    let ry := comp μ y ctx sz (n + rc.2.length + rx.2.length)
    (n + rc.2.length + rx.2.length + ry.2.length, rc.2 ++ (rx.2 ++ (ry.2 ++ [.ite rc.1 rx.1 ry.1])))

/-- Expressions as nodes, one after another: each as it is, or with `w`
    each read as a field element. -/
def compOuts (μ : Nat) (w : Bool) : List E → Trie Nat → Nat → Nat → List Nat × List Node
  | [], _, _, _ => ([], [])
  | e :: es, ctx, sz, n =>
    let r := lift w e n (comp μ e ctx sz n)
    let rs := compOuts μ w es ctx sz (n + r.2.length)
    (r.1 :: rs.1, r.2 ++ rs.2)

/-- A body as nodes: the nodes, those it returns, those it requires to be
    nonzero, each with the data to revert with, the first asked first, and
    the bodies of its loops. -/
structure Flat where
  nodes : List Node
  outs : List Nat
  requires : List (Nat × List Nat)
  bodies : List Body

/-- `d` bindings are around the body, its first node is node `n`, and `nb`
    loops come before it. A loop's nodes are what it carries, the state it
    starts from, then a node for each component of the state it ends in;
    before them all, its count. -/
def Prog.comp (μ : Nat) : Prog → Trie Nat → Nat → Nat → Nat → Nat → Flat
  | .ret outs, ctx, _, sz, n, _ =>
    let r := compOuts μ false outs ctx sz n
    ⟨r.2, r.1, [], []⟩
  | .let_ a b, ctx, d, sz, n, nb =>
    let ra := Adder.comp μ a ctx sz n
    let rb := b.comp μ (ctx.put (d + 1) d ra.1) (d + 1) sz (n + ra.2.length) nb
    ⟨ra.2 ++ rb.nodes, rb.outs, rb.requires, rb.bodies⟩
  | .req c data b, ctx, d, sz, n, nb =>
    let rc := Adder.comp μ c ctx sz n
    let rb := b.comp μ ctx d sz (n + rc.2.length) nb
    ⟨rc.2 ++ rb.nodes, rb.outs, (rc.1, data) :: rb.requires, rb.bodies⟩
  | .loop count init carried body rest, ctx, d, sz, n, nb =>
    let k := init.length
    let size := k + carried.length
    let rn := Adder.comp μ count ctx sz n
    let rc := compOuts μ true carried ctx sz (n + rn.2.length)
    let ri := compOuts μ false init ctx sz (n + rn.2.length + rc.2.length)
    let first := n + rn.2.length + rc.2.length + ri.2.length
    let fb := body.comp μ (puts .nil 0 (List.range' 0 size)) size size size 0
    let rb := rest.comp μ (puts ctx d (List.range' first k)) (d + k) sz (first + size) (nb + 1)
    ⟨rn.2 ++ (rc.2 ++ (ri.2 ++ ((List.range' 0 size).map (Node.loop nb rn.1 (ri.1 ++ rc.1)) ++ rb.nodes))), rb.outs,
      rb.requires,
      -- The body's parameters are its first nodes; what it carries stays.
      ⟨(List.range' 0 size).map Node.var ++ fb.nodes, fb.outs ++ List.range' k carried.length⟩ :: rb.bodies⟩

/-! ### The check -/

def belowB (k : Nat) : List Nat → Bool
  | [] => true
  | x :: l => decide (x < k) && belowB k l

theorem belowB_sound {k : Nat} : ∀ (l : List Nat), belowB k l = true → allBelow k l
  | [], _ => trivial
  | x :: l, h => by
      simp only [belowB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, belowB_sound l h.2⟩

/-- A node whose value is a residue, whatever it reads. -/
def residueNode : Node → Bool
  | .input _ | .const _ | .add .. | .mul .. | .neg _ | .ofWord _ | .var _ | .pick .. | .loop .. => true
  | _ => false

/-- Each of these nodes of `g` is a residue. -/
def residues (g : List Node) : List Nat → Bool
  | [] => true
  | i :: l =>
    (match nodeAt g i with
      | some n => residueNode n
      | none => false) && residues g l

/-- Node `n` of `g`, at position `k`, reads only nodes before it, and a loop
    starts from residues. Only the nodes `comp` writes pass. -/
def readsB (g : List Node) (k : Nat) : Node → Bool
  | .input _ => true
  | .const _ => true
  | .word _ => true
  | .num _ => true
  | .var _ => true
  | .pick .. => true
  | .add x y => decide (x < k) && decide (y < k)
  | .mul x y => decide (x < k) && decide (y < k)
  | .neg x => decide (x < k)
  | .ofWord x => decide (x < k)
  | .ite c x y => decide (c < k) && decide (x < k) && decide (y < k)
  | .op _ args => belowB k args
  -- One look at where the loop starts from is enough: at its first node.
  | .loop _ count init j => decide (count < k) && belowB k init && (j != 0 || residues g init)
  | _ => false

/-- Every node of the list, the first being node `k` of `g`, passes. -/
def inOrder (g : List Node) : Nat → List Node → Bool
  | _, [] => true
  | k, n :: ns => readsB g k n && inOrder g (k + 1) ns

/-- An operand of field arithmetic: any variable, or what passes as `s` says. -/
def loose (a : E) (s : Bool) : Bool :=
  match a with
  | .var _ => true
  | _ => s

/-- The expression reads a variable from `lo` up to `hi`, which a loop's
    body knows by its residue alone, only as an operand of field arithmetic. -/
def strict (lo hi : Nat) : E → Bool
  | .var k => !(decide (lo ≤ k) && decide (k < hi))
  | .arg _ | .num _ | .pick _ => true
  | .op1 _ a => strict lo hi a
  | .op2 _ a b => strict lo hi a && strict lo hi b
  | .op3 _ a b c => strict lo hi a && strict lo hi b && strict lo hi c
  | .fadd _ _ a b | .fmul _ _ a b => loose a (strict lo hi a) && loose b (strict lo hi b)
  | .fneg _ a | .felt a => loose a (strict lo hi a)
  | .ite c x y => strict lo hi c && strict lo hi x && strict lo hi y

/-- Bindings, then what is returned: what a loop's body may be. -/
def Prog.simple : Prog → Bool
  | .ret _ => true
  | .let_ _ b => b.simple
  | _ => false

/-- The body passes: `strict` everywhere, and for each loop, a state that
    starts and stays as residues and a body that is `simple` and in order. -/
def Prog.ok (μ : Nat) (lo hi : Nat) : Prog → Bool
  | .ret outs => outs.all (strict lo hi)
  | .let_ a b => strict lo hi a && b.ok μ lo hi
  | .req c _ b => strict lo hi c && b.ok μ lo hi
  | .loop count init carried body rest =>
    let k := init.length
    let size := k + carried.length
    let fb := body.comp μ (puts .nil 0 (List.range' 0 size)) size size size 0
    let nodes := (List.range' 0 size).map Node.var ++ fb.nodes
    !init.isEmpty && init.all (strict lo hi) && carried.all (fun e => loose e (strict lo hi e)) && body.simple
      && body.ok μ k size && inOrder nodes 0 nodes && decide (fb.outs.length = k) && residues nodes fb.outs
      && rest.ok μ lo hi && strict lo hi count

/-- What `denote_plain` asks of a function's body, and of its modulus: that
    it is above zero and a word. -/
def Prog.checked (μ : Nat) (p : Prog) : Bool :=
  inOrder (p.comp μ .nil 0 0 0 0).nodes 0 (p.comp μ .nil 0 0 0 0).nodes && p.ok μ 0 0
    && decide (0 < μ) && decide (μ < W)

theorem inOrder_at {g : List Node} : ∀ (ns : List Node) (k i : Nat) (n : Node),
    inOrder g k ns = true → nodeAt ns i = some n → readsB g (k + i) n = true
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

/-- A node of `G` after `pre` and `mid`: it is there, it reads only earlier
    nodes, and it is a node of `G`. -/
theorem node_at {G pre mid rest : List Node} {n : Node} (hs : inOrder G 0 G = true)
    (hG : G = pre ++ (mid ++ n :: rest)) :
    nodeAt G (pre.length + mid.length) = some n ∧ readsB G (pre.length + mid.length) n = true ∧
      pre.length + mid.length < G.length := by
  have hat : nodeAt G (pre.length + mid.length) = some n := by
    rw [hG, ← List.append_assoc, ← List.length_append]
    exact nodeAt_append _ _ _
  refine ⟨hat, ?_, nodeAt_within _ _ _ hat⟩
  have := inOrder_at G 0 _ n hs hat
  rwa [Nat.zero_add] at this

/-- The same after two runs of nodes. -/
theorem node_at2 {G pre m1 m2 rest : List Node} {n : Node} (hs : inOrder G 0 G = true)
    (hG : G = pre ++ (m1 ++ (m2 ++ n :: rest))) :
    nodeAt G (pre.length + m1.length + m2.length) = some n ∧
      readsB G (pre.length + m1.length + m2.length) n = true ∧ pre.length + m1.length + m2.length < G.length := by
  have := node_at (pre := pre) (mid := m1 ++ m2) hs (by rw [List.append_assoc]; exact hG)
  rwa [List.length_append, ← Nat.add_assoc] at this

/-- The same after three. -/
theorem node_at3 {G pre m1 m2 m3 rest : List Node} {n : Node} (hs : inOrder G 0 G = true)
    (hG : G = pre ++ (m1 ++ (m2 ++ (m3 ++ n :: rest)))) :
    nodeAt G (pre.length + m1.length + m2.length + m3.length) = some n ∧
      readsB G (pre.length + m1.length + m2.length + m3.length) n = true ∧
      pre.length + m1.length + m2.length + m3.length < G.length := by
  have := node_at2 (pre := pre) (m1 := m1 ++ m2) (m2 := m3) hs (by rw [List.append_assoc]; exact hG)
  rwa [List.length_append, ← Nat.add_assoc] at this

/-! ### The nodes compute the expression -/

section
variable {μ : Nat} {cd : Calldata} {L : Loops} {env : Env} {G : List Node} {lo hi sz r : Nat}

/-- What a binding's node is to its value. A variable from `lo` up to `hi`
    is known by its residue alone; any other is the node's value. -/
def Bound (μ : Nat) (cd : Calldata) (L : Loops) (env : Env) (G : List Node) (lo hi k v i : Nat) : Prop :=
  i < G.length ∧ den μ cd L env G i % μ = v % μ ∧ (¬(lo ≤ k ∧ k < hi) → den μ cd L env G i = v)

def tied (R : Nat → Nat → Prop) : Option Nat → Option Nat → Prop
  | some v, some i => R v i
  | none, none => True
  | _, _ => False

/-- The values of the bindings and their nodes: bound at the same numbers,
    each node to its value. -/
def Tied (R : Nat → Nat → Nat → Prop) (cv ci : Trie Nat) : Prop :=
  ∀ k, tied (R k) (cv.get k) (ci.get k)

theorem Tied.nil (R : Nat → Nat → Nat → Prop) : Tied R .nil .nil := fun _ => trivial

theorem Tied.put {R : Nat → Nat → Nat → Prop} {cv ci : Trie Nat} (h : Tied R cv ci) (d : Nat) {v i : Nat}
    (hr : R d v i) : Tied R (cv.put (d + 1) d v) (ci.put (d + 1) d i) := by
  intro k
  by_cases hk : k = d
  · subst hk
    rw [Trie.get_put_same v _ _ _ (Nat.lt_succ_self _), Trie.get_put_same i _ _ _ (Nat.lt_succ_self _)]
    exact hr
  · rw [Trie.get_put_other v _ _ _ _ hk, Trie.get_put_other i _ _ _ _ hk]
    exact h k

theorem Tied.puts {R : Nat → Nat → Nat → Prop} {cv ci : Trie Nat} (h : Tied R cv ci) (d : Nat) {vs is : List Nat}
    (hl : is.length = vs.length) (hr : ∀ j, j < vs.length → R (d + j) (nth vs j) (nth is j)) :
    Tied R (puts cv d vs) (puts ci d is) := by
  intro k
  rw [get_puts, get_puts, hl]
  by_cases hk : d ≤ k ∧ k < d + vs.length
  · rw [if_pos hk, if_pos hk]
    have := hr (k - d) (by omega)
    rwa [show d + (k - d) = k by omega] at this
  · rw [if_neg hk, if_neg hk]
    exact h k

/-- A variable's node: there, and its value's residue; its value where the
    variable is not one known by its residue alone. -/
theorem var_ok (hs : inOrder G 0 G = true) {cv ci : Trie Nat} (ht : Tied (Bound μ cd L env G lo hi) cv ci) (k : Nat)
    (pre rest : List Node) (hG : G = pre ++ ((comp μ (.var k) ci sz pre.length).2 ++ rest)) :
    Bound μ cd L env G lo hi k ((E.var k).den μ cd cv r) (comp μ (.var k) ci sz pre.length).1 := by
  have hk := ht k
  simp only [comp, E.den] at hG ⊢
  cases hv : cv.get k <;> cases hi : ci.get k <;> simp only [hv, hi, tied] at hk hG ⊢
  · obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
    simp only [List.length_nil, Nat.add_zero] at hat hlt
    exact ⟨hlt, by rw [den_num μ cd L env G hat], fun _ => den_num μ cd L env G hat⟩
  · exact hk

/-- The operand of a field operation: its node, read as a field element, is
    the operand's residue, and with `w` it is a residue. `ih` is what is
    known of the operand as it is. -/
theorem lift_ok [Modulus μ] (hs : inOrder G 0 G = true) (a : E) (cv ci : Trie Nat)
    (ih : ∀ (pre rest : List Node), G = pre ++ ((comp μ a ci sz pre.length).2 ++ rest) →
      (comp μ a ci sz pre.length).1 < G.length ∧ den μ cd L env G (comp μ a ci sz pre.length).1 % μ = a.den μ cd cv r % μ)
    (w : Bool) (pre rest : List Node)
    (hG : G = pre ++ ((lift w a pre.length (comp μ a ci sz pre.length)).2 ++ rest)) :
    (lift w a pre.length (comp μ a ci sz pre.length)).1 < G.length ∧
      den μ cd L env G (lift w a pre.length (comp μ a ci sz pre.length)).1 % μ = a.den μ cd cv r % μ ∧
      (w = true → den μ cd L env G (lift w a pre.length (comp μ a ci sz pre.length)).1 < μ) := by
  have hP : 0 < μ := Modulus.pos
  cases w with
  | false =>
    have e : lift false a pre.length (comp μ a ci sz pre.length) = comp μ a ci sz pre.length := by cases a <;> rfl
    rw [e] at hG ⊢
    obtain ⟨l, v⟩ := ih pre rest hG
    exact ⟨l, v, fun h => by cases h⟩
  | true =>
    -- Any word but an argument or a number: read through `ofWord`.
    have wrap : lift true a pre.length (comp μ a ci sz pre.length) =
        (pre.length + (comp μ a ci sz pre.length).2.length,
          (comp μ a ci sz pre.length).2 ++ [.ofWord (comp μ a ci sz pre.length).1]) →
        (lift true a pre.length (comp μ a ci sz pre.length)).1 < G.length ∧
          den μ cd L env G (lift true a pre.length (comp μ a ci sz pre.length)).1 % μ = a.den μ cd cv r % μ ∧
          (true = true → den μ cd L env G (lift true a pre.length (comp μ a ci sz pre.length)).1 < μ) := by
      intro e
      rw [e] at hG ⊢
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hG
      obtain ⟨_, v⟩ := ih pre _ hG
      obtain ⟨hat, hr, hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr
      rw [den_ofWord μ cd L env G hat hr, Nat.mod_mod, v]
      exact ⟨hlt, rfl, fun _ => Nat.mod_lt _ hP⟩
    cases a <;> first | exact wrap rfl | skip
    · simp only [lift, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      rw [den_input μ cd L env G hat]
      exact ⟨hlt, by simp [E.den], fun _ => Nat.mod_lt _ hP⟩
    · simp only [lift, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      rw [den_const μ cd L env G hat]
      exact ⟨hlt, by simp [E.den], fun _ => Nat.mod_lt _ hP⟩

/-- What is known of an operand of field arithmetic as it is: its residue.
    `exact` is what is known where it reads no variable by its residue. -/
theorem operand_ok (hs : inOrder G 0 G = true) {cv ci : Trie Nat} (ht : Tied (Bound μ cd L env G lo hi) cv ci) (a : E)
    (hl : loose a (strict lo hi a) = true)
    (exact : strict lo hi a = true → ∀ (pre rest : List Node), G = pre ++ ((comp μ a ci sz pre.length).2 ++ rest) →
      (comp μ a ci sz pre.length).1 < G.length ∧ den μ cd L env G (comp μ a ci sz pre.length).1 = a.den μ cd cv r)
    (pre rest : List Node) (hG : G = pre ++ ((comp μ a ci sz pre.length).2 ++ rest)) :
    (comp μ a ci sz pre.length).1 < G.length ∧ den μ cd L env G (comp μ a ci sz pre.length).1 % μ = a.den μ cd cv r % μ := by
  have strictly : strict lo hi a = true → (comp μ a ci sz pre.length).1 < G.length ∧
      den μ cd L env G (comp μ a ci sz pre.length).1 % μ = a.den μ cd cv r % μ := fun h => by
    obtain ⟨l, v⟩ := exact h pre rest hG
    exact ⟨l, by rw [v]⟩
  cases a <;> first | exact strictly hl | skip
  obtain ⟨l, v, _⟩ := var_ok (r := r) hs ht _ pre rest hG
  exact ⟨l, v⟩

/-- COMPILE. Where the nodes of an expression are part of `G`, and each
    binding's node has its value, the node the expression ends in has the
    expression's. -/
theorem comp_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) :
    ∀ (e : E) (cv ci : Trie Nat), Tied (Bound μ cd L env G lo hi) cv ci → strict lo hi e = true →
      ∀ (pre rest : List Node), G = pre ++ ((comp μ e ci sz pre.length).2 ++ rest) →
        (comp μ e ci sz pre.length).1 < G.length ∧ den μ cd L env G (comp μ e ci sz pre.length).1 = e.den μ cd cv r
  | .var k, cv, ci, ht, hst, pre, rest, hG => by
      obtain ⟨l, _, v⟩ := var_ok (r := r) hs ht k pre rest hG
      simp only [strict, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hst
      exact ⟨l, v (by omega)⟩
  | .arg o, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, den_word μ cd L env G hat⟩
  | .num c, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, den_num μ cd L env G hat⟩
  | .pick table, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, by rw [den_pick μ cd L env G hat, hr, entry_eval]; rfl⟩
  | .op1 o a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      refine ⟨hlt, ?_⟩
      rw [den_op μ cd L env G hat (belowB_sound _ hr')]
      simp only [List.map, E.den, va, un_eval]
  | .op2 o a b, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst.1 pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs hr b cv ci ht hst.2 (pre ++ (comp μ a ci sz pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr', hlt⟩ := node_at2 hs hG
      refine ⟨hlt, ?_⟩
      rw [den_op μ cd L env G hat (belowB_sound _ hr')]
      simp only [List.map, E.den, va, vb, bin_eval]
  | .op3 o a b c, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst.1.1 pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs hr b cv ci ht hst.1.2 (pre ++ (comp μ a ci sz pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨_, vc⟩ := comp_ok hs hr c cv ci ht hst.2
        (pre ++ ((comp μ a ci sz pre.length).2 ++ (comp μ b ci sz (pre.length + (comp μ a ci sz pre.length).2.length)).2)) _
        (by rw [List.length_append, List.length_append, ← Nat.add_assoc]; simp only [List.append_assoc]; exact hG)
      rw [List.length_append, List.length_append, ← Nat.add_assoc] at vc
      obtain ⟨hat, hr', hlt⟩ := node_at3 hs hG
      refine ⟨hlt, ?_⟩
      rw [den_op μ cd L env G hat (belowB_sound _ hr')]
      simp only [List.map, E.den, va, vb, vc, ter_eval]
  | .fadd wa wb a b, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va, _⟩ := lift_ok hs a cv ci (operand_ok hs ht a hst.1 (comp_ok hs hr a cv ci ht)) wa pre _ hG
      obtain ⟨_, vb, _⟩ := lift_ok hs b cv ci (operand_ok hs ht b hst.2 (comp_ok hs hr b cv ci ht)) wb
        (pre ++ (lift wa a pre.length (comp μ a ci sz pre.length)).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr', hlt⟩ := node_at2 hs hG
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hr'
      refine ⟨hlt, ?_⟩
      rw [den_add μ cd L env G hat hr'.1 hr'.2]
      simp only [E.den, Mod.add]
      rw [Nat.add_mod, va, vb, ← Nat.add_mod]
  | .fmul wa wb a b, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va, _⟩ := lift_ok hs a cv ci (operand_ok hs ht a hst.1 (comp_ok hs hr a cv ci ht)) wa pre _ hG
      obtain ⟨_, vb, _⟩ := lift_ok hs b cv ci (operand_ok hs ht b hst.2 (comp_ok hs hr b cv ci ht)) wb
        (pre ++ (lift wa a pre.length (comp μ a ci sz pre.length)).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr', hlt⟩ := node_at2 hs hG
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hr'
      refine ⟨hlt, ?_⟩
      rw [den_mul μ cd L env G hat hr'.1 hr'.2]
      simp only [E.den, Mod.mul]
      rw [Nat.mul_mod, va, vb, ← Nat.mul_mod]
  | .fneg wa a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va, _⟩ := lift_ok hs a cv ci (operand_ok hs ht a hst (comp_ok hs hr a cv ci ht)) wa pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr'
      refine ⟨hlt, ?_⟩
      rw [den_neg μ cd L env G hat hr', va]
      simp only [E.den, Mod.neg]
  | .felt a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict] at hst
      simp only [comp] at hG ⊢
      obtain ⟨l, va, lt⟩ := lift_ok hs a cv ci (operand_ok hs ht a hst (comp_ok hs hr a cv ci ht)) true pre _ hG
      exact ⟨l, by rw [← Nat.mod_eq_of_lt (lt rfl), va]; rfl⟩
  | .ite c x y, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr c cv ci ht hst.1.1 pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs hr x cv ci ht hst.1.2 (pre ++ (comp μ c ci sz pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨_, vc⟩ := comp_ok hs hr y cv ci ht hst.2
        (pre ++ ((comp μ c ci sz pre.length).2 ++ (comp μ x ci sz (pre.length + (comp μ c ci sz pre.length).2.length)).2)) _
        (by rw [List.length_append, List.length_append, ← Nat.add_assoc]; simp only [List.append_assoc]; exact hG)
      rw [List.length_append, List.length_append, ← Nat.add_assoc] at vc
      obtain ⟨hat, hr', hlt⟩ := node_at3 hs hG
      refine ⟨hlt, ?_⟩
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hr'
      rw [den_ite μ cd L env G hat hr'.1.1 hr'.1.2 hr'.2]
      simp only [E.den, va, vb, vc, choose]

/-- Expressions one after another, each as it is: their nodes have their values. -/
theorem compOuts_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) {cv ci : Trie Nat}
    (ht : Tied (Bound μ cd L env G lo hi) cv ci) :
    ∀ (es : List E), es.all (strict lo hi) = true →
      ∀ (pre rest : List Node), G = pre ++ ((compOuts μ false es ci sz pre.length).2 ++ rest) →
        (compOuts μ false es ci sz pre.length).1.map (den μ cd L env G) = denOuts μ cd es cv r
  | [], _, _, _, _ => rfl
  | e :: es, hst, pre, rest, hG => by
      simp only [List.all_cons, Bool.and_eq_true] at hst
      have el : lift false e pre.length (comp μ e ci sz pre.length) = comp μ e ci sz pre.length := by cases e <;> rfl
      simp only [compOuts, el, List.append_assoc] at hG ⊢
      obtain ⟨_, v⟩ := comp_ok hs hr e cv ci ht hst.1 pre _ hG
      have hrest := compOuts_ok hs hr ht es hst.2 (pre ++ (comp μ e ci sz pre.length).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hrest
      simp only [List.map, denOuts, v, hrest]

/-- Each read as a field element: their nodes have their residues. -/
theorem liftOuts_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) {cv ci : Trie Nat}
    (ht : Tied (Bound μ cd L env G lo hi) cv ci) :
    ∀ (es : List E), es.all (fun e => loose e (strict lo hi e)) = true →
      ∀ (pre rest : List Node), G = pre ++ ((compOuts μ true es ci sz pre.length).2 ++ rest) →
        (compOuts μ true es ci sz pre.length).1.map (den μ cd L env G) = (denOuts μ cd es cv r).map (· % μ)
  | [], _, _, _, _ => rfl
  | e :: es, hst, pre, rest, hG => by
      simp only [List.all_cons, Bool.and_eq_true] at hst
      simp only [compOuts, List.append_assoc] at hG ⊢
      obtain ⟨_, v, lt⟩ := lift_ok hs e cv ci (operand_ok hs ht e hst.1 (comp_ok hs hr e cv ci ht)) true pre _ hG
      have hrest := liftOuts_ok hs hr ht es hst.2 (pre ++ (lift true e pre.length (comp μ e ci sz pre.length)).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hrest
      simp only [List.map, denOuts, hrest, ← v, Nat.mod_eq_of_lt (lt rfl)]

end

/-! ### A loop: the kernel's turns are the function's steps -/

theorem untup_length : ∀ (k : Nat) (s : Tup k), (untup k s).length = k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, s => by simp [untup, untup_length (k + 1) s.2]

theorem untup_tup : ∀ (k : Nat) (l : List Nat), l.length = k → untup k (tup k l) = l
  | 0, [], _ => rfl
  | 1, [_], _ => rfl
  | k + 2, a :: l, h => by
      simp only [untup, tup, nth, List.drop_succ_cons, List.drop_zero]
      rw [untup_tup (k + 1) l (by simpa using h)]

/-- TURNS. Where one turn of a body's nodes is one step on the state, what
    it carries kept, every number of turns is that many steps. `D` is the
    step; the state is residues before each and after. -/
theorem turns_ok {cd : Calldata} {nodes : List Node} {next : List Nat} {k size : Nat} {κ : List Nat}
    (D : Nat → List Nat → List Nat)
    (hturn : ∀ (t : Nat) (σ : List Nat), σ.length = k → (∀ i, nth σ i < μ) →
      turn μ cd nodes next size t (σ ++ κ) = D t σ ++ κ ∧ (D t σ).length = k ∧ ∀ i, nth (D t σ) i < μ) :
    ∀ (n : Nat) (s : Tup k), (∀ i, nth (untup k s) i < μ) →
      turns μ cd nodes next size n (untup k s ++ κ) = untup k (iterate n s fun t s => tup k (D t (untup k s))) ++ κ ∧
        ∀ i, nth (untup k (iterate n s fun t s => tup k (D t (untup k s)))) i < μ
  | 0, _, hf => ⟨rfl, hf⟩
  | n + 1, s, hf => by
      obtain ⟨ht, hl, hd⟩ := hturn (n + 1) (untup k s) (untup_length k s) hf
      have ih := turns_ok D hturn n (tup k (D (n + 1) (untup k s))) (by rw [untup_tup k _ hl]; exact hd)
      rw [untup_tup k _ hl] at ih
      rw [turns, ht]
      exact ih

/-- A residue: a field node's value. -/
theorem field_lt [Modulus μ] {cd : Calldata} {L : Loops} {env : Env} {G : List Node} (hs : inOrder G 0 G = true) :
    ∀ (l : List Nat), residues G l = true → ∀ i, nth (l.map (den μ cd L env G)) i < μ
  | [], _, _ => (Modulus.pos (μ := μ))
  | x :: l, h, i => by
      simp only [residues, Bool.and_eq_true] at h
      cases i with
      | succ i => exact field_lt hs l h.2 i
      | zero =>
        have hP : 0 < μ := Modulus.pos
        cases hn : nodeAt G x with
        | none => simp [hn] at h
        | some n =>
          have hf : residueNode n = true := by simpa [hn] using h.1
          have hb := inOrder_at G 0 x n hs hn
          rw [Nat.zero_add] at hb
          show den μ cd L env G x < μ
          cases n <;> first | (simp [residueNode] at hf; done) | skip
          all_goals try simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hb
          all_goals first
            | rw [den_input μ cd L env G hn]
            | rw [den_const μ cd L env G hn]
            | rw [den_add μ cd L env G hn hb.1 hb.2]
            | rw [den_mul μ cd L env G hn hb.1 hb.2]
            | rw [den_neg μ cd L env G hn hb]
            | rw [den_ofWord μ cd L env G hn hb]
            | rw [den_var μ cd L env G hn]
            | rw [den_pick μ cd L env G hn]
            | rw [den_loop μ cd L env G hn hb.1.1 (belowB_sound _ hb.1.2)]
          all_goals exact Nat.mod_lt _ hP

/-- A parameter of a loop's body is its component of the state, as a residue. -/
theorem param_den {cd : Calldata} (nodes : List Node) (τ : List Nat) (t : Nat) {j : Nat} (hj : j < τ.length) :
    den μ cd noLoops (loopEnv τ.length τ t) ((List.range' 0 τ.length).map Node.var ++ nodes) j = nth τ j % μ := by
  have hat := block_at Node.var τ.length 0 [] nodes j hj
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hat
  rw [den_var μ cd _ _ _ hat]
  simp [loopEnv, Nat.ne_of_lt hj]

/-- The parameters of a body are tied to the state `σ` as it is, while it
    is residues, and to what is carried, `κ`, by its residue. -/
theorem params_tied [Modulus μ] {cd : Calldata} (nodes : List Node) (σ κ : List Nat) (t : Nat) (hσ : ∀ i, nth σ i < μ) :
    Tied (Bound μ cd noLoops (loopEnv (σ ++ κ.map (· % μ)).length (σ ++ κ.map (· % μ)) t)
        ((List.range' 0 (σ ++ κ.map (· % μ)).length).map Node.var ++ nodes) σ.length (σ.length + κ.length))
      (puts .nil 0 (σ ++ κ)) (puts .nil 0 (List.range' 0 (σ ++ κ.map (· % μ)).length)) := by
  refine (Tied.nil _).puts 0 (by simp) fun j hj => ?_
  have hj' : j < (σ ++ κ.map (· % μ)).length := by simpa using hj
  have hd := param_den (μ := μ) (cd := cd) nodes (σ ++ κ.map (· % μ)) t hj'
  have hl : j < ((List.range' 0 (σ ++ κ.map (· % μ)).length).map Node.var ++ nodes).length := by
    simp only [List.length_append, List.length_map, List.length_range'] at hj' ⊢
    omega
  rw [Nat.zero_add, nth_range' _ _ _ hj', Nat.zero_add]
  by_cases h : j < σ.length
  · rw [nth_append_left _ _ _ h, Nat.mod_eq_of_lt (hσ j)] at hd
    rw [nth_append_left _ _ _ h]
    exact ⟨hl, by rw [hd], fun _ => hd⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = σ.length + i := ⟨j - σ.length, by omega⟩
    rw [nth_append_right, nth_mod] at hd
    rw [nth_append_right]
    refine ⟨hl, by rw [hd, Nat.mod_mod, Nat.mod_mod], fun hn => absurd ⟨Nat.le_add_right _ _, ?_⟩ hn⟩
    simp only [List.length_append, List.length_map] at hj'
    exact hj'

theorem denOuts_length (μ : Nat) (cd : Calldata) : ∀ (es : List E) (ctx : Trie Nat) (r : Nat),
    (denOuts μ cd es ctx r).length = es.length
  | [], _, _ => rfl
  | _ :: es, ctx, r => by simp [denOuts, denOuts_length μ cd es ctx r]

theorem simple_bodies : ∀ (p : Prog) (ci : Trie Nat) (d sz n nb : Nat), p.simple = true →
    (p.comp μ ci d sz n nb).bodies = []
  | .ret _, _, _, _, _, _, _ => rfl
  | .let_ _ b, _, _, _, _, _, h => simple_bodies b _ _ _ _ _ h
  | .req .., _, _, _, _, _, h => by simp [Prog.simple] at h
  | .loop .., _, _, _, _, _, h => by simp [Prog.simple] at h

/-- BODY. The nodes of a body that passes compute it, loops and all: what
    it returns where no requirement fails, and what a call of it does. -/
theorem Prog.comp_ok [Modulus μ] (cd : Calldata) :
    ∀ (p : Prog) (L : Loops) (env : Env) (G : List Node) (Bs : List Body) (sz r lo hi : Nat),
      inOrder G 0 G = true → env sz = r →
      (∀ b B, bodyAt Bs b = some B → ∀ t τ, L b t τ = turns μ cd B.nodes B.next B.next.length t τ) →
      ∀ (cv ci : Trie Nat) (d : Nat), Tied (Bound μ cd L env G lo hi) cv ci → p.ok μ lo hi = true →
      ∀ (pre rest : List Node) (bpre brest : List Body),
        G = pre ++ ((p.comp μ ci d sz pre.length bpre.length).nodes ++ rest) →
        Bs = bpre ++ ((p.comp μ ci d sz pre.length bpre.length).bodies ++ brest) →
        (p.comp μ ci d sz pre.length bpre.length).outs.map (Adder.den μ cd L env G) = p.den μ cd cv d r ∧
          outcomeOf μ cd L env G (p.comp μ ci d sz pre.length bpre.length).outs
            (p.comp μ ci d sz pre.length bpre.length).requires = p.out μ cd cv d r
  | .ret outs, L, env, G, Bs, sz, r, lo, hi, hs, hr, _, cv, ci, d, ht, hok, pre, rest, bpre, brest, hG, _ => by
      simp only [Prog.comp, Prog.den, Prog.out, Prog.ok] at hG hok ⊢
      have h := compOuts_ok hs hr ht outs hok pre rest hG
      exact ⟨h, by rw [outcomeOf, h]⟩
  | .let_ a b, L, env, G, Bs, sz, r, lo, hi, hs, hr, hL, cv, ci, d, ht, hok, pre, rest, bpre, brest, hG, hB => by
      simp only [Prog.comp, Prog.den, Prog.out, Prog.ok, Bool.and_eq_true, List.append_assoc] at hG hB hok ⊢
      obtain ⟨la, va⟩ := Adder.comp_ok hs hr a cv ci ht hok.1 pre _ hG
      have hb := Prog.comp_ok cd b L env G Bs sz r lo hi hs hr hL _ _ (d + 1)
        (ht.put d (v := a.den μ cd cv r) ⟨la, by rw [va], fun _ => va⟩) hok.2
        (pre ++ (Adder.comp μ a ci sz pre.length).2) rest bpre brest
        (by rw [List.length_append, List.append_assoc]; exact hG) (by rw [List.length_append]; exact hB)
      rw [List.length_append] at hb
      exact hb
  | .req c data b, L, env, G, Bs, sz, r, lo, hi, hs, hr, hL, cv, ci, d, ht, hok, pre, rest, bpre, brest, hG, hB => by
      simp only [Prog.comp, Prog.den, Prog.out, Prog.ok, Bool.and_eq_true, List.append_assoc] at hG hB hok ⊢
      obtain ⟨_, vc⟩ := Adder.comp_ok hs hr c cv ci ht hok.1 pre _ hG
      have hb := Prog.comp_ok cd b L env G Bs sz r lo hi hs hr hL cv ci d ht hok.2
        (pre ++ (Adder.comp μ c ci sz pre.length).2) rest bpre brest
        (by rw [List.length_append, List.append_assoc]; exact hG) (by rw [List.length_append]; exact hB)
      rw [List.length_append] at hb
      exact ⟨hb.1, by simp only [outcomeOf, vc, hb.2, Outcome.require]⟩
  | .loop count init carried body rest', L, env, G, Bs, sz, r, lo, hi, hs, hr, hL, cv, ci, d, ht, hok, pre, rest,
      bpre, brest, hG, hB => by
      have hP : 0 < μ := Modulus.pos
      simp only [Prog.ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hinit⟩, hcar⟩, hsimple⟩, hbody⟩, hbs⟩, hlen⟩, hfield⟩, hrest⟩, hcnt⟩ := hok
      have hk : 0 < init.length := by cases init <;> simp_all
      simp only [Prog.comp, Prog.den, Prog.out, List.append_assoc, List.cons_append] at hG hB ⊢
      -- The count: its nodes are part of what comes before the loop's own.
      obtain ⟨_, vn⟩ := Adder.comp_ok hs hr count cv ci ht hcnt pre _ hG
      generalize Adder.comp μ count ci sz pre.length = rn at hG hB vn ⊢
      generalize count.den μ cd cv r = turnsN at vn ⊢
      have e0 : pre.length + rn.2.length = (pre ++ rn.2).length := by simp
      rw [← List.append_assoc] at hG
      simp only [e0] at hG hB ⊢
      generalize pre ++ rn.2 = q at hG hB ⊢
      -- What is carried, where the loop starts from, and the names of both.
      have hκ := liftOuts_ok hs hr ht carried hcar q _ hG
      have hσ := compOuts_ok hs hr ht init hinit (q ++ (compOuts μ true carried ci sz q.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hσ
      have hκl := denOuts_length μ cd carried cv r
      have hσl := denOuts_length μ cd init cv r
      generalize compOuts μ true carried ci sz q.length = rc at hG hB hκ hσ ⊢
      generalize compOuts μ false init ci sz (q.length + rc.2.length) = ri at hG hB hσ ⊢
      generalize denOuts μ cd carried cv r = κ at hκ hκl ⊢
      generalize denOuts μ cd init cv r = σ₀ at hσ hσl ⊢
      -- The loop's nodes: one for each component of the state it ends in.
      have hnode : ∀ j, j < init.length + carried.length →
          nodeAt G (q.length + rc.2.length + ri.2.length + j) = some (.loop bpre.length rn.1 (ri.1 ++ rc.1) j) := by
        intro j hj
        rw [hG, ← List.append_assoc rc.2, ← List.append_assoc q,
          show q.length + rc.2.length + ri.2.length = (q ++ (rc.2 ++ ri.2)).length by simp [Nat.add_assoc],
          show Node.loop bpre.length rn.1 (ri.1 ++ rc.1) j = Node.loop bpre.length rn.1 (ri.1 ++ rc.1) (0 + j) by
            rw [Nat.zero_add]]
        exact block_at _ _ 0 _ _ j hj
      have hfirst := inOrder_at G 0 _ _ hs (hnode 0 (by omega))
      simp only [Nat.zero_add, Nat.add_zero, readsB, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hfirst
      have hstart := field_lt (μ := μ) (cd := cd) (L := L) (env := env) hs _ hfirst.2
      rw [List.map_append, hσ, hκ] at hstart
      have hσ₀ : ∀ i, nth σ₀ i < μ := fun i => by
        by_cases h : i < σ₀.length
        · rw [← nth_append_left σ₀ (κ.map (· % μ)) i h]; exact hstart i
        · rw [nth_ge σ₀ i (by omega)]; exact hP
      -- One turn of the body's nodes is the body, once.
      obtain ⟨fb, hfb⟩ : ∃ fb, fb = Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + carried.length)))
          (init.length + carried.length) (init.length + carried.length) (init.length + carried.length) 0 := ⟨_, rfl⟩
      rw [← hfb] at hB hbs hlen hfield
      have hturn : ∀ (t : Nat) (σ : List Nat), σ.length = init.length → (∀ i, nth σ i < μ) →
          turn μ cd ((List.range' 0 (init.length + carried.length)).map Node.var ++ fb.nodes)
              (fb.outs ++ List.range' init.length carried.length) (init.length + carried.length) t
              (σ ++ κ.map (· % μ)) =
            body.den μ cd (puts .nil 0 (σ ++ κ)) (init.length + carried.length) t ++ κ.map (· % μ) ∧
          (body.den μ cd (puts .nil 0 (σ ++ κ)) (init.length + carried.length) t).length = init.length ∧
          ∀ i, nth (body.den μ cd (puts .nil 0 (σ ++ κ)) (init.length + carried.length) t) i < μ := by
        intro t σ hl hf
        subst hfb
        have hτ : (σ ++ κ.map (· % μ)).length = init.length + carried.length := by simp [hl, hκl]
        have htied := params_tied (cd := cd) (Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + carried.length)))
          (init.length + carried.length) (init.length + carried.length) (init.length + carried.length) 0).nodes σ κ t hf
        rw [hτ, hl, hκl] at htied
        have ih := (Prog.comp_ok cd body noLoops _ _ [] (init.length + carried.length) t init.length
          (init.length + carried.length) hbs (by simp [loopEnv]) (fun b B h => by simp [bodyAt] at h) _ _
          (init.length + carried.length) htied hbody ((List.range' 0 (init.length + carried.length)).map Node.var) []
          [] [] (by simp) (by simp [simple_bodies body _ _ _ _ _ hsimple])).1
        simp only [List.length_map, List.length_range', List.length_nil] at ih
        refine ⟨?_, by rw [← ih, List.length_map, hlen], fun i => by rw [← ih]; exact field_lt hbs _ hfield i⟩
        rw [turn, List.map_append, ih]
        congr 1
        have := map_range' (Adder.den μ cd noLoops (loopEnv (init.length + carried.length) (σ ++ κ.map (· % μ)) t) _)
          (κ.map (· % μ)) init.length fun j hj => by
            have hj' : init.length + j < (σ ++ κ.map (· % μ)).length := by
              simp only [List.length_map] at hj; omega
            have hd := param_den (μ := μ) (cd := cd) (Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + carried.length)))
              (init.length + carried.length) (init.length + carried.length) (init.length + carried.length) 0).nodes
              (σ ++ κ.map (· % μ)) t hj'
            have e : nth (σ ++ κ.map (· % μ)) (init.length + j) = nth (κ.map (· % μ)) j := by
              rw [← hl]; exact nth_append_right _ _ _
            rw [hτ, e, nth_mod, Nat.mod_mod, ← nth_mod] at hd
            exact hd
        rwa [List.length_map, hκl] at this
      -- So every number of turns is that many steps, from where the loop starts.
      obtain ⟨hturns, hend⟩ := turns_ok (fun t σ => body.den μ cd (puts .nil 0 (σ ++ κ)) (init.length + carried.length) t)
        hturn turnsN (tup init.length σ₀) (by rw [untup_tup _ _ hσl]; exact hσ₀)
      rw [untup_tup _ _ hσl] at hturns
      have hbody_at : bodyAt Bs bpre.length = some ⟨(List.range' 0 (init.length + carried.length)).map Node.var ++
          fb.nodes, fb.outs ++ List.range' init.length carried.length⟩ := by rw [hB]; exact bodyAt_append _ _ _
      have hloop : ∀ j, j < init.length → Adder.den μ cd L env G (q.length + rc.2.length + ri.2.length + j) =
          nth (loopEnd init.length turnsN σ₀ κ fun c t => body.den μ cd c (init.length + carried.length) t) j := by
        intro j hj
        have hat := hnode j (by omega)
        have hb := inOrder_at G 0 _ _ hs hat
        simp only [Nat.zero_add, readsB, Bool.and_eq_true] at hb
        simp only [decide_eq_true_eq] at hb
        rw [den_loop μ cd L env G hat hb.1.1 (belowB_sound _ hb.1.2), vn, List.map_append, hσ, hκ, hL _ _ hbody_at]
        simp only [List.length_append, List.length_range', hlen]
        rw [hturns, nth_append_left _ _ _ (by rw [untup_length]; exact hj)]
        exact Nat.mod_eq_of_lt (hend j)
      -- The state the loop ends in is bound for what follows.
      have htied : Tied (Bound μ cd L env G lo hi)
          (puts cv d (loopEnd init.length turnsN σ₀ κ fun c t => body.den μ cd c (init.length + carried.length) t))
          (puts ci d (List.range' (q.length + rc.2.length + ri.2.length) init.length)) :=
        ht.puts d (by rw [List.length_range', loopEnd, untup_length]) fun j hj => by
          have hj' : j < init.length := by rwa [loopEnd, untup_length] at hj
          rw [nth_range' _ _ _ hj']
          exact ⟨nodeAt_within _ _ _ (hnode j (by omega)), by rw [hloop j hj'], fun _ => hloop j hj'⟩
      have e : (q ++ (rc.2 ++ (ri.2 ++ (List.range' 0 (init.length + carried.length)).map
          (Node.loop bpre.length rn.1 (ri.1 ++ rc.1))))).length =
          q.length + rc.2.length + ri.2.length + (init.length + carried.length) := by
        simp only [List.length_append, List.length_map, List.length_range']
        omega
      have hb := Prog.comp_ok cd rest' L env G Bs sz r lo hi hs hr hL _ _ (d + init.length) htied hrest
        (q ++ (rc.2 ++ (ri.2 ++ (List.range' 0 (init.length + carried.length)).map
          (Node.loop bpre.length rn.1 (ri.1 ++ rc.1))))) rest
        (bpre ++ [⟨(List.range' 0 (init.length + carried.length)).map Node.var ++ fb.nodes,
          fb.outs ++ List.range' init.length carried.length⟩]) brest
        (by rw [e, List.length_append, List.length_singleton]; simp only [List.append_assoc]; exact hG)
        (by rw [e, List.length_append, List.length_singleton]
            simp only [List.append_assoc, List.cons_append, List.nil_append]; exact hB)
      rw [e, List.length_append, List.length_singleton] at hb
      exact hb

/-! ### The kernel of a function -/

/-- A kernel that is these nodes, with these outputs, requirements and loop
    bodies, and this modulus. -/
def kernelOf (μ : Nat) (f : Flat) : K (List V) := fun s =>
  (f.outs.map V.mk,
    { s with rev := f.nodes.reverse ++ s.rev, count := s.count + f.nodes.length,
             bodies := s.bodies ++ f.bodies, requires := f.requires.reverse ++ s.requires, modulus := μ })

theorem compile_kernelOf (μ : Nat) (f : Flat) :
    compile (kernelOf μ f) = ⟨f.nodes, f.outs, f.bodies, f.requires, μ⟩ := by
  simp [compile, kernelOf, List.map_map, Function.comp_def]

/-- The kernel a function's body compiles to. -/
def Prog.kernel (μ : Nat) (p : Prog) : K (List V) := kernelOf μ (p.comp μ .nil 0 0 0 0)

theorem plain_ok (μ : Nat) (cd : Calldata) (p : Prog) (hs : p.checked μ = true) :
    denote (p.kernel μ) cd = p.den μ cd .nil 0 0 ∧ outcome (p.kernel μ) cd = p.out μ cd .nil 0 0 := by
  simp only [Prog.checked, Bool.and_eq_true, decide_eq_true_eq] at hs
  have : Modulus μ := ⟨hs.1.2, hs.2⟩
  unfold denote outcome Prog.kernel
  rw [compile_kernelOf]
  exact Prog.comp_ok cd p _ noEnv _ (p.comp μ .nil 0 0 0 0).bodies 0 0 0 0 hs.1.1.1 rfl
    (fun b B h t τ => loopsOf_at μ cd h t τ) .nil .nil 0 (Tied.nil _) hs.1.1.2 [] [] [] [] (by simp) (by simp)

/-- PLAIN. The kernel of a function's body computes the body: what its
    theorem about bytecode says of the kernel, it says of the function. -/
theorem denote_plain (μ : Nat) (cd : Calldata) (p : Prog) (hs : p.checked μ = true) :
    denote (p.kernel μ) cd = p.den μ cd .nil 0 0 :=
  (plain_ok μ cd p hs).1

/-- The same for a body that may revert: a call of its kernel does what a
    call of the body does. -/
theorem outcome_plain (μ : Nat) (cd : Calldata) (p : Prog) (hs : p.checked μ = true) :
    outcome (p.kernel μ) cd = p.out μ cd .nil 0 0 :=
  (plain_ok μ cd p hs).2

end Adder

/-- info: 'Adder.denote_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.denote_plain

/-- info: 'Adder.outcome_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.outcome_plain
