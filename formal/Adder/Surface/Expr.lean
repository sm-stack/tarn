/-
A kernel written as an ordinary Lean function, on its way to a node list.

`Read.lean` reads the function as a body (`Prog`): bindings of expressions
(`E`), requirements and loops, then what it returns. A variable is the
number of the binding that bound it, counted from the first. The body's
meaning (`den`, `out`) keeps what the variables are in a trie, so that
reading one costs the same however long ago it was bound, and is the
function again by unfolding alone: a loop is `iterate` there as it is in the
function, on a state that is the function's tuple (`Tup`). `comp` writes the
body as nodes of `Kernel.lean`, the language the checkers are stated in,
over words alone (a loop and a call with no array), and `denote_plain` and `outcome_plain` say the kernel of
those nodes computes the body. That is proved once, here, for every body
that passes a check Lean's kernel computes for each function (`checked`).

A loop of the kernel language keeps each component of its state as a
residue or as a word, and its body sees nothing else, where `iterate` runs
any step on any state. `turns_ok` joins them, and the check says when: a
component the kernel keeps as a residue starts as a field element and each
step leaves one, and what the step reads from outside the loop is carried
in the kernel's state too, as the word it is or, where the step reads it
only as an operand of field arithmetic, as a residue. A component kept as a
word asks nothing: the kernel's turns are then the function's steps as
they are.

A function the reader keeps as one (`Prog.fn`) is a body of the kernel that
is called (`Prog.call`): its meaning takes what each function defined so
far computes (`Fns`), so that a call is the function's body on the
arguments, and unfolds to the Lean function that was called. Its
parameters and results are words. `Prog.comp_ok` is stated of the bodies a
kernel's loops and calls mean (`loopsBelow`), each body seeing those before
it, so that it holds of a function's body with the functions it calls.

A contract of functions read is `Kernel.Functions`, and what a call of it
does `Kernel.dispatchOf`.

Nothing here is read to understand a final theorem of one function: it
states the function, and `Plain.lean` is what the function is written with.
A contract's theorem adds `dispatchOf` and each function's `outcome`.
-/
import Adder.Proof.Build
import Adder.Plain
import Adder.Proof.Sound

namespace Adder

/-! ### The operations of `Plain.lean` are the instructions of `Lang.lean` -/

def un : Op → Nat → Nat
  | .iszero, a => wiszero a
  | .clz, a => wclz a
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
  | .byte, a, b => wbyte a b
  | _, _, _ => 0

def ter : Op → Nat → Nat → Nat → Nat
  | .addmod, a, b, n => waddmod a b n
  | .mulmod, a, b, n => wmulmod a b n
  | _, _, _, _ => 0

theorem un_eval (o : Op) (a : Nat) : un o a = o.eval [a] := by cases o <;> rfl

/-- `wsub` has its constant first (`Plain.lean`) and the kernel language's
    subtraction has it second: the one case that is not by unfolding. -/
theorem bin_eval (o : Op) (a b : Nat) : bin o a b = o.eval [a, b] := by
  cases o <;> first | rfl | exact congrArg (fun s => (s - b) % 2 ^ 256) (Nat.add_comm (2 ^ 256) a)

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

theorem nodeAt_append : ∀ (xs : List Kernel.Node) (n : Kernel.Node) (ys : List Kernel.Node), Kernel.nodeAt (xs ++ n :: ys) xs.length = some n
  | [], _, _ => rfl
  | _ :: xs, n, ys => by simpa [Kernel.nodeAt] using nodeAt_append xs n ys

theorem nodeAt_within : ∀ (g : List Kernel.Node) (i : Nat) (n : Kernel.Node), Kernel.nodeAt g i = some n → i < g.length
  | [], _, _, h => by simp [Kernel.nodeAt] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: g, i + 1, n, h => by
      have := nodeAt_within g i n (by simpa [Kernel.nodeAt] using h)
      simpa using this

/-- The nodes of a run written by position, after `A`. -/
theorem block_at (f : Nat → Kernel.Node) : ∀ (K lo : Nat) (A C : List Kernel.Node) (j : Nat), j < K →
    Kernel.nodeAt (A ++ ((List.range' lo K).map f ++ C)) (A.length + j) = some (f (lo + j))
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, lo, A, C, 0, _ => by
      rw [List.range'_succ, List.map_cons, List.cons_append]
      exact nodeAt_append A (f lo) _
  | K + 1, lo, A, C, j + 1, h => by
      have := block_at f K (lo + 1) (A ++ [f lo]) C j (by omega)
      rw [List.range'_succ, List.map_cons, List.cons_append]
      rw [List.append_assoc, List.length_append, List.length_singleton] at this
      rwa [show A.length + (j + 1) = A.length + 1 + j by omega, show lo + (j + 1) = lo + 1 + j by omega]

theorem bodyAt_append : ∀ (xs : List Kernel.Body) (b : Kernel.Body) (ys : List Kernel.Body), Kernel.bodyAt (xs ++ b :: ys) xs.length = some b
  | [], _, _ => rfl
  | _ :: xs, b, ys => by simpa [Kernel.bodyAt] using bodyAt_append xs b ys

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
  | [], t, d, j => by rw [ite_eq_right fun h => by simp only [List.length_nil] at h; omega]; rfl
  | v :: vs, t, d, j => by
      rw [puts, get_puts vs _ (d + 1) j, List.length_cons]
      by_cases hj : j = d
      · subst hj
        rw [ite_eq_right fun h => by omega, Trie.get_put_same v _ _ _ (Nat.lt_succ_self _),
          ite_eq_left ⟨Nat.le_refl _, by omega⟩, Nat.sub_self]
        rfl
      · rw [Trie.get_put_other v _ _ _ _ hj]
        -- `omega` is kept away from a conjunction denied: that takes choice.
        by_cases h1 : d + 1 ≤ j
        · by_cases h2 : j < d + 1 + vs.length
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨by omega, by omega⟩, show j - d = j - (d + 1) + 1 by omega]
            rfl
          · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h => by omega]
        · rw [ite_eq_right fun h => h1 h.1, ite_eq_right fun h => by omega]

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
  /-- The calldata word at the byte offset `a` is. -/
  | read (a : E)
  /-- The length of the call's data, and the value sent with it. -/
  | size
  | value
  /-- The turns a loop's body has left, as a word. -/
  | turns
  /-- The hash of one word, and of two, one after the other. -/
  | hash1 (a : E)
  | hash2 (a b : E)
  /-- The hash of bytes of words: `parts` is the words, one `more` after
      another down to `last`, and of each the bytes its cut names. -/
  | hashOf (parts : E) (cuts : List (Nat × Nat))
  /-- The words of a `hashOf`: this one and the rest; and none. As a
      number either is 0. -/
  | more (a rest : E)
  | last

/-- A function's body: bindings, requirements and loops, then the values it
    returns. A requirement reverts with `data` where `c` is zero. A loop
    runs as many turns as the word `count` says, from the state `init`. Its
    `body` is a body of its own, which returns the next state: there the
    state is variables 0 up to `init.length`, and what is taken from outside
    the variables after them: `cw` first, then `cr`. The state the loop ends
    in is bound for `rest`.

    `ws`, `cw` and `cr` say how the kernel keeps each: a component of the
    state marked in `ws`, and what is in `cw`, as the word it is; the rest
    as a residue. That changes the nodes and not the meaning. -/
inductive Prog where
  | ret (outs : List E)
  | let_ (a : E) (b : Prog)
  | req (c : E) (data : List Nat) (b : Prog)
  | loop (count : E) (init : List E) (ws : List Bool) (cw cr : List E) (body rest : Prog)
  /-- A loop a turn may leave or fail in. Its state is words. `body`
      returns, before the next state, a word that is not zero where the
      turn is the last, and for each of `datas` a word that is zero where
      the turn fails with those bytes. Where the loop fails the call
      reverts with them: only where `under` is not zero, if there is one.
      The state bound for `rest` is then zeros. -/
  | loopE (count : E) (init : List E) (cw cr : List E) (datas : List (List Nat)) (under : Option E) (body rest : Prog)
  /-- A function of `k` words, for `rest` to call: `body`, whose variables
      0 up to `k` are the arguments, returns its results. It is body `idx`
      of the kernel, after the bodies of its own loops. -/
  | fn (idx k : Nat) (body rest : Prog)
  /-- A call of function `idx` on `args`: its `m` results are bound for `rest`. -/
  | call (idx : Nat) (args : List E) (m : Nat) (rest : Prog)
  /-- The last thing of a body that may revert: `a` where `t` is not zero
      and `b` where it is. A side is requirements, choices and what it
      returns (`Prog.side`). `ne` is which the function says: `if t ≠ 0
      then a else b`, or `if t = 0 then b else a`. -/
  | choice (ne : Bool) (t : E) (a b : Prog)

/-- What each function defined so far computes, by the number of its body:
    its results from its arguments. -/
abbrev Fns := Nat → List Nat → List Nat

/-- No function is defined. -/
def noFns : Fns := fun _ _ => []

/-- The same, and function `idx` is `f`. -/
def Fns.and (F : Fns) (idx : Nat) (f : List Nat → List Nat) : Fns :=
  fun i xs => cond (Nat.beq i idx) (f xs) (F i xs)

mutual
/-- What an expression is, where the variables' values are `ctx` and, in a
    loop's body, `r` turns are left. A variable no binding names is 0. -/
def E.den (μ : Nat) (cd : Call) : E → Trie Nat → Nat → Nat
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
  | .read a, ctx, r => cd (a.den μ cd ctx r)
  | .size, _, _ => dataSize cd
  | .value, _, _ => callValue cd
  | .turns, _, r => r
  | .hash1 a, ctx, r => keccak cd [a.den μ cd ctx r]
  | .hash2 a b, ctx, r => keccak cd [a.den μ cd ctx r, b.den μ cd ctx r]
  | .hashOf parts cuts, ctx, r => cd.hashParts (parts.dens μ cd ctx r) cuts
  | .more _ _, _, _ => 0
  | .last, _, _ => 0
termination_by structural e => e

/-- The words a `hashOf` takes bytes of. -/
def E.dens (μ : Nat) (cd : Call) : E → Trie Nat → Nat → List Nat
  | .more a rest, ctx, r => a.den μ cd ctx r :: rest.dens μ cd ctx r
  | _, _, _ => []
termination_by structural e => e
end

def denOuts (μ : Nat) (cd : Call) : List E → Trie Nat → Nat → List Nat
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

/-- The first `k` of these expressions as a tuple, each still an expression
    to work out: where Lean's kernel compares a loop with the function's
    `iterate`, it meets an expression's meaning on this side and unfolds
    that first. A component taken out of a list of values is a lookup, and
    the kernel would unfold the arithmetic beside it first, down to 2^256
    steps of a `wsub`. -/
def denTup (μ : Nat) (cd : Call) : (k : Nat) → List E → Trie Nat → Nat → Tup k
  | 0, _, _, _ => ()
  | 1, [], _, _ => (0 : Nat)
  | 1, e :: _, ctx, r => e.den μ cd ctx r
  | _ + 2, [], _, _ => (0, tup _ [])
  | k + 2, e :: es, ctx, r => (e.den μ cd ctx r, denTup μ cd (k + 1) es ctx r)

/-- What a turn of a loop's body leaves, as the tuple the function has: the
    body is bindings, then what it returns. -/
def Prog.tupOf (μ : Nat) (cd : Call) (F : Fns) (k : Nat) : Prog → Trie Nat → Nat → Nat → Tup k
  | .ret outs, ctx, _, r => denTup μ cd k outs ctx r
  | .let_ a b, ctx, d, r => b.tupOf μ cd F k (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .call idx args m b, ctx, d, r => b.tupOf μ cd F k (puts ctx d (F idx (denOuts μ cd args ctx r))) (d + m) r
  | _, _, _, _ => Adder.tup k []

/-- `loopEnd`, with the state a tuple throughout. -/
def loopTup (k n : Nat) (start : Tup k) (κ : List Nat) (step : Trie Nat → Nat → Tup k) : List Nat :=
  untup k (iterate n start fun t s => step (puts .nil 0 (untup k s ++ κ)) t)

/-- The bytes of the first of a turn's requirements whose word is zero. -/
def firstZero : List Nat → List (List Nat) → Option (List Nat)
  | v :: vs, data :: datas => if v = 0 then some data else firstZero vs datas
  | _, _ => none

/-- A loop a turn may leave or fail in: at most `n` turns from a state.
    `step` is what a turn returns: whether it is the last, a word for
    each requirement, then the next state. -/
def loopMay (datas : List (List Nat)) (κ : List Nat) (step : Trie Nat → Nat → List Nat) :
    Nat → List Nat → Except (List Nat) (List Nat)
  | 0, σ => .ok σ
  | n + 1, σ =>
    match firstZero ((step (puts .nil 0 (σ ++ κ)) (n + 1)).drop 1) datas with
    | some data => .error data
    | none =>
      if nth (step (puts .nil 0 (σ ++ κ)) (n + 1)) 0 = 0 then
        loopMay datas κ step n ((step (puts .nil 0 (σ ++ κ)) (n + 1)).drop (1 + datas.length))
      else .ok ((step (puts .nil 0 (σ ++ κ)) (n + 1)).drop (1 + datas.length))

/-- The state such a loop leaves for what follows: zeros where it failed.
    It is `k` words whatever the loop did, each still to be worked out:
    Lean's kernel, comparing a function with what is read of it, finds
    the variables after the loop without running it. -/
def ended (k : Nat) (may : Except (List Nat) (List Nat)) : List Nat :=
  untup k (tup k (match may with
    | .ok σ => σ
    | .error _ => []))

/-- What the call reverts with for it: what it failed with, where `on`
    is not zero. -/
def raised : Except (List Nat) (List Nat) → Nat → Option (List Nat)
  | .ok _, _ => none
  | .error data, on => if on = 0 then none else some data

/-- The word a loop's failure is asked under: 1 where it is always asked. -/
def onOf (μ : Nat) (cd : Call) : Option E → Trie Nat → Nat → Nat
  | none, _, _ => 1
  | some u, ctx, r => u.den μ cd ctx r

/-- How a loop a turn may leave or fail in ends, `step` being its turn. -/
def mayOf (μ : Nat) (cd : Call) (count : E) (init cw cr : List E) (datas : List (List Nat))
    (step : Trie Nat → Nat → List Nat) (ctx : Trie Nat) (r : Nat) : Except (List Nat) (List Nat) :=
  loopMay datas (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r) step (count.den μ cd ctx r) (denOuts μ cd init ctx r)

/-- What a body returns where no requirement fails; `d` bindings are around it. -/
def Prog.den (μ : Nat) (cd : Call) : Prog → Fns → Trie Nat → Nat → Nat → List Nat
  | .ret outs, _, ctx, _, r => denOuts μ cd outs ctx r
  | .let_ a b, F, ctx, d, r => b.den μ cd F (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .req _ _ b, F, ctx, d, r => b.den μ cd F ctx d r
  | .loop count init _ cw cr body rest, F, ctx, d, r =>
    rest.den μ cd F (puts ctx d (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t)) (d + init.length) r
  | .loopE count init cw cr datas _ body rest, F, ctx, d, r =>
    rest.den μ cd F (puts ctx d (ended init.length (mayOf μ cd count init cw cr datas
      (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) ctx r))) (d + init.length) r
  -- A function is its body on the arguments, with no turns left to read.
  | .fn idx k body rest, F, ctx, d, r =>
    rest.den μ cd (F.and idx fun xs => body.den μ cd F (puts .nil 0 xs) k 0) ctx d r
  | .call idx args m rest, F, ctx, d, r =>
    rest.den μ cd F (puts ctx d (F idx (denOuts μ cd args ctx r))) (d + m) r
  | .choice true t a b, F, ctx, d, r =>
    if t.den μ cd ctx r ≠ 0 then a.den μ cd F ctx d r else b.den μ cd F ctx d r
  | .choice false t a b, F, ctx, d, r =>
    if t.den μ cd ctx r = 0 then b.den μ cd F ctx d r else a.den μ cd F ctx d r

/-- What a call of a body does. -/
def Prog.out (μ : Nat) (cd : Call) : Prog → Fns → Trie Nat → Nat → Nat → Outcome
  | .ret outs, _, ctx, _, r => .returns (denOuts μ cd outs ctx r)
  | .let_ a b, F, ctx, d, r => b.out μ cd F (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .req c data b, F, ctx, d, r => .require (c.den μ cd ctx r) data (b.out μ cd F ctx d r)
  | .loop count init _ cw cr body rest, F, ctx, d, r =>
    rest.out μ cd F (puts ctx d (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t)) (d + init.length) r
  | .loopE count init cw cr datas under body rest, F, ctx, d, r =>
    match raised (mayOf μ cd count init cw cr datas
        (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) ctx r) (onOf μ cd under ctx r) with
    | some data => .reverts data
    | none =>
      rest.out μ cd F (puts ctx d (ended init.length (mayOf μ cd count init cw cr datas
        (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) ctx r))) (d + init.length) r
  | .fn idx k body rest, F, ctx, d, r =>
    rest.out μ cd (F.and idx fun xs => body.den μ cd F (puts .nil 0 xs) k 0) ctx d r
  | .call idx args m rest, F, ctx, d, r =>
    rest.out μ cd F (puts ctx d (F idx (denOuts μ cd args ctx r))) (d + m) r
  -- A choice is the function's own `if`, in the form it was written.
  | .choice true t a b, F, ctx, d, r =>
    if t.den μ cd ctx r ≠ 0 then a.out μ cd F ctx d r else b.out μ cd F ctx d r
  | .choice false t a b, F, ctx, d, r =>
    if t.den μ cd ctx r = 0 then b.out μ cd F ctx d r else a.out μ cd F ctx d r

/-! ### A choice between outcomes

The kernel language has none: a kernel's requirements are one list, and the
first whose node is zero reverts. A choice is written as that list, each
requirement of a side asked only where the test takes that side. -/

/-- A requirement asked only where the test `t` is as `yes` says: 1, which
    never fails, where it is not. -/
def guard (t : E) (yes : Bool) (c : E) : E :=
  cond yes (.ite t c (.num 1)) (.ite t (.num 1) c)

/-- The choice by `t` of each pair of results. -/
def zipIte (t : E) : List E → List E → List E
  | x :: xs, y :: ys => .ite t x y :: zipIte t xs ys
  | _, _ => []

/-- The requirements of a side, the first asked first, each under `g`: the
    tests of the choices around it. -/
def Prog.sideAsks (g : E → E) : Prog → List (E × List Nat)
  | .req c data b => (g c, data) :: b.sideAsks g
  | .choice _ t a b => a.sideAsks (fun c => g (guard t true c)) ++ b.sideAsks (fun c => g (guard t false c))
  | _ => []

/-- What a side returns. -/
def Prog.sideOuts : Prog → List E
  | .ret outs => outs
  | .req _ _ b => b.sideOuts
  | .choice _ t a b => zipIte t a.sideOuts b.sideOuts
  | _ => []

/-- A side of a choice: requirements, choices between sides that return as
    many results, and what is returned. -/
def Prog.side : Prog → Bool
  | .ret _ => true
  | .req _ _ b => b.side
  | .choice _ _ a b => a.side && b.side && Nat.beq a.sideOuts.length b.sideOuts.length
  | _ => false

/-- Requirements in order, around what follows them. -/
def asks : List (Nat × List Nat) → Outcome → Outcome
  | [], X => X
  | (v, data) :: l, X => .require v data (asks l X)

/-- What follows an outcome that returns: one that reverts stays. -/
def Outcome.next : Outcome → Outcome → Outcome
  | .returns _, X | .raw _, X => X
  | .reverts data, _ => .reverts data

/-! ### As nodes -/

/-- The operand of a field operation as a node read as a field element. `r`
    is the operand compiled as it is, from node `n` on: an argument or a
    number becomes the field's own node, and any other word is read
    through `ofWord`. -/
def lift (w : Bool) (a : E) (n : Nat) (r : Nat × List Kernel.Node) : Nat × List Kernel.Node :=
  match w, a with
  | true, .arg o => (n, [.input o])
  | true, .num c => (n, [.const c])
  | true, _ => (n + r.2.length, r.2 ++ [.ofWord r.1])
  | false, _ => r

mutual
/-- An expression as nodes, the first of them node `n`, where the
    variables' nodes are `ctx`: the node that is its value, and the nodes.
    `sz` is the parameter of a loop's body that holds the turns left. -/
def comp (μ : Nat) : E → Trie Nat → Nat → Nat → Nat × List Kernel.Node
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
  | .read a, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    (n + ra.2.length, ra.2 ++ [.read ra.1])
  | .size, _, _, n => (n, [.size])
  | .value, _, _, n => (n, [.value])
  | .turns, _, sz, n => (n, [.wvar sz])
  | .hash1 a, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    (n + ra.2.length, ra.2 ++ [.keccak [ra.1]])
  | .hash2 a b, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    let rb := comp μ b ctx sz (n + ra.2.length)
    (n + ra.2.length + rb.2.length, ra.2 ++ (rb.2 ++ [.keccak [ra.1, rb.1]]))
  | .hashOf parts cuts, ctx, sz, n =>
    let rp := comps μ parts ctx sz n
    (n + rp.2.length, rp.2 ++ [.hash rp.1 cuts])
  | .more _ _, _, _, n => (n, [.num 0])
  | .last, _, _, n => (n, [.num 0])
termination_by structural e => e

/-- The words of a `hashOf` as nodes, one after another from node `n` on:
    the node of each, and the nodes. -/
def comps (μ : Nat) : E → Trie Nat → Nat → Nat → List Nat × List Kernel.Node
  | .more a rest, ctx, sz, n =>
    let ra := comp μ a ctx sz n
    let rr := comps μ rest ctx sz (n + ra.2.length)
    (ra.1 :: rr.1, ra.2 ++ rr.2)
  | _, _, _, _ => ([], [])
termination_by structural e => e
end

/-- Expressions as nodes, one after another: each as it is, or with `w`
    each read as a field element. -/
def compOuts (μ : Nat) (w : Bool) : List E → Trie Nat → Nat → Nat → List Nat × List Kernel.Node
  | [], _, _, _ => ([], [])
  | e :: es, ctx, sz, n =>
    let r := lift w e n (comp μ e ctx sz n)
    let rs := compOuts μ w es ctx sz (n + r.2.length)
    (r.1 :: rs.1, r.2 ++ rs.2)

/-- A body as nodes: the nodes, those it returns, what it asks, the first
    asked first (a node to be nonzero, with the data to revert with, or a
    loop not to have failed), and the bodies of its loops. -/
structure Flat where
  nodes : List Kernel.Node
  outs : List Nat
  requires : List Kernel.Req
  bodies : List Kernel.Body

/-- Result `j` of function `f` on these arguments, a word, as a node. -/
abbrev wcallNode (f : Nat) (args : List Nat) (j : Nat) : Kernel.Node := .call f args [] (.word j)

/-- Whether parameter `j` of a loop's body is kept as a word: one of the `k`
    components of the state that `ws` marks, or one of the `m` taken from
    outside as words, which come next. -/
def isWord (ws : List Bool) (k m j : Nat) : Bool :=
  cond (decide (j < k)) (ws.getD j false) (decide (j < k + m))

/-- Parameter `j` of a loop's body, as a node. -/
def param (ws : List Bool) (k m j : Nat) : Kernel.Node := cond (isWord ws k m j) (.wvar j) (.var j)

/-- Component `j` of the state a loop ends in, as a node of the kernel. -/
def result (ws : List Bool) (k m nb c : Nat) (init : List Nat) (j : Nat) : Kernel.Node :=
  cond (isWord ws k m j) (.loop nb c init [] (.word j)) (.loop nb c init [] (.res j))

/-- Requirements, then what is returned, as nodes: what `Prog.comp` makes
    of `.req`s and a `.ret`, for a list. -/
def compAsked (μ : Nat) : List (E × List Nat) → List E → Trie Nat → Nat → Nat → Flat
  | [], outs, ctx, sz, n =>
    let r := compOuts μ false outs ctx sz n
    ⟨r.2, r.1, [], []⟩
  | (c, data) :: l, outs, ctx, sz, n =>
    let rc := Adder.comp μ c ctx sz n
    let rb := compAsked μ l outs ctx sz (n + rc.2.length)
    ⟨rc.2 ++ rb.nodes, rb.outs, .nonzero rc.1 data [] :: rb.requires, []⟩

/-- The requirements of a turn: each of these nodes, with its bytes. -/
def zipAsk : List Nat → List (List Nat) → List (Nat × List Nat)
  | x :: xs, data :: datas => (x, data) :: zipAsk xs datas
  | _, _ => []

/-- The node a loop's failure is asked under, where there is one. -/
def compUnder (μ : Nat) : Option E → Trie Nat → Nat → Nat → Nat × List Kernel.Node
  | none, _, _, _ => (0, [])
  | some u, ctx, sz, n => Adder.comp μ u ctx sz n

/-- What a kernel asks of a loop whose turns have requirements, node
    `first`: that it did not fail, where node `u` is not zero if it is
    asked under one. A loop whose turns ask nothing is not asked about. -/
def askRan (datas : List (List Nat)) (under : Option E) (u first : Nat) (reqs : List Kernel.Req) : List Kernel.Req :=
  match datas, under with
  | [], _ => reqs
  | _ :: _, none => .ran first :: reqs
  | _ :: _, some _ => .ranIf u first :: reqs

/-- `d` bindings are around the body, its first node is node `n`, and `nb`
    loops come before it. A loop's nodes are its count, what it carries,
    words then residues, the state it starts from, then a node for each
    component of the state it ends in. -/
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
    ⟨rc.2 ++ rb.nodes, rb.outs, .nonzero rc.1 data [] :: rb.requires, rb.bodies⟩
  | .loop count init ws cw cr body rest, ctx, d, sz, n, nb =>
    let k := init.length
    let m := cw.length
    let size := k + m + cr.length
    let rn := Adder.comp μ count ctx sz n
    let rw := compOuts μ false cw ctx sz (n + rn.2.length)
    let rc := compOuts μ true cr ctx sz (n + rn.2.length + rw.2.length)
    let ri := compOuts μ false init ctx sz (n + rn.2.length + rw.2.length + rc.2.length)
    let first := n + rn.2.length + rw.2.length + rc.2.length + ri.2.length
    let fb := body.comp μ (puts .nil 0 (List.range' 0 size)) size size size nb
    let rb := rest.comp μ (puts ctx d (List.range' first k)) (d + k) sz (first + size) (nb + 1)
    ⟨rn.2 ++ (rw.2 ++ (rc.2 ++ (ri.2 ++
        ((List.range' 0 size).map (result ws k m nb rn.1 (ri.1 ++ (rw.1 ++ rc.1))) ++ rb.nodes)))), rb.outs,
      rb.requires,
      -- The body's parameters are its first nodes; what it carries stays.
      .plain ((List.range' 0 size).map (param ws k m) ++ fb.nodes) (fb.outs ++ List.range' k (m + cr.length)) :: rb.bodies⟩
  -- A loop a turn may leave: the same nodes, with the node its failure is
  -- asked under before its own. Its body asks and stops, and all of its
  -- state is words.
  | .loopE count init cw cr datas under body rest, ctx, d, sz, n, nb =>
    let k := init.length
    let m := cw.length
    let size := k + m + cr.length
    let rn := Adder.comp μ count ctx sz n
    let rw := compOuts μ false cw ctx sz (n + rn.2.length)
    let rc := compOuts μ true cr ctx sz (n + rn.2.length + rw.2.length)
    let ri := compOuts μ false init ctx sz (n + rn.2.length + rw.2.length + rc.2.length)
    let ru := compUnder μ under ctx sz (n + rn.2.length + rw.2.length + rc.2.length + ri.2.length)
    let first := n + rn.2.length + rw.2.length + rc.2.length + ri.2.length + ru.2.length
    let fb := body.comp μ (puts .nil 0 (List.range' 0 size)) size size size nb
    let rb := rest.comp μ (puts ctx d (List.range' first k)) (d + k) sz (first + size) (nb + 1)
    ⟨rn.2 ++ (rw.2 ++ (rc.2 ++ (ri.2 ++ (ru.2 ++
        ((List.range' 0 size).map (result (List.replicate k true) k m nb rn.1 (ri.1 ++ (rw.1 ++ rc.1))) ++ rb.nodes))))),
      rb.outs, askRan datas under ru.1 first rb.requires,
      .ends ((List.range' 0 size).map (param (List.replicate k true) k m) ++ fb.nodes)
        (fb.outs.drop (1 + datas.length) ++ List.range' k (m + cr.length)) (zipAsk (fb.outs.drop 1) datas)
        (some (nth fb.outs 0)) :: rb.bodies⟩
  -- A function is no node where it is defined: a body of the kernel, after
  -- the bodies of its own loops. Its parameters are words.
  | .fn _ k body rest, ctx, d, sz, n, nb =>
    let fb := body.comp μ (puts .nil 0 (List.range' 0 k)) k k k nb
    let rb := rest.comp μ ctx d sz n (nb + fb.bodies.length + 1)
    ⟨rb.nodes, rb.outs, rb.requires, fb.bodies ++ (.plain ((List.range' 0 k).map Kernel.Node.wvar ++ fb.nodes) fb.outs :: rb.bodies)⟩
  -- A call's nodes are its arguments, then a node for each result, a word.
  | .call idx args m rest, ctx, d, sz, n, nb =>
    let ra := compOuts μ false args ctx sz n
    let first := n + ra.2.length
    let rb := rest.comp μ (puts ctx d (List.range' first m)) (d + m) sz (first + m) nb
    ⟨ra.2 ++ ((List.range' 0 m).map (wcallNode idx ra.1) ++ rb.nodes), rb.outs, rb.requires, rb.bodies⟩
  -- A choice is the requirements of its sides, each under its test, then
  -- the choice of what the sides return.
  | .choice ne t a b, ctx, _, sz, n, _ =>
    compAsked μ ((Prog.choice ne t a b).sideAsks fun c => c) (Prog.choice ne t a b).sideOuts ctx sz n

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
def residueNode : Kernel.Node → Bool
  | .input _ | .const _ | .add .. | .mul .. | .neg _ | .ofWord _ | .var _ | .pick .. | .loop _ _ _ _ (.res _) => true
  | _ => false

/-- Node `i` of `g` is a residue. -/
def resAt (g : List Kernel.Node) (i : Nat) : Bool :=
  match Kernel.nodeAt g i with
  | some n => residueNode n
  | none => false

/-- Each of these nodes of `g` is a residue, but for those `ws` marks as
    kept as words. -/
def residues (g : List Kernel.Node) : List Bool → List Nat → Bool
  | _, [] => true
  | ws, i :: l => (ws.headD false || resAt g i) && residues g ws.tail l

/-- Node `n` of `g`, at position `k`, reads only nodes before it, and a
    component a loop keeps as a residue starts from one. Only the nodes
    `comp` writes pass. -/
def readsB (g : List Kernel.Node) (k : Nat) : Kernel.Node → Bool
  | .input _ => true
  | .const _ => true
  | .word _ => true
  | .num _ => true
  | .var _ => true
  | .wvar _ => true
  | .size => true
  | .value => true
  | .read x => decide (x < k)
  | .keccak args => belowB k args
  | .hash args _ => belowB k args
  | .pick .. => true
  | .add x y => decide (x < k) && decide (y < k)
  | .mul x y => decide (x < k) && decide (y < k)
  | .neg x => decide (x < k)
  | .ofWord x => decide (x < k)
  | .ite c x y => decide (c < k) && decide (x < k) && decide (y < k)
  | .op _ args => belowB k args
  | .loop _ count init [] (.res j) =>
    decide (count < k) && belowB k init &&
      (match nth? init j with
        | some i => resAt g i
        | none => false)
  | .loop _ count init [] (.word _) => decide (count < k) && belowB k init
  | .call _ args [] (.res _) => belowB k args
  | .call _ args [] (.word _) => belowB k args
  | _ => false

/-- Every node of the list, the first being node `k` of `g`, passes. The
    count goes up by `Nat.add k 1`: the reader writes a binding's number so
    (`comp`), and with `k + 1` here Lean's kernel, which a function's
    check evaluates this in, worked each number out again from the first. -/
def inOrder (g : List Kernel.Node) : Nat → List Kernel.Node → Bool
  | _, [] => true
  | k, n :: ns => readsB g k n && inOrder g (Nat.add k 1) ns

/-- An operand of field arithmetic: any variable, or what passes as `s` says. -/
def loose (a : E) (s : Bool) : Bool :=
  match a with
  | .var _ => true
  | _ => s

/-- The expression reads a variable from `lo` up to `hi`, which a loop's
    body knows by its residue alone, only as an operand of field arithmetic. -/
def strict (lo hi : Nat) : E → Bool
  | .var k => !(decide (lo ≤ k) && decide (k < hi))
  | .arg _ | .num _ | .pick _ | .size | .value | .turns => true
  | .op1 _ a | .read a | .hash1 a => strict lo hi a
  | .op2 _ a b | .hash2 a b => strict lo hi a && strict lo hi b
  | .op3 _ a b c => strict lo hi a && strict lo hi b && strict lo hi c
  | .hashOf parts _ => strict lo hi parts
  | .more a rest => strict lo hi a && strict lo hi rest
  | .last => true
  | .fadd _ _ a b | .fmul _ _ a b => loose a (strict lo hi a) && loose b (strict lo hi b)
  | .fneg _ a | .felt a => loose a (strict lo hi a)
  | .ite c x y => strict lo hi c && strict lo hi x && strict lo hi y

/-- Whether a function of body `i`, `k` arguments and `a` results is among
    those defined, each written so. -/
def hasDef : List (Nat × Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | (i', k', a') :: l, i, k, a => (decide (i' = i) && decide (k' = k) && decide (a' = a)) || hasDef l i k a

/-- Bindings and calls, then what is returned: what a loop's body may be. -/
def Prog.simple : Prog → Bool
  | .ret _ => true
  | .let_ _ b => b.simple
  | .call _ _ _ b => b.simple
  | _ => false

/-- The body passes: `strict` everywhere, and for each loop, a body that is
    `simple` and in order and leaves a residue for each component the kernel
    keeps as one. That such a component starts from a residue is asked of
    the kernel's nodes (`readsB`). -/
def Prog.ok (μ : Nat) (lo hi : Nat) : Prog → Nat → List (Nat × Nat × Nat) → Bool
  | .ret outs, _, _ => outs.all (strict lo hi)
  | .let_ a b, nb, fs => strict lo hi a && b.ok μ lo hi nb fs
  | .req c _ b, nb, fs => strict lo hi c && b.ok μ lo hi nb fs
  | .loop count init ws cw cr body rest, nb, fs =>
    let k := init.length
    let m := cw.length
    let size := k + m + cr.length
    let fb := body.comp μ (puts .nil 0 (List.range' 0 size)) size size size nb
    let nodes := (List.range' 0 size).map (param ws k m) ++ fb.nodes
    !init.isEmpty && init.all (strict lo hi) && cr.all (fun e => loose e (strict lo hi e)) && body.simple
      && body.ok μ (k + m) size nb fs && inOrder nodes 0 nodes && decide (fb.outs.length = k) && residues nodes ws fb.outs
      && rest.ok μ lo hi (nb + 1) fs && strict lo hi count && cw.all (strict lo hi)
  | .loopE count init cw cr datas under body rest, nb, fs =>
    let k := init.length
    let m := cw.length
    let size := k + m + cr.length
    let fb := body.comp μ (puts .nil 0 (List.range' 0 size)) size size size nb
    let nodes := (List.range' 0 size).map (param (List.replicate k true) k m) ++ fb.nodes
    !init.isEmpty && init.all (strict lo hi) && cr.all (fun e => loose e (strict lo hi e)) && body.simple
      && body.ok μ (k + m) size nb fs && inOrder nodes 0 nodes && decide (fb.outs.length = 1 + datas.length + k)
      && rest.ok μ lo hi (nb + 1) fs && strict lo hi count && cw.all (strict lo hi)
      && (match under with
          | some u => strict lo hi u
          | none => true)
  -- A function's body passes on its own, its nodes are in order, and it
  -- is the body of the number it is called by.
  | .fn idx k body rest, nb, fs =>
    let fb := body.comp μ (puts .nil 0 (List.range' 0 k)) k k k nb
    let nodes := (List.range' 0 k).map Kernel.Node.wvar ++ fb.nodes
    decide (idx = nb + fb.bodies.length) && body.ok μ 0 0 nb fs && inOrder nodes 0 nodes
      && rest.ok μ lo hi (idx + 1) ((idx, k, fb.outs.length) :: fs)
  -- A call is of a function defined before it, with as many arguments
  -- and results as that one has.
  | .call idx args m rest, nb, fs => args.all (strict lo hi) && hasDef fs idx args.length m && rest.ok μ lo hi nb fs
  -- A choice has sides, and what they are written as passes.
  | .choice ne t a b, _, _ =>
    (Prog.choice ne t a b).side && ((Prog.choice ne t a b).sideAsks fun c => c).all (fun q => strict lo hi q.1)
      && (Prog.choice ne t a b).sideOuts.all (strict lo hi)

/-- What `denote_plain` asks of a function's body, and of its modulus: that
    it is above zero and a word. -/
def Prog.checked (μ : Nat) (p : Prog) : Bool :=
  inOrder (p.comp μ .nil 0 0 0 0).nodes 0 (p.comp μ .nil 0 0 0 0).nodes && p.ok μ 0 0 0 []
    && decide (0 < μ) && decide (μ < W)

theorem inOrder_at {g : List Kernel.Node} : ∀ (ns : List Kernel.Node) (k i : Nat) (n : Kernel.Node),
    inOrder g k ns = true → Kernel.nodeAt ns i = some n → readsB g (k + i) n = true
  | [], _, _, _, _, h => by simp [Kernel.nodeAt] at h
  | m :: _, k, 0, n, hs, h => by
      simp only [inOrder, Bool.and_eq_true] at hs
      have : m = n := by simpa [Kernel.nodeAt] using h
      rw [← this]
      exact hs.1
  | _ :: ns, k, i + 1, n, hs, h => by
      simp only [inOrder, Bool.and_eq_true] at hs
      have h' : Kernel.nodeAt ns i = some n := by simpa [Kernel.nodeAt] using h
      have := inOrder_at ns (Nat.add k 1) i n hs.2 h'
      rw [show k + (i + 1) = Nat.add k 1 + i by show _ = k + 1 + i; omega]
      exact this

/-- A node of `G` after `pre` and `mid`: it is there, it reads only earlier
    nodes, and it is a node of `G`. -/
theorem node_at {G pre mid rest : List Kernel.Node} {n : Kernel.Node} (hs : inOrder G 0 G = true)
    (hG : G = pre ++ (mid ++ n :: rest)) :
    Kernel.nodeAt G (pre.length + mid.length) = some n ∧ readsB G (pre.length + mid.length) n = true ∧
      pre.length + mid.length < G.length := by
  have hat : Kernel.nodeAt G (pre.length + mid.length) = some n := by
    rw [hG, ← List.append_assoc, ← List.length_append]
    exact nodeAt_append _ _ _
  refine ⟨hat, ?_, nodeAt_within _ _ _ hat⟩
  have := inOrder_at G 0 _ n hs hat
  rwa [Nat.zero_add] at this

/-- The same after two runs of nodes. -/
theorem node_at2 {G pre m1 m2 rest : List Kernel.Node} {n : Kernel.Node} (hs : inOrder G 0 G = true)
    (hG : G = pre ++ (m1 ++ (m2 ++ n :: rest))) :
    Kernel.nodeAt G (pre.length + m1.length + m2.length) = some n ∧
      readsB G (pre.length + m1.length + m2.length) n = true ∧ pre.length + m1.length + m2.length < G.length := by
  have := node_at (pre := pre) (mid := m1 ++ m2) hs (by rw [List.append_assoc]; exact hG)
  rwa [List.length_append, ← Nat.add_assoc] at this

/-- The same after three. -/
theorem node_at3 {G pre m1 m2 m3 rest : List Kernel.Node} {n : Kernel.Node} (hs : inOrder G 0 G = true)
    (hG : G = pre ++ (m1 ++ (m2 ++ (m3 ++ n :: rest)))) :
    Kernel.nodeAt G (pre.length + m1.length + m2.length + m3.length) = some n ∧
      readsB G (pre.length + m1.length + m2.length + m3.length) n = true ∧
      pre.length + m1.length + m2.length + m3.length < G.length := by
  have := node_at2 (pre := pre) (m1 := m1 ++ m2) (m2 := m3) hs (by rw [List.append_assoc]; exact hG)
  rwa [List.length_append, ← Nat.add_assoc] at this

/-! ### The nodes compute the expression -/


section
variable {μ : Nat} {cd : Call} {L : Kernel.Loops} {env : Kernel.Env} {G : List Kernel.Node} {lo hi sz r : Nat}

/-- What a binding's node is to its value. A variable from `lo` up to `hi`
    is known by its residue alone; any other is the node's value. -/
def Bound (μ : Nat) (cd : Call) (L : Kernel.Loops) (env : Kernel.Env) (G : List Kernel.Node) (lo hi k v i : Nat) : Prop :=
  i < G.length ∧ Kernel.den μ cd L env G i % μ = v % μ ∧ (¬(lo ≤ k ∧ k < hi) → Kernel.den μ cd L env G i = v)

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
  · rw [ite_eq_left hk, ite_eq_left hk]
    have := hr (k - d) (by omega)
    rwa [show d + (k - d) = k by omega] at this
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact h k

/-- A variable's node: there, and its value's residue; its value where the
    variable is not one known by its residue alone. -/
theorem var_ok (hs : inOrder G 0 G = true) {cv ci : Trie Nat} (ht : Tied (Bound μ cd L env G lo hi) cv ci) (k : Nat)
    (pre rest : List Kernel.Node) (hG : G = pre ++ ((comp μ (.var k) ci sz pre.length).2 ++ rest)) :
    Bound μ cd L env G lo hi k ((E.var k).den μ cd cv r) (comp μ (.var k) ci sz pre.length).1 := by
  have hk := ht k
  simp only [comp, E.den] at hG ⊢
  cases hv : cv.get k <;> cases hi : ci.get k <;> simp only [hv, hi, tied] at hk hG ⊢
  · obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
    simp only [List.length_nil, Nat.add_zero] at hat hlt
    exact ⟨hlt, by rw [Kernel.den_num μ cd L env G hat], fun _ => Kernel.den_num μ cd L env G hat⟩
  · exact hk

/-- The operand of a field operation: its node, read as a field element, is
    the operand's residue, and with `w` it is a residue. `ih` is what is
    known of the operand as it is. -/
theorem lift_ok [Modulus μ] (hs : inOrder G 0 G = true) (a : E) (cv ci : Trie Nat)
    (ih : ∀ (pre rest : List Kernel.Node), G = pre ++ ((comp μ a ci sz pre.length).2 ++ rest) →
      (comp μ a ci sz pre.length).1 < G.length ∧ Kernel.den μ cd L env G (comp μ a ci sz pre.length).1 % μ = a.den μ cd cv r % μ)
    (w : Bool) (pre rest : List Kernel.Node)
    (hG : G = pre ++ ((lift w a pre.length (comp μ a ci sz pre.length)).2 ++ rest)) :
    (lift w a pre.length (comp μ a ci sz pre.length)).1 < G.length ∧
      Kernel.den μ cd L env G (lift w a pre.length (comp μ a ci sz pre.length)).1 % μ = a.den μ cd cv r % μ ∧
      (w = true → Kernel.den μ cd L env G (lift w a pre.length (comp μ a ci sz pre.length)).1 < μ) := by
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
          Kernel.den μ cd L env G (lift true a pre.length (comp μ a ci sz pre.length)).1 % μ = a.den μ cd cv r % μ ∧
          (true = true → Kernel.den μ cd L env G (lift true a pre.length (comp μ a ci sz pre.length)).1 < μ) := by
      intro e
      rw [e] at hG ⊢
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hG
      obtain ⟨_, v⟩ := ih pre _ hG
      obtain ⟨hat, hr, hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr
      rw [Kernel.den_ofWord μ cd L env G hat hr, Nat.mod_mod, v]
      exact ⟨hlt, rfl, fun _ => Nat.mod_lt _ hP⟩
    cases a <;> first | exact wrap rfl | skip
    · simp only [lift, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      rw [Kernel.den_input μ cd L env G hat]
      exact ⟨hlt, by simp [E.den], fun _ => Nat.mod_lt _ hP⟩
    · simp only [lift, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      rw [Kernel.den_const μ cd L env G hat]
      exact ⟨hlt, by simp [E.den], fun _ => Nat.mod_lt _ hP⟩

/-- What is known of an operand of field arithmetic as it is: its residue.
    `exact` is what is known where it reads no variable by its residue. -/
theorem operand_ok (hs : inOrder G 0 G = true) {cv ci : Trie Nat} (ht : Tied (Bound μ cd L env G lo hi) cv ci) (a : E)
    (hl : loose a (strict lo hi a) = true)
    (exact : strict lo hi a = true → ∀ (pre rest : List Kernel.Node), G = pre ++ ((comp μ a ci sz pre.length).2 ++ rest) →
      (comp μ a ci sz pre.length).1 < G.length ∧ Kernel.den μ cd L env G (comp μ a ci sz pre.length).1 = a.den μ cd cv r)
    (pre rest : List Kernel.Node) (hG : G = pre ++ ((comp μ a ci sz pre.length).2 ++ rest)) :
    (comp μ a ci sz pre.length).1 < G.length ∧ Kernel.den μ cd L env G (comp μ a ci sz pre.length).1 % μ = a.den μ cd cv r % μ := by
  have strictly : strict lo hi a = true → (comp μ a ci sz pre.length).1 < G.length ∧
      Kernel.den μ cd L env G (comp μ a ci sz pre.length).1 % μ = a.den μ cd cv r % μ := fun h => by
    obtain ⟨l, v⟩ := exact h pre rest hG
    exact ⟨l, by rw [v]⟩
  cases a <;> first | exact strictly hl | skip
  obtain ⟨l, v, _⟩ := var_ok (r := r) hs ht _ pre rest hG
  exact ⟨l, v⟩

mutual
/-- COMPILE. Where the nodes of an expression are part of `G`, and each
    binding's node has its value, the node the expression ends in has the
    expression's. -/
theorem comp_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) :
    ∀ (e : E) (cv ci : Trie Nat), Tied (Bound μ cd L env G lo hi) cv ci → strict lo hi e = true →
      ∀ (pre rest : List Kernel.Node), G = pre ++ ((comp μ e ci sz pre.length).2 ++ rest) →
        (comp μ e ci sz pre.length).1 < G.length ∧ Kernel.den μ cd L env G (comp μ e ci sz pre.length).1 = e.den μ cd cv r
  | .var k, cv, ci, ht, hst, pre, rest, hG => by
      obtain ⟨l, _, v⟩ := var_ok (r := r) hs ht k pre rest hG
      simp only [strict, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hst
      exact ⟨l, v (by omega)⟩
  | .arg o, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, Kernel.den_word μ cd L env G hat⟩
  | .num c, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, Kernel.den_num μ cd L env G hat⟩
  | .pick table, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, by rw [Kernel.den_pick μ cd L env G hat, hr, entry_eval]; rfl⟩
  | .op1 o a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      refine ⟨hlt, ?_⟩
      rw [Kernel.den_op μ cd L env G hat (belowB_sound _ hr')]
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
      rw [Kernel.den_op μ cd L env G hat (belowB_sound _ hr')]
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
      rw [Kernel.den_op μ cd L env G hat (belowB_sound _ hr')]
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
      rw [Kernel.den_add μ cd L env G hat hr'.1 hr'.2]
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
      rw [Kernel.den_mul μ cd L env G hat hr'.1 hr'.2]
      simp only [E.den, Mod.mul]
      rw [Nat.mul_mod, va, vb, ← Nat.mul_mod]
  | .fneg wa a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va, _⟩ := lift_ok hs a cv ci (operand_ok hs ht a hst (comp_ok hs hr a cv ci ht)) wa pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr'
      refine ⟨hlt, ?_⟩
      rw [Kernel.den_neg μ cd L env G hat hr', va]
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
      rw [Kernel.den_ite μ cd L env G hat hr'.1.1 hr'.1.2 hr'.2]
      simp only [E.den, va, vb, vc, choose]
  | .read a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      simp only [readsB, decide_eq_true_eq] at hr'
      refine ⟨hlt, ?_⟩
      rw [Kernel.den_read μ cd L env G hat hr', va]
      rfl
  | .size, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, Kernel.den_size μ cd L env G hat⟩
  | .value, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, Kernel.den_value μ cd L env G hat⟩
  | .turns, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, by rw [Kernel.den_wvar μ cd L env G hat, hr]; rfl⟩
  | .hash1 a, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      refine ⟨hlt, ?_⟩
      rw [Kernel.den_keccak μ cd L env G hat (belowB_sound _ hr')]
      simp only [List.map, E.den, va, keccak]
  | .hash2 a b, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst.1 pre _ hG
      obtain ⟨_, vb⟩ := comp_ok hs hr b cv ci ht hst.2 (pre ++ (comp μ a ci sz pre.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vb
      obtain ⟨hat, hr', hlt⟩ := node_at2 hs hG
      refine ⟨hlt, ?_⟩
      rw [Kernel.den_keccak μ cd L env G hat (belowB_sound _ hr')]
      simp only [List.map, E.den, va, vb, keccak]
  | .hashOf parts cuts, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict] at hst
      simp only [comp, List.append_assoc, List.cons_append, List.nil_append] at hG ⊢
      have vp := comps_ok hs hr parts cv ci ht hst pre _ hG
      obtain ⟨hat, hr', hlt⟩ := node_at hs hG
      refine ⟨hlt, ?_⟩
      rw [Kernel.den_hash μ cd L env G hat (belowB_sound _ hr'), vp]
      simp only [E.den]
  | .more _ _, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, Kernel.den_num μ cd L env G hat⟩
  | .last, cv, ci, _, _, pre, rest, hG => by
      simp only [comp, List.cons_append, List.nil_append] at hG ⊢
      obtain ⟨hat, _, hlt⟩ := node_at (pre := pre) (mid := []) hs (by simpa using hG)
      simp only [List.length_nil, Nat.add_zero] at hat hlt
      exact ⟨hlt, Kernel.den_num μ cd L env G hat⟩

/-- The same for the words of a `hashOf`: their nodes have their values. -/
theorem comps_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) :
    ∀ (e : E) (cv ci : Trie Nat), Tied (Bound μ cd L env G lo hi) cv ci → strict lo hi e = true →
      ∀ (pre rest : List Kernel.Node), G = pre ++ ((comps μ e ci sz pre.length).2 ++ rest) →
        (comps μ e ci sz pre.length).1.map (Kernel.den μ cd L env G) = e.dens μ cd cv r
  | .more a more, cv, ci, ht, hst, pre, rest, hG => by
      simp only [strict, Bool.and_eq_true] at hst
      simp only [comps, List.append_assoc] at hG ⊢
      obtain ⟨_, va⟩ := comp_ok hs hr a cv ci ht hst.1 pre _ hG
      have vr := comps_ok hs hr more cv ci ht hst.2 (pre ++ (comp μ a ci sz pre.length).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at vr
      simp only [List.map, E.dens, va, vr]
  | .var _, _, _, _, _, _, _, _ | .arg _, _, _, _, _, _, _, _ | .num _, _, _, _, _, _, _, _
  | .op1 _ _, _, _, _, _, _, _, _ | .op2 _ _ _, _, _, _, _, _, _, _ | .op3 _ _ _ _, _, _, _, _, _, _, _
  | .fadd _ _ _ _, _, _, _, _, _, _, _ | .fmul _ _ _ _, _, _, _, _, _, _, _ | .fneg _ _, _, _, _, _, _, _, _
  | .felt _, _, _, _, _, _, _, _ | .pick _, _, _, _, _, _, _, _ | .ite _ _ _, _, _, _, _, _, _, _
  | .read _, _, _, _, _, _, _, _ | .size, _, _, _, _, _, _, _ | .value, _, _, _, _, _, _, _
  | .turns, _, _, _, _, _, _, _ | .hash1 _, _, _, _, _, _, _, _ | .hash2 _ _, _, _, _, _, _, _, _
  | .hashOf _ _, _, _, _, _, _, _, _ | .last, _, _, _, _, _, _, _ => rfl
end

/-- Expressions one after another, each as it is: their nodes have their values. -/
theorem compOuts_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) {cv ci : Trie Nat}
    (ht : Tied (Bound μ cd L env G lo hi) cv ci) :
    ∀ (es : List E), es.all (strict lo hi) = true →
      ∀ (pre rest : List Kernel.Node), G = pre ++ ((compOuts μ false es ci sz pre.length).2 ++ rest) →
        (compOuts μ false es ci sz pre.length).1.map (Kernel.den μ cd L env G) = denOuts μ cd es cv r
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
      ∀ (pre rest : List Kernel.Node), G = pre ++ ((compOuts μ true es ci sz pre.length).2 ++ rest) →
        (compOuts μ true es ci sz pre.length).1.map (Kernel.den μ cd L env G) = (denOuts μ cd es cv r).map (· % μ)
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
    step, and `Inv` what holds of the state before each and after: that the
    components the kernel keeps as residues are residues. -/
theorem turns_ok {cd : Call} {Lb : Kernel.Loops} {nodes : List Kernel.Node} {next : List Nat} {k size : Nat} {κ : List Nat}
    (Inv : List Nat → Prop) (D : Nat → List Nat → List Nat)
    (hturn : ∀ (t : Nat) (σ : List Nat), σ.length = k → Inv σ →
      Kernel.wturn μ cd Lb nodes next size t (σ ++ κ) = D t σ ++ κ ∧ (D t σ).length = k ∧ Inv (D t σ)) :
    ∀ (n : Nat) (s : Tup k), Inv (untup k s) →
      Kernel.wturns μ cd Lb nodes next size n (untup k s ++ κ) = untup k (iterate n s fun t s => tup k (D t (untup k s))) ++ κ ∧
        Inv (untup k (iterate n s fun t s => tup k (D t (untup k s))))
  | 0, _, hf => ⟨rfl, hf⟩
  | n + 1, s, hf => by
      obtain ⟨ht, hl, hd⟩ := hturn (n + 1) (untup k s) (untup_length k s) hf
      have ih := turns_ok Inv D hturn n (tup k (D (n + 1) (untup k s))) (by rw [untup_tup k _ hl]; exact hd)
      rw [untup_tup k _ hl] at ih
      rw [Kernel.wturns, ht]
      exact ih

/-- The requirements of a turn fail as the words of their nodes say. -/
theorem wfails_zipAsk (cd : Call) (L : Kernel.Loops) (env : Kernel.Env) (g : List Kernel.Node) :
    ∀ (xs : List Nat) (datas : List (List Nat)),
      Kernel.wfails μ cd L env g (zipAsk xs datas) = firstZero (xs.map (Kernel.den μ cd L env g)) datas
  | [], datas => by cases datas <;> rfl
  | _ :: _, [] => rfl
  | x :: xs, data :: datas => by
      simp only [zipAsk, Kernel.wfails, List.map, firstZero, wfails_zipAsk cd L env g xs datas]

theorem replicate_getD : ∀ (k i : Nat), i < k → (List.replicate k true).getD i false = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => by
      have := replicate_getD k i (Nat.lt_of_succ_lt_succ h)
      simpa [List.replicate] using this

theorem nth_replicate : ∀ (k i : Nat), nth (List.replicate k 0) i = 0
  | 0, i => nth_ge [] i (Nat.zero_le _)
  | _ + 1, 0 => rfl
  | k + 1, i + 1 => nth_replicate k i

theorem ended_ok {k : Nat} {σ : List Nat} (h : σ.length = k) : ended k (.ok σ) = σ := untup_tup k σ h

theorem ended_length (k : Nat) (may : Except (List Nat) (List Nat)) : (ended k may).length = k := untup_length k _

theorem ended_error : ∀ (k : Nat) (data : List Nat), ended k (.error data) = List.replicate k 0
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, data => by
      have ih := ended_error (k + 1) data
      simp only [ended] at ih ⊢
      simp only [untup, tup, nth, List.drop_nil, ih, List.replicate]

theorem firstZero_nil : ∀ (l : List Nat), firstZero l [] = none
  | [] => rfl
  | _ :: _ => rfl

/-- A loop whose turns ask nothing does not fail. -/
theorem loopMay_nil (κ : List Nat) (step : Trie Nat → Nat → List Nat) :
    ∀ (n : Nat) (σ : List Nat), ∃ σ', loopMay [] κ step n σ = .ok σ'
  | 0, σ => ⟨σ, rfl⟩
  | n + 1, σ => by
      simp only [loopMay, firstZero_nil]
      by_cases h0 : nth (step (puts .nil 0 (σ ++ κ)) (n + 1)) 0 = 0
      · rw [ite_eq_left h0]; exact loopMay_nil κ step n _
      · rw [ite_eq_right h0]; exact ⟨_, rfl⟩

/-- MAYS. Where one turn of a body fails, goes on or stops as a step on
    the state says, what it carries kept, the body's turns end as the
    steps do: failing with the same bytes, or in the same state. -/
theorem mays_ok {cd : Call} {Lb : Kernel.Loops} {B : Kernel.Body} {k : Nat} {κ' : List Nat}
    (datas : List (List Nat)) (κ : List Nat) (step : Trie Nat → Nat → List Nat)
    (hturn : ∀ (t : Nat) (σ : List Nat), σ.length = k →
      Kernel.turn μ cd Lb B t ⟨σ ++ κ', []⟩ =
        (match firstZero ((step (puts .nil 0 (σ ++ κ)) t).drop 1) datas with
        | some data => .fail data
        | none =>
          if nth (step (puts .nil 0 (σ ++ κ)) t) 0 = 0 then
            .go ⟨(step (puts .nil 0 (σ ++ κ)) t).drop (1 + datas.length) ++ κ', []⟩
          else .stop ⟨(step (puts .nil 0 (σ ++ κ)) t).drop (1 + datas.length) ++ κ', []⟩) ∧
      ((step (puts .nil 0 (σ ++ κ)) t).drop (1 + datas.length)).length = k) :
    ∀ (n : Nat) (σ : List Nat), σ.length = k →
      Kernel.turns μ cd Lb B n ⟨σ ++ κ', []⟩ =
        (match loopMay datas κ step n σ with
        | .ok σ' => .done ⟨σ' ++ κ', []⟩
        | .error data => .failed data) ∧
      ∀ σ', loopMay datas κ step n σ = .ok σ' → σ'.length = k
  | 0, _, hl => ⟨rfl, fun _ h => by cases h; exact hl⟩
  | n + 1, σ, hl => by
      obtain ⟨ht, hk⟩ := hturn (n + 1) σ hl
      have ih := mays_ok datas κ step hturn n _ hk
      simp only [loopMay]
      generalize step (puts .nil 0 (σ ++ κ)) (n + 1) = o at ht hk ih ⊢
      cases hz : firstZero (o.drop 1) datas with
      | some data =>
        rw [hz] at ht
        exact ⟨Kernel.turns_fail μ cd Lb B n _ data ht, fun _ h => by cases h⟩
      | none =>
        rw [hz] at ht
        by_cases h0 : nth o 0 = 0
        · rw [ite_eq_left h0] at ht
          simp only [ite_eq_left h0]
          rw [Kernel.turns_go μ cd Lb B n _ _ ht]
          exact ih
        · rw [ite_eq_right h0] at ht
          simp only [ite_eq_right h0]
          exact ⟨Kernel.turns_stop μ cd Lb B n _ _ ht, fun _ h => by cases h; exact hk⟩

/-- A residue: a field node's value. -/
theorem res_lt [Modulus μ] {cd : Call} {L : Kernel.Loops} {env : Kernel.Env} {G : List Kernel.Node} (hs : inOrder G 0 G = true)
    {x : Nat} (h : resAt G x = true) : Kernel.den μ cd L env G x < μ := by
  have hP : 0 < μ := Modulus.pos
  unfold resAt at h
  cases hn : Kernel.nodeAt G x with
  | none => simp [hn] at h
  | some n =>
    have hf : residueNode n = true := by simpa [hn] using h
    have hb := inOrder_at G 0 x n hs hn
    rw [Nat.zero_add] at hb
    cases n with
    | loop b count init ainit out =>
      cases out <;> first | (simp [residueNode] at hf; done) | skip
      cases ainit <;> first | (simp [readsB] at hb; done) | skip
      simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [Kernel.den_loop μ cd L env G hn hb.1.1 (belowB_sound _ hb.1.2)]
      exact Nat.mod_lt _ hP
    | _ =>
      first | (simp [residueNode] at hf; done) | skip
      all_goals try simp only [readsB, Bool.and_eq_true, decide_eq_true_eq] at hb
      all_goals first
        | rw [Kernel.den_input μ cd L env G hn]
        | rw [Kernel.den_const μ cd L env G hn]
        | rw [Kernel.den_add μ cd L env G hn hb.1 hb.2]
        | rw [Kernel.den_mul μ cd L env G hn hb.1 hb.2]
        | rw [Kernel.den_neg μ cd L env G hn hb]
        | rw [Kernel.den_ofWord μ cd L env G hn hb]
        | rw [Kernel.den_var μ cd L env G hn]
        | rw [Kernel.den_pick μ cd L env G hn]
      all_goals exact Nat.mod_lt _ hP

/-- The nodes a body leaves for the components kept as residues have
    residues for values. -/
theorem field_lt [Modulus μ] {cd : Call} {L : Kernel.Loops} {env : Kernel.Env} {G : List Kernel.Node} (hs : inOrder G 0 G = true) :
    ∀ (ws : List Bool) (l : List Nat), residues G ws l = true →
      ∀ i, ws.getD i false = false → nth (l.map (Kernel.den μ cd L env G)) i < μ
  | _, [], _, _, _ => (Modulus.pos (μ := μ))
  | ws, x :: l, h, i, hw => by
      simp only [residues, Bool.and_eq_true, Bool.or_eq_true] at h
      cases i with
      | succ i => exact field_lt hs ws.tail l h.2 i (by cases ws <;> simp_all)
      | zero =>
        have hh : ws.headD false = false := by cases ws <;> simp_all
        rcases h.1 with h1 | h1
        · rw [hh] at h1; cases h1
        · exact res_lt hs h1

theorem nth?_nth : ∀ (l r : List Nat) (i : Nat), i < l.length → nth? (l ++ r) i = some (nth l i)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => nth?_nth l r i (by simpa using h)

/-- A parameter of a loop's body is its component of the state: as it is
    where the kernel keeps a word, and as a residue where it keeps one. -/
theorem param_den {cd : Call} {Lb : Kernel.Loops} (ws : List Bool) (k m : Nat) (nodes : List Kernel.Node) (τ : List Nat) (t : Nat) {j : Nat}
    (hj : j < τ.length) :
    Kernel.den μ cd Lb (Kernel.wloopEnv τ.length τ t) ((List.range' 0 τ.length).map (param ws k m) ++ nodes) j =
      cond (isWord ws k m j) (nth τ j) (nth τ j % μ) := by
  have hat := block_at (param ws k m) τ.length 0 [] nodes j hj
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hat
  cases hw : isWord ws k m j
  · rw [show param ws k m j = Kernel.Node.var j by simp [param, hw]] at hat
    rw [Kernel.den_var μ cd _ _ _ hat]
    simp [Kernel.wloopEnv, Kernel.loopEnv, Nat.ne_of_lt hj]
  · rw [show param ws k m j = Kernel.Node.wvar j by simp [param, hw]] at hat
    rw [Kernel.den_wvar μ cd _ _ _ hat]
    simp [Kernel.wloopEnv, Kernel.loopEnv, Nat.ne_of_lt hj]

/-- The parameters of a body are tied to the state `σ` as it is, while its
    components kept as residues are residues, to what is carried as words,
    `ω`, as it is, and to what is carried as residues, `κ`, by its residue. -/
theorem params_tied [Modulus μ] {cd : Call} {Lb : Kernel.Loops} (ws : List Bool) (nodes : List Kernel.Node) (σ ω κ : List Nat) (t : Nat)
    (hσ : ∀ i, i < σ.length → ws.getD i false = false → nth σ i < μ) :
    Tied (Bound μ cd Lb (Kernel.wloopEnv (σ ++ (ω ++ κ.map (· % μ))).length (σ ++ (ω ++ κ.map (· % μ))) t)
        ((List.range' 0 (σ ++ (ω ++ κ.map (· % μ))).length).map (param ws σ.length ω.length) ++ nodes)
        (σ.length + ω.length) (σ.length + ω.length + κ.length))
      (puts .nil 0 (σ ++ (ω ++ κ))) (puts .nil 0 (List.range' 0 (σ ++ (ω ++ κ.map (· % μ))).length)) := by
  refine (Tied.nil _).puts 0 (by simp) fun j hj => ?_
  have hj' : j < (σ ++ (ω ++ κ.map (· % μ))).length := by simpa using hj
  have hd := param_den (μ := μ) (cd := cd) (Lb := Lb) ws σ.length ω.length nodes (σ ++ (ω ++ κ.map (· % μ))) t hj'
  have hl : j < ((List.range' 0 (σ ++ (ω ++ κ.map (· % μ))).length).map (param ws σ.length ω.length) ++ nodes).length := by
    simp only [List.length_append, List.length_map, List.length_range'] at hj' ⊢
    omega
  rw [Nat.zero_add, nth_range' _ _ _ hj', Nat.zero_add]
  by_cases h : j < σ.length
  · -- A component of the state.
    have hw : isWord ws σ.length ω.length j = ws.getD j false := by
      unfold isWord; rw [decide_eq_true h]; rfl
    rw [nth_append_left _ _ _ h, hw] at hd
    rw [nth_append_left _ _ _ h]
    cases hk : ws.getD j false
    · rw [hk] at hd
      simp only [Bool.cond_false] at hd
      rw [Nat.mod_eq_of_lt (hσ j h hk)] at hd
      exact ⟨hl, by rw [hd], fun _ => hd⟩
    · rw [hk] at hd
      simp only [Bool.cond_true] at hd
      exact ⟨hl, by rw [hd], fun _ => hd⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = σ.length + i := ⟨j - σ.length, by omega⟩
    have a : ¬ σ.length + i < σ.length := by omega
    rw [nth_append_right] at hd
    rw [nth_append_right]
    by_cases h2 : i < ω.length
    · -- Carried as a word.
      have b : σ.length + i < σ.length + ω.length := by omega
      have hw : isWord ws σ.length ω.length (σ.length + i) = true := by simp [isWord, a, b]
      rw [hw] at hd
      simp only [Bool.cond_true] at hd
      rw [nth_append_left _ _ _ h2] at hd
      rw [nth_append_left _ _ _ h2]
      exact ⟨hl, by rw [hd], fun _ => hd⟩
    · -- Carried as a residue: known by its residue alone.
      obtain ⟨i', rfl⟩ : ∃ i', i = ω.length + i' := ⟨i - ω.length, by omega⟩
      have b : ¬ σ.length + (ω.length + i') < σ.length + ω.length := by omega
      have hw : isWord ws σ.length ω.length (σ.length + (ω.length + i')) = false := by simp [isWord, a, b]
      rw [hw] at hd
      simp only [Bool.cond_false] at hd
      rw [nth_append_right, nth_mod] at hd
      rw [nth_append_right]
      have h1 : σ.length + ω.length ≤ σ.length + (ω.length + i') := by omega
      have h3 : σ.length + (ω.length + i') < σ.length + ω.length + κ.length := by
        simp only [List.length_append, List.length_map] at hj'
        omega
      exact ⟨hl, by rw [hd, Nat.mod_mod, Nat.mod_mod], fun hn => absurd ⟨h1, h3⟩ hn⟩

theorem denOuts_length (μ : Nat) (cd : Call) : ∀ (es : List E) (ctx : Trie Nat) (r : Nat),
    (denOuts μ cd es ctx r).length = es.length
  | [], _, _ => rfl
  | _ :: es, ctx, r => by simp [denOuts, denOuts_length μ cd es ctx r]

theorem simple_bodies : ∀ (p : Prog) (ci : Trie Nat) (d sz n nb : Nat), p.simple = true →
    (p.comp μ ci d sz n nb).bodies = []
  | .ret _, _, _, _, _, _, _ => rfl
  | .let_ _ b, _, _, _, _, _, h => simple_bodies b _ _ _ _ _ h
  | .call _ _ _ b, _, _, _, _, _, h => simple_bodies b _ _ _ _ _ h
  | .req .., _, _, _, _, _, h => by simp [Prog.simple] at h
  | .loop .., _, _, _, _, _, h => by simp [Prog.simple] at h
  | .loopE .., _, _, _, _, _, h => by simp [Prog.simple] at h
  | .fn .., _, _, _, _, _, h => by simp [Prog.simple] at h

/-- The tuple of some expressions is the tuple of their values. -/
theorem denTup_eq (μ : Nat) (cd : Call) : ∀ (k : Nat) (es : List E) (ctx : Trie Nat) (r : Nat),
    denTup μ cd k es ctx r = tup k (denOuts μ cd es ctx r)
  | 0, _, _, _ => rfl
  | 1, [], _, _ => rfl
  | 1, _ :: _, _, _ => rfl
  | k + 2, [], _, _ => rfl
  | k + 2, e :: es, ctx, r => by
      simp only [denTup, denOuts, tup, nth, List.drop_succ_cons, List.drop_zero]
      rw [denTup_eq μ cd (k + 1) es ctx r]

/-- What a turn of a simple body leaves, as a tuple, is the tuple of what it returns. -/
theorem Prog.tupOf_eq (μ : Nat) (cd : Call) (F : Fns) (k : Nat) : ∀ (p : Prog) (ctx : Trie Nat) (d r : Nat), p.simple = true →
    p.tupOf μ cd F k ctx d r = Adder.tup k (p.den μ cd F ctx d r)
  | .ret outs, ctx, _, r, _ => denTup_eq μ cd k outs ctx r
  | .let_ _ b, ctx, d, r, h => Prog.tupOf_eq μ cd F k b _ (d + 1) r h
  | .call _ _ m b, ctx, d, r, h => Prog.tupOf_eq μ cd F k b _ (d + m) r h
  | .req .., _, _, _, h => by simp [Prog.simple] at h
  | .loop .., _, _, _, h => by simp [Prog.simple] at h
  | .loopE .., _, _, _, h => by simp [Prog.simple] at h
  | .fn .., _, _, _, h => by simp [Prog.simple] at h

/-- A loop with its state a tuple throughout is the loop on the values. -/
theorem loopTup_eq (μ : Nat) (cd : Call) (F : Fns) (k n : Nat) (init : List E) (ctx : Trie Nat) (r : Nat) (κ : List Nat)
    (body : Prog) (size : Nat) (hs : body.simple = true) :
    loopTup k n (denTup μ cd k init ctx r) κ (fun c t => body.tupOf μ cd F k c size t) =
      loopEnd k n (denOuts μ cd init ctx r) κ (fun c t => body.den μ cd F c size t) := by
  unfold loopTup loopEnd
  rw [denTup_eq]
  congr 2
  funext t s
  exact Prog.tupOf_eq μ cd F k body _ size t hs

/-- What is known of the functions defined so far, each written as the
    number of its body, how many arguments it takes and how many results
    it gives: the body is one of the kernel's, before body `nb`, and on
    that many arguments it gives what `F` says, that many results. -/
def Known (μ : Nat) (cd : Call) (Bs : List Kernel.Body) (F : Fns) (fs : List (Nat × Nat × Nat)) (nb : Nat) : Prop :=
  ∀ i k a, hasDef fs i k a = true → i < nb ∧ ∃ nodes next, Kernel.bodyAt Bs i = some (.plain nodes next) ∧
    ∀ xs, xs.length = k → Kernel.wapplied μ cd (Kernel.loopsBelow μ cd Bs i) nodes next xs = F i xs ∧ (F i xs).length = a

theorem Known.nil (μ : Nat) (cd : Call) (Bs : List Kernel.Body) (F : Fns) (nb : Nat) : Known μ cd Bs F [] nb :=
  fun _ _ _ h => by simp [hasDef] at h

theorem Known.mono {cd : Call} {Bs : List Kernel.Body} {F : Fns} {fs : List (Nat × Nat × Nat)} {nb nb' : Nat}
    (h : Known μ cd Bs F fs nb) (hle : nb ≤ nb') : Known μ cd Bs F fs nb' :=
  fun i k a hd => ⟨Nat.lt_of_lt_of_le (h i k a hd).1 hle, (h i k a hd).2⟩

/-- A function's parameters, words, are tied to its arguments. -/
theorem args_tied [Modulus μ] {cd : Call} {L : Kernel.Loops} (nodes : List Kernel.Node) (xs : List Nat) :
    Tied (Bound μ cd L (Kernel.wcallEnv xs) ((List.range' 0 xs.length).map Kernel.Node.wvar ++ nodes) 0 0)
      (puts .nil 0 xs) (puts .nil 0 (List.range' 0 xs.length)) := by
  refine (Tied.nil _).puts 0 (by simp) fun j hj => ?_
  have hat := block_at Kernel.Node.wvar xs.length 0 [] nodes j hj
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hat
  have hd : Kernel.den μ cd L (Kernel.wcallEnv xs) ((List.range' 0 xs.length).map Kernel.Node.wvar ++ nodes) j = nth xs j := by
    rw [Kernel.den_wvar μ cd _ _ _ hat]; rfl
  rw [Nat.zero_add, nth_range' _ _ _ hj, Nat.zero_add]
  exact ⟨by simp only [List.length_append, List.length_map, List.length_range']; omega, by rw [hd], fun _ => hd⟩

/-! ### A choice between outcomes, as requirements -/

/-- The nodes of requirements and of what is returned compute them: the
    first requirement that is zero reverts, with its data. -/
theorem compAsked_ok [Modulus μ] (hs : inOrder G 0 G = true) (hr : env sz = r) {cv ci : Trie Nat}
    (ht : Tied (Bound μ cd L env G lo hi) cv ci) (outs : List E) (ho : outs.all (strict lo hi) = true) :
    ∀ (l : List (E × List Nat)), l.all (fun q => strict lo hi q.1) = true →
      ∀ (pre rest : List Kernel.Node), G = pre ++ ((compAsked μ l outs ci sz pre.length).nodes ++ rest) →
        (compAsked μ l outs ci sz pre.length).outs.map (Kernel.den μ cd L env G) = denOuts μ cd outs cv r ∧
          Kernel.outcomeOf μ cd L env G (compAsked μ l outs ci sz pre.length).outs
            (compAsked μ l outs ci sz pre.length).requires
            = asks (l.map fun q => (q.1.den μ cd cv r, q.2)) (.returns (denOuts μ cd outs cv r))
  | [], _, pre, rest, hG => by
      simp only [compAsked] at hG ⊢
      have h := compOuts_ok hs hr ht outs ho pre rest hG
      exact ⟨h, (Kernel.outcomeOf_nil μ cd L env G _).trans (by rw [h]; rfl)⟩
  | (c, data) :: l, hl, pre, rest, hG => by
      simp only [List.all_cons, Bool.and_eq_true] at hl
      simp only [compAsked, List.append_assoc] at hG ⊢
      obtain ⟨_, vc⟩ := comp_ok hs hr c cv ci ht hl.1 pre _ hG
      have hb := compAsked_ok hs hr ht outs ho l hl.2 (pre ++ (comp μ c ci sz pre.length).2) rest
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hb
      exact ⟨hb.1, by simp only [Kernel.outcomeOf_nonzero, vc, hb.2, List.map, asks, Outcome.require]⟩

theorem asks_append (l l' : List (Nat × List Nat)) (X : Outcome) : asks (l ++ l') X = asks l (asks l' X) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [List.cons_append, asks, ih]

/-- SIDES. The requirements of a side, each under the tests around it, ask
    what the side asks where those tests take it, in its order and with its
    data, and nothing where they do not: `g` is those tests, and `live`
    whether they hold. -/
theorem asks_side (μ : Nat) (cd : Call) (F : Fns) (ctx : Trie Nat) (d r : Nat) :
    ∀ (p : Prog), p.side = true → ∀ (g : E → E) (live : Bool),
      (∀ c, (g c).den μ cd ctx r = cond live (c.den μ cd ctx r) 1) → ∀ (X : Outcome),
        asks ((p.sideAsks g).map fun q => (q.1.den μ cd ctx r, q.2)) X
          = cond live ((p.out μ cd F ctx d r).next X) X
  | .ret outs, _, g, live, _, X => by cases live <;> rfl
  | .req c data b, hp, g, live, hg, X => by
      simp only [Prog.side] at hp
      have ih := asks_side μ cd F ctx d r b hp g live hg X
      simp only [Prog.sideAsks, List.map, asks, ih, hg c, Prog.out]
      cases live
      · simp [Outcome.require]
      · simp only [cond, Outcome.require]
        split <;> rfl
  | .choice ne t a b, hp, g, live, hg, X => by
      simp only [Prog.side, Bool.and_eq_true] at hp
      have ha := asks_side μ cd F ctx d r a hp.1.1 (fun c => g (guard t true c))
        (live && !decide (t.den μ cd ctx r = 0))
        (by intro c; rw [hg]; cases live <;> by_cases h : t.den μ cd ctx r = 0 <;> simp [guard, E.den, choose, h])
      have hb := asks_side μ cd F ctx d r b hp.1.2 (fun c => g (guard t false c))
        (live && decide (t.den μ cd ctx r = 0))
        (by intro c; rw [hg]; cases live <;> by_cases h : t.den μ cd ctx r = 0 <;> simp [guard, E.den, choose, h])
      simp only [Prog.sideAsks, List.map_append, asks_append, ha, hb]
      cases ne <;> cases live <;> by_cases h : t.den μ cd ctx r = 0 <;> simp [Prog.out, h]
  | .let_ _ _, hp, _, _, _, _ | .loop _ _ _ _ _ _ _, hp, _, _, _, _ | .loopE _ _ _ _ _ _ _ _, hp, _, _, _, _ | .fn _ _ _ _, hp, _, _, _, _
  | .call _ _ _ _, hp, _, _, _, _ => by simp [Prog.side] at hp

theorem zipIte_den (μ : Nat) (cd : Call) (t : E) (ctx : Trie Nat) (r : Nat) :
    ∀ (xs ys : List E), xs.length = ys.length →
      denOuts μ cd (zipIte t xs ys) ctx r
        = if t.den μ cd ctx r = 0 then denOuts μ cd ys ctx r else denOuts μ cd xs ctx r
  | [], [], _ => by
      show denOuts μ cd [] ctx r = _
      simp only [denOuts]
      split <;> rfl
  | x :: xs, y :: ys, h => by
      have ih := zipIte_den μ cd t ctx r xs ys (Nat.succ.inj h)
      simp only [zipIte, denOuts, E.den, choose, ih]
      split <;> rfl
  | [], _ :: _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)

/-- What the sides are written to return is what the side taken returns. -/
theorem sideOuts_den (μ : Nat) (cd : Call) (F : Fns) (ctx : Trie Nat) (d r : Nat) :
    ∀ (p : Prog), p.side = true → denOuts μ cd p.sideOuts ctx r = p.den μ cd F ctx d r
  | .ret outs, _ => rfl
  | .req c data b, hp => by
      simp only [Prog.side] at hp
      simp only [Prog.sideOuts, Prog.den, sideOuts_den μ cd F ctx d r b hp]
  | .choice ne t a b, hp => by
      simp only [Prog.side, Bool.and_eq_true] at hp
      rw [Prog.sideOuts, zipIte_den μ cd t ctx r _ _ (Nat.eq_of_beq_eq_true hp.2), sideOuts_den μ cd F ctx d r a hp.1.1,
        sideOuts_den μ cd F ctx d r b hp.1.2]
      cases ne <;> by_cases h : t.den μ cd ctx r = 0 <;> simp [Prog.den, h]
  | .let_ _ _, hp | .loop _ _ _ _ _ _ _, hp | .loopE _ _ _ _ _ _ _ _, hp | .fn _ _ _ _, hp | .call _ _ _ _, hp => by simp [Prog.side] at hp

/-- A side that returns, returns what `den` says of it. -/
theorem side_next (μ : Nat) (cd : Call) (F : Fns) (ctx : Trie Nat) (d r : Nat) :
    ∀ (p : Prog), p.side = true →
      (p.out μ cd F ctx d r).next (.returns (p.den μ cd F ctx d r)) = p.out μ cd F ctx d r
  | .ret outs, _ => rfl
  | .req c data b, hp => by
      simp only [Prog.side] at hp
      have ih := side_next μ cd F ctx d r b hp
      simp only [Prog.out, Prog.den, Outcome.require]
      split
      · rfl
      · exact ih
  | .choice ne t a b, hp => by
      simp only [Prog.side, Bool.and_eq_true] at hp
      have ha := side_next μ cd F ctx d r a hp.1.1
      have hb := side_next μ cd F ctx d r b hp.1.2
      cases ne <;> by_cases h : t.den μ cd ctx r = 0 <;> simp [Prog.out, Prog.den, h, ha, hb]
  | .let_ _ _, hp | .loop _ _ _ _ _ _ _, hp | .loopE _ _ _ _ _ _ _ _, hp | .fn _ _ _ _, hp | .call _ _ _ _, hp => by simp [Prog.side] at hp

/-- BODY. The nodes of a body that passes compute it, loops and all: what
    it returns where no requirement fails, and what a call of it does. -/
theorem Prog.comp_ok [Modulus μ] (cd : Call) :
    ∀ (p : Prog) (L : Kernel.Loops) (N : Nat) (F : Fns) (fs : List (Nat × Nat × Nat)) (env : Kernel.Env) (G : List Kernel.Node)
      (Bs : List Kernel.Body) (sz r lo hi : Nat),
      L = Kernel.loopsBelow μ cd Bs N → inOrder G 0 G = true → env sz = r →
      ∀ (cv ci : Trie Nat) (d : Nat), Tied (Bound μ cd L env G lo hi) cv ci →
      ∀ (pre rest : List Kernel.Node) (bpre brest : List Kernel.Body),
        Known μ cd Bs F fs bpre.length → p.ok μ lo hi bpre.length fs = true →
        G = pre ++ ((p.comp μ ci d sz pre.length bpre.length).nodes ++ rest) →
        Bs = bpre ++ ((p.comp μ ci d sz pre.length bpre.length).bodies ++ brest) →
        bpre.length + (p.comp μ ci d sz pre.length bpre.length).bodies.length ≤ N →
        (p.comp μ ci d sz pre.length bpre.length).outs.map (Kernel.den μ cd L env G) = p.den μ cd F cv d r ∧
          Kernel.outcomeOf μ cd L env G (p.comp μ ci d sz pre.length bpre.length).outs
            (p.comp μ ci d sz pre.length bpre.length).requires = p.out μ cd F cv d r
  | .ret outs, L, N, F, fs, env, G, Bs, sz, r, lo, hi, _, hs, hr, cv, ci, d, ht, pre, rest, bpre, brest, _, hok, hG, _, _ => by
      simp only [Prog.comp, Prog.den, Prog.out, Prog.ok] at hG hok ⊢
      have h := compOuts_ok hs hr ht outs hok pre rest hG
      exact ⟨h, (Kernel.outcomeOf_nil μ cd L env G _).trans (by rw [h])⟩
  | .let_ a b, L, N, F, fs, env, G, Bs, sz, r, lo, hi, hLN, hs, hr, cv, ci, d, ht, pre, rest, bpre, brest, hK, hok, hG, hB, hN => by
      simp only [Prog.comp, Prog.den, Prog.out, Prog.ok, Bool.and_eq_true, List.append_assoc] at hG hB hN hok ⊢
      obtain ⟨la, va⟩ := Adder.comp_ok hs hr a cv ci ht hok.1 pre _ hG
      have hb := Prog.comp_ok cd b L N F fs env G Bs sz r lo hi hLN hs hr _ _ (d + 1)
        (ht.put d (v := a.den μ cd cv r) ⟨la, by rw [va], fun _ => va⟩)
        (pre ++ (Adder.comp μ a ci sz pre.length).2) rest bpre brest hK hok.2
        (by rw [List.length_append, List.append_assoc]; exact hG) (by rw [List.length_append]; exact hB)
        (by rw [List.length_append]; exact hN)
      rw [List.length_append] at hb
      exact hb
  | .req c data b, L, N, F, fs, env, G, Bs, sz, r, lo, hi, hLN, hs, hr, cv, ci, d, ht, pre, rest, bpre, brest, hK, hok, hG, hB, hN => by
      simp only [Prog.comp, Prog.den, Prog.out, Prog.ok, Bool.and_eq_true, List.append_assoc] at hG hB hN hok ⊢
      obtain ⟨_, vc⟩ := Adder.comp_ok hs hr c cv ci ht hok.1 pre _ hG
      have hb := Prog.comp_ok cd b L N F fs env G Bs sz r lo hi hLN hs hr cv ci d ht
        (pre ++ (Adder.comp μ c ci sz pre.length).2) rest bpre brest hK hok.2
        (by rw [List.length_append, List.append_assoc]; exact hG) (by rw [List.length_append]; exact hB)
        (by rw [List.length_append]; exact hN)
      rw [List.length_append] at hb
      exact ⟨hb.1, by simp only [Kernel.outcomeOf_nonzero, vc, hb.2, Outcome.require]⟩
  -- A choice: its nodes are its sides' requirements under their tests,
  -- which ask what the side taken asks (`asks_side`).
  | .choice ne t a b, L, N, F, fs, env, G, Bs, sz, r, lo, hi, _, hs, hr, cv, ci, d, ht, pre, rest, bpre, brest, _, hok, hG,
      _, _ => by
      simp only [Prog.ok, Bool.and_eq_true] at hok
      simp only [Prog.comp] at hG ⊢
      obtain ⟨ho, hq⟩ := compAsked_ok hs hr ht _ hok.2 _ hok.1.2 pre rest hG
      have hv := sideOuts_den μ cd F cv d r _ hok.1.1
      have hside := asks_side μ cd F cv d r _ hok.1.1 (fun c => c) true (fun _ => rfl)
        (.returns ((Prog.choice ne t a b).den μ cd F cv d r))
      exact ⟨ho.trans hv, by rw [hq, hv, hside]; exact side_next μ cd F cv d r _ hok.1.1⟩
  -- A function: its body's nodes compute the body on any arguments, and
  -- what follows knows it so.
  | .fn idx k body rest', L, N, F, fs, env, G, Bs, sz, r, lo, hi, hLN, hs, hr, cv, ci, d, ht, pre, rest, bpre, brest, hK,
      hok, hG, hB, hN => by
      simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hidx, hbody⟩, hbs⟩, hrest⟩ := hok
      simp only [Prog.comp, Prog.den, Prog.out, List.append_assoc, List.cons_append, List.length_append,
        List.length_cons] at hG hB hN ⊢
      obtain ⟨fb, hfb⟩ : ∃ fb, fb = Prog.comp μ body (puts .nil 0 (List.range' 0 k)) k k k bpre.length := ⟨_, rfl⟩
      rw [← hfb] at hG hB hN hidx hbs hrest ⊢
      have hat : Kernel.bodyAt Bs idx = some (.plain ((List.range' 0 k).map Kernel.Node.wvar ++ fb.nodes) fb.outs) := by
        rw [hB, ← List.append_assoc, hidx, ← List.length_append]
        exact bodyAt_append _ _ _
      -- The body on arguments `xs`, with the bodies before it for its own loops and calls.
      have hfn : ∀ xs : List Nat, xs.length = k →
          Kernel.wapplied μ cd (Kernel.loopsBelow μ cd Bs idx) ((List.range' 0 k).map Kernel.Node.wvar ++ fb.nodes) fb.outs xs =
            body.den μ cd F (puts .nil 0 xs) k 0 := by
        intro xs hx
        subst hx hfb
        have ih := (Prog.comp_ok cd body (Kernel.loopsBelow μ cd Bs idx) idx F fs (Kernel.wcallEnv xs) _ Bs xs.length 0 0 0 rfl hbs
          (by show nth xs xs.length = 0; exact nth_ge xs _ (Nat.le_refl _)) _ _ xs.length (args_tied _ xs)
          ((List.range' 0 xs.length).map Kernel.Node.wvar) [] bpre _ hK hbody
          (by simp) (by rw [List.length_map, List.length_range']; exact hB)
          (by rw [List.length_map, List.length_range']; exact Nat.le_of_eq hidx.symm)).1
        rw [List.length_map, List.length_range'] at ih
        exact ih
      have hK' : Known μ cd Bs (F.and idx fun xs => body.den μ cd F (puts .nil 0 xs) k 0)
          ((idx, k, fb.outs.length) :: fs) (idx + 1) := by
        intro i k' a hd
        simp only [hasDef, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨rfl, rfl⟩, rfl⟩ | hd
        · refine ⟨Nat.lt_succ_self _, _, _, hat, fun xs hx => ?_⟩
          have hsame : (F.and idx fun xs => body.den μ cd F (puts .nil 0 xs) k 0) idx xs =
              body.den μ cd F (puts .nil 0 xs) k 0 := by simp [Fns.and]
          rw [hsame, ← hfn xs hx]
          exact ⟨rfl, by simp [Kernel.wapplied]⟩
        · obtain ⟨hlt, bn, bx, hB', hxs⟩ := hK i k' a hd
          refine ⟨by omega, bn, bx, hB', fun xs hx => ?_⟩
          have hne : Nat.beq i idx = false := by
            rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
          have hother : (F.and idx fun xs => body.den μ cd F (puts .nil 0 xs) k 0) i xs = F i xs := by
            simp [Fns.and, hne]
          rw [hother]
          exact hxs xs hx
      have hb := Prog.comp_ok cd rest' L N _ _ env G Bs sz r lo hi hLN hs hr cv ci d ht pre rest
        (bpre ++ (fb.bodies ++ [.plain ((List.range' 0 k).map Kernel.Node.wvar ++ fb.nodes) fb.outs])) brest
        (by simp only [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hidx]; exact hK')
        (by simp only [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hidx]; exact hrest)
        (by simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]; exact hG)
        (by simp only [List.length_append, List.length_singleton, ← Nat.add_assoc, List.append_assoc, List.cons_append,
              List.nil_append]; exact hB)
        (by simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]; omega)
      simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at hb
      exact hb
  -- A call: its result nodes are what the function gives on the arguments.
  | .call idx args m rest', L, N, F, fs, env, G, Bs, sz, r, lo, hi, hLN, hs, hr, cv, ci, d, ht, pre, rest, bpre, brest, hK,
      hok, hG, hB, hN => by
      simp only [Prog.ok, Bool.and_eq_true] at hok
      obtain ⟨⟨hargs, hdef⟩, hrest⟩ := hok
      simp only [Prog.comp, Prog.den, Prog.out, List.append_assoc] at hG hB hN ⊢
      have hσ := compOuts_ok hs hr ht args hargs pre _ hG
      have hσl := denOuts_length μ cd args cv r
      generalize compOuts μ false args ci sz pre.length = ra at hG hB hN hσ ⊢
      generalize denOuts μ cd args cv r = xs at hσ hσl ⊢
      obtain ⟨hlt, bn, bx, hBat, hxs⟩ := hK idx args.length m hdef
      obtain ⟨hF, hFl⟩ := hxs xs hσl
      have hnode : ∀ j, j < m → Kernel.nodeAt G (pre.length + ra.2.length + j) = some (wcallNode idx ra.1 j) := by
        intro j hj
        rw [hG, ← List.append_assoc, show pre.length + ra.2.length = (pre ++ ra.2).length by simp,
          show wcallNode idx ra.1 j = wcallNode idx ra.1 (0 + j) by rw [Nat.zero_add]]
        exact block_at _ _ 0 _ _ j hj
      have hres : ∀ j, j < m → Kernel.den μ cd L env G (pre.length + ra.2.length + j) = nth (F idx xs) j := by
        intro j hj
        have hat := hnode j hj
        have hb := inOrder_at G 0 _ _ hs hat
        simp only [Nat.zero_add, readsB] at hb
        rw [Kernel.den_wcall μ cd L env G hat (belowB_sound _ hb), hσ, hLN, Kernel.calledBelow_at μ cd hBat N (by omega), hF]
      have htied : Tied (Bound μ cd L env G lo hi) (puts cv d (F idx xs))
          (puts ci d (List.range' (pre.length + ra.2.length) m)) :=
        ht.puts d (by rw [List.length_range', hFl]) fun j hj => by
          have hj' : j < m := by rwa [hFl] at hj
          rw [nth_range' _ _ _ hj']
          exact ⟨nodeAt_within _ _ _ (hnode j hj'), by rw [hres j hj'], fun _ => hres j hj'⟩
      have e : (pre ++ (ra.2 ++ (List.range' 0 m).map (wcallNode idx ra.1))).length = pre.length + ra.2.length + m := by
        simp only [List.length_append, List.length_map, List.length_range']
        omega
      have hb := Prog.comp_ok cd rest' L N F fs env G Bs sz r lo hi hLN hs hr _ _ (d + m) htied
        (pre ++ (ra.2 ++ (List.range' 0 m).map (wcallNode idx ra.1))) rest bpre brest hK hrest
        (by rw [e]; simp only [List.append_assoc]; exact hG) (by rw [e]; exact hB) (by rw [e]; exact hN)
      rw [e] at hb
      exact hb
  | .loop count init ws cw cr body rest', L, N, F, fs, env, G, Bs, sz, r, lo, hi, hLN, hs, hr, cv, ci, d, ht, pre, rest,
      bpre, brest, hK, hok, hG, hB, hN => by
      have hP : 0 < μ := Modulus.pos
      simp only [Prog.ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hinit⟩, hcar⟩, hsimple⟩, hbody⟩, hbs⟩, hlen⟩, hfield⟩, hrest⟩, hcnt⟩, hcw⟩ := hok
      have hk : 0 < init.length := by cases init <;> simp_all
      simp only [Prog.comp, Prog.den, Prog.out, List.append_assoc, List.cons_append, List.length_cons] at hG hB hN ⊢
      rw [loopTup_eq μ cd F _ _ _ _ _ _ _ _ hsimple]
      -- The count: its nodes are part of what comes before the loop's own.
      obtain ⟨_, vn⟩ := Adder.comp_ok hs hr count cv ci ht hcnt pre _ hG
      generalize Adder.comp μ count ci sz pre.length = rn at hG hB hN vn ⊢
      generalize count.den μ cd cv r = turnsN at vn ⊢
      have e0 : pre.length + rn.2.length = (pre ++ rn.2).length := by simp
      rw [← List.append_assoc] at hG
      simp only [e0] at hG hB hN ⊢
      generalize pre ++ rn.2 = q at hG hB hN ⊢
      -- What is carried, as words and as residues, and where the loop starts from.
      have hω := compOuts_ok hs hr ht cw hcw q _ hG
      have hκ := liftOuts_ok hs hr ht cr hcar (q ++ (compOuts μ false cw ci sz q.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hκ
      have hσ := compOuts_ok hs hr ht init hinit
        (q ++ ((compOuts μ false cw ci sz q.length).2 ++
          (compOuts μ true cr ci sz (q.length + (compOuts μ false cw ci sz q.length).2.length)).2)) _
        (by rw [List.length_append, List.length_append, ← Nat.add_assoc]; simp only [List.append_assoc]; exact hG)
      rw [List.length_append, List.length_append, ← Nat.add_assoc] at hσ
      have hωl := denOuts_length μ cd cw cv r
      have hκl := denOuts_length μ cd cr cv r
      have hσl := denOuts_length μ cd init cv r
      generalize compOuts μ false cw ci sz q.length = rv at hG hB hN hω hκ hσ ⊢
      generalize compOuts μ true cr ci sz (q.length + rv.2.length) = rc at hG hB hN hκ hσ ⊢
      generalize compOuts μ false init ci sz (q.length + rv.2.length + rc.2.length) = ri at hG hB hN hσ ⊢
      generalize denOuts μ cd cw cv r = ω at hω hωl ⊢
      generalize denOuts μ cd cr cv r = κ at hκ hκl ⊢
      generalize denOuts μ cd init cv r = σ₀ at hσ hσl ⊢
      have hri : ri.1.length = init.length := by rw [← hσl, ← hσ, List.length_map]
      -- The loop's nodes: one for each component of the state it ends in.
      have hnode : ∀ j, j < init.length + cw.length + cr.length →
          Kernel.nodeAt G (q.length + rv.2.length + rc.2.length + ri.2.length + j) =
            some (result ws init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) j) := by
        intro j hj
        rw [hG, ← List.append_assoc rc.2, ← List.append_assoc rv.2, ← List.append_assoc q,
          show q.length + rv.2.length + rc.2.length + ri.2.length = (q ++ (rv.2 ++ (rc.2 ++ ri.2))).length by
            simp [Nat.add_assoc],
          show result ws init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) j =
              result ws init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) (0 + j) by rw [Nat.zero_add]]
        exact block_at _ _ 0 _ _ j hj
      -- A component kept as a residue starts from one.
      have hσ₀ : ∀ i, i < σ₀.length → ws.getD i false = false → nth σ₀ i < μ := by
        intro i hi hw
        rw [hσl] at hi
        have hb := inOrder_at G 0 _ _ hs (hnode i (by omega))
        have hiw : isWord ws init.length cw.length i = false := by
          unfold isWord; rw [decide_eq_true hi]; exact hw
        simp only [Nat.zero_add, result, hiw, Bool.cond_false, readsB, Bool.and_eq_true] at hb
        rw [nth?_nth _ _ _ (by rw [hri]; exact hi)] at hb
        have := res_lt (μ := μ) (cd := cd) (L := L) (env := env) hs hb.2
        rw [← hσ, nth_map_at _ _ _ (by rw [hri]; exact hi)]
        exact this
      -- One turn of the body's nodes is the body, once.
      obtain ⟨fb, hfb⟩ : ∃ fb, fb = Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + cw.length + cr.length)))
          (init.length + cw.length + cr.length) (init.length + cw.length + cr.length)
          (init.length + cw.length + cr.length) bpre.length := ⟨_, rfl⟩
      rw [← hfb] at hB hbs hlen hfield
      have hbody_at : Kernel.bodyAt Bs bpre.length =
          some (.plain ((List.range' 0 (init.length + cw.length + cr.length)).map (param ws init.length cw.length) ++ fb.nodes)
            (fb.outs ++ List.range' init.length (cw.length + cr.length))) := by rw [hB]; exact bodyAt_append _ _ _
      -- The loops this body sees are those of the bodies before it; it holds no loop of its own.
      have hLb : ∀ t τ, L.wturned bpre.length t τ = Kernel.wturns μ cd (Kernel.loopsBelow μ cd Bs bpre.length) _ _ _ t τ := fun t τ => by
        rw [hLN]
        exact Kernel.loopsBelow_at μ cd hbody_at N (by omega) t τ
      generalize hLbdef : Kernel.loopsBelow μ cd Bs bpre.length = Lb at hLb
      have hturn : ∀ (t : Nat) (σ : List Nat), σ.length = init.length →
          (∀ i, i < σ.length → ws.getD i false = false → nth σ i < μ) →
          Kernel.wturn μ cd Lb ((List.range' 0 (init.length + cw.length + cr.length)).map (param ws init.length cw.length) ++ fb.nodes)
              (fb.outs ++ List.range' init.length (cw.length + cr.length)) (init.length + cw.length + cr.length) t
              (σ ++ (ω ++ κ.map (· % μ))) =
            body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t ++ (ω ++ κ.map (· % μ)) ∧
          (body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).length = init.length ∧
          ∀ i, i < (body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).length →
            ws.getD i false = false →
            nth (body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t) i < μ := by
        intro t σ hl hf
        subst hfb
        have hτ : (σ ++ (ω ++ κ.map (· % μ))).length = init.length + cw.length + cr.length := by
          simp [hl, hωl, hκl, Nat.add_assoc]
        have htied := params_tied (cd := cd) (Lb := Lb) ws (Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + cw.length + cr.length)))
          (init.length + cw.length + cr.length) (init.length + cw.length + cr.length)
          (init.length + cw.length + cr.length) bpre.length).nodes σ ω κ t hf
        rw [hτ, hl, hωl, hκl] at htied
        have ih := (Prog.comp_ok cd body Lb bpre.length F fs _ _ Bs (init.length + cw.length + cr.length) t
          (init.length + cw.length) (init.length + cw.length + cr.length) hLbdef.symm hbs (by simp [Kernel.wloopEnv, Kernel.loopEnv]) _ _
          (init.length + cw.length + cr.length) htied
          ((List.range' 0 (init.length + cw.length + cr.length)).map (param ws init.length cw.length)) []
          bpre _ hK hbody (by simp)
          (by rw [simple_bodies body _ _ _ _ _ hsimple, List.nil_append]; exact hB)
          (by rw [simple_bodies body _ _ _ _ _ hsimple]; exact Nat.le_refl _)).1
        simp only [List.length_map, List.length_range'] at ih
        refine ⟨?_, by rw [← ih, List.length_map, hlen], fun i _ hw => by rw [← ih]; exact field_lt hbs ws _ hfield i hw⟩
        rw [Kernel.wturn, List.map_append, ih]
        congr 1
        have := map_range' (Kernel.den μ cd Lb (Kernel.wloopEnv (init.length + cw.length + cr.length) (σ ++ (ω ++ κ.map (· % μ))) t) _)
          (ω ++ κ.map (· % μ)) init.length fun j hj => by
            have hj' : init.length + j < (σ ++ (ω ++ κ.map (· % μ))).length := by
              simp only [List.length_append, List.length_map] at hj ⊢
              omega
            have hd := param_den (μ := μ) (cd := cd) (Lb := Lb) ws init.length cw.length
              (Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + cw.length + cr.length)))
                (init.length + cw.length + cr.length) (init.length + cw.length + cr.length)
                (init.length + cw.length + cr.length) bpre.length).nodes
              (σ ++ (ω ++ κ.map (· % μ))) t hj'
            have e : nth (σ ++ (ω ++ κ.map (· % μ))) (init.length + j) = nth (ω ++ κ.map (· % μ)) j := by
              rw [← hl]; exact nth_append_right _ _ _
            rw [hτ, e] at hd
            have a : ¬ init.length + j < init.length := by omega
            by_cases h2 : j < ω.length
            · have b : init.length + j < init.length + cw.length := by omega
              have hw : isWord ws init.length cw.length (init.length + j) = true := by simp [isWord, a, b]
              rw [hw] at hd
              exact hd
            · have b : ¬ init.length + j < init.length + cw.length := by omega
              have hw : isWord ws init.length cw.length (init.length + j) = false := by simp [isWord, a, b]
              rw [hw] at hd
              simp only [Bool.cond_false] at hd
              obtain ⟨j', rfl⟩ : ∃ j', j = ω.length + j' := ⟨j - ω.length, by omega⟩
              rw [nth_append_right, nth_mod, Nat.mod_mod, ← nth_mod] at hd
              rw [nth_append_right]
              exact hd
        rwa [List.length_append, List.length_map, hωl, hκl] at this
      -- So every number of turns is that many steps, from where the loop starts.
      obtain ⟨hturns, hend⟩ := turns_ok (κ := ω ++ κ.map (· % μ))
        (fun σ => ∀ i, i < σ.length → ws.getD i false = false → nth σ i < μ)
        (fun t σ => body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t)
        hturn turnsN (tup init.length σ₀) (by rw [untup_tup _ _ hσl]; exact hσ₀)
      rw [untup_tup _ _ hσl] at hturns
      have hloop : ∀ j, j < init.length →
          Kernel.den μ cd L env G (q.length + rv.2.length + rc.2.length + ri.2.length + j) =
            nth (loopEnd init.length turnsN σ₀ (ω ++ κ)
              fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) j := by
        intro j hj
        have hat := hnode j (by omega)
        have hb := inOrder_at G 0 _ _ hs hat
        cases hw : ws.getD j false
        · have hiw : isWord ws init.length cw.length j = false := by
            unfold isWord; rw [decide_eq_true hj]; exact hw
          simp only [result, hiw, Bool.cond_false] at hat
          simp only [Nat.zero_add, result, hiw, Bool.cond_false, readsB, Bool.and_eq_true, decide_eq_true_eq] at hb
          rw [Kernel.den_loop μ cd L env G hat hb.1.1 (belowB_sound _ hb.1.2), vn, List.map_append, List.map_append, hσ, hω, hκ,
            hLb]
          simp only [List.length_append, List.length_range', hlen, ← Nat.add_assoc]
          rw [hturns, nth_append_left _ _ _ (by rw [untup_length]; exact hj)]
          exact Nat.mod_eq_of_lt (hend j (by rw [untup_length]; exact hj) hw)
        · have hiw : isWord ws init.length cw.length j = true := by
            unfold isWord; rw [decide_eq_true hj]; exact hw
          simp only [result, hiw, Bool.cond_true] at hat
          simp only [Nat.zero_add, result, hiw, Bool.cond_true, readsB, Bool.and_eq_true, decide_eq_true_eq] at hb
          rw [Kernel.den_wloop μ cd L env G hat hb.1 (belowB_sound _ hb.2), vn, List.map_append, List.map_append, hσ, hω, hκ,
            hLb]
          simp only [List.length_append, List.length_range', hlen, ← Nat.add_assoc]
          rw [hturns, nth_append_left _ _ _ (by rw [untup_length]; exact hj)]
          rfl
      -- The state the loop ends in is bound for what follows.
      have htied : Tied (Bound μ cd L env G lo hi)
          (puts cv d (loopEnd init.length turnsN σ₀ (ω ++ κ)
            fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t))
          (puts ci d (List.range' (q.length + rv.2.length + rc.2.length + ri.2.length) init.length)) :=
        ht.puts d (by rw [List.length_range', loopEnd, untup_length]) fun j hj => by
          have hj' : j < init.length := by rwa [loopEnd, untup_length] at hj
          rw [nth_range' _ _ _ hj']
          exact ⟨nodeAt_within _ _ _ (hnode j (by omega)), by rw [hloop j hj'], fun _ => hloop j hj'⟩
      have e : (q ++ (rv.2 ++ (rc.2 ++ (ri.2 ++ (List.range' 0 (init.length + cw.length + cr.length)).map
          (result ws init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1))))))).length =
          q.length + rv.2.length + rc.2.length + ri.2.length + (init.length + cw.length + cr.length) := by
        simp only [List.length_append, List.length_map, List.length_range']
        omega
      have hb := Prog.comp_ok cd rest' L N F fs env G Bs sz r lo hi hLN hs hr _ _ (d + init.length) htied
        (q ++ (rv.2 ++ (rc.2 ++ (ri.2 ++ (List.range' 0 (init.length + cw.length + cr.length)).map
          (result ws init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1))))))) rest
        (bpre ++ [.plain ((List.range' 0 (init.length + cw.length + cr.length)).map (param ws init.length cw.length) ++ fb.nodes)
          (fb.outs ++ List.range' init.length (cw.length + cr.length))]) brest
        (by rw [List.length_append, List.length_singleton]; exact hK.mono (Nat.le_succ _))
        (by rw [List.length_append, List.length_singleton]; exact hrest)
        (by rw [e, List.length_append, List.length_singleton]; simp only [List.append_assoc]; exact hG)
        (by rw [e, List.length_append, List.length_singleton]
            simp only [List.append_assoc, List.cons_append, List.nil_append]; exact hB)
        (by rw [e, List.length_append, List.length_singleton]; omega)
      rw [e, List.length_append, List.length_singleton] at hb
      exact hb

  -- A loop a turn may leave: a turn of its body's nodes fails, goes on or
  -- stops as the body says (`mays_ok`), and the kernel asks of its failure
  -- what a call of the body does with it.
  | .loopE count init cw cr datas under body rest', L, N, F, fs, env, G, Bs, sz, r, lo, hi, hLN, hs, hr, cv, ci, d, ht, pre,
      rest, bpre, brest, hK, hok, hG, hB, hN => by
      simp only [Prog.ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hinit⟩, hcar⟩, hsimple⟩, hbody⟩, hbs⟩, hlen⟩, hrest⟩, hcnt⟩, hcw⟩, hund⟩ := hok
      have hk : 0 < init.length := by cases init <;> simp_all
      simp only [Prog.comp, Prog.den, Prog.out, mayOf, List.append_assoc, List.cons_append, List.length_cons] at hG hB hN ⊢
      obtain ⟨_, vn⟩ := Adder.comp_ok hs hr count cv ci ht hcnt pre _ hG
      generalize Adder.comp μ count ci sz pre.length = rn at hG hB hN vn ⊢
      generalize count.den μ cd cv r = turnsN at vn ⊢
      have e0 : pre.length + rn.2.length = (pre ++ rn.2).length := by simp
      rw [← List.append_assoc] at hG
      simp only [e0] at hG hB hN ⊢
      generalize pre ++ rn.2 = q at hG hB hN ⊢
      -- What is carried, where the loop starts from, and what its failure is asked under.
      have hω := compOuts_ok hs hr ht cw hcw q _ hG
      have hκ := liftOuts_ok hs hr ht cr hcar (q ++ (compOuts μ false cw ci sz q.length).2) _
        (by rw [List.length_append, List.append_assoc]; exact hG)
      rw [List.length_append] at hκ
      have hσ := compOuts_ok hs hr ht init hinit
        (q ++ ((compOuts μ false cw ci sz q.length).2 ++
          (compOuts μ true cr ci sz (q.length + (compOuts μ false cw ci sz q.length).2.length)).2)) _
        (by rw [List.length_append, List.length_append, ← Nat.add_assoc]; simp only [List.append_assoc]; exact hG)
      rw [List.length_append, List.length_append, ← Nat.add_assoc] at hσ
      have hωl := denOuts_length μ cd cw cv r
      have hκl := denOuts_length μ cd cr cv r
      have hσl := denOuts_length μ cd init cv r
      generalize compOuts μ false cw ci sz q.length = rv at hG hB hN hω hκ hσ ⊢
      generalize compOuts μ true cr ci sz (q.length + rv.2.length) = rc at hG hB hN hκ hσ ⊢
      generalize compOuts μ false init ci sz (q.length + rv.2.length + rc.2.length) = ri at hG hB hN hσ ⊢
      generalize denOuts μ cd cw cv r = ω at hω hωl ⊢
      generalize denOuts μ cd cr cv r = κ at hκ hκl ⊢
      generalize denOuts μ cd init cv r = σ₀ at hσ hσl ⊢
      have e1 : (q ++ (rv.2 ++ (rc.2 ++ ri.2))).length = q.length + rv.2.length + rc.2.length + ri.2.length := by
        simp [Nat.add_assoc]
      have hu : ∀ u, under = some u →
          Kernel.den μ cd L env G (compUnder μ under ci sz (q.length + rv.2.length + rc.2.length + ri.2.length)).1 =
            u.den μ cd cv r := by
        intro u hu
        subst hu
        simp only [compUnder] at hG ⊢
        have := (Adder.comp_ok hs hr u cv ci ht hund (q ++ (rv.2 ++ (rc.2 ++ ri.2))) _
          (by rw [e1]; simp only [List.append_assoc]; exact hG)).2
        rw [e1] at this
        exact this
      generalize compUnder μ under ci sz (q.length + rv.2.length + rc.2.length + ri.2.length) = ru at hG hB hN hu ⊢
      -- The loop's nodes: one for each component of the state it ends in, a word.
      have hnode : ∀ j, j < init.length + cw.length + cr.length →
          Kernel.nodeAt G (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + j) =
            some (.loop bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) [] (.word j)) ∨
          Kernel.nodeAt G (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + j) =
            some (.loop bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) [] (.res j)) := by
        intro j hj
        have : Kernel.nodeAt G (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + j) =
            some (result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) j) := by
          rw [hG, ← List.append_assoc ri.2, ← List.append_assoc rc.2, ← List.append_assoc rv.2, ← List.append_assoc q,
            show q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length =
                (q ++ (rv.2 ++ (rc.2 ++ (ri.2 ++ ru.2)))).length by simp [Nat.add_assoc],
            show result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) j =
                result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) (0 + j) by
              rw [Nat.zero_add]]
          exact block_at _ _ 0 _ _ j hj
        rw [this]
        unfold result
        cases isWord (List.replicate init.length true) init.length cw.length j
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hword : ∀ j, j < init.length →
          Kernel.nodeAt G (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + j) =
            some (.loop bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) [] (.word j)) := by
        intro j hj
        have : Kernel.nodeAt G (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + j) =
            some (result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) j) := by
          rw [hG, ← List.append_assoc ri.2, ← List.append_assoc rc.2, ← List.append_assoc rv.2, ← List.append_assoc q,
            show q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length =
                (q ++ (rv.2 ++ (rc.2 ++ (ri.2 ++ ru.2)))).length by simp [Nat.add_assoc],
            show result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) j =
                result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)) (0 + j) by
              rw [Nat.zero_add]]
          exact block_at _ _ 0 _ _ j (by omega)
        have hiw : isWord (List.replicate init.length true) init.length cw.length j = true := by
          unfold isWord; rw [decide_eq_true hj]; exact replicate_getD _ _ hj
        rw [this]
        simp only [result, hiw, Bool.cond_true]
      -- One turn of the body's nodes is the body, once.
      obtain ⟨fb, hfb⟩ : ∃ fb, fb = Prog.comp μ body (puts .nil 0 (List.range' 0 (init.length + cw.length + cr.length)))
          (init.length + cw.length + cr.length) (init.length + cw.length + cr.length)
          (init.length + cw.length + cr.length) bpre.length := ⟨_, rfl⟩
      rw [← hfb] at hB hbs hlen
      have hbody_at : Kernel.bodyAt Bs bpre.length =
          some (.ends ((List.range' 0 (init.length + cw.length + cr.length)).map
              (param (List.replicate init.length true) init.length cw.length) ++ fb.nodes)
            (fb.outs.drop (1 + datas.length) ++ List.range' init.length (cw.length + cr.length))
            (zipAsk (fb.outs.drop 1) datas) (some (nth fb.outs 0))) := by rw [hB]; exact bodyAt_append _ _ _
      have hLb : ∀ t τ, L.turned bpre.length t τ = Kernel.turns μ cd (Kernel.loopsBelow μ cd Bs bpre.length) _ t τ :=
        fun t τ => by
          rw [hLN]
          exact Kernel.turnedBelow_at μ cd hbody_at N (by omega) t τ
      generalize hLbdef : Kernel.loopsBelow μ cd Bs bpre.length = Lb at hLb
      have hnl : (fb.outs.drop (1 + datas.length) ++ List.range' init.length (cw.length + cr.length)).length =
          init.length + cw.length + cr.length := by
        simp only [List.length_append, List.length_drop, List.length_range', hlen]; omega
      have hturn : ∀ (t : Nat) (σ : List Nat), σ.length = init.length →
          Kernel.turn μ cd Lb (.ends ((List.range' 0 (init.length + cw.length + cr.length)).map
                (param (List.replicate init.length true) init.length cw.length) ++ fb.nodes)
              (fb.outs.drop (1 + datas.length) ++ List.range' init.length (cw.length + cr.length))
              (zipAsk (fb.outs.drop 1) datas) (some (nth fb.outs 0))) t ⟨σ ++ (ω ++ κ.map (· % μ)), []⟩ =
            (match firstZero ((body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).drop 1)
                datas with
            | some data => .fail data
            | none =>
              if nth (body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t) 0 = 0 then
                .go ⟨(body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).drop
                  (1 + datas.length) ++ (ω ++ κ.map (· % μ)), []⟩
              else .stop ⟨(body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).drop
                  (1 + datas.length) ++ (ω ++ κ.map (· % μ)), []⟩) ∧
          ((body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).drop
            (1 + datas.length)).length = init.length := by
        intro t σ hl
        have hτ : (σ ++ (ω ++ κ.map (· % μ))).length = init.length + cw.length + cr.length := by
          simp [hl, hωl, hκl, Nat.add_assoc]
        have htied := params_tied (μ := μ) (cd := cd) (Lb := Lb) (List.replicate init.length true) fb.nodes σ ω κ t
          (fun i hi hw => by rw [hl] at hi; rw [replicate_getD _ _ hi] at hw; cases hw)
        rw [hτ, hl, hωl, hκl] at htied
        have ih := (Prog.comp_ok cd body Lb bpre.length F fs _ _ Bs (init.length + cw.length + cr.length) t
          (init.length + cw.length) (init.length + cw.length + cr.length) hLbdef.symm hbs (by simp [Kernel.wloopEnv, Kernel.loopEnv]) _ _
          (init.length + cw.length + cr.length) htied
          ((List.range' 0 (init.length + cw.length + cr.length)).map (param (List.replicate init.length true) init.length cw.length)) []
          bpre _ hK hbody (by rw [hfb]; simp)
          (by rw [simple_bodies body _ _ _ _ _ hsimple, List.nil_append]; exact hB)
          (by rw [simple_bodies body _ _ _ _ _ hsimple]; exact Nat.le_refl _)).1
        simp only [List.length_map, List.length_range'] at ih
        rw [← hfb] at ih
        have hcar' := map_range' (Kernel.den μ cd Lb (Kernel.wloopEnv (init.length + cw.length + cr.length) (σ ++ (ω ++ κ.map (· % μ))) t)
            ((List.range' 0 (init.length + cw.length + cr.length)).map (param (List.replicate init.length true) init.length cw.length) ++
              fb.nodes))
          (ω ++ κ.map (· % μ)) init.length fun j hj => by
            have hj' : init.length + j < (σ ++ (ω ++ κ.map (· % μ))).length := by
              simp only [List.length_append, List.length_map] at hj ⊢
              omega
            have hd := param_den (μ := μ) (cd := cd) (Lb := Lb) (List.replicate init.length true) init.length cw.length fb.nodes
              (σ ++ (ω ++ κ.map (· % μ))) t hj'
            have e : nth (σ ++ (ω ++ κ.map (· % μ))) (init.length + j) = nth (ω ++ κ.map (· % μ)) j := by
              rw [← hl]; exact nth_append_right _ _ _
            rw [hτ, e] at hd
            have a : ¬ init.length + j < init.length := by omega
            by_cases h2 : j < ω.length
            · have b : init.length + j < init.length + cw.length := by omega
              have hw : isWord (List.replicate init.length true) init.length cw.length (init.length + j) = true := by
                simp [isWord, a, b]
              rw [hw] at hd
              exact hd
            · have b : ¬ init.length + j < init.length + cw.length := by omega
              have hw : isWord (List.replicate init.length true) init.length cw.length (init.length + j) = false := by
                simp [isWord, a, b]
              rw [hw] at hd
              simp only [Bool.cond_false] at hd
              obtain ⟨j', rfl⟩ : ∃ j', j = ω.length + j' := ⟨j - ω.length, by omega⟩
              rw [nth_append_right, nth_mod, Nat.mod_mod, ← nth_mod] at hd
              rw [nth_append_right]
              exact hd
        rw [List.length_append, List.length_map, hωl, hκl] at hcar'
        refine ⟨?_, by rw [← ih, List.length_drop, List.length_map, hlen]; omega⟩
        have hstop : Kernel.den μ cd Lb (Kernel.wloopEnv (init.length + cw.length + cr.length) (σ ++ (ω ++ κ.map (· % μ))) t)
            ((List.range' 0 (init.length + cw.length + cr.length)).map (param (List.replicate init.length true) init.length cw.length) ++
              fb.nodes) (nth fb.outs 0) =
            nth (body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t) 0 := by
          rw [← ih, nth_map_at _ _ _ (by omega)]
        have hnext : Kernel.wturn μ cd Lb
            ((List.range' 0 (init.length + cw.length + cr.length)).map (param (List.replicate init.length true) init.length cw.length) ++
              fb.nodes)
            (fb.outs.drop (1 + datas.length) ++ List.range' init.length (cw.length + cr.length))
            (init.length + cw.length + cr.length) t (σ ++ (ω ++ κ.map (· % μ))) =
            (body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).drop (1 + datas.length) ++
              (ω ++ κ.map (· % μ)) := by
          rw [Kernel.wturn, List.map_append, List.map_drop, ih, hcar']
        rw [Kernel.turn_ends, hnl, wfails_zipAsk, List.map_drop, ih]
        simp only [hstop, hnext]
        cases firstZero ((body.den μ cd F (puts .nil 0 (σ ++ (ω ++ κ))) (init.length + cw.length + cr.length) t).drop 1) datas <;> rfl
      -- So the loop ends as the steps do, from where it starts.
      obtain ⟨hturns, hendl⟩ := mays_ok (κ' := ω ++ κ.map (· % μ)) datas (ω ++ κ)
        (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) hturn turnsN σ₀ hσl
      generalize hmay : loopMay datas (ω ++ κ) (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) turnsN σ₀ =
        may at hturns hendl ⊢
      have hrun : L.turned bpre.length (Kernel.den μ cd L env G rn.1)
            ⟨(ri.1 ++ (rv.1 ++ rc.1)).map (Kernel.den μ cd L env G), []⟩ =
          (match (generalizing := false) may with
          | .ok σ' => .done ⟨σ' ++ (ω ++ κ.map (· % μ)), []⟩
          | .error data => .failed data) := by
        rw [vn, List.map_append, List.map_append, hσ, hω, hκ, hLb]
        exact hturns
      have hloop : ∀ j, j < init.length →
          Kernel.den μ cd L env G (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + j) =
            nth (ended init.length may) j := by
        intro j hj
        have hat := hword j hj
        have hb := inOrder_at G 0 _ _ hs hat
        simp only [Nat.zero_add, readsB, Bool.and_eq_true, decide_eq_true_eq] at hb
        rw [Kernel.den_wloop μ cd L env G hat hb.1 (belowB_sound _ hb.2), Kernel.Loops.wturned, hrun]
        cases may with
        | ok σ' =>
          have hl' : σ'.length = init.length := hendl σ' rfl
          rw [ended_ok hl']
          exact nth_append_left _ _ _ (by rw [hl']; exact hj)
        | error data =>
          rw [ended_error, nth_replicate]
          exact nth_ge [] j (Nat.zero_le _)
      -- The state the loop ends in is bound for what follows.
      have htied : Tied (Bound μ cd L env G lo hi) (puts cv d (ended init.length may))
          (puts ci d (List.range' (q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length) init.length)) :=
        ht.puts d (by rw [List.length_range', ended_length]) fun j hj => by
          have hj' : j < init.length := by rwa [ended_length] at hj
          rw [nth_range' _ _ _ hj']
          exact ⟨nodeAt_within _ _ _ (hword j hj'), by rw [hloop j hj'], fun _ => hloop j hj'⟩
      have e : (q ++ (rv.2 ++ (rc.2 ++ (ri.2 ++ (ru.2 ++ (List.range' 0 (init.length + cw.length + cr.length)).map
          (result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)))))))).length =
          q.length + rv.2.length + rc.2.length + ri.2.length + ru.2.length + (init.length + cw.length + cr.length) := by
        simp only [List.length_append, List.length_map, List.length_range']
        omega
      have hb := Prog.comp_ok cd rest' L N F fs env G Bs sz r lo hi hLN hs hr _ _ (d + init.length) htied
        (q ++ (rv.2 ++ (rc.2 ++ (ri.2 ++ (ru.2 ++ (List.range' 0 (init.length + cw.length + cr.length)).map
          (result (List.replicate init.length true) init.length cw.length bpre.length rn.1 (ri.1 ++ (rv.1 ++ rc.1)))))))) rest
        (bpre ++ [.ends ((List.range' 0 (init.length + cw.length + cr.length)).map
              (param (List.replicate init.length true) init.length cw.length) ++ fb.nodes)
            (fb.outs.drop (1 + datas.length) ++ List.range' init.length (cw.length + cr.length))
            (zipAsk (fb.outs.drop 1) datas) (some (nth fb.outs 0))]) brest
        (by rw [List.length_append, List.length_singleton]; exact hK.mono (Nat.le_succ _))
        (by rw [List.length_append, List.length_singleton]; exact hrest)
        (by rw [e, List.length_append, List.length_singleton]; simp only [List.append_assoc]; exact hG)
        (by rw [e, List.length_append, List.length_singleton]
            simp only [List.append_assoc, List.cons_append, List.nil_append]; exact hB)
        (by rw [e, List.length_append, List.length_singleton]; omega)
      rw [e, List.length_append, List.length_singleton] at hb
      refine ⟨hb.1, ?_⟩
      -- What the kernel asks of the loop's failure.
      have h0 := hword 0 hk
      rw [Nat.add_zero] at h0
      have hfail : (L.turned bpre.length (Kernel.den μ cd L env G rn.1)
            ⟨(ri.1 ++ (rv.1 ++ rc.1)).map (Kernel.den μ cd L env G), []⟩).failure =
          (match (generalizing := false) may with
          | .ok _ => none
          | .error data => some data) := by
        rw [hrun]; cases may <;> rfl
      cases datas with
      | nil =>
        obtain ⟨σ', hσ'⟩ := loopMay_nil (ω ++ κ) (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) turnsN σ₀
        rw [hσ'] at hmay
        subst hmay
        exact hb.2
      | cons data0 datas' =>
        cases under with
        | none =>
          simp only [askRan]
          rw [Kernel.outcomeOf_ran μ cd L env G _ _ _ h0, hfail]
          cases may with
          | ok σ' => exact hb.2
          | error data => rfl
        | some u =>
          simp only [askRan]
          rw [Kernel.outcomeOf_ranIf μ cd L env G _ _ _ _ h0, hfail, hu u rfl]
          cases may with
          | ok σ' =>
            simp only [raised, ite_self]
            exact hb.2
          | error data =>
            by_cases hz : u.den μ cd cv r = 0
            · simp only [raised, onOf, hz, ↓reduceIte]; exact hb.2
            · simp only [raised, onOf, hz, ↓reduceIte]

/-! ### The kernel of a function -/

/-- A kernel that is these nodes, with these outputs, requirements and loop
    bodies, and this modulus: of `Kernel.lean`'s language, as it is written
    here, with nothing of `Lang.lean` between. -/
def kernelOf (μ : Nat) (f : Flat) : Kernel.Compiled := ⟨f.nodes, f.outs, f.bodies, f.requires, μ⟩

/-- The kernel a function's body compiles to. -/
def Prog.kernel (μ : Nat) (p : Prog) : Kernel.Compiled := kernelOf μ (p.comp μ .nil 0 0 0 0)

/-- A contract of functions read: each kernel under its selector. -/
abbrev Kernel.Functions := List (Nat × Kernel.Compiled)

/-- What a call of such a contract does: what the first function with the
    call's selector does, and a revert with no data if no function has it. -/
def Kernel.dispatchOf : Kernel.Functions → Call → Outcome
  | [], _ => .reverts []
  | (sel, k) :: rest, cd => if selector cd = sel then k.outcome cd else Kernel.dispatchOf rest cd

theorem Kernel.dispatchOf_skip {sel : Nat} {k : Kernel.Compiled} {rest : Kernel.Functions} {cd : Call}
    (h : selector cd ≠ sel) : Kernel.dispatchOf ((sel, k) :: rest) cd = Kernel.dispatchOf rest cd := by
  simp [Kernel.dispatchOf, h]

theorem Kernel.dispatchOf_hit {sel : Nat} {k : Kernel.Compiled} {rest : Kernel.Functions} {cd : Call}
    (h : selector cd = sel) : Kernel.dispatchOf ((sel, k) :: rest) cd = k.outcome cd := by
  simp [Kernel.dispatchOf, h]

theorem Kernel.dispatchOf_none (cd : Call) : Kernel.dispatchOf [] cd = .reverts [] := rfl

theorem plain_ok (μ : Nat) (cd : Call) (p : Prog) (hs : p.checked μ = true) :
    (p.kernel μ).denote cd = p.den μ cd noFns .nil 0 0 ∧ (p.kernel μ).outcome cd = p.out μ cd noFns .nil 0 0 := by
  simp only [Prog.checked, Bool.and_eq_true, decide_eq_true_eq] at hs
  have : Modulus μ := ⟨hs.1.2, hs.2⟩
  exact Prog.comp_ok (μ := μ) cd p _ (p.comp μ .nil 0 0 0 0).bodies.length noFns [] Kernel.noEnv _ (p.comp μ .nil 0 0 0 0).bodies 0 0 0 0
    rfl hs.1.1.1 rfl .nil .nil 0 (Tied.nil _) [] [] [] [] (Known.nil μ cd _ _ _) hs.1.1.2 (by simp) (by simp) (by simp)

/-- PLAIN. The kernel of a function's body computes the body: what its
    theorem about bytecode says of the kernel, it says of the function. -/
theorem denote_plain (μ : Nat) (cd : Call) (p : Prog) (hs : p.checked μ = true) :
    (p.kernel μ).denote cd = p.den μ cd noFns .nil 0 0 :=
  (plain_ok μ cd p hs).1

/-- The same for a body that may revert: a call of its kernel does what a
    call of the body does. -/
theorem outcome_plain (μ : Nat) (cd : Call) (p : Prog) (hs : p.checked μ = true) :
    (p.kernel μ).outcome cd = p.out μ cd noFns .nil 0 0 :=
  (plain_ok μ cd p hs).2

end Adder

/-- info: 'Adder.denote_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.denote_plain

/-- info: 'Adder.outcome_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.outcome_plain
