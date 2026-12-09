/-
A function written with `do`: what the reader makes of one, and that it is
the body `Expr.lean` already knows.

A `do` function returns `May (List Nat)`: it tests numbers with `<`, `≤` and
`=`, raises bytes with `throw`, assigns under an `if`, and adds, multiplies
and subtracts with Nat's own operations. `Dp` is such a body; `Dp.run` is
what it means, written so that Lean's kernel finds it the function by
unfolding; `Dp.prog` is the `Prog` it is read as; and `run_prog` says the two
do the same where `Dp.fits` passes. Nothing here is trusted: the theorem
about bytecode states the function.

- A test is a word of the kernel: `Cnd.word`, not zero where it holds;
  `∨` and `∧` of two tests are an OR of their words.
- `if c then throw data` is a requirement of `Cnd.nword c`, and `unless c
  do throw data` one of `Cnd.word c`: Lean's kernel does not take the one
  `if` for the other.
- An `if` whose sides go on with the same rest is a `join`: each side's
  bindings and requirements stand before the rest, a requirement asked only
  where the tests around it take its side (`guard`), and what the sides give
  is chosen by the test, value by value. The rest is there once.
- Nat's `+` and `*` are ADD and MUL where a bound says the result is a
  word: `E.hi` from the bounds of the variables, which a requirement that
  passed lowers. Without one `fits` fails, and the reader says which. `-`
  is SUB where a requirement said the second is no larger, and else the
  choice of 0.
- `for i in [0:n]` is `loopExc` of its body (`forl`): a turn is the body
  on the state and what it takes from outside, told `min t n` turns are
  left, and it is the loop of the body's `Prog` (`for_turns`). The body
  binds, joins and calls (`Dp.plain`); its `i` is `n` less the turns
  left, a SUB with no choice, since the turns left do not pass the count
  (`forF`), where the count has a bound (`forB`).
- A `for` whose body may `break` or `throw` is `fore`: the kernel's loop
  keeps one word more, first in its state, 0 while it goes on, 1 after a
  `break` and the error's place in `codes` plus 2 after a `throw`. A turn
  leaves that word (`Dp.evt`) and, of each component, what the body gives
  where the word is 0 and what it had where it is not (`maskOuts`); the
  requirements after the loop ask the word for each error (`posts`), and
  `fore_turns` says the loop is `loopExc` of the body. The kernel's loop
  takes every turn of the count: that the code leaves it sooner is the
  optimizer's, and the checker's rule for it (`loop_stops`, `Loop.lean`).

What it does not do: a bound learned on a side of an `if` (a requirement
there, or the test itself) is not used for that side's arithmetic. A
`for`'s body holds no loop, and one that breaks or raises has a state: a
`for` that assigns nothing is not read.
-/
import Adder.Expr
import Adder.PlainProps

namespace Adder

/-- A test of two numbers, or tests joined by `¬`, `∨` and `∧`. -/
inductive Cnd where
  | lt (a b : E)
  | le (a b : E)
  | eq (a b : E)
  | not (c : Cnd)
  | or (a b : Cnd)
  | and (a b : Cnd)

/-- That the test holds. -/
def Cnd.holds (μ : Nat) (cd : Call) : Cnd → Trie Nat → Nat → Prop
  | .lt a b, ctx, r => a.den μ cd ctx r < b.den μ cd ctx r
  | .le a b, ctx, r => a.den μ cd ctx r ≤ b.den μ cd ctx r
  | .eq a b, ctx, r => a.den μ cd ctx r = b.den μ cd ctx r
  | .not c, ctx, r => ¬ c.holds μ cd ctx r
  | .or a b, ctx, r => a.holds μ cd ctx r ∨ b.holds μ cd ctx r
  | .and a b, ctx, r => a.holds μ cd ctx r ∧ b.holds μ cd ctx r

/-- Decided as Lean decides the function's own test. -/
def Cnd.dec (μ : Nat) (cd : Call) : (c : Cnd) → (ctx : Trie Nat) → (r : Nat) → Decidable (c.holds μ cd ctx r)
  | .lt a b, ctx, r => Nat.decLt (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .le a b, ctx, r => Nat.decLe (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .eq a b, ctx, r => instDecidableEqNat (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .not c, ctx, r => @instDecidableNot _ (c.dec μ cd ctx r)
  | .or a b, ctx, r => @instDecidableOr _ _ (a.dec μ cd ctx r) (b.dec μ cd ctx r)
  | .and a b, ctx, r => @instDecidableAnd _ _ (a.dec μ cd ctx r) (b.dec μ cd ctx r)

instance (μ : Nat) (cd : Call) (c : Cnd) (ctx : Trie Nat) (r : Nat) : Decidable (c.holds μ cd ctx r) :=
  c.dec μ cd ctx r

/-- The number 0 as it is written. -/
def E.isZero : E → Bool
  | .num c => Nat.beq c 0
  | _ => false

mutual
/-- A word that is not zero exactly where the test holds. -/
def Cnd.word : Cnd → E
  | .lt a b => .op2 .lt a b
  | .le a b => .op1 .iszero (.op2 .lt b a)
  | .eq a b => cond b.isZero (.op1 .iszero a) (.op2 .eq a b)
  | .not c => c.nword
  | .or a b => .op2 .or a.word b.word
  | .and a b => .op1 .iszero (.op2 .or a.nword b.nword)
/-- A word that is not zero exactly where the test fails. -/
def Cnd.nword : Cnd → E
  | .lt a b => .op1 .iszero (.op2 .lt a b)
  | .le a b => .op2 .lt b a
  | .eq a b => cond b.isZero a (.op1 .iszero (.op2 .eq a b))
  | .not c => c.word
  | .or a b => .op1 .iszero (.op2 .or a.word b.word)
  | .and a b => .op2 .or a.nword b.nword
end

/-- Nat's own operations. -/
inductive NOp where
  | add | mul | sub

def NOp.den : NOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .sub, a, b => a - b

/-- The body of a `do` function. `nat` binds what Nat's operation gives;
    `exact` says its SUB needs no choice. `req` raises `data` where `c`
    holds, and `need` where it does not. `join` runs `a` where `c` holds and `b` where it does not, each
    ending in the `m` numbers it gives, and `rest` with those bound. The
    variables are numbered as the bindings stand in `Dp.prog`. -/
inductive Dp where
  | ret (outs : List E)
  | let_ (a : E) (b : Dp)
  | nat (o : NOp) (exact : Bool) (a b : E) (rest : Dp)
  | req (c : Cnd) (data : List Nat) (b : Dp)
  | need (c : Cnd) (data : List Nat) (b : Dp)
  | join (c : Cnd) (a b : Dp) (m : Nat) (rest : Dp)
  | loop (count : E) (init : List E) (ws : List Bool) (cw cr : List E) (body : Prog) (rest : Dp)
  | forl (count : E) (init : List E) (ws : List Bool) (cw cr : List E) (body : Dp) (rest : Dp)
  | fore (count : E) (init : List E) (ws : List Bool) (cw cr : List E) (codes : List (List Nat)) (body : Dp)
      (rest : Dp)
  | call (idx : Nat) (args : List E) (m : Nat) (rest : Dp)

/-- How many variables a body binds. A join binds its test, each side's
    own, and what is chosen of what the two give. -/
def Dp.width : Dp → Nat
  | .ret _ => 0
  | .let_ _ b => 1 + b.width
  | .nat _ _ _ _ rest => 1 + rest.width
  | .req _ _ b => b.width
  | .need _ _ b => b.width
  | .join _ a b m rest => 1 + a.width + b.width + m + rest.width
  | .loop _ init _ _ _ _ rest => init.length + rest.width
  | .forl _ init _ _ _ _ rest => init.length + rest.width
  | .fore _ init _ _ _ _ _ rest => init.length + 1 + rest.width
  | .call _ _ m rest => m + rest.width

/-- What a body gives at its end. -/
def Dp.outs : Dp → List E
  | .ret outs => outs
  | .let_ _ b => b.outs
  | .nat _ _ _ _ rest => rest.outs
  | .req _ _ b => b.outs
  | .need _ _ b => b.outs
  | .join _ _ _ _ rest => rest.outs
  | .loop _ _ _ _ _ _ rest => rest.outs
  | .forl _ _ _ _ _ _ rest => rest.outs
  | .fore _ _ _ _ _ _ _ rest => rest.outs
  | .call _ _ _ rest => rest.outs

/-! ### A `for` over a range

`for i in [0:n]` of a `do` function is, by `forIn_range` (`For.lean`),
`loopExc` of its body: as many turns as `n`, each told how many are left.
Its state is the variables the body assigns, a number or a tuple of them,
as `iterate`'s is. -/

/-- A `for`'s turns: `f` on the turns left and the state, until none is
    left, the body breaks or it raises. -/
def loopExc {ε σ : Type} (f : Nat → σ → Except ε (ForInStep σ)) : Nat → σ → Except ε σ
  | 0, s => .ok s
  | r + 1, s =>
    match f (r + 1) s with
    | .error e => .error e
    | .ok (.done s') => .ok s'
    | .ok (.yield s') => loopExc f r s'


/-- The variables after these bindings. -/
def binds (μ : Nat) (cd : Call) : List E → Trie Nat → Nat → Nat → Trie Nat
  | [], ctx, _, _ => ctx
  | e :: es, ctx, d, r => binds μ cd es (ctx.put (d + 1) d (e.den μ cd ctx r)) (d + 1) r

/-! ### As a `Prog` -/

/-- Bindings one after another, then `t`. -/
def lets : List E → Prog → Prog
  | [], t => t
  | e :: es, t => .let_ e (lets es t)

/-- What Nat's operation is in words: `exact` says the SUB needs no choice. -/
def natE : NOp → Bool → E → E → E
  | .add, _, a, b => .op2 .add a b
  | .mul, _, a, b => .op2 .mul a b
  | .sub, true, a, b => .op2 .sub a b
  | .sub, false, a, b => .ite (.op2 .lt a b) (.num 0) (.op2 .sub a b)

/-! ### A `for` that may break or raise

Its kernel loop runs every turn. A word before the state, the flag, says
why the turns stopped: 0 while they go on, 1 after a `break`, and from 2
on the error raised, by its place in `codes`. A turn whose flag is set
leaves the flag and the state as they were, so the loop ends in what the
function's ends in, and the requirements after it (`posts`) raise what
the function raised. The body gives, before the next state, 1 where it
breaks and 0 where it goes on. -/

/-- Variables `i` up to `i + n`. -/
def varsFrom : Nat → Nat → List E
  | _, 0 => []
  | i, n + 1 => .var i :: varsFrom (i + 1) n

/-- Where an error stands among `codes`: their number where it does not. -/
def idxOf (data : List Nat) : List (List Nat) → Nat
  | [] => 0
  | x :: xs => cond (x == data) 0 (idxOf data xs + 1)

/-- The word a turn sets the flag to: the code of the first requirement
    that fails, in the order they are asked, and `z` where none does. `g`
    is the tests of the joins around a requirement, `d` the first binding. -/
def Dp.evt (codes : List (List Nat)) (g : E → E) : Dp → Nat → E → E
  | .let_ _ b, d, z => b.evt codes g (d + 1) z
  | .nat _ _ _ _ rest, d, z => rest.evt codes g (d + 1) z
  | .req c data b, d, z => .ite (g c.nword) (b.evt codes g d z) (.num (idxOf data codes + 2))
  | .need c data b, d, z => .ite (g c.word) (b.evt codes g d z) (.num (idxOf data codes + 2))
  | .join _ a b m rest, d, z =>
    a.evt codes (fun q => g (guard (.var d) true q)) (d + 1)
      (b.evt codes (fun q => g (guard (.var d) false q)) (d + 1 + a.width)
        (rest.evt codes g (d + 1 + a.width + b.width + m) z))
  | .call _ _ m rest, d, z => rest.evt codes g (d + m) z
  | _, _, z => z

/-- What a turn of the kernel loop leaves: the flag, then the state; both
    as they were where the flag is set. The body's variable 0 is the flag,
    the `k` after it the state, and `D` its first binding. -/
def maskOuts (codes : List (List Nat)) (body : Dp) (k D : Nat) : List E :=
  match body.outs with
  | [] => []
  | m :: outs => .ite (.var 0) (.var 0) (body.evt codes (fun q => q) D m) :: zipIte (.var 0) (varsFrom 1 k) outs

/-- A turn's bindings before `t`, its requirements left out. -/
def Dp.pure : Dp → Nat → Prog → Prog
  | .let_ a b, d, t => .let_ a (b.pure (d + 1) t)
  | .nat o x a b rest, d, t => .let_ (natE o x a b) (rest.pure (d + 1) t)
  | .req _ _ b, d, t => b.pure d t
  | .need _ _ b, d, t => b.pure d t
  | .join c a b m rest, d, t =>
    .let_ c.word (a.pure (d + 1) (b.pure (d + 1 + a.width)
      (lets (zipIte (.var d) a.outs b.outs) (rest.pure (d + 1 + a.width + b.width + m) t))))
  | .call idx args m rest, d, t => .call idx args m (rest.pure (d + m) t)
  | _, _, t => t

/-- The requirements after the loop, on its flag, variable `d`: error `j`
    of `codes` is raised where the flag is `j + 2`. -/
def posts (g : E → E) (d : Nat) : List (List Nat) → Nat → Prog → Prog
  | [], _, t => t
  | data :: l, j, t => .req (g (.op1 .iszero (.op2 .eq (.var d) (.num (j + 2))))) data (posts g d l (j + 1) t)

/-- The body's bindings and requirements before `t`, the first binding
    being variable `d`. `g` is the tests of the joins around it: a
    requirement of a side is asked under them. -/
def Dp.items (g : E → E) : Dp → Nat → Prog → Prog
  | .ret _, _, t => t
  | .let_ a b, d, t => .let_ a (b.items g (d + 1) t)
  | .nat o x a b rest, d, t => .let_ (natE o x a b) (rest.items g (d + 1) t)
  | .req c data b, d, t => .req (g c.nword) data (b.items g d t)
  | .need c data b, d, t => .req (g c.word) data (b.items g d t)
  | .join c a b m rest, d, t =>
    .let_ c.word (a.items (fun q => g (guard (.var d) true q)) (d + 1)
      (b.items (fun q => g (guard (.var d) false q)) (d + 1 + a.width)
        (lets (zipIte (.var d) a.outs b.outs) (rest.items g (d + 1 + a.width + b.width + m) t))))
  | .loop count init ws cw cr body rest, d, t => .loop count init ws cw cr body (rest.items g (d + init.length) t)
  | .forl count init ws cw cr body rest, d, t =>
    .loop count init ws cw cr
      (body.items (fun q => q) (init.length + cw.length + cr.length) (.ret body.outs))
      (rest.items g (d + init.length) t)
  | .fore count init ws cw cr codes body rest, d, t =>
    .loop count (.num 0 :: init) (true :: ws) cw cr
      (body.pure (init.length + 1 + cw.length + cr.length)
        (.ret (maskOuts codes body init.length (init.length + 1 + cw.length + cr.length))))
      (posts g d codes 0 (rest.items g (d + (init.length + 1)) t))
  | .call idx args m rest, d, t => .call idx args m (rest.items g (d + m) t)

/-- The body as `Expr.lean` knows one. -/
def Dp.prog (p : Dp) : Prog := p.items (fun q => q) 0 (.ret p.outs)

/-- A loop's body as `Expr.lean` knows one: its bindings from variable `d`
    on, then the state it leaves. -/
abbrev Dp.bodyProg (p : Dp) (d : Nat) : Prog := p.items (fun q => q) d (.ret p.outs)

/-- The words the kernel loop of a `for` that may break or raise ends in,
    the flag first. -/
def foreTup (μ : Nat) (cd : Call) (F : Fns) (count : E) (init cw cr : List E) (codes : List (List Nat)) (body : Dp)
    (ctx : Trie Nat) (r : Nat) : List Nat :=
  loopTup (init.length + 1) (count.den μ cd ctx r) (denTup μ cd (init.length + 1) (.num 0 :: init) ctx r)
    (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
    fun c t => (body.pure (init.length + 1 + cw.length + cr.length)
        (.ret (maskOuts codes body init.length (init.length + 1 + cw.length + cr.length)))).tupOf μ cd F
      (init.length + 1) c (init.length + 1 + cw.length + cr.length) t

/-- How a turn ends: it breaks where the first number it gives is not 0. -/
def stepOf {σ : Type} (m : Nat) (s : σ) : ForInStep σ :=
  match m with
  | 0 => .yield s
  | _ + 1 => .done s

/-- What a turn of a `for` that may break gives its loop: of what the body
    gives, the first says whether it breaks and the rest is the state. -/
def endOf (μ : Nat) (cd : Call) (k : Nat) (outs : List E) (c : Trie Nat) (t : Nat) :
    Except (List Nat) (ForInStep (Tup k)) :=
  match outs with
  | [] => .ok (.yield (denTup μ cd k [] c t))
  | m :: outs => .ok (stepOf (m.den μ cd c t) (denTup μ cd k outs c t))

/-- The variables once every binding of the body is made, a requirement
    passing or not: where `Dp.prog` has them after the body's items. -/
def Dp.flat (μ : Nat) (cd : Call) : Dp → Fns → Trie Nat → Nat → Nat → Trie Nat
  | .ret _, _, ctx, _, _ => ctx
  | .let_ a b, F, ctx, d, r => b.flat μ cd F (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .nat o _ a b rest, F, ctx, d, r =>
    rest.flat μ cd F (ctx.put (d + 1) d (o.den (a.den μ cd ctx r) (b.den μ cd ctx r))) (d + 1) r
  | .req _ _ b, F, ctx, d, r => b.flat μ cd F ctx d r
  | .need _ _ b, F, ctx, d, r => b.flat μ cd F ctx d r
  | .join c a b m rest, F, ctx, d, r =>
    let c0 := ctx.put (d + 1) d (c.word.den μ cd ctx r)
    let ea := a.flat μ cd F c0 (d + 1) r
    let eb := b.flat μ cd F ea (d + 1 + a.width) r
    rest.flat μ cd F (binds μ cd (zipIte (.var d) a.outs b.outs) eb (d + 1 + a.width + b.width) r)
      (d + 1 + a.width + b.width + m) r
  | .loop count init _ cw cr body rest, F, ctx, d, r =>
    rest.flat μ cd F (puts ctx d (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t)) (d + init.length) r
  | .forl count init _ cw cr body rest, F, ctx, d, r =>
    rest.flat μ cd F (puts ctx d (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => (body.bodyProg (init.length + cw.length + cr.length)).tupOf μ cd F init.length c
        (init.length + cw.length + cr.length) t)) (d + init.length) r
  | .fore count init _ cw cr codes body rest, F, ctx, d, r =>
    rest.flat μ cd F (puts ctx d (foreTup μ cd F count init cw cr codes body ctx r)) (d + (init.length + 1)) r
  | .call idx args m rest, F, ctx, d, r =>
    rest.flat μ cd F (puts ctx d (F idx (denOuts μ cd args ctx r))) (d + m) r

/-- What the body does, given what follows it: `K` of what it gives, each
    still an expression, and the variables there. A requirement and a join
    are the function's own `if`, and a `for` its `loopExc`: a turn is the
    body with the state and what it takes from outside for variables,
    which ends in the next state. -/
def Dp.run (μ : Nat) (cd : Call) :
    Dp → Fns → Trie Nat → Nat → Nat → (α : Type) → (List E → Trie Nat → Except (List Nat) α) → Except (List Nat) α
  | .ret outs, _, ctx, _, _, _, K => K outs ctx
  | .let_ a b, F, ctx, d, r, α, K => b.run μ cd F (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r α K
  | .nat o _ a b rest, F, ctx, d, r, α, K =>
    rest.run μ cd F (ctx.put (d + 1) d (o.den (a.den μ cd ctx r) (b.den μ cd ctx r))) (d + 1) r α K
  | .req c data b, F, ctx, d, r, α, K =>
    @_root_.ite _ (c.holds μ cd ctx r) (c.dec μ cd ctx r) (.error data) (b.run μ cd F ctx d r α K)
  | .need c data b, F, ctx, d, r, α, K =>
    @_root_.ite _ (c.holds μ cd ctx r) (c.dec μ cd ctx r) (b.run μ cd F ctx d r α K) (.error data)
  | .join c a b m rest, F, ctx, d, r, α, K =>
    let c0 := ctx.put (d + 1) d (c.word.den μ cd ctx r)
    let ea := a.flat μ cd F c0 (d + 1) r
    let eb := b.flat μ cd F ea (d + 1 + a.width) r
    let K' := fun (outs : List E) (c : Trie Nat) =>
      rest.run μ cd F (puts eb (d + 1 + a.width + b.width) (denOuts μ cd outs c r)) (d + 1 + a.width + b.width + m) r α K
    @_root_.ite _ (c.holds μ cd ctx r) (c.dec μ cd ctx r) (a.run μ cd F c0 (d + 1) r α K')
      (b.run μ cd F ea (d + 1 + a.width) r α K')
  | .loop count init _ cw cr body rest, F, ctx, d, r, α, K =>
    rest.run μ cd F (puts ctx d (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t)) (d + init.length) r α K
  | .forl count init _ cw cr body rest, F, ctx, d, r, α, K =>
    Except.bind
      (loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
            (init.length + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => .ok (.yield (denTup μ cd init.length outs c (min t (count.den μ cd ctx r)))))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r))
      fun s => rest.run μ cd F (puts ctx d (untup init.length s)) (d + init.length) r α K
  | .fore count init _ cw cr codes body rest, F, ctx, d, r, α, K =>
    Except.bind
      (loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (0 :: (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))))
            (init.length + 1 + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => endOf μ cd init.length outs c (min t (count.den μ cd ctx r)))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r))
      fun s => rest.run μ cd F
        (puts ctx d (nth (foreTup μ cd F count init cw cr codes body ctx r) 0 :: untup init.length s))
        (d + (init.length + 1)) r α K
  | .call idx args m rest, F, ctx, d, r, α, K =>
    rest.run μ cd F (puts ctx d (F idx (denOuts μ cd args ctx r))) (d + m) r α K

/-! ### Bounds -/

/-- A variable, an argument, a number or the turns left: what a side gives,
    and what a requirement is remembered of. A variable is below `lim`. -/
def E.atom (lim : Nat) : E → Bool
  | .var n => decide (n < lim)
  | .num _ | .arg _ | .turns => true
  | _ => false

def E.same (s b : E) : Bool :=
  match s with
  | .var n => (match b with | .var k => Nat.beq n k | _ => false)
  | .num n => (match b with | .num k => Nat.beq n k | _ => false)
  | .arg n => (match b with | .arg k => Nat.beq n k | _ => false)
  | .turns => (match b with | .turns => true | _ => false)
  | _ => false

/-- A bound of an operation's result from its operands'. -/
def hi1 : Op → Option Nat
  | .iszero => some 1
  | _ => none

def hi2 (o : Op) (hx hy : Option Nat) : Option Nat :=
  match o with
  | .lt | .eq => some 1
  | .add => some (match hx, hy with | some x, some y => min (x + y) (W - 1) | _, _ => W - 1)
  | .mul => some (match hx, hy with | some x, some y => min (x * y) (W - 1) | _, _ => W - 1)
  | .sub => some (W - 1)
  | .and => (match hx, hy with | some x, some y => some (min x y) | some x, none => some x | none, y => y)
  | .div => hx
  | _ => none

/-- A number the expression does not pass, where the bounds `B` of the
    variables say one. -/
def E.hi (B : Trie Nat) : E → Option Nat
  | .var n => B.get n
  | .num c => some c
  | .arg _ | .read _ | .size | .value => some (W - 1)
  | .op1 o _ => hi1 o
  | .op2 o a b => hi2 o (a.hi B) (b.hi B)
  | .ite _ x y =>
    match x.hi B, y.hi B with
    | some p, some q => some (max p q)
    | _, _ => none
  | _ => none

/-- `B` with variable `d` bounded, where a bound is known. -/
def bput (B : Trie Nat) (d : Nat) : Option Nat → Trie Nat
  | some h => B.put (d + 1) d h
  | none => B

/-- The bounds after these bindings. -/
def bindsB : List E → Trie Nat → Nat → Trie Nat
  | [], B, _ => B
  | e :: es, B, d => bindsB es (bput B d (e.hi B)) (d + 1)

/-- What a test that did not hold says: `s < g` where the flag is set, else `s ≤ g`. -/
def Cnd.fails : Cnd → Option (Bool × E × E)
  | .lt a b => some (false, b, a)
  | .le a b => some (true, b, a)
  | .not (.lt a b) => some (true, a, b)
  | .not (.le a b) => some (false, a, b)
  | _ => none

/-- The bounds once a requirement of `c` passed: a variable below, or not
    above, something bounded is bounded. -/
def lower (B : Trie Nat) (d : Nat) : E → Option Nat → Trie Nat
  | .var n, some new =>
    cond (decide (n < d)) (B.put (n + 1) n (match B.get n with | some o => min o new | none => new)) B
  | _, _ => B

def learnB (c : Cnd) (B : Trie Nat) (d : Nat) : Trie Nat :=
  match c.fails with
  | some (st, s, g) => lower B d s (match g.hi B with | some h => some (cond st (h - 1) h) | none => none)
  | none => B

/-- And what is remembered of it: that one atom is not above another. -/
def learnF (c : Cnd) (fs : List (E × E)) (d : Nat) : List (E × E) :=
  match c.fails with
  | some (_, s, g) => cond (s.atom d && g.atom d) ((s, g) :: fs) fs
  | none => fs

def knows : List (E × E) → E → E → Bool
  | [], _, _ => false
  | (s, g) :: fs, b, a => (s.same b && g.same a) || knows fs b a

/-- Nat's operation is the word's: the sum or the product is a word by
    the bounds, and a SUB with no choice has `b ≤ a` remembered. -/
def natOk (o : NOp) (exact : Bool) (a b : E) (B : Trie Nat) (fs : List (E × E)) : Bool :=
  match o, a.hi B, b.hi B with
  | .add, some p, some q => decide (p + q < W)
  | .mul, some p, some q => decide (p * q < W)
  | .sub, some p, _ => decide (p < W) && (!exact || knows fs b a)
  | _, _, _ => false

def natHi (o : NOp) (a b : E) (B : Trie Nat) : Nat :=
  match o, a.hi B, b.hi B with
  | .add, some p, some q => p + q
  | .mul, some p, some q => p * q
  | .sub, some p, _ => p
  | _, _, _ => 0

/-- The bounds after a side's bindings: nothing is learned on a side. -/
def Dp.bnd : Dp → Trie Nat → Nat → Trie Nat
  | .ret _, B, _ => B
  | .let_ a b, B, d => b.bnd (bput B d (a.hi B)) (d + 1)
  | .nat o _ a b rest, B, d => rest.bnd (B.put (d + 1) d (natHi o a b B)) (d + 1)
  | .req _ _ b, B, d => b.bnd B d
  | .need _ _ b, B, d => b.bnd B d
  | .join c a b m rest, B, d =>
    let Ba := a.bnd (bput B d (c.word.hi B)) (d + 1)
    let Bb := b.bnd Ba (d + 1 + a.width)
    rest.bnd (bindsB (zipIte (.var d) a.outs b.outs) Bb (d + 1 + a.width + b.width)) (d + 1 + a.width + b.width + m)
  | .loop _ init _ _ _ _ rest, B, d => rest.bnd B (d + init.length)
  | .forl _ init _ _ _ _ rest, B, d => rest.bnd B (d + init.length)
  | .fore _ init _ _ _ _ _ rest, B, d => rest.bnd B (d + (init.length + 1))
  | .call _ _ m rest, B, d => rest.bnd B (d + m)

/-- Where the count stands among what a `for`'s body takes from outside. -/
def findAtom (c : E) : List E → Nat → Option Nat
  | [], _ => none
  | e :: es, j => cond (e.same c) (some j) (findAtom c es (j + 1))

/-- What a turn knows: the turns left do not pass the count, where the
    body takes the count; and the count's bound. Variable `k + j` of the
    body is what it takes from outside at `j`. -/
def forF (count : E) (cw : List E) (k : Nat) : List (E × E) :=
  match findAtom count cw 0 with
  | some j => [(.turns, .var (k + j))]
  | none => []

def forB (count : E) (cw : List E) (B : Trie Nat) (k : Nat) : Trie Nat :=
  match findAtom count cw 0 with
  | some j => (match count.hi B with | some p => Trie.nil.put (k + j + 1) (k + j) p | none => .nil)
  | none => .nil

/-- Every variable of the expression is below `lim`. -/
def E.under (lim : Nat) : E → Bool
  | .var n => Nat.blt n lim
  | .arg _ | .num _ | .pick _ | .size | .value | .turns | .last => true
  | .op1 _ a | .fneg _ a | .felt a | .read a | .hash1 a | .hashOf a _ => a.under lim
  | .op2 _ a b | .fadd _ _ a b | .fmul _ _ a b | .hash2 a b | .more a b => a.under lim && b.under lim
  | .op3 _ a b c | .ite a b c => a.under lim && b.under lim && c.under lim

/-- A turn of a `for` that may break or raise: bindings, requirements,
    joins and calls, each requirement's test of variables bound before it.
    It holds no loop. -/
def Dp.scoped : Dp → Nat → Bool
  | .ret _, _ => true
  | .let_ _ b, d => b.scoped (d + 1)
  | .nat _ _ _ _ rest, d => rest.scoped (d + 1)
  | .req c _ b, d => c.nword.under d && b.scoped d
  | .need c _ b, d => c.word.under d && b.scoped d
  | .join _ a b m rest, d =>
    a.scoped (d + 1) && b.scoped (d + 1 + a.width) && rest.scoped (d + 1 + a.width + b.width + m)
  | .call _ _ m rest, d => rest.scoped (d + m)
  | _, _ => false

/-- Each error the turn raises is among `codes`. -/
def Dp.coded (codes : List (List Nat)) : Dp → Bool
  | .let_ _ b => b.coded codes
  | .nat _ _ _ _ rest => rest.coded codes
  | .req _ data b => Nat.blt (idxOf data codes) codes.length && b.coded codes
  | .need _ data b => Nat.blt (idxOf data codes) codes.length && b.coded codes
  | .join _ a b _ rest => a.coded codes && b.coded codes && rest.coded codes
  | .call _ _ _ rest => rest.coded codes
  | _ => true

/-- The first of what a turn gives, which says whether it breaks, is 0 or 1. -/
def markOk (B : Trie Nat) : List E → Bool
  | m :: _ => (match m.hi B with | some h => Nat.ble h 1 | none => false)
  | [] => false

/-- A turn of a `for`: bindings, joins and calls. It requires nothing and
    holds no loop: a loop inside one is in a function the body calls. -/
def Dp.plain : Dp → Bool
  | .ret _ => true
  | .let_ _ b => b.plain
  | .nat _ _ _ _ rest => rest.plain
  | .join _ a b _ rest => a.plain && b.plain && rest.plain
  | .call _ _ _ rest => rest.plain
  | _ => false

/-- The body passes: each of Nat's operations is the word's by the bounds
    at its place, and each side of a join gives `m` atoms. `top` is whether
    the body is outside every join: there a requirement that passed is
    learned from. -/
def Dp.fits (top : Bool) : Dp → Trie Nat → List (E × E) → Nat → Bool
  | .ret _, _, _, _ => true
  | .let_ a b, B, fs, d => b.fits top (bput B d (a.hi B)) fs (d + 1)
  | .nat o x a b rest, B, fs, d => natOk o x a b B fs && rest.fits top (B.put (d + 1) d (natHi o a b B)) fs (d + 1)
  | .req c _ b, B, fs, d => cond top (b.fits top (learnB c B d) (learnF c fs d) d) (b.fits top B fs d)
  | .need c _ b, B, fs, d =>
    cond top (b.fits top (learnB (.not c) B d) (learnF (.not c) fs d) d) (b.fits top B fs d)
  | .join c a b m rest, B, fs, d =>
    let B0 := bput B d (c.word.hi B)
    let Ba := a.bnd B0 (d + 1)
    let Bb := b.bnd Ba (d + 1 + a.width)
    a.fits false B0 fs (d + 1) && Nat.beq a.outs.length m && a.outs.all (E.atom (d + 1 + a.width))
      && b.fits false Ba fs (d + 1 + a.width) && Nat.beq b.outs.length m && b.outs.all (E.atom (d + 1 + a.width + b.width))
      && rest.fits top (bindsB (zipIte (.var d) a.outs b.outs) Bb (d + 1 + a.width + b.width)) fs
          (d + 1 + a.width + b.width + m)
  | .loop _ init _ _ _ _ rest, B, fs, d => rest.fits top B fs (d + init.length)
  | .forl count init _ cw cr body rest, B, fs, d =>
    body.plain && body.fits false (forB count cw B init.length) (forF count cw init.length)
        (init.length + cw.length + cr.length)
      && rest.fits top B fs (d + init.length)
  | .fore count init _ cw cr codes body rest, B, fs, d =>
    body.scoped (init.length + 1 + cw.length + cr.length) && body.coded codes
      && Nat.beq body.outs.length (init.length + 1)
      && body.fits false (forB count cw B (init.length + 1)) (forF count cw (init.length + 1))
        (init.length + 1 + cw.length + cr.length)
      && markOk (body.bnd (forB count cw B (init.length + 1)) (init.length + 1 + cw.length + cr.length)) body.outs
      && rest.fits top B fs (d + (init.length + 1))
  | .call _ _ m rest, B, fs, d => rest.fits top B fs (d + m)

/-! ### The two are the same -/

/-- What a variable is: 0 where no binding names it. -/
def val (ctx : Trie Nat) (n : Nat) : Nat :=
  match ctx.get n with
  | some v => v
  | none => 0

/-- `ctx'` has the variables below `d` as `ctx` has them. -/
def Ext (d : Nat) (ctx ctx' : Trie Nat) : Prop := ∀ n, n < d → ctx'.get n = ctx.get n

theorem Ext.refl (d : Nat) (ctx : Trie Nat) : Ext d ctx ctx := fun _ _ => rfl

theorem Ext.trans {d d' : Nat} {a b c : Trie Nat} (h : Ext d a b) (h' : Ext d' b c) (hd : d ≤ d') :
    Ext d a c := fun n hn => (h' n (Nat.lt_of_lt_of_le hn hd)).trans (h n hn)

theorem Ext.put (d : Nat) (ctx : Trie Nat) {d' : Nat} (v : Nat) (hd : d ≤ d') :
    Ext d ctx (ctx.put (d' + 1) d' v) :=
  fun _ hn => Trie.get_put_other v _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hn hd))

theorem Ext.puts (d : Nat) (ctx : Trie Nat) {d' : Nat} (vs : List Nat) (hd : d ≤ d') :
    Ext d ctx (puts ctx d' vs) := fun _ hn => by
  rw [get_puts, if_neg fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn hd) h.1)]

theorem Ext.val {d : Nat} {ctx ctx' : Trie Nat} (h : Ext d ctx ctx') {n : Nat} (hn : n < d) :
    val ctx' n = val ctx n := by
  unfold Adder.val; rw [h n hn]

theorem evar_den (μ : Nat) (cd : Call) (n : Nat) (ctx : Trie Nat) (r : Nat) :
    (E.var n).den μ cd ctx r = val ctx n := by
  simp only [E.den]; rfl

theorem atom_mono {lim lim' : Nat} (hl : lim ≤ lim') : ∀ (e : E), e.atom lim = true → e.atom lim' = true
  | .var n, h => by
      simp only [E.atom, decide_eq_true_eq] at h ⊢
      exact Nat.lt_of_lt_of_le h hl
  | .num _, _ => rfl
  | .arg _, _ => rfl
  | .turns, _ => rfl

theorem atom_ext (μ : Nat) (cd : Call) {lim : Nat} {ctx ctx' : Trie Nat} (r : Nat) (hx : Ext lim ctx ctx') :
    ∀ (e : E), e.atom lim = true → e.den μ cd ctx' r = e.den μ cd ctx r
  | .var n, h => by
      simp only [E.atom, decide_eq_true_eq] at h
      rw [evar_den, evar_den, hx.val h]
  | .num _, _ => by simp only [E.den]
  | .arg _, _ => by simp only [E.den]
  | .turns, _ => by simp only [E.den]

theorem denOuts_ext (μ : Nat) (cd : Call) {lim : Nat} {ctx ctx' : Trie Nat} (r : Nat) (hx : Ext lim ctx ctx') :
    ∀ (es : List E), es.all (E.atom lim) = true → denOuts μ cd es ctx' r = denOuts μ cd es ctx r
  | [], _ => rfl
  | e :: es, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [denOuts, atom_ext μ cd r hx e h.1, denOuts_ext μ cd r hx es h.2]

/-- The bounds hold: each is of a variable below `d`, which does not pass it. -/
def Inv (B : Trie Nat) (d : Nat) (ctx : Trie Nat) : Prop :=
  ∀ n h, B.get n = some h → n < d ∧ val ctx n ≤ h

theorem Inv.ext {B : Trie Nat} {d d' : Nat} {ctx ctx' : Trie Nat} (h : Inv B d ctx) (hx : Ext d ctx ctx')
    (hd : d ≤ d') : Inv B d' ctx' := fun n b hb =>
  ⟨Nat.lt_of_lt_of_le (h n b hb).1 hd, by rw [hx.val (h n b hb).1]; exact (h n b hb).2⟩

/-- What is remembered holds, and is of atoms. -/
def FactsOk (μ : Nat) (cd : Call) (r : Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) : Prop :=
  ∀ s g, (s, g) ∈ fs → s.atom d = true ∧ g.atom d = true ∧ s.den μ cd ctx r ≤ g.den μ cd ctx r

theorem FactsOk.ext {μ : Nat} {cd : Call} {r : Nat} {fs : List (E × E)} {d d' : Nat} {ctx ctx' : Trie Nat}
    (h : FactsOk μ cd r fs d ctx) (hx : Ext d ctx ctx') (hd : d ≤ d') : FactsOk μ cd r fs d' ctx' :=
  fun s g hm => by
    have ⟨hs, hg, hle⟩ := h s g hm
    refine ⟨atom_mono hd s hs, atom_mono hd g hg, ?_⟩
    rw [atom_ext μ cd r hx s hs, atom_ext μ cd r hx g hg]
    exact hle

theorem W_pos : 0 < W := Nat.two_pow_pos 256

theorem le_pred_W {x : Nat} (h : x < W) : x ≤ W - 1 := Nat.le_sub_one_of_lt h

theorem mod_W_le (x : Nat) : x % 2 ^ 256 ≤ W - 1 := le_pred_W (Nat.mod_lt x W_pos)

theorem hi1_sound (o : Op) (x h : Nat) (hh : hi1 o = some h) : un o x ≤ h := by
  cases o <;> first | (simp only [hi1, reduceCtorEq] at hh; done) | skip
  have := Option.some.inj hh; subst this
  show wiszero x ≤ 1
  unfold wiszero; split <;> decide

theorem hi2_sound (o : Op) (x y : Nat) (hx hy : Option Nat) (h : Nat)
    (sx : ∀ p, hx = some p → x ≤ p) (sy : ∀ q, hy = some q → y ≤ q) (hh : hi2 o hx hy = some h) :
    bin o x y ≤ h := by
  cases o <;> first | (simp only [hi2, reduceCtorEq] at hh; done) | skip
  · -- add
    have := Option.some.inj hh; subst this
    show wadd x y ≤ _
    unfold wadd
    cases hx with
    | none => exact mod_W_le _
    | some p =>
      cases hy with
      | none => exact mod_W_le _
      | some q =>
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add (sx p rfl) (sy q rfl)), mod_W_le _⟩
  · -- mul
    have := Option.some.inj hh; subst this
    show wmul x y ≤ _
    unfold wmul
    cases hx with
    | none => exact mod_W_le _
    | some p =>
      cases hy with
      | none => exact mod_W_le _
      | some q =>
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul (sx p rfl) (sy q rfl)), mod_W_le _⟩
  · -- sub
    have := Option.some.inj hh; subst this
    exact mod_W_le _
  · -- div
    show wdiv x y ≤ h
    have hxp : x ≤ h := sx h hh
    unfold wdiv
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (Nat.div_le_self _ _) hxp
  · -- lt
    have := Option.some.inj hh; subst this
    show wlt x y ≤ 1
    unfold wlt; split <;> decide
  · -- eq
    have := Option.some.inj hh; subst this
    show weq x y ≤ 1
    unfold weq; split <;> decide
  · -- and
    show Nat.land x y ≤ h
    cases hx with
    | none => exact Nat.le_trans Nat.and_le_right (sy h hh)
    | some p =>
      cases hy with
      | none => have := Option.some.inj hh; subst this; exact Nat.le_trans Nat.and_le_left (sx p rfl)
      | some q =>
        have := Option.some.inj hh; subst this
        exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left (sx p rfl), Nat.le_trans Nat.and_le_right (sy q rfl)⟩

theorem hi_sound (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) :
    ∀ (e : E) (h : Nat), e.hi B = some h → e.den μ cd ctx r ≤ h := by
  intro e
  induction e with
  | var n => intro h hh; rw [evar_den]; exact (hi n h hh).2
  | num c => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact Nat.le_refl _
  | arg o => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact le_pred_W (Call.word_lt cd o)
  | read a _ =>
    intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact le_pred_W (Call.word_lt cd _)
  | size => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | value => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | op1 o a _ => intro h hh; simp only [E.den]; exact hi1_sound o _ h hh
  | op2 o a b iha ihb => intro h hh; simp only [E.den]; exact hi2_sound o _ _ _ _ h iha ihb hh
  | ite c x y _ ihx ihy =>
    intro h hh
    simp only [E.hi] at hh
    simp only [E.den]
    cases hx : x.hi B with
    | none => rw [hx] at hh; simp only [reduceCtorEq] at hh
    | some p =>
      cases hy : y.hi B with
      | none => rw [hx, hy] at hh; simp only [reduceCtorEq] at hh
      | some q =>
        rw [hx, hy] at hh
        have := Option.some.inj hh; subst this
        unfold choose
        split
        · exact Nat.le_trans (ihy q hy) (Nat.le_max_right _ _)
        · exact Nat.le_trans (ihx p hx) (Nat.le_max_left _ _)
  | _ => intro h hh; simp only [E.hi, reduceCtorEq] at hh

theorem bput_inv {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) (ho : Option Nat) (v : Nat)
    (hv : ∀ h, ho = some h → v ≤ h) : Inv (bput B d ho) (d + 1) (ctx.put (d + 1) d v) := by
  cases ho with
  | none => exact hi.ext (Ext.put d ctx v (Nat.le_refl _)) (Nat.le_succ _)
  | some h0 =>
    intro n h hn
    by_cases hnd : n = d
    · subst hnd
      have hn' : (B.put (n + 1) n h0).get n = some h := hn
      rw [Trie.get_put_same h0 _ _ _ (Nat.lt_succ_self _)] at hn'
      have := Option.some.inj hn'; subst this
      refine ⟨Nat.lt_succ_self _, ?_⟩
      unfold val; rw [Trie.get_put_same v _ _ _ (Nat.lt_succ_self _)]
      exact hv _ rfl
    · have hn' : (B.put (d + 1) d h0).get n = some h := hn
      rw [Trie.get_put_other h0 _ _ _ _ hnd] at hn'
      refine ⟨Nat.lt_succ_of_lt (hi n h hn').1, ?_⟩
      unfold val; rw [Trie.get_put_other v _ _ _ _ hnd]
      exact (hi n h hn').2

theorem lets_out (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (t : Prog) : ∀ (es : List E) (ctx : Trie Nat) (d : Nat),
    (lets es t).out μ cd F ctx d r = t.out μ cd F (binds μ cd es ctx d r) (d + es.length) r
  | [], _, _ => rfl
  | e :: es, ctx, d => by
      simp only [lets, Prog.out, binds, List.length_cons]
      rw [lets_out μ cd F r t es, show d + 1 + es.length = d + (es.length + 1) by omega]

theorem binds_ext (μ : Nat) (cd : Call) (r : Nat) {d0 : Nat} : ∀ (es : List E) (ctx : Trie Nat) (d : Nat), d0 ≤ d →
    Ext d0 ctx (binds μ cd es ctx d r)
  | [], ctx, _, _ => Ext.refl _ ctx
  | _ :: es, ctx, d, hd =>
    (Ext.put d0 ctx _ hd).trans (binds_ext μ cd r es _ (d + 1) (Nat.le_succ_of_le hd)) (Nat.le_refl _)

theorem binds_inv (μ : Nat) (cd : Call) (r : Nat) : ∀ (es : List E) (B : Trie Nat) (d : Nat) (ctx : Trie Nat),
    Inv B d ctx → Inv (bindsB es B d) (d + es.length) (binds μ cd es ctx d r)
  | [], _, _, _, hi => hi
  | e :: es, B, d, ctx, hi => by
      rw [show d + (e :: es).length = d + 1 + es.length by simp only [List.length_cons]; omega]
      exact binds_inv μ cd r es _ (d + 1) _ (bput_inv hi _ _ (hi_sound μ cd r hi e))

theorem zipIte_length (t : E) : ∀ (xs ys : List E) (m : Nat), xs.length = m → ys.length = m →
    (zipIte t xs ys).length = m
  | [], [], _, h, _ => h
  | [], _ :: _, _, h, h' => by rw [← h] at h'; cases h'
  | _ :: _, [], _, h, h' => by rw [← h'] at h; cases h
  | x :: xs, y :: ys, m, h, h' => by
      cases m with
      | zero => cases h
      | succ m =>
        simp only [zipIte, List.length_cons]
        rw [zipIte_length t xs ys m (Nat.succ.inj h) (Nat.succ.inj h')]

/-- What is chosen of what two sides give, each an atom: what the side the test takes gives. -/
theorem binds_zipIte (μ : Nat) (cd : Call) (r t : Nat) : ∀ (xs ys : List E) (ctx : Trie Nat) (d : Nat), t < d →
    xs.all (E.atom d) = true → ys.all (E.atom d) = true → xs.length = ys.length →
    binds μ cd (zipIte (.var t) xs ys) ctx d r =
      puts ctx d (if val ctx t = 0 then denOuts μ cd ys ctx r else denOuts μ cd xs ctx r)
  | [], [], ctx, d, _, _, _, _ => by simp only [zipIte, binds, denOuts, ite_self]; rfl
  | [], _ :: _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | x :: xs, y :: ys, ctx, d, ht, hx, hy, hl => by
      simp only [List.all_cons, Bool.and_eq_true] at hx hy
      have hx' := List.all_eq_true.mpr fun e he => atom_mono (Nat.le_succ d) e (List.all_eq_true.mp hx.2 e he)
      have hy' := List.all_eq_true.mpr fun e he => atom_mono (Nat.le_succ d) e (List.all_eq_true.mp hy.2 e he)
      have hext := Ext.put d ctx (d' := d) ((E.ite (.var t) x y).den μ cd ctx r) (Nat.le_refl _)
      simp only [zipIte, binds]
      rw [binds_zipIte μ cd r t xs ys _ (d + 1) (Nat.lt_succ_of_lt ht) hx' hy' (Nat.succ.inj hl),
        hext.val ht, denOuts_ext μ cd r hext xs hx.2, denOuts_ext μ cd r hext ys hy.2]
      have hv : (E.ite (.var t) x y).den μ cd ctx r =
          if val ctx t = 0 then y.den μ cd ctx r else x.den μ cd ctx r := by
        simp only [E.den, choose]; rfl
      rw [hv]
      by_cases h0 : val ctx t = 0
      · rw [if_pos h0, if_pos h0, if_pos h0]; rfl
      · rw [if_neg h0, if_neg h0, if_neg h0]; rfl

theorem isZero_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (b : E), b.isZero = true → b.den μ cd ctx r = 0
  | .num c, h => by simp only [E.den]; exact Nat.eq_of_beq_eq_true h

/-- An OR of two words is zero exactly where both are. -/
theorem lor_zero (x y : Nat) : Nat.lor x y = 0 ↔ x = 0 ∧ y = 0 := by
  show x ||| y = 0 ↔ _
  exact Nat.or_eq_zero_iff

theorem wiszero_zero (x : Nat) : wiszero x = 0 ↔ x ≠ 0 := by
  unfold wiszero
  split <;> simp [*]

/-- A test's word is zero exactly where it does not hold, and the other where it does. -/
theorem word_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (c : Cnd),
    (c.word.den μ cd ctx r = 0 ↔ ¬ c.holds μ cd ctx r) ∧ (c.nword.den μ cd ctx r = 0 ↔ c.holds μ cd ctx r)
  | .lt a b => by
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wlt, wiszero]
      constructor <;> split <;> simp [*]
  | .le a b => by
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wlt, wiszero]
      constructor <;> split <;> simp [*] <;> omega
  | .eq a b => by
      cases hz : b.isZero with
      | true =>
        simp only [Cnd.word, Cnd.nword, Cnd.holds, hz, cond_true, E.den, un, wiszero, isZero_den μ cd ctx r b hz]
        constructor <;> try split <;> simp [*]
        all_goals trivial
      | false =>
        simp only [Cnd.word, Cnd.nword, Cnd.holds, hz, cond_false, E.den, bin, un, weq, wiszero]
        constructor <;> split <;> simp [*]
  | .not c => by
      have ih := word_den μ cd ctx r c
      simp only [Cnd.word, Cnd.nword, Cnd.holds]
      exact ⟨ih.2.trans Decidable.not_not.symm, ih.1⟩
  | .or a b => by
      have ha := word_den μ cd ctx r a
      have hb := word_den μ cd ctx r b
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wor]
      have hz := lor_zero (a.word.den μ cd ctx r) (b.word.den μ cd ctx r)
      have none : Nat.lor (a.word.den μ cd ctx r) (b.word.den μ cd ctx r) = 0 ↔
          ¬ (a.holds μ cd ctx r ∨ b.holds μ cd ctx r) :=
        hz.trans ⟨fun h hab => hab.elim (ha.1.mp h.1) (hb.1.mp h.2),
          fun h => ⟨ha.1.mpr fun x => h (.inl x), hb.1.mpr fun x => h (.inr x)⟩⟩
      refine ⟨none, (wiszero_zero _).trans ⟨fun h0 => ?_, fun h h0 => none.mp h0 h⟩⟩
      by_cases hA : a.holds μ cd ctx r
      · exact .inl hA
      · by_cases hB : b.holds μ cd ctx r
        · exact .inr hB
        · exact (h0 (hz.mpr ⟨ha.1.mpr hA, hb.1.mpr hB⟩)).elim
  | .and a b => by
      have ha := word_den μ cd ctx r a
      have hb := word_den μ cd ctx r b
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wor]
      have hz := lor_zero (a.nword.den μ cd ctx r) (b.nword.den μ cd ctx r)
      have both : Nat.lor (a.nword.den μ cd ctx r) (b.nword.den μ cd ctx r) = 0 ↔
          a.holds μ cd ctx r ∧ b.holds μ cd ctx r :=
        hz.trans ⟨fun h => ⟨ha.2.mp h.1, hb.2.mp h.2⟩, fun h => ⟨ha.2.mpr h.1, hb.2.mpr h.2⟩⟩
      exact ⟨(wiszero_zero _).trans ⟨fun h0 h => h0 (both.mpr h), fun h h0 => h (both.mp h0)⟩, both⟩

theorem fails_sound (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (c : Cnd) (st : Bool) (s g : E),
    c.fails = some (st, s, g) → ¬ c.holds μ cd ctx r →
    (st = true → s.den μ cd ctx r < g.den μ cd ctx r) ∧ s.den μ cd ctx r ≤ g.den μ cd ctx r
  | .lt a b, st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      exact ⟨fun h => Bool.noConfusion h, Nat.le_of_not_lt hn⟩
  | .le a b, st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      exact ⟨fun _ => Nat.lt_of_not_le hn, Nat.le_of_lt (Nat.lt_of_not_le hn)⟩
  | .eq _ _, _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.lt a b), st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      have : a.den μ cd ctx r < b.den μ cd ctx r := Decidable.not_not.mp hn
      exact ⟨fun _ => this, Nat.le_of_lt this⟩
  | .not (.le a b), st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      have : a.den μ cd ctx r ≤ b.den μ cd ctx r := Decidable.not_not.mp hn
      exact ⟨fun h => Bool.noConfusion h, this⟩
  | .not (.eq _ _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.not _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.or _ _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.and _ _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .or _ _, _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .and _ _, _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf

theorem lower_inv (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) :
    ∀ (s : E) (ho : Option Nat), (∀ h, ho = some h → s.den μ cd ctx r ≤ h) → Inv (lower B d s ho) d ctx
  | .var k, some new, hs => by
      simp only [lower]
      by_cases hk : k < d
      · simp only [hk, decide_true, cond_true]
        intro n h hn
        by_cases hnk : n = k
        · subst hnk
          rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self _)] at hn
          have := Option.some.inj hn; subst this
          refine ⟨hk, ?_⟩
          have hle := hs new rfl
          rw [evar_den] at hle
          cases hb : B.get n with
          | none => exact hle
          | some o => exact Nat.le_min.mpr ⟨(hi n o hb).2, hle⟩
        · rw [Trie.get_put_other _ _ _ _ _ hnk] at hn
          exact hi n h hn
      · simp only [hk, decide_false, cond_false]
        exact hi
  | .var _, none, _ => hi
  | .arg _, _, _ => hi
  | .num _, _, _ => hi
  | .op1 _ _, _, _ => hi
  | .op2 _ _ _, _, _ => hi
  | .op3 _ _ _ _, _, _ => hi
  | .fadd _ _ _ _, _, _ => hi
  | .fmul _ _ _ _, _, _ => hi
  | .fneg _ _, _, _ => hi
  | .felt _, _, _ => hi
  | .pick _, _, _ => hi
  | .ite _ _ _, _, _ => hi
  | .read _, _, _ => hi
  | .size, _, _ => hi
  | .value, _, _ => hi
  | .turns, _, _ => hi
  | .hash1 _, _, _ => hi
  | .hash2 _ _, _, _ => hi
  | .hashOf _ _, _, _ => hi
  | .more _ _, _, _ => hi
  | .last, _, _ => hi

theorem learnB_inv (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx)
    (c : Cnd) (hn : ¬ c.holds μ cd ctx r) : Inv (learnB c B d) d ctx := by
  unfold learnB
  cases hf : c.fails with
  | none => exact hi
  | some q =>
    obtain ⟨st, s, g⟩ := q
    have hs := fails_sound μ cd ctx r c st s g hf hn
    refine lower_inv μ cd r hi s _ fun h hh => ?_
    cases hg : g.hi B with
    | none => rw [hg] at hh; simp only [reduceCtorEq] at hh
    | some b =>
      rw [hg] at hh
      have := Option.some.inj hh; subst this
      have hgb := hi_sound μ cd r hi g b hg
      cases st with
      | false => exact Nat.le_trans hs.2 hgb
      | true => exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (hs.1 rfl) hgb)

theorem learnF_ok (μ : Nat) (cd : Call) (r : Nat) {fs : List (E × E)} {d : Nat} {ctx : Trie Nat}
    (hf : FactsOk μ cd r fs d ctx) (c : Cnd) (hn : ¬ c.holds μ cd ctx r) : FactsOk μ cd r (learnF c fs d) d ctx := by
  unfold learnF
  cases hc : c.fails with
  | none => exact hf
  | some q =>
    obtain ⟨st, s, g⟩ := q
    have hs := fails_sound μ cd ctx r c st s g hc hn
    show FactsOk μ cd r (cond (s.atom d && g.atom d) ((s, g) :: fs) fs) d ctx
    cases ha : (s.atom d && g.atom d) with
    | false => exact hf
    | true =>
      simp only [Bool.and_eq_true] at ha
      intro s' g' hm
      simp only [cond_true, List.mem_cons, Prod.mk.injEq] at hm
      cases hm with
      | inl h => obtain ⟨h1, h2⟩ := h; subst h1 h2; exact ⟨ha.1, ha.2, hs.2⟩
      | inr h => exact hf s' g' h

theorem same_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (s b : E), s.same b = true →
    s.den μ cd ctx r = b.den μ cd ctx r
  | .var n, .var k, h => by have := Nat.eq_of_beq_eq_true h; subst this; rfl
  | .num n, .num k, h => by have := Nat.eq_of_beq_eq_true h; subst this; rfl
  | .arg n, .arg k, h => by have := Nat.eq_of_beq_eq_true h; subst this; rfl
  | .turns, .turns, _ => rfl

theorem knows_sound (μ : Nat) (cd : Call) (r : Nat) {d : Nat} {ctx : Trie Nat} (b a : E) :
    ∀ (fs : List (E × E)), FactsOk μ cd r fs d ctx → knows fs b a = true → b.den μ cd ctx r ≤ a.den μ cd ctx r
  | [], _, h => Bool.noConfusion h
  | (s, g) :: fs, hf, h => by
      simp only [knows, Bool.or_eq_true, Bool.and_eq_true] at h
      cases h with
      | inl h =>
        rw [← same_den μ cd ctx r s b h.1, ← same_den μ cd ctx r g a h.2]
        exact (hf s g (List.mem_cons_self ..)).2.2
      | inr h => exact knows_sound μ cd r b a fs (fun s' g' hm => hf s' g' (List.mem_cons_of_mem _ hm)) h

theorem wsub_exact {a b : Nat} (ha : a < W) (hb : b ≤ a) : wsub a b = a - b := by
  unfold wsub
  rw [show 2 ^ 256 + a - b = 2 ^ 256 + (a - b) from Nat.add_sub_assoc hb _, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)

/-- Nat's operation is what its words compute, and does not pass its bound. -/
theorem natE_den (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {fs : List (E × E)} {d : Nat} {ctx : Trie Nat}
    (hi : Inv B d ctx) (hf : FactsOk μ cd r fs d ctx) (o : NOp) (x : Bool) (a b : E)
    (hok : natOk o x a b B fs = true) :
    (natE o x a b).den μ cd ctx r = o.den (a.den μ cd ctx r) (b.den μ cd ctx r)
      ∧ o.den (a.den μ cd ctx r) (b.den μ cd ctx r) ≤ natHi o a b B := by
  have sa := hi_sound μ cd r hi a
  have sb := hi_sound μ cd r hi b
  unfold natOk at hok
  unfold natHi
  cases o with
  | add =>
    cases ha : a.hi B with
    | none => rw [ha] at hok; exact Bool.noConfusion hok
    | some p =>
      cases hb : b.hi B with
      | none => rw [ha, hb] at hok; exact Bool.noConfusion hok
      | some q =>
        rw [ha, hb] at hok
        have hlt : p + q < W := of_decide_eq_true hok
        have hle : a.den μ cd ctx r + b.den μ cd ctx r ≤ p + q := Nat.add_le_add (sa p ha) (sb q hb)
        refine ⟨?_, hle⟩
        simp only [natE, E.den, bin, wadd, NOp.den]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)
  | mul =>
    cases ha : a.hi B with
    | none => rw [ha] at hok; exact Bool.noConfusion hok
    | some p =>
      cases hb : b.hi B with
      | none => rw [ha, hb] at hok; exact Bool.noConfusion hok
      | some q =>
        rw [ha, hb] at hok
        have hlt : p * q < W := of_decide_eq_true hok
        have hle : a.den μ cd ctx r * b.den μ cd ctx r ≤ p * q := Nat.mul_le_mul (sa p ha) (sb q hb)
        refine ⟨?_, hle⟩
        simp only [natE, E.den, bin, wmul, NOp.den]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)
  | sub =>
    cases ha : a.hi B with
    | none => rw [ha] at hok; exact Bool.noConfusion hok
    | some p =>
      rw [ha] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hok
      have haW : a.den μ cd ctx r < W := Nat.lt_of_le_of_lt (sa p ha) hok.1
      refine ⟨?_, Nat.le_trans (Nat.sub_le _ _) (sa p ha)⟩
      cases x with
      | true =>
        have hk : knows fs b a = true := by
          cases hok.2 with
          | inl h => exact Bool.noConfusion h
          | inr h => exact h
        simp only [natE, E.den, bin, NOp.den]
        exact wsub_exact haW (knows_sound μ cd r b a fs hf hk)
      | false =>
        simp only [natE, E.den, bin, NOp.den, choose, wlt]
        by_cases hlt : a.den μ cd ctx r < b.den μ cd ctx r
        · simp only [hlt, if_true]
          rw [if_neg (by decide)]
          exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)).symm
        · simp only [hlt, if_false, if_true]
          exact wsub_exact haW (Nat.le_of_not_lt hlt)

theorem guard_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r d : Nat) (yes : Bool) (q : E) :
    (guard (.var d) yes q).den μ cd ctx r =
      if val ctx d = 0 then cond yes 1 (q.den μ cd ctx r) else cond yes (q.den μ cd ctx r) 1 := by
  have hv : ∀ x y : E, (E.ite (.var d) x y).den μ cd ctx r =
      if val ctx d = 0 then y.den μ cd ctx r else x.den μ cd ctx r := fun x y => by
    simp only [E.den, choose]; rfl
  cases yes with
  | true =>
    show (E.ite (.var d) q (.num 1)).den μ cd ctx r = _
    rw [hv]; simp only [E.den, cond_true]
  | false =>
    show (E.ite (.var d) (.num 1) q).den μ cd ctx r = _
    rw [hv]; simp only [E.den, cond_false]

theorem flat_ext (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) : ∀ (ctx : Trie Nat) (d : Nat),
    Ext d ctx (p.flat μ cd F ctx d r) := by
  induction p with
  | ret outs => intro ctx d; exact Ext.refl d ctx
  | let_ a b ih => intro ctx d; exact (Ext.put d ctx _ (Nat.le_refl _)).trans (ih _ (d + 1)) (Nat.le_succ _)
  | nat o x a b rest ih =>
    intro ctx d; exact (Ext.put d ctx _ (Nat.le_refl _)).trans (ih _ (d + 1)) (Nat.le_succ _)
  | req c data b ih => intro ctx d; exact ih ctx d
  | need c data b ih => intro ctx d; exact ih ctx d
  | join c a b m rest iha ihb ihr =>
    intro ctx d
    simp only [Dp.flat]
    have h0 := Ext.put d ctx (c.word.den μ cd ctx r) (Nat.le_refl d)
    have ha := iha (ctx.put (d + 1) d (c.word.den μ cd ctx r)) (d + 1)
    have hb := ihb (a.flat μ cd F (ctx.put (d + 1) d (c.word.den μ cd ctx r)) (d + 1) r) (d + 1 + a.width)
    have hz := binds_ext μ cd r (d0 := d + 1 + a.width + b.width) (zipIte (.var d) a.outs b.outs)
      (b.flat μ cd F (a.flat μ cd F (ctx.put (d + 1) d (c.word.den μ cd ctx r)) (d + 1) r) (d + 1 + a.width) r)
      (d + 1 + a.width + b.width) (Nat.le_refl _)
    have hr := ihr (binds μ cd (zipIte (.var d) a.outs b.outs)
      (b.flat μ cd F (a.flat μ cd F (ctx.put (d + 1) d (c.word.den μ cd ctx r)) (d + 1) r) (d + 1 + a.width) r)
      (d + 1 + a.width + b.width) r) (d + 1 + a.width + b.width + m)
    exact ((((h0.trans ha (Nat.le_succ _)).trans hb (by omega)).trans hz (by omega)).trans hr (by omega))
  | loop count init ws cw cr body rest ih =>
    intro ctx d; exact (Ext.puts d ctx _ (Nat.le_refl _)).trans (ih _ _) (Nat.le_add_right _ _)
  | forl count init ws cw cr body rest _ ih =>
    intro ctx d; exact (Ext.puts d ctx _ (Nat.le_refl _)).trans (ih _ _) (Nat.le_add_right _ _)
  | fore count init ws cw cr codes body rest _ ih =>
    intro ctx d; exact (Ext.puts d ctx _ (Nat.le_refl _)).trans (ih _ _) (Nat.le_add_right _ _)
  | call idx args m rest ih =>
    intro ctx d; exact (Ext.puts d ctx _ (Nat.le_refl _)).trans (ih _ _) (Nat.le_add_right _ _)

/-- A side's bounds hold of the variables after its bindings. -/
theorem flat_good (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat), p.fits false B fs d = true → Inv B d ctx →
      FactsOk μ cd r fs d ctx → Inv (p.bnd B d) (d + p.width) (p.flat μ cd F ctx d r) := by
  induction p with
  | ret outs => intro B fs d ctx _ hi _; exact hi
  | let_ a b ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [show d + (1 + b.width) = d + 1 + b.width by omega]
    exact ih _ fs (d + 1) _ hfit (bput_inv hi _ _ (hi_sound μ cd r hi a))
      (hf.ext (Ext.put d ctx _ (Nat.le_refl _)) (Nat.le_succ _))
  | nat o x a b rest ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [show d + (1 + rest.width) = d + 1 + rest.width by omega]
    exact ih _ fs (d + 1) _ hfit.2
      (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
      (hf.ext (Ext.put d ctx _ (Nat.le_refl _)) (Nat.le_succ _))
  | req c data b ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, cond_false] at hfit
    exact ih B fs d ctx hfit hi hf
  | need c data b ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, cond_false] at hfit
    exact ih B fs d ctx hfit hi hf
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, _⟩, fb⟩, lb⟩, _⟩, fr⟩ := hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    have x0 := Ext.put d ctx (c.word.den μ cd ctx r) (Nat.le_refl d)
    have i0 := bput_inv hi _ _ (hi_sound μ cd r hi c.word)
    have f0 := hf.ext x0 (Nat.le_succ d)
    have ia := iha _ fs (d + 1) _ fa i0 f0
    have fa' := f0.ext (flat_ext μ cd F r a _ (d + 1)) (Nat.le_add_right _ a.width)
    have ib := ihb _ fs _ _ fb ia fa'
    have fb' := fa'.ext (flat_ext μ cd F r b _ (d + 1 + a.width)) (Nat.le_add_right _ b.width)
    have iz := binds_inv μ cd r (zipIte (.var d) a.outs b.outs) _ _ _ ib
    rw [zipIte_length _ _ _ m (Nat.eq_of_beq_eq_true la) (Nat.eq_of_beq_eq_true lb)] at iz
    have fz := fb'.ext (binds_ext μ cd r (zipIte (.var d) a.outs b.outs) _ _ (Nat.le_refl _)) (Nat.le_add_right _ m)
    have := ihr _ fs _ _ fr iz fz
    rw [show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
    exact this
  | loop count init ws cw cr body rest ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [← Nat.add_assoc]
    exact ih B fs _ _ hfit (hi.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
      (hf.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
  | forl count init ws cw cr body rest _ ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [← Nat.add_assoc]
    exact ih B fs _ _ hfit.2 (hi.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
      (hf.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
  | fore count init ws cw cr codes body rest _ ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [show d + (init.length + 1 + rest.width) = d + (init.length + 1) + rest.width by omega]
    exact ih B fs _ _ hfit.2 (hi.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
      (hf.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
  | call idx args m rest ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [← Nat.add_assoc]
    exact ih B fs _ _ hfit (hi.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))
      (hf.ext (Ext.puts d ctx _ (Nat.le_refl _)) (Nat.le_add_right _ _))

/-! The variables at a join: with the test bound, after the first side,
after the second, and with what is chosen bound. -/

abbrev jc0 (μ : Nat) (cd : Call) (c : Cnd) (ctx : Trie Nat) (d r : Nat) : Trie Nat :=
  ctx.put (d + 1) d (c.word.den μ cd ctx r)

abbrev jea (μ : Nat) (cd : Call) (F : Fns) (c : Cnd) (a : Dp) (ctx : Trie Nat) (d r : Nat) : Trie Nat :=
  a.flat μ cd F (jc0 μ cd c ctx d r) (d + 1) r

abbrev jeb (μ : Nat) (cd : Call) (F : Fns) (c : Cnd) (a b : Dp) (ctx : Trie Nat) (d r : Nat) : Trie Nat :=
  b.flat μ cd F (jea μ cd F c a ctx d r) (d + 1 + a.width) r

abbrev jez (μ : Nat) (cd : Call) (F : Fns) (c : Cnd) (a b : Dp) (ctx : Trie Nat) (d r : Nat) : Trie Nat :=
  binds μ cd (zipIte (.var d) a.outs b.outs) (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width) r

/-- The bounds at a join's rest: what `Dp.fits` and `Dp.bnd` hand it. -/
abbrev jBz (c : Cnd) (a b : Dp) (B : Trie Nat) (d : Nat) : Trie Nat :=
  bindsB (zipIte (.var d) a.outs b.outs) (b.bnd (a.bnd (bput B d (c.word.hi B)) (d + 1)) (d + 1 + a.width))
    (d + 1 + a.width + b.width)

theorem join_good (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (c : Cnd) (a b : Dp) (m : Nat) {B : Trie Nat}
    {fs : List (E × E)} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) (hf : FactsOk μ cd r fs d ctx)
    (fa : a.fits false (bput B d (c.word.hi B)) fs (d + 1) = true) (la : a.outs.length = m)
    (fb : b.fits false (a.bnd (bput B d (c.word.hi B)) (d + 1)) fs (d + 1 + a.width) = true)
    (lb : b.outs.length = m) :
    (Inv (bput B d (c.word.hi B)) (d + 1) (jc0 μ cd c ctx d r) ∧ FactsOk μ cd r fs (d + 1) (jc0 μ cd c ctx d r))
    ∧ (Inv (a.bnd (bput B d (c.word.hi B)) (d + 1)) (d + 1 + a.width) (jea μ cd F c a ctx d r)
      ∧ FactsOk μ cd r fs (d + 1 + a.width) (jea μ cd F c a ctx d r))
    ∧ FactsOk μ cd r fs (d + 1 + a.width + b.width) (jeb μ cd F c a b ctx d r)
    ∧ Inv (jBz c a b B d) (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r)
    ∧ FactsOk μ cd r fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) := by
  have x0 := Ext.put d ctx (c.word.den μ cd ctx r) (Nat.le_refl d)
  have i0 := bput_inv hi _ _ (hi_sound μ cd r hi c.word)
  have f0 := hf.ext x0 (Nat.le_succ d)
  have ia := flat_good μ cd F r a _ fs (d + 1) _ fa i0 f0
  have fa' := f0.ext (flat_ext μ cd F r a _ (d + 1)) (Nat.le_add_right _ a.width)
  have ib := flat_good μ cd F r b _ fs _ _ fb ia fa'
  have fb' := fa'.ext (flat_ext μ cd F r b _ (d + 1 + a.width)) (Nat.le_add_right _ b.width)
  have iz := binds_inv μ cd r (zipIte (.var d) a.outs b.outs) _ _ _ ib
  rw [zipIte_length _ _ _ m la lb] at iz
  have fz := fb'.ext (binds_ext μ cd r (zipIte (.var d) a.outs b.outs) _ _ (Nat.le_refl _)) (Nat.le_add_right _ m)
  exact ⟨⟨i0, f0⟩, ⟨ia, fa'⟩, fb', iz, fz⟩

/-- What is chosen at a join is what the side the test takes gives. -/
theorem join_chosen (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (c : Cnd) (a b : Dp) (ctx : Trie Nat) (d : Nat)
    (aa : a.outs.all (E.atom (d + 1 + a.width)) = true) (ab : b.outs.all (E.atom (d + 1 + a.width + b.width)) = true)
    (hl : a.outs.length = b.outs.length) :
    val (jeb μ cd F c a b ctx d r) d = c.word.den μ cd ctx r ∧
    jez μ cd F c a b ctx d r = puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
      (if c.word.den μ cd ctx r = 0 then denOuts μ cd b.outs (jeb μ cd F c a b ctx d r) r
       else denOuts μ cd a.outs (jea μ cd F c a ctx d r) r) := by
  have xa := flat_ext μ cd F r a (jc0 μ cd c ctx d r) (d + 1)
  have xb := flat_ext μ cd F r b (jea μ cd F c a ctx d r) (d + 1 + a.width)
  have hv : val (jeb μ cd F c a b ctx d r) d = c.word.den μ cd ctx r := by
    rw [(xa.trans xb (Nat.le_add_right _ _)).val (Nat.lt_succ_self d)]
    unfold val jc0
    rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self d)]
  refine ⟨hv, ?_⟩
  have aa' := List.all_eq_true.mpr fun e he =>
    atom_mono (Nat.le_add_right _ b.width) e (List.all_eq_true.mp aa e he)
  unfold jez
  rw [binds_zipIte μ cd r d a.outs b.outs _ _ (by omega) aa' ab hl, hv, denOuts_ext μ cd r xb a.outs aa]

/-! The requirements after a `for` that may break or raise. -/

/-- Under a test that does not take them they ask nothing. -/
theorem posts_off (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (g : E → E) (d : Nat) (t : Prog) (ctx : Trie Nat) (D : Nat)
    (hoff : ∀ q, (g q).den μ cd ctx r = 1) : ∀ (l : List (List Nat)) (j : Nat),
      (posts g d l j t).out μ cd F ctx D r = t.out μ cd F ctx D r
  | [], _ => rfl
  | data :: l, j => by
      simp only [posts, Prog.out]
      rw [hoff]
      show (if (1 : Nat) = 0 then _ else _) = _
      rw [if_neg (by decide)]
      exact posts_off μ cd F r g d t ctx D hoff l (j + 1)

/-- The word of one: zero exactly where the flag is its code. -/
theorem post_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r d c : Nat) :
    (E.op1 .iszero (.op2 .eq (.var d) (.num c))).den μ cd ctx r = if val ctx d = c then 0 else 1 := by
  have h2 : (E.op1 .iszero (.op2 .eq (.var d) (.num c))).den μ cd ctx r = wiszero (weq (val ctx d) c) := by
    simp only [E.den, un, bin]; rfl
  rw [h2]; unfold wiszero weq
  by_cases h : val ctx d = c
  · rw [if_pos h, if_pos h, if_neg (by decide)]
  · rw [if_neg h, if_neg h, if_pos rfl]

/-- A flag below every code left passes them all. -/
theorem posts_pass (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (g : E → E) (d : Nat) (t : Prog) (ctx : Trie Nat) (D : Nat)
    (hon : ∀ q, (g q).den μ cd ctx r = q.den μ cd ctx r) : ∀ (l : List (List Nat)) (j : Nat), val ctx d < j + 2 →
      (posts g d l j t).out μ cd F ctx D r = t.out μ cd F ctx D r
  | [], _, _ => rfl
  | data :: l, j, hv => by
      have hne : ¬ val ctx d = j + 2 := by omega
      simp only [posts, Prog.out]
      rw [hon, post_den, if_neg hne]
      show (if (1 : Nat) = 0 then _ else _) = _
      rw [if_neg (by decide)]
      exact posts_pass μ cd F r g d t ctx D hon l (j + 1) (by omega)

/-- A flag that is an error's code raises that error. -/
theorem posts_hit (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (g : E → E) (d : Nat) (t : Prog) (ctx : Trie Nat) (D : Nat)
    (hon : ∀ q, (g q).den μ cd ctx r = q.den μ cd ctx r) : ∀ (l : List (List Nat)) (j : Nat) (e : List Nat),
      idxOf e l < l.length → val ctx d = idxOf e l + j + 2 → (posts g d l j t).out μ cd F ctx D r = .reverts e
  | [], _, _, h, _ => by simp only [List.length_nil, Nat.not_lt_zero] at h
  | data :: l, j, e, hi, hv => by
      simp only [posts, Prog.out]
      rw [hon, post_den]
      cases hb : (data == e) with
      | true =>
        have hde : data = e := eq_of_beq hb
        simp only [idxOf, hb, cond_true, Nat.zero_add] at hv
        rw [if_pos hv, hde]
        show (if (0 : Nat) = 0 then _ else _) = _
        rw [if_pos rfl]
      | false =>
        simp only [idxOf, hb, cond_false, List.length_cons] at hi hv
        have hne : ¬ val ctx d = j + 2 := by omega
        rw [if_neg hne]
        show (if (1 : Nat) = 0 then _ else _) = _
        rw [if_neg (by decide)]
        exact posts_hit μ cd F r g d t ctx D hon l (j + 1) e (by omega) (by omega)

/-- OFF. Under a test that does not take it, a side's requirements ask
    nothing: its items are its bindings. -/
theorem items_off (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (g : E → E) (tail : Prog),
      p.fits false B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (∀ ctx' q, Ext d ctx ctx' → (g q).den μ cd ctx' r = 1) →
      (p.items g d tail).out μ cd F ctx d r = tail.out μ cd F (p.flat μ cd F ctx d r) (d + p.width) r := by
  induction p with
  | ret outs => intro B fs d ctx g tail _ _ _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.put d ctx (a.den μ cd ctx r) (Nat.le_refl d)
    rw [ih _ fs (d + 1) _ g tail hfit (bput_inv hi _ _ (hi_sound μ cd r hi a)) (hf.ext x (Nat.le_succ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_succ _))),
      show d + (1 + b.width) = d + 1 + b.width by omega]
  | nat o x a b rest ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [hn.1]
    have x := Ext.put d ctx (o.den (a.den μ cd ctx r) (b.den μ cd ctx r)) (Nat.le_refl d)
    rw [ih _ fs (d + 1) _ g tail hfit.2
      (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
      (hf.ext x (Nat.le_succ _)) (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_succ _))),
      show d + (1 + rest.width) = d + 1 + rest.width by omega]
  | req c data b ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits, cond_false] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [hoff ctx _ (Ext.refl d ctx)]
    show (if (1 : Nat) = 0 then _ else _) = _
    rw [if_neg (by decide)]
    exact ih B fs d ctx g tail hfit hi hf hoff
  | need c data b ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits, cond_false] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [hoff ctx _ (Ext.refl d ctx)]
    show (if (1 : Nat) = 0 then _ else _) = _
    rw [if_neg (by decide)]
    exact ih B fs d ctx g tail hfit hi hf hoff
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, _⟩, fb⟩, lb⟩, _⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨⟨i0, f0⟩, ⟨ia, fa'⟩, _, iz, fz⟩ := join_good μ cd F r c a b m hi hf fa la fb lb
    have x0 : Ext d ctx (jc0 μ cd c ctx d r) := Ext.put d ctx _ (Nat.le_refl d)
    have xa : Ext d ctx (jea μ cd F c a ctx d r) := x0.trans (flat_ext μ cd F r a _ (d + 1)) (Nat.le_succ _)
    have xb : Ext d ctx (jeb μ cd F c a b ctx d r) := xa.trans (flat_ext μ cd F r b _ _) (by omega)
    have xz : Ext d ctx (jez μ cd F c a b ctx d r) := xb.trans (binds_ext μ cd r _ _ _ (Nat.le_refl _)) (by omega)
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ fa i0 f0
        (fun ctx' q hx => hoff ctx' _ (x0.trans hx (Nat.le_succ _))),
      ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) _ _ fb ia fa'
        (fun ctx' q hx => hoff ctx' _ (xa.trans hx (by omega))),
      lets_out, zipIte_length _ _ _ m la lb,
      ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) g tail fr iz fz
        (fun ctx' q hx => hoff ctx' q (xz.trans hx (by omega))),
      show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
  | loop count init ws cw cr body rest ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    rw [show d + (init.length + rest.width) = d + init.length + rest.width by omega]
    exact ih B fs _ _ g tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))
  | forl count init ws cw cr body rest _ ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => (body.bodyProg (init.length + cw.length + cr.length)).tupOf μ cd F init.length c
        (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    rw [show d + (init.length + rest.width) = d + init.length + rest.width by omega]
    exact ih B fs _ _ g tail hfit.2 (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))
  | fore count init ws cw cr codes body rest _ ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width, List.length_cons]
    have x := Ext.puts d ctx (foreTup μ cd F count init cw cr codes body ctx r) (Nat.le_refl d)
    rw [show d + (init.length + 1 + rest.width) = d + (init.length + 1) + rest.width by omega]
    show (posts g d codes 0 (rest.items g (d + (init.length + 1)) tail)).out μ cd F
      (puts ctx d (foreTup μ cd F count init cw cr codes body ctx r)) (d + (init.length + 1)) r = _
    rw [posts_off μ cd F r g d _ _ _ (fun q => hoff _ q x) codes 0]
    exact ih B fs _ _ g tail hfit.2 (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))
  | call idx args m rest ih =>
    intro B fs d ctx g tail hfit hi hf hoff
    simp only [Dp.fits] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    rw [show d + (m + rest.width) = d + m + rest.width by omega]
    exact ih B fs _ _ g tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))

theorem lets_tupOf (μ : Nat) (cd : Call) (F : Fns) (k r : Nat) (t : Prog) :
    ∀ (es : List E) (ctx : Trie Nat) (d : Nat),
      (lets es t).tupOf μ cd F k ctx d r = t.tupOf μ cd F k (binds μ cd es ctx d r) (d + es.length) r
  | [], _, _ => rfl
  | e :: es, ctx, d => by
      simp only [lets, Prog.tupOf, binds, List.length_cons]
      rw [lets_tupOf μ cd F k r t es, show d + 1 + es.length = d + (es.length + 1) by omega]

/-- A turn's items leave the variables the body's bindings do. -/
theorem plain_tup (μ : Nat) (cd : Call) (F : Fns) (k r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (g : E → E) (tail : Prog),
      p.plain = true → p.fits false B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (p.items g d tail).tupOf μ cd F k ctx d r = tail.tupOf μ cd F k (p.flat μ cd F ctx d r) (d + p.width) r := by
  induction p with
  | ret outs => intro B fs d ctx g tail _ _ _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx g tail hp hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    rw [ih _ fs (d + 1) _ g tail hp hfit (bput_inv hi _ _ (hi_sound μ cd r hi a))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + b.width) = d + 1 + b.width by omega]
  | nat o x a b rest ih =>
    intro B fs d ctx g tail hp hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.plain] at hp
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    rw [hn.1, ih _ fs (d + 1) _ g tail hp hfit.2
        (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + rest.width) = d + 1 + rest.width by omega]
  | req c data b _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | need c data b _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx g tail hp hfit hi hf
    simp only [Dp.plain, Bool.and_eq_true] at hp
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, _⟩, fb⟩, lb⟩, _⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨⟨i0, f0⟩, ⟨ia, fa'⟩, _, iz, fz⟩ := join_good μ cd F r c a b m hi hf fa la fb lb
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ hp.1.1 fa i0 f0,
      ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) _ _ hp.1.2 fb ia fa',
      lets_tupOf, zipIte_length _ _ _ m la lb,
      ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) g tail hp.2 fr iz fz,
      show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | fore count init ws cw cr codes body rest _ _ =>
    intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | call idx args m rest ih =>
    intro B fs d ctx g tail hp hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    rw [ih B fs _ _ g tail hp hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _)),
      show d + (m + rest.width) = d + m + rest.width by omega]

/-- A turn does what follows it, of what it gives and the variables its
    bindings leave: it raises nothing. -/
theorem plain_run (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (α : Type)
      (K : List E → Trie Nat → Except (List Nat) α),
      p.plain = true → p.fits false B fs d = true →
      p.run μ cd F ctx d r α K = K p.outs (p.flat μ cd F ctx d r) := by
  induction p with
  | ret outs => intro B fs d ctx α K _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx α K hp hfit
    simp only [Dp.fits] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.run, Dp.outs, Dp.flat]
    exact ih _ fs _ _ α K hp hfit
  | nat o x a b rest ih =>
    intro B fs d ctx α K hp hfit
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.run, Dp.outs, Dp.flat]
    exact ih _ fs _ _ α K hp hfit.2
  | req c data b _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | need c data b _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx α K hp hfit
    simp only [Dp.plain, Bool.and_eq_true] at hp
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, aa⟩, fb⟩, lb⟩, ab⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨_, hz⟩ := join_chosen μ cd F r c a b ctx d aa ab (la.trans lb.symm)
    have hrest := ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) α K hp.2 fr
    simp only [Dp.run, Dp.outs, Dp.flat]
    by_cases hc : c.holds μ cd ctx r
    · have hw : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      rw [if_neg hw] at hz
      rw [if_pos hc, iha _ fs (d + 1) (jc0 μ cd c ctx d r) α _ hp.1.1 fa]
      show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
        (denOuts μ cd a.outs (jea μ cd F c a ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
      rw [← hz]
      exact hrest
    · have hw : c.word.den μ cd ctx r = 0 := (word_den μ cd ctx r c).1.mpr hc
      rw [if_pos hw] at hz
      rw [if_neg hc, ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) α _ hp.1.2 fb]
      show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
        (denOuts μ cd b.outs (jeb μ cd F c a b ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
      rw [← hz]
      exact hrest
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | fore count init ws cw cr codes body rest _ _ =>
    intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | call idx args m rest ih =>
    intro B fs d ctx α K hp hfit
    simp only [Dp.fits] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.run, Dp.outs, Dp.flat]
    exact ih B fs _ _ α K hp hfit

/-! ### A turn of a `for` -/

/-- What a turn leaves: the next state, from the state and the turns left. -/
def Dp.turn (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (k D : Nat) (κ : List Nat) : Nat → Tup k → Tup k :=
  fun t s => denTup μ cd k body.outs (body.flat μ cd F (puts .nil 0 (untup k s ++ κ)) D t) t

theorem val_puts_nil (vs : List Nat) (i : Nat) (h : i < vs.length) : val (puts .nil 0 vs) i = nth vs i := by
  unfold val
  rw [get_puts, if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]

theorem findAtom_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) (c : E) (tl : List Nat) :
    ∀ (cw : List E) (j0 j : Nat), findAtom c cw j0 = some j →
      j0 ≤ j ∧ j - j0 < cw.length ∧ nth (denOuts μ cd cw ctx r ++ tl) (j - j0) = c.den μ cd ctx r
  | [], _, _, h => by simp only [findAtom, reduceCtorEq] at h
  | e :: es, j0, j, h => by
      cases hs : e.same c with
      | true =>
        simp only [findAtom, hs, cond_true] at h
        have := Option.some.inj h; subst this
        refine ⟨Nat.le_refl _, by simp only [Nat.sub_self, List.length_cons]; omega, ?_⟩
        rw [Nat.sub_self]
        show e.den μ cd ctx r = _
        exact same_den μ cd ctx r e c hs
      | false =>
        simp only [findAtom, hs, cond_false] at h
        have ⟨h1, h2, h3⟩ := findAtom_den μ cd ctx r c tl es (j0 + 1) j h
        refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
        rw [show j - j0 = (j - (j0 + 1)) + 1 by omega]
        show nth (e.den μ cd ctx r :: (denOuts μ cd es ctx r ++ tl)) (j - (j0 + 1) + 1) = _
        exact h3

theorem denOuts_len (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (es : List E),
    (denOuts μ cd es ctx r).length = es.length
  | [] => rfl
  | _ :: es => by simp only [denOuts, List.length_cons, denOuts_len μ cd ctx r es]

/-- In a turn's variables the bounds hold, and the turns left do not pass
    the count, where the body takes the count from outside. -/
theorem turn_good (μ : Nat) (cd : Call) (count : E) (cw cr : List E) (k : Nat) (s : Tup k) {B : Trie Nat} {d : Nat}
    {ctx : Trie Nat} (r t : Nat) (hi : Inv B d ctx) (ht : t ≤ count.den μ cd ctx r) :
    Inv (forB count cw B k) (k + cw.length + cr.length)
        (puts .nil 0 (untup k s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) ∧
      FactsOk μ cd t (forF count cw k) (k + cw.length + cr.length)
        (puts .nil 0 (untup k s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) := by
  cases hfa : findAtom count cw 0 with
  | none =>
    simp only [forB, forF, hfa]
    exact ⟨fun _ _ hn => (by cases hn), fun _ _ hm => (by cases hm)⟩
  | some j =>
    simp only [forB, forF, hfa]
    have ⟨_, hj, hden⟩ := findAtom_den μ cd ctx r count (denOuts μ cd cr ctx r) cw 0 j hfa
    rw [Nat.sub_zero] at hj hden
    have hv : val (puts .nil 0 (untup k s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) (k + j) =
        count.den μ cd ctx r := by
      rw [val_puts_nil _ _ (by
        simp only [List.length_append, untup_length, denOuts_len]; omega)]
      have := nth_append_right (untup k s) (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r) j
      rw [untup_length] at this
      rw [this, hden]
    have hF : FactsOk μ cd t [(E.turns, E.var (k + j))] (k + cw.length + cr.length)
        (puts .nil 0 (untup k s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) := by
      intro s' g' hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨h1, h2⟩ := hm; subst h1 h2
      refine ⟨rfl, by simp only [E.atom, decide_eq_true_eq]; omega, ?_⟩
      rw [evar_den, hv]
      simp only [E.den]
      exact ht
    refine ⟨?_, hF⟩
    cases hp : count.hi B with
    | none =>
      show Inv Trie.nil _ _
      exact fun _ _ hn => by cases hn
    | some p =>
      show Inv ((Trie.nil : Trie Nat).put (k + j + 1) (k + j) p) _ _
      intro n' h hn
      by_cases hnj : n' = k + j
      · subst hnj
        have hn' : ((Trie.nil : Trie Nat).put (k + j + 1) (k + j) p).get (k + j) = some h := hn
        rw [Trie.get_put_same p _ _ _ (Nat.lt_succ_self _)] at hn'
        have := Option.some.inj hn'; subst this
        refine ⟨by omega, ?_⟩
        rw [hv]
        exact hi_sound μ cd r hi count _ hp
      · have hn' : ((Trie.nil : Trie Nat).put (k + j + 1) (k + j) p).get n' = some h := hn
        rw [Trie.get_put_other p _ _ _ _ hnj] at hn'
        cases hn'

/-- The turns of `loopExc` are told no more than the count. -/
theorem loopExc_min {ε σ : Type} (g : Nat → σ → Except ε (ForInStep σ)) (n : Nat) :
    ∀ (k : Nat) (s : σ), k ≤ n → loopExc (fun t s => g (min t n) s) k s = loopExc g k s
  | 0, _, _ => rfl
  | k + 1, s, h => by
      simp only [loopExc, Nat.min_eq_left h]
      cases g (k + 1) s with
      | error e => rfl
      | ok st =>
        cases st with
        | done s' => rfl
        | yield s' => exact loopExc_min g n k s' (Nat.le_of_succ_le h)

/-- A body that always goes on runs every turn: `iterate` of what it leaves. -/
theorem loopExc_yield {ε σ : Type} (f : Nat → σ → Except ε (ForInStep σ)) (g : Nat → σ → σ)
    (h : ∀ t s, f t s = .ok (.yield (g t s))) : ∀ (n : Nat) (s : σ), loopExc f n s = .ok (iterate n s g)
  | 0, _ => rfl
  | n + 1, s => by
      rw [loopExc, h]
      exact loopExc_yield f g h n _

theorem iterate_cong {σ : Type} (g h : Nat → σ → σ) (n : Nat) (hgh : ∀ t s, t ≤ n → g t s = h t s) :
    ∀ (k : Nat) (s : σ), k ≤ n → iterate k s g = iterate k s h
  | 0, _, _ => rfl
  | k + 1, s, hk => by
      show iterate k (g (k + 1) s) g = iterate k (h (k + 1) s) h
      rw [hgh (k + 1) s hk]
      exact iterate_cong g h n hgh k _ (Nat.le_of_succ_le hk)

/-- FOR. The turns of a `for` end in the state the loop of its body's
    `Prog` ends in. -/
theorem for_turns (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (count : E) (init cw cr : List E) {B : Trie Nat}
    {d : Nat} (ctx : Trie Nat) (r : Nat) (hi : Inv B d ctx) (hp : body.plain = true)
    (hfit : body.fits false (forB count cw B init.length) (forF count cw init.length)
      (init.length + cw.length + cr.length) = true) :
    ∃ s : Tup init.length,
      loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
            (init.length + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => .ok (.yield (denTup μ cd init.length outs c (min t (count.den μ cd ctx r)))))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r) = .ok s ∧
      untup init.length s = loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
        (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
        (fun c t => (body.bodyProg (init.length + cw.length + cr.length)).tupOf μ cd F init.length c
          (init.length + cw.length + cr.length) t) := by
  refine ⟨iterate (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
    (body.turn μ cd F init.length (init.length + cw.length + cr.length)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)), ?_, ?_⟩
  · have h1 : (fun t s =>
          body.run μ cd F (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
            (init.length + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => .ok (.yield (denTup μ cd init.length outs c (min t (count.den μ cd ctx r))))) =
        fun t s => (.ok (.yield (body.turn μ cd F init.length (init.length + cw.length + cr.length)
          (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r) (min t (count.den μ cd ctx r)) s)) :
            Except (List Nat) (ForInStep (Tup init.length))) :=
      funext fun t => funext fun s => plain_run μ cd F (min t (count.den μ cd ctx r)) body _ _ _ _ _ _ hp hfit
    rw [h1]
    exact (loopExc_min (fun t s => (.ok (.yield (body.turn μ cd F init.length (init.length + cw.length + cr.length)
        (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r) t s)) : Except (List Nat) (ForInStep (Tup init.length))))
      _ _ _ (Nat.le_refl _)).trans (loopExc_yield _ _ (fun _ _ => rfl) _ _)
  · unfold loopTup
    exact congrArg (untup init.length) (iterate_cong _ _ (count.den μ cd ctx r) (fun t s ht => by
      obtain ⟨hI, hF⟩ := turn_good μ cd count cw cr init.length s r t hi ht
      show denTup μ cd init.length body.outs (body.flat μ cd F
          (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
          (init.length + cw.length + cr.length) t) t =
        (body.items (fun q => q) (init.length + cw.length + cr.length) (.ret body.outs)).tupOf μ cd F init.length
          (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
          (init.length + cw.length + cr.length) t
      rw [plain_tup μ cd F init.length t body _ _ _ _ (fun q => q) _ hp hfit hI hF]
      rfl) _ _ (Nat.le_refl _))

/-! ### A `for` that may break or raise -/

/-- A tuple with a word before it, and the two parts of one. -/
def Tup.cons : (k : Nat) → Nat → Tup k → Tup (k + 1)
  | 0, a, _ => a
  | _ + 1, a, s => (a, s)

def Tup.head : (k : Nat) → Tup (k + 1) → Nat
  | 0, a => a
  | _ + 1, s => s.1

def Tup.tail : (k : Nat) → Tup (k + 1) → Tup k
  | 0, _ => ()
  | _ + 1, s => s.2

theorem untup_cons : ∀ (k a : Nat) (s : Tup k), untup (k + 1) (Tup.cons k a s) = a :: untup k s
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem cons_eta : ∀ (k : Nat) (x : Tup (k + 1)), Tup.cons k (Tup.head k x) (Tup.tail k x) = x
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem head_cons : ∀ (k a : Nat) (s : Tup k), Tup.head k (Tup.cons k a s) = a
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem tail_cons : ∀ (k a : Nat) (s : Tup k), Tup.tail k (Tup.cons k a s) = s
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem tup_cons : ∀ (k a : Nat) (l : List Nat), tup (k + 1) (a :: l) = Tup.cons k a (tup k l)
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem tup_untup : ∀ (k : Nat) (s : Tup k), tup k (untup k s) = s
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, s => by
      show (s.1, tup (k + 1) (untup (k + 1) s.2)) = s
      rw [tup_untup (k + 1) s.2]
      rfl

theorem varsFrom_length : ∀ (n i : Nat), (varsFrom i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp only [varsFrom, List.length_cons, varsFrom_length n (i + 1)]

/-- A choice of each pair is one list or the other. -/
theorem denOuts_zipIte (μ : Nat) (cd : Call) (r : Nat) (ctx : Trie Nat) (t : E) : ∀ (xs ys : List E),
    xs.length = ys.length →
    denOuts μ cd (zipIte t xs ys) ctx r =
      if t.den μ cd ctx r = 0 then denOuts μ cd ys ctx r else denOuts μ cd xs ctx r
  | [], [], _ => by simp only [zipIte, denOuts, ite_self]
  | [], _ :: _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], h => by simp only [List.length_nil, List.length_cons] at h; omega
  | x :: xs, y :: ys, h => by
      have ih := denOuts_zipIte μ cd r ctx t xs ys (by simp only [List.length_cons] at h; omega)
      simp only [zipIte, denOuts, ih, E.den, choose]
      by_cases hz : t.den μ cd ctx r = 0
      · simp only [if_pos hz]
      · simp only [if_neg hz]

theorem denOuts_vars (μ : Nat) (cd : Call) (r : Nat) (ctx : Trie Nat) : ∀ (l : List Nat) (i : Nat),
    (∀ j, j < l.length → val ctx (i + j) = nth l j) → denOuts μ cd (varsFrom i l.length) ctx r = l
  | [], _, _ => rfl
  | v :: l, i, h => by
      simp only [List.length_cons, varsFrom, denOuts]
      rw [evar_den, denOuts_vars μ cd r ctx l (i + 1) (fun j hj => by
        have := h (j + 1) (by simp only [List.length_cons]; omega)
        rw [show i + 1 + j = i + (j + 1) by omega]; exact this)]
      have := h 0 (by simp only [List.length_cons]; omega)
      rw [Nat.add_zero] at this; rw [this]; rfl

/-- An expression of variables below `lim` is the same wherever they are. -/
theorem under_ext (μ : Nat) (cd : Call) {lim : Nat} {ctx ctx' : Trie Nat} (r : Nat) (hx : Ext lim ctx ctx') :
    ∀ (e : E), e.under lim = true →
      e.den μ cd ctx' r = e.den μ cd ctx r ∧ e.dens μ cd ctx' r = e.dens μ cd ctx r := by
  intro e
  induction e with
  | var n =>
    intro h
    simp only [E.under, Nat.blt_eq] at h
    exact ⟨by rw [evar_den, evar_den, hx.val h], by simp only [E.dens]⟩
  | _ => intro h; simp_all [E.under, E.den, E.dens]

/-- A state whose turns leave it as it is, is what the loop ends in. -/
theorem iterate_frozen {τ : Type} (G : Nat → τ → τ) (x : τ) (h : ∀ t, G t x = x) : ∀ (n : Nat), iterate n x G = x
  | 0 => rfl
  | n + 1 => by
      show iterate n (G (n + 1) x) G = x
      rw [h]; exact iterate_frozen G x h n

/-- FLAG. A loop that may break or raise, as one that runs every turn on a
    flag and its state: where the flag is set a turn changes nothing, and
    where it is not, the turn sets it as the first ended. -/
theorem loopExc_flag {ε σ τ : Type} (f : Nat → σ → Except ε (ForInStep σ)) (G : Nat → τ → τ)
    (mk : Nat → σ → τ) (fl : τ → Nat) (st : τ → σ) (code : ε → Nat) (P : ε → Prop)
    (hfl : ∀ a s, fl (mk a s) = a) (hst : ∀ a s, st (mk a s) = s) (hmk : ∀ x, mk (fl x) (st x) = x)
    (hstop : ∀ t a s, a ≠ 0 → G t (mk a s) = mk a s)
    (he : ∀ t s e, f t s = .error e → fl (G t (mk 0 s)) = code e ∧ code e ≠ 0 ∧ P e)
    (hy : ∀ t s s', f t s = .ok (.yield s') → G t (mk 0 s) = mk 0 s')
    (hd : ∀ t s s', f t s = .ok (.done s') → G t (mk 0 s) = mk 1 s') :
    ∀ (n : Nat) (s : σ),
      (∀ e, loopExc f n s = .error e → fl (iterate n (mk 0 s) G) = code e ∧ P e) ∧
      (∀ s', loopExc f n s = .ok s' → fl (iterate n (mk 0 s) G) ≤ 1 ∧ st (iterate n (mk 0 s) G) = s')
  | 0, s => by
      refine ⟨fun e h => ?_, fun s' h => ?_⟩
      · simp only [loopExc, reduceCtorEq] at h
      · simp only [loopExc, Except.ok.injEq] at h
        subst h
        show fl (mk 0 s) ≤ 1 ∧ st (mk 0 s) = s
        rw [hfl, hst]; exact ⟨Nat.zero_le _, rfl⟩
  | n + 1, s => by
      show (∀ e, loopExc f (n + 1) s = .error e → fl (iterate n (G (n + 1) (mk 0 s)) G) = code e ∧ P e) ∧
        (∀ s', loopExc f (n + 1) s = .ok s' →
          fl (iterate n (G (n + 1) (mk 0 s)) G) ≤ 1 ∧ st (iterate n (G (n + 1) (mk 0 s)) G) = s')
      cases hf : f (n + 1) s with
      | error e =>
        have ⟨h1, h2, h3⟩ := he _ _ _ hf
        have hfz : iterate n (G (n + 1) (mk 0 s)) G = G (n + 1) (mk 0 s) :=
          iterate_frozen G _ (fun t => by
            rw [← hmk (G (n + 1) (mk 0 s))]; exact hstop t _ _ (by rw [h1]; exact h2)) n
        rw [hfz]
        refine ⟨fun e' h => ?_, fun s' h => ?_⟩
        · simp only [loopExc, hf, Except.error.injEq] at h
          subst h; exact ⟨h1, h3⟩
        · simp only [loopExc, hf, reduceCtorEq] at h
      | ok stp =>
        cases stp with
        | done s1 =>
          have hfz : iterate n (mk 1 s1) G = mk 1 s1 := iterate_frozen G _ (fun t => hstop t 1 s1 (by decide)) n
          rw [hd _ _ _ hf, hfz]
          refine ⟨fun e' h => ?_, fun s' h => ?_⟩
          · simp only [loopExc, hf, reduceCtorEq] at h
          · simp only [loopExc, hf, Except.ok.injEq] at h
            subst h
            rw [hfl, hst]; exact ⟨Nat.le_refl _, rfl⟩
        | yield s1 =>
          rw [hy _ _ _ hf]
          have ih := loopExc_flag f G mk fl st code P hfl hst hmk hstop he hy hd n s1
          refine ⟨fun e' h => ih.1 e' ?_, fun s' h => ih.2 s' ?_⟩
          · simp only [loopExc, hf] at h; exact h
          · simp only [loopExc, hf] at h; exact h

/-- The first error a turn raises, in the order its requirements are asked. -/
def Dp.err (μ : Nat) (cd : Call) : Dp → Fns → Trie Nat → Nat → Nat → Option (List Nat)
  | .let_ a b, F, ctx, d, r => b.err μ cd F (ctx.put (d + 1) d (a.den μ cd ctx r)) (d + 1) r
  | .nat o _ a b rest, F, ctx, d, r =>
    rest.err μ cd F (ctx.put (d + 1) d (o.den (a.den μ cd ctx r) (b.den μ cd ctx r))) (d + 1) r
  | .req c data b, F, ctx, d, r => if c.holds μ cd ctx r then some data else b.err μ cd F ctx d r
  | .need c data b, F, ctx, d, r => if c.holds μ cd ctx r then b.err μ cd F ctx d r else some data
  | .join c a b m rest, F, ctx, d, r =>
    match (if c.holds μ cd ctx r then a.err μ cd F (jc0 μ cd c ctx d r) (d + 1) r
        else b.err μ cd F (jea μ cd F c a ctx d r) (d + 1 + a.width) r) with
    | some e => some e
    | none => rest.err μ cd F (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m) r
  | .call idx args m rest, F, ctx, d, r => rest.err μ cd F (puts ctx d (F idx (denOuts μ cd args ctx r))) (d + m) r
  | _, _, _, _, _ => none

/-- A turn raises its first error, and where it has none gives what
    follows it what its bindings leave. -/
theorem scoped_run (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (α : Type)
      (K : List E → Trie Nat → Except (List Nat) α),
      p.scoped d = true → p.fits false B fs d = true →
      p.run μ cd F ctx d r α K =
        match p.err μ cd F ctx d r with
        | some e => .error e
        | none => K p.outs (p.flat μ cd F ctx d r) := by
  induction p with
  | ret outs => intro B fs d ctx α K _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    exact ih _ fs _ _ α K hs hfit
  | nat o x a b rest ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    exact ih _ fs _ _ α K hs hfit.2
  | req c data b ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits, cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · simp only [if_pos hc]
    · simp only [if_neg hc]; exact ih B fs d ctx α K hs.2 hfit
  | need c data b ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits, cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · simp only [if_pos hc]; exact ih B fs d ctx α K hs.2 hfit
    · simp only [if_neg hc]
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, aa⟩, fb⟩, lb⟩, ab⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨_, hz⟩ := join_chosen μ cd F r c a b ctx d aa ab (la.trans lb.symm)
    have hrest := ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) α K hs.2 fr
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · have hw : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      rw [if_neg hw] at hz
      simp only [if_pos hc]
      rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) α _ hs.1.1 fa]
      cases a.err μ cd F (jc0 μ cd c ctx d r) (d + 1) r with
      | some e => rfl
      | none =>
        show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd a.outs (jea μ cd F c a ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
        rw [← hz]
        exact hrest
    · have hw : c.word.den μ cd ctx r = 0 := (word_den μ cd ctx r c).1.mpr hc
      rw [if_pos hw] at hz
      simp only [if_neg hc]
      rw [ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) α _ hs.1.2 fb]
      cases b.err μ cd F (jea μ cd F c a ctx d r) (d + 1 + a.width) r with
      | some e => rfl
      | none =>
        show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd b.outs (jeb μ cd F c a b ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
        rw [← hz]
        exact hrest
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | fore count init ws cw cr codes body rest _ _ =>
    intro _ _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | call idx args m rest ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    exact ih B fs _ _ α K hs hfit

/-- An error a turn raises is among the loop's. -/
theorem err_coded (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (codes : List (List Nat)) (p : Dp) :
    ∀ (ctx : Trie Nat) (d : Nat) (e : List Nat), p.coded codes = true → p.err μ cd F ctx d r = some e →
      idxOf e codes < codes.length := by
  induction p with
  | ret outs => intro ctx d e _ h; simp only [Dp.err, reduceCtorEq] at h
  | let_ a b ih => intro ctx d e hc h; simp only [Dp.coded] at hc; simp only [Dp.err] at h; exact ih _ _ e hc h
  | nat o x a b rest ih =>
    intro ctx d e hc h; simp only [Dp.coded] at hc; simp only [Dp.err] at h; exact ih _ _ e hc h
  | req c data b ih =>
    intro ctx d e hc h
    simp only [Dp.coded, Bool.and_eq_true, Nat.blt_eq] at hc
    simp only [Dp.err] at h
    by_cases hh : c.holds μ cd ctx r
    · rw [if_pos hh] at h; have := Option.some.inj h; subst this; exact hc.1
    · rw [if_neg hh] at h; exact ih _ _ e hc.2 h
  | need c data b ih =>
    intro ctx d e hc h
    simp only [Dp.coded, Bool.and_eq_true, Nat.blt_eq] at hc
    simp only [Dp.err] at h
    by_cases hh : c.holds μ cd ctx r
    · rw [if_pos hh] at h; exact ih _ _ e hc.2 h
    · rw [if_neg hh] at h; have := Option.some.inj h; subst this; exact hc.1
  | join c a b m rest iha ihb ihr =>
    intro ctx d e hc h
    simp only [Dp.coded, Bool.and_eq_true] at hc
    simp only [Dp.err] at h
    by_cases hh : c.holds μ cd ctx r
    · simp only [if_pos hh] at h
      cases ha : a.err μ cd F (jc0 μ cd c ctx d r) (d + 1) r with
      | some e' => rw [ha] at h; have := Option.some.inj h; subst this; exact iha _ _ _ hc.1.1 ha
      | none => rw [ha] at h; exact ihr _ _ e hc.2 h
    · simp only [if_neg hh] at h
      cases hb : b.err μ cd F (jea μ cd F c a ctx d r) (d + 1 + a.width) r with
      | some e' => rw [hb] at h; have := Option.some.inj h; subst this; exact ihb _ _ _ hc.1.2 hb
      | none => rw [hb] at h; exact ihr _ _ e hc.2 h
  | loop count init ws cw cr body rest _ => intro ctx d e _ h; simp only [Dp.err, reduceCtorEq] at h
  | forl count init ws cw cr body rest _ _ => intro ctx d e _ h; simp only [Dp.err, reduceCtorEq] at h
  | fore count init ws cw cr codes' body rest _ _ => intro ctx d e _ h; simp only [Dp.err, reduceCtorEq] at h
  | call idx args m rest ih =>
    intro ctx d e hc h; simp only [Dp.coded] at hc; simp only [Dp.err] at h; exact ih _ _ e hc h

/-- Under a test that does not take it a side sets no flag. -/
theorem evt_off (μ : Nat) (cd : Call) (r : Nat) (codes : List (List Nat)) (fin : Trie Nat) (p : Dp) :
    ∀ (g : E → E) (d : Nat) (z : E), (∀ q, (g q).den μ cd fin r = 1) →
      (p.evt codes g d z).den μ cd fin r = z.den μ cd fin r := by
  induction p with
  | ret outs => intro g d z _; rfl
  | let_ a b ih => intro g d z h; simp only [Dp.evt]; exact ih g _ z h
  | nat o x a b rest ih => intro g d z h; simp only [Dp.evt]; exact ih g _ z h
  | req c data b ih =>
    intro g d z h
    simp only [Dp.evt, E.den, h, choose]
    rw [if_neg (by decide)]; exact ih g d z h
  | need c data b ih =>
    intro g d z h
    simp only [Dp.evt, E.den, h, choose]
    rw [if_neg (by decide)]; exact ih g d z h
  | join c a b m rest iha ihb ihr =>
    intro g d z h
    simp only [Dp.evt]
    rw [iha _ _ _ (fun q => h _), ihb _ _ _ (fun q => h _)]
    exact ihr g _ z h
  | loop count init ws cw cr body rest _ => intro g d z _; rfl
  | forl count init ws cw cr body rest _ _ => intro g d z _; rfl
  | fore count init ws cw cr codes' body rest _ _ => intro g d z _; rfl
  | call idx args m rest ih => intro g d z h; simp only [Dp.evt]; exact ih g _ z h

/-- The flag a turn sets is the code of its first error, and `z` where it
    has none: read where every binding of the turn is made. -/
theorem evt_den (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (codes : List (List Nat)) (fin : Trie Nat) (p : Dp) :
    ∀ (g : E → E) (d : Nat) (ctx : Trie Nat) (z : E), p.scoped d = true →
      Ext (d + p.width) (p.flat μ cd F ctx d r) fin → (∀ q, (g q).den μ cd fin r = q.den μ cd fin r) →
      (p.evt codes g d z).den μ cd fin r =
        match p.err μ cd F ctx d r with
        | some e => idxOf e codes + 2
        | none => z.den μ cd fin r := by
  induction p with
  | ret outs => intro g d ctx z _ _ _; rfl
  | let_ a b ih =>
    intro g d ctx z hs hx hg
    simp only [Dp.scoped] at hs
    simp only [Dp.flat, Dp.width] at hx
    simp only [Dp.evt, Dp.err]
    exact ih g (d + 1) _ z hs (by rw [show d + 1 + b.width = d + (1 + b.width) by omega]; exact hx) hg
  | nat o x a b rest ih =>
    intro g d ctx z hs hx hg
    simp only [Dp.scoped] at hs
    simp only [Dp.flat, Dp.width] at hx
    simp only [Dp.evt, Dp.err]
    exact ih g (d + 1) _ z hs (by rw [show d + 1 + rest.width = d + (1 + rest.width) by omega]; exact hx) hg
  | req c data b ih =>
    intro g d ctx z hs hx hg
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.flat, Dp.width] at hx
    have hxc : Ext d ctx fin := (flat_ext μ cd F r b ctx d).trans hx (Nat.le_add_right _ _)
    have hden : (g c.nword).den μ cd fin r = c.nword.den μ cd ctx r := by
      rw [hg, (under_ext μ cd r hxc c.nword hs.1).1]
    simp only [Dp.evt, Dp.err, E.den]
    rw [hden]
    by_cases hc : c.holds μ cd ctx r
    · rw [if_pos hc, (word_den μ cd ctx r c).2.mpr hc]; rfl
    · rw [if_neg hc]
      have hnz : c.nword.den μ cd ctx r ≠ 0 := fun h => hc ((word_den μ cd ctx r c).2.mp h)
      unfold choose; rw [if_neg hnz]
      exact ih g d ctx z hs.2 hx hg
  | need c data b ih =>
    intro g d ctx z hs hx hg
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.flat, Dp.width] at hx
    have hxc : Ext d ctx fin := (flat_ext μ cd F r b ctx d).trans hx (Nat.le_add_right _ _)
    have hden : (g c.word).den μ cd fin r = c.word.den μ cd ctx r := by
      rw [hg, (under_ext μ cd r hxc c.word hs.1).1]
    simp only [Dp.evt, Dp.err, E.den]
    rw [hden]
    by_cases hc : c.holds μ cd ctx r
    · rw [if_pos hc]
      have hnz : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      unfold choose; rw [if_neg hnz]
      exact ih g d ctx z hs.2 hx hg
    · rw [if_neg hc, (word_den μ cd ctx r c).1.mpr hc]; rfl
  | join c a b m rest iha ihb ihr =>
    intro g d ctx z hs hx hg
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.flat, Dp.width] at hx
    have xa := flat_ext μ cd F r a (jc0 μ cd c ctx d r) (d + 1)
    have xb := flat_ext μ cd F r b (jea μ cd F c a ctx d r) (d + 1 + a.width)
    have xz : Ext (d + 1 + a.width + b.width) (jeb μ cd F c a b ctx d r) (jez μ cd F c a b ctx d r) :=
      binds_ext μ cd r _ _ _ (Nat.le_refl _)
    have xr := flat_ext μ cd F r rest (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m)
    have hx' : Ext (d + 1 + a.width + b.width + m + rest.width)
        (rest.flat μ cd F (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m) r) fin := by
      rw [show d + 1 + a.width + b.width + m + rest.width = d + (1 + a.width + b.width + m + rest.width) by omega]
      exact hx
    have xbf : Ext (d + 1 + a.width + b.width) (jeb μ cd F c a b ctx d r) fin :=
      (xz.trans xr (by omega)).trans hx' (by omega)
    have xaf : Ext (d + 1 + a.width) (jea μ cd F c a ctx d r) fin := xb.trans xbf (by omega)
    have x0f : Ext (d + 1) (jc0 μ cd c ctx d r) fin := xa.trans xaf (by omega)
    have hv : val fin d = c.word.den μ cd ctx r := by
      rw [x0f.val (Nat.lt_succ_self d)]
      unfold val jc0
      rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self d)]
    have hr := ihr g _ (jez μ cd F c a b ctx d r) z hs.2 hx' hg
    simp only [Dp.evt, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · have hw : val fin d ≠ 0 := by rw [hv]; exact fun h => (word_den μ cd ctx r c).1.mp h hc
      have hoffb := evt_off μ cd r codes fin b (fun q => g (guard (.var d) false q)) (d + 1 + a.width)
        (rest.evt codes g (d + 1 + a.width + b.width + m) z) (fun q => by rw [hg, guard_den, if_neg hw]; rfl)
      rw [iha (fun q => g (guard (.var d) true q)) (d + 1) (jc0 μ cd c ctx d r) _ hs.1.1 xaf
        (fun q => by rw [hg, guard_den, if_neg hw]; rfl)]
      simp only [if_pos hc]
      cases a.err μ cd F (jc0 μ cd c ctx d r) (d + 1) r with
      | some e => rfl
      | none => rw [hoffb]; exact hr
    · have hw : val fin d = 0 := by rw [hv]; exact (word_den μ cd ctx r c).1.mpr hc
      rw [evt_off μ cd r codes fin a (fun q => g (guard (.var d) true q)) (d + 1) _
          (fun q => by rw [hg, guard_den, if_pos hw]; rfl),
        ihb (fun q => g (guard (.var d) false q)) (d + 1 + a.width) (jea μ cd F c a ctx d r) _ hs.1.2 xbf
          (fun q => by rw [hg, guard_den, if_pos hw]; rfl)]
      simp only [if_neg hc]
      cases b.err μ cd F (jea μ cd F c a ctx d r) (d + 1 + a.width) r with
      | some e => rfl
      | none => exact hr
  | loop count init ws cw cr body rest _ => intro _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | fore count init ws cw cr codes' body rest _ _ =>
    intro _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | call idx args m rest ih =>
    intro g d ctx z hs hx hg
    simp only [Dp.scoped] at hs
    simp only [Dp.flat, Dp.width] at hx
    simp only [Dp.evt, Dp.err]
    exact ih g (d + m) _ z hs (by rw [show d + m + rest.width = d + (m + rest.width) by omega]; exact hx) hg

/-- The kernel's turn leaves the variables the body's bindings do. -/
theorem pure_tup (μ : Nat) (cd : Call) (F : Fns) (k r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (tail : Prog),
      p.scoped d = true → p.fits false B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (p.pure d tail).tupOf μ cd F k ctx d r = tail.tupOf μ cd F k (p.flat μ cd F ctx d r) (d + p.width) r := by
  induction p with
  | ret outs => intro B fs d ctx tail _ _ _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.pure, Prog.tupOf, Dp.flat, Dp.width]
    rw [ih _ fs (d + 1) _ tail hs hfit (bput_inv hi _ _ (hi_sound μ cd r hi a))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + b.width) = d + 1 + b.width by omega]
  | nat o x a b rest ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.scoped] at hs
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.pure, Prog.tupOf, Dp.flat, Dp.width]
    rw [hn.1, ih _ fs (d + 1) _ tail hs hfit.2
        (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + rest.width) = d + 1 + rest.width by omega]
  | req c data b ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits, cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.pure, Dp.flat, Dp.width]
    exact ih B fs d ctx tail hs.2 hfit hi hf
  | need c data b ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits, cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.pure, Dp.flat, Dp.width]
    exact ih B fs d ctx tail hs.2 hfit hi hf
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, _⟩, fb⟩, lb⟩, _⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨⟨i0, f0⟩, ⟨ia, fa'⟩, _, iz, fz⟩ := join_good μ cd F r c a b m hi hf fa la fb lb
    simp only [Dp.pure, Prog.tupOf, Dp.flat, Dp.width]
    rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) _ hs.1.1 fa i0 f0,
      ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) _ hs.1.2 fb ia fa',
      lets_tupOf, zipIte_length _ _ _ m la lb,
      ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) tail hs.2 fr iz fz,
      show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | fore count init ws cw cr codes body rest _ _ =>
    intro _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | call idx args m rest ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.pure, Prog.tupOf, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    rw [ih B fs _ _ tail hs hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _)),
      show d + (m + rest.width) = d + m + rest.width by omega]

theorem denTup_cons (μ : Nat) (cd : Call) : ∀ (k : Nat) (e : E) (es : List E) (ctx : Trie Nat) (r : Nat),
    denTup μ cd (k + 1) (e :: es) ctx r = Tup.cons k (e.den μ cd ctx r) (denTup μ cd k es ctx r)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

/-- A turn of the kernel loop: the flag and the state after it, from those before. -/
def Dp.mturn (μ : Nat) (cd : Call) (F : Fns) (codes : List (List Nat)) (body : Dp) (k D : Nat) (κ : List Nat) :
    Nat → Tup (k + 1) → Tup (k + 1) :=
  fun t x => denTup μ cd (k + 1) (maskOuts codes body k D) (body.flat μ cd F (puts .nil 0 (untup (k + 1) x ++ κ)) D t) t

/-- A turn's first variables: the flag, then the state. -/
theorem val_turn (k a : Nat) (s : Tup k) (κ : List Nat) :
    val (puts .nil 0 (untup (k + 1) (Tup.cons k a s) ++ κ)) 0 = a ∧
    ∀ j, j < k → val (puts .nil 0 (untup (k + 1) (Tup.cons k a s) ++ κ)) (j + 1) = nth (untup k s) j := by
  rw [untup_cons]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [val_puts_nil _ _ (by simp only [List.cons_append, List.length_cons]; omega)]; rfl
  · rw [val_puts_nil _ _ (by
      simp only [List.cons_append, List.length_cons, List.length_append, untup_length]; omega)]
    show nth (untup k s ++ κ) j = _
    exact nth_append_left _ _ _ (by rw [untup_length]; exact hj)

/-- Where the flag is set, a turn leaves the flag and the state as they were. -/
theorem mturn_stop (μ : Nat) (cd : Call) (F : Fns) (codes : List (List Nat)) (body : Dp) (k D : Nat) (κ : List Nat)
    (hk : k + 1 ≤ D) (ho : body.outs.length = k + 1) (t a : Nat) (s : Tup k) :
    a ≠ 0 → body.mturn μ cd F codes k D κ t (Tup.cons k a s) = Tup.cons k a s := by
  have h0D : 0 < D := Nat.lt_of_lt_of_le (Nat.succ_pos k) hk
  have hjD : ∀ j, j < k → j + 1 < D := fun j hj => Nat.lt_of_lt_of_le (Nat.succ_lt_succ hj) hk
  cases hb : body.outs with
  | nil => rw [hb] at ho; exact absurd ho.symm (Nat.succ_ne_zero k)
  | cons m outs =>
    rw [hb] at ho
    have hol : outs.length = k := Nat.succ.inj ho
    intro ha
    have hv := val_turn k a s κ
    have hx := flat_ext μ cd F t body (puts .nil 0 (untup (k + 1) (Tup.cons k a s) ++ κ)) D
    have h0 : val (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k a s) ++ κ)) D t) 0 = a := by
      rw [hx.val h0D]; exact hv.1
    unfold Dp.mturn maskOuts
    rw [hb]
    show denTup μ cd (k + 1)
      (E.ite (.var 0) (.var 0) (body.evt codes (fun q => q) D m) :: zipIte (.var 0) (varsFrom 1 k) outs)
      (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k a s) ++ κ)) D t) t = Tup.cons k a s
    generalize body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k a s) ++ κ)) D t = fin at h0 hx ⊢
    have hvar : (E.var 0).den μ cd fin t = a := by rw [evar_den]; exact h0
    have hite : (E.ite (.var 0) (.var 0) (body.evt codes (fun q => q) D m)).den μ cd fin t = a := by
      simp only [E.den]
      show choose (val fin 0) (val fin 0) _ = a
      rw [h0]; unfold choose; rw [if_neg ha]
    have hvars : denOuts μ cd (varsFrom 1 k) fin t = untup k s := by
      have := denOuts_vars μ cd t fin (untup k s) 1 (fun j hj => by
        rw [untup_length] at hj
        rw [Nat.add_comm, hx.val (hjD j hj)]; exact hv.2 j hj)
      rw [untup_length] at this; exact this
    rw [denTup_cons, denTup_eq, denOuts_zipIte μ cd t fin (.var 0) _ _ (by rw [varsFrom_length, hol]), hvar,
      if_neg ha, hite, hvars, tup_untup]

/-- Where it is not, the flag is the code of the turn's first error, or
    what the body says of breaking, and the state what the body gives. -/
theorem mturn_go (μ : Nat) (cd : Call) (F : Fns) (codes : List (List Nat)) (body : Dp) (k D : Nat) (κ : List Nat)
    (hk : k + 1 ≤ D) (m : E) (outs : List E) (hb : body.outs = m :: outs) (hol : outs.length = k)
    (hs : body.scoped D = true) (t : Nat) (s : Tup k) :
    body.mturn μ cd F codes k D κ t (Tup.cons k 0 s) =
      Tup.cons k
        (match body.err μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t with
          | some e => idxOf e codes + 2
          | none => m.den μ cd (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t) t)
        (denTup μ cd k outs (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t) t) := by
  have hv := val_turn k 0 s κ
  have hx := flat_ext μ cd F t body (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D
  have h0 : val (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t) 0 = 0 := by
    rw [hx.val (by omega)]; exact hv.1
  have hev := evt_den μ cd F t codes (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t)
    body (fun q => q) D (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) m hs (Ext.refl _ _) (fun _ => rfl)
  unfold Dp.mturn maskOuts
  rw [hb]
  show denTup μ cd (k + 1)
    (E.ite (.var 0) (.var 0) (body.evt codes (fun q => q) D m) :: zipIte (.var 0) (varsFrom 1 k) outs)
    (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t) t = _
  rw [← hev]
  generalize body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t = fin at h0 ⊢
  have hvar : (E.var 0).den μ cd fin t = 0 := by rw [evar_den]; exact h0
  have hite : (E.ite (.var 0) (.var 0) (body.evt codes (fun q => q) D m)).den μ cd fin t =
      (body.evt codes (fun q => q) D m).den μ cd fin t := by
    simp only [E.den]
    show choose (val fin 0) (val fin 0) _ = _
    rw [h0]; rfl
  rw [denTup_cons, denTup_eq, denOuts_zipIte μ cd t fin (.var 0) _ _ (by rw [varsFrom_length, hol]), hvar,
    if_pos rfl, hite, ← denTup_eq]

/-- The function's turn raises the first error, and else ends as the body says. -/
theorem raw_turn (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (k D : Nat) (κ : List Nat) {B : Trie Nat}
    {fs : List (E × E)} (m : E) (outs : List E) (hb : body.outs = m :: outs) (hs : body.scoped D = true)
    (hfit : body.fits false B fs D = true) (t : Nat) (s : Tup k) :
    body.run μ cd F (puts .nil 0 (0 :: (untup k s ++ κ))) D t (ForInStep (Tup k)) (fun outs c => endOf μ cd k outs c t) =
      match body.err μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t with
      | some e => .error e
      | none => .ok (stepOf (m.den μ cd (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t) t)
          (denTup μ cd k outs (body.flat μ cd F (puts .nil 0 (untup (k + 1) (Tup.cons k 0 s) ++ κ)) D t) t)) := by
  rw [untup_cons, scoped_run μ cd F t body B fs D _ _ _ hs hfit, hb]
  rfl

/-- FORE. The turns of a `for` that may break or raise, and the kernel
    loop's: where the function's end, the loop's flag is 0 or 1 and its
    state is theirs; where they raise, the flag is the error's code. -/
theorem fore_turns (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (count : E) (init cw cr : List E)
    (codes : List (List Nat)) {B : Trie Nat} {d : Nat} (ctx : Trie Nat) (r : Nat) (hi : Inv B d ctx)
    (hs : body.scoped (init.length + 1 + cw.length + cr.length) = true) (hcod : body.coded codes = true)
    (hlen : body.outs.length = init.length + 1)
    (hfit : body.fits false (forB count cw B (init.length + 1)) (forF count cw (init.length + 1))
      (init.length + 1 + cw.length + cr.length) = true)
    (hmark : markOk (body.bnd (forB count cw B (init.length + 1)) (init.length + 1 + cw.length + cr.length))
      body.outs = true) :
    (∃ s : Tup init.length,
      loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (0 :: (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))))
            (init.length + 1 + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => endOf μ cd init.length outs c (min t (count.den μ cd ctx r)))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r) = .ok s ∧
      foreTup μ cd F count init cw cr codes body ctx r =
        nth (foreTup μ cd F count init cw cr codes body ctx r) 0 :: untup init.length s ∧
      nth (foreTup μ cd F count init cw cr codes body ctx r) 0 ≤ 1) ∨
    (∃ e : List Nat,
      loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (0 :: (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))))
            (init.length + 1 + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => endOf μ cd init.length outs c (min t (count.den μ cd ctx r)))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r) = .error e ∧
      idxOf e codes < codes.length ∧
      nth (foreTup μ cd F count init cw cr codes body ctx r) 0 = idxOf e codes + 2) := by
  have hgood : ∀ (x : Tup (init.length + 1)) (t : Nat), t ≤ count.den μ cd ctx r →
      Inv (forB count cw B (init.length + 1)) (init.length + 1 + cw.length + cr.length)
          (puts .nil 0 (untup (init.length + 1) x ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) ∧
        FactsOk μ cd t (forF count cw (init.length + 1)) (init.length + 1 + cw.length + cr.length)
          (puts .nil 0 (untup (init.length + 1) x ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) :=
    fun x t ht => turn_good μ cd count cw cr (init.length + 1) x r t hi ht
  have hft : foreTup μ cd F count init cw cr codes body ctx r =
      untup (init.length + 1) (iterate (count.den μ cd ctx r) (Tup.cons init.length 0 (denTup μ cd init.length init ctx r))
        fun t x => body.mturn μ cd F codes init.length (init.length + 1 + cw.length + cr.length)
          (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r) (min t (count.den μ cd ctx r)) x) := by
    unfold foreTup loopTup
    rw [denTup_cons]
    exact congrArg (untup (init.length + 1)) (iterate_cong _ _ (count.den μ cd ctx r) (fun t x ht => by
      obtain ⟨hI, hF⟩ := hgood x t ht
      show (body.pure (init.length + 1 + cw.length + cr.length)
          (.ret (maskOuts codes body init.length (init.length + 1 + cw.length + cr.length)))).tupOf μ cd F
        (init.length + 1) (puts .nil 0 (untup (init.length + 1) x ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
        (init.length + 1 + cw.length + cr.length) t = _
      rw [pure_tup μ cd F (init.length + 1) t body _ _ _ _ _ hs hfit hI hF, Nat.min_eq_left ht]
      rfl) _ _ (Nat.le_refl _))
  generalize hκ : denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r = κ at hgood hft ⊢
  generalize hn : count.den μ cd ctx r = n at hgood hft ⊢
  generalize denTup μ cd init.length init ctx r = s0 at hft ⊢
  have hk : init.length + 1 ≤ init.length + 1 + cw.length + cr.length := by omega
  cases hb : body.outs with
  | nil => rw [hb] at hlen; exact absurd hlen.symm (Nat.succ_ne_zero _)
  | cons m outs =>
    have hol : outs.length = init.length := by rw [hb] at hlen; simp only [List.length_cons] at hlen; omega
    have hmb : ∀ (x : Tup (init.length + 1)) (t : Nat), t ≤ n →
        m.den μ cd (body.flat μ cd F (puts .nil 0 (untup (init.length + 1) x ++ κ))
          (init.length + 1 + cw.length + cr.length) t) t ≤ 1 := fun x t ht => by
      rw [hb] at hmark
      simp only [markOk] at hmark
      cases hh : m.hi (body.bnd (forB count cw B (init.length + 1)) (init.length + 1 + cw.length + cr.length)) with
      | none => rw [hh] at hmark; simp only [Bool.false_eq_true] at hmark
      | some h =>
        rw [hh] at hmark
        have hle : h ≤ 1 := Nat.le_of_ble_eq_true hmark
        have hI := flat_good μ cd F t body _ _ _ _ hfit (hgood x t ht).1 (hgood x t ht).2
        exact Nat.le_trans (hi_sound μ cd t hI m h hh) hle
    have hraw := fun (t : Nat) (s : Tup init.length) =>
      raw_turn μ cd F body init.length (init.length + 1 + cw.length + cr.length) κ m outs hb hs hfit (min t n) s
    have hgo := fun (t : Nat) (s : Tup init.length) =>
      mturn_go μ cd F codes body init.length (init.length + 1 + cw.length + cr.length) κ hk m outs hb hol hs (min t n) s
    have hfl := loopExc_flag
      (fun t s => body.run μ cd F (puts .nil 0 (0 :: (untup init.length s ++ κ)))
        (init.length + 1 + cw.length + cr.length) (min t n) (ForInStep (Tup init.length))
        fun outs c => endOf μ cd init.length outs c (min t n))
      (fun t x => body.mturn μ cd F codes init.length (init.length + 1 + cw.length + cr.length) κ (min t n) x)
      (Tup.cons init.length) (Tup.head init.length) (Tup.tail init.length) (fun e => idxOf e codes + 2)
      (fun e => idxOf e codes < codes.length)
      (head_cons init.length) (tail_cons init.length) (cons_eta init.length)
      (fun t a s ha => mturn_stop μ cd F codes body init.length _ κ hk (by rw [hb, List.length_cons, hol]) (min t n) a s ha)
      (fun t s e hf => by
        have hr := hraw t s
        have hg := hgo t s
        rw [hr] at hf
        cases herr : body.err μ cd F (puts .nil 0 (untup (init.length + 1) (Tup.cons init.length 0 s) ++ κ))
            (init.length + 1 + cw.length + cr.length) (min t n) with
        | none => simp only [herr, reduceCtorEq] at hf
        | some e' =>
          simp only [herr, Except.error.injEq] at hf
          subst hf
          rw [hg, head_cons]
          simp only [herr]
          exact ⟨trivial, by omega, err_coded μ cd F (min t n) codes body _ _ _ hcod herr⟩)
      (fun t s s' hf => by
        have hr := hraw t s
        have hg := hgo t s
        have hm := hmb (Tup.cons init.length 0 s) (min t n) (Nat.min_le_right _ _)
        rw [hr] at hf
        cases herr : body.err μ cd F (puts .nil 0 (untup (init.length + 1) (Tup.cons init.length 0 s) ++ κ))
            (init.length + 1 + cw.length + cr.length) (min t n) with
        | some e' => simp only [herr, reduceCtorEq] at hf
        | none =>
          simp only [herr] at hf hg
          rw [hg]
          generalize m.den μ cd (body.flat μ cd F (puts .nil 0 (untup (init.length + 1) (Tup.cons init.length 0 s) ++ κ))
            (init.length + 1 + cw.length + cr.length) (min t n)) (min t n) = mv at hf hm ⊢
          match mv, hm, hf with
          | 0, _, hf =>
            simp only [stepOf, Except.ok.injEq, ForInStep.yield.injEq] at hf
            rw [hf]
          | 1, _, hf => simp only [stepOf, Except.ok.injEq, reduceCtorEq] at hf
          | _ + 2, hm, _ => exact absurd hm (by omega))
      (fun t s s' hf => by
        have hr := hraw t s
        have hg := hgo t s
        have hm := hmb (Tup.cons init.length 0 s) (min t n) (Nat.min_le_right _ _)
        rw [hr] at hf
        cases herr : body.err μ cd F (puts .nil 0 (untup (init.length + 1) (Tup.cons init.length 0 s) ++ κ))
            (init.length + 1 + cw.length + cr.length) (min t n) with
        | some e' => simp only [herr, reduceCtorEq] at hf
        | none =>
          simp only [herr] at hf hg
          rw [hg]
          generalize m.den μ cd (body.flat μ cd F (puts .nil 0 (untup (init.length + 1) (Tup.cons init.length 0 s) ++ κ))
            (init.length + 1 + cw.length + cr.length) (min t n)) (min t n) = mv at hf hm ⊢
          match mv, hm, hf with
          | 0, _, hf => simp only [stepOf, Except.ok.injEq, reduceCtorEq] at hf
          | 1, _, hf =>
            simp only [stepOf, Except.ok.injEq, ForInStep.done.injEq] at hf
            rw [hf]
          | _ + 2, hm, _ => exact absurd hm (by omega))
      n s0
    cases hl : loopExc (fun t s => body.run μ cd F (puts .nil 0 (0 :: (untup init.length s ++ κ)))
        (init.length + 1 + cw.length + cr.length) (min t n) (ForInStep (Tup init.length))
        fun outs c => endOf μ cd init.length outs c (min t n)) n s0 with
    | ok s =>
      have ⟨h1, h2⟩ := hfl.2 s hl
      refine Or.inl ⟨s, rfl, ?_, ?_⟩
      · rw [hft, ← cons_eta init.length (iterate n _ _), untup_cons, h2]; rfl
      · rw [hft, ← cons_eta init.length (iterate n _ _), untup_cons]; exact h1
    | error e =>
      have ⟨h1, h2⟩ := hfl.1 e hl
      refine Or.inr ⟨e, rfl, h2, ?_⟩
      rw [hft, ← cons_eta init.length (iterate n _ _), untup_cons]; exact h1

/-- ON. Where the tests around it take it, a body does what its items do
    before `tail`, given that what follows it does what `tail` does. -/
theorem run_items (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (top : Bool) (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (g : E → E)
      (K : List E → Trie Nat → May (List Nat)) (tail : Prog),
      p.fits top B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (∀ ctx' q, Ext d ctx ctx' → (g q).den μ cd ctx' r = q.den μ cd ctx' r) →
      Outcome.of (K p.outs (p.flat μ cd F ctx d r)) =
        tail.out μ cd F (p.flat μ cd F ctx d r) (d + p.width) r →
      Outcome.of (p.run μ cd F ctx d r (List Nat) K) = (p.items g d tail).out μ cd F ctx d r := by
  induction p with
  | ret outs => intro top B fs d ctx g K tail _ _ _ _ hK; exact hK
  | let_ a b ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    have x := Ext.put d ctx (a.den μ cd ctx r) (Nat.le_refl d)
    exact ih top _ fs (d + 1) _ g K tail hfit (bput_inv hi _ _ (hi_sound μ cd r hi a)) (hf.ext x (Nat.le_succ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_succ _)))
      (by rw [show d + 1 + b.width = d + (1 + b.width) by omega]; exact hK)
  | nat o x a b rest ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    rw [hn.1]
    have x := Ext.put d ctx (o.den (a.den μ cd ctx r) (b.den μ cd ctx r)) (Nat.le_refl d)
    exact ih top _ fs (d + 1) _ g K tail hfit.2
      (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
      (hf.ext x (Nat.le_succ _)) (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_succ _)))
      (by rw [show d + 1 + rest.width = d + (1 + rest.width) by omega]; exact hK)
  | req c data b ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    rw [hon ctx _ (Ext.refl d ctx)]
    by_cases hc : c.holds μ cd ctx r
    · rw [if_pos hc, (word_den μ cd ctx r c).2.mpr hc]
      rfl
    · have hnz : c.nword.den μ cd ctx r ≠ 0 := fun h => hc ((word_den μ cd ctx r c).2.mp h)
      rw [if_neg hc]
      show _ = if _ = 0 then _ else _
      rw [if_neg hnz]
      cases top with
      | true =>
        simp only [cond_true] at hfit
        exact ih true _ _ d ctx g K tail hfit (learnB_inv μ cd r hi c hc) (learnF_ok μ cd r hf c hc) hon hK
      | false =>
        simp only [cond_false] at hfit
        exact ih false B fs d ctx g K tail hfit hi hf hon hK
  | need c data b ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    rw [hon ctx _ (Ext.refl d ctx)]
    by_cases hc : c.holds μ cd ctx r
    · have hnz : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      have hn : ¬ (Cnd.not c).holds μ cd ctx r := fun h => h hc
      rw [if_pos hc]
      show _ = if _ = 0 then _ else _
      rw [if_neg hnz]
      cases top with
      | true =>
        simp only [cond_true] at hfit
        exact ih true _ _ d ctx g K tail hfit (learnB_inv μ cd r hi _ hn) (learnF_ok μ cd r hf _ hn) hon hK
      | false =>
        simp only [cond_false] at hfit
        exact ih false B fs d ctx g K tail hfit hi hf hon hK
    · rw [if_neg hc, (word_den μ cd ctx r c).1.mpr hc]
      rfl
  | join c a b m rest iha ihb ihr =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, aa⟩, fb⟩, lb⟩, ab⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨⟨i0, f0⟩, ⟨ia, fa'⟩, _, iz, fz⟩ := join_good μ cd F r c a b m hi hf fa la fb lb
    obtain ⟨_, hz⟩ := join_chosen μ cd F r c a b ctx d aa ab (la.trans lb.symm)
    have x0 : Ext d ctx (jc0 μ cd c ctx d r) := Ext.put d ctx _ (Nat.le_refl d)
    have x0a : Ext (d + 1) (jc0 μ cd c ctx d r) (jea μ cd F c a ctx d r) := flat_ext μ cd F r a _ (d + 1)
    have xa : Ext d ctx (jea μ cd F c a ctx d r) := x0.trans x0a (Nat.le_succ _)
    have xb : Ext d ctx (jeb μ cd F c a b ctx d r) := xa.trans (flat_ext μ cd F r b _ _) (by omega)
    have xz : Ext d ctx (jez μ cd F c a b ctx d r) := xb.trans (binds_ext μ cd r _ _ _ (Nat.le_refl _)) (by omega)
    have hv0 : val (jc0 μ cd c ctx d r) d = c.word.den μ cd ctx r := by
      unfold val jc0; rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self d)]
    have honr : ∀ ctx' q, Ext (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) ctx' →
        (g q).den μ cd ctx' r = q.den μ cd ctx' r := fun ctx' q hx => hon ctx' q (xz.trans hx (by omega))
    have hK' : Outcome.of (K rest.outs
          (rest.flat μ cd F (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m) r)) =
        tail.out μ cd F (rest.flat μ cd F (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m) r)
          (d + 1 + a.width + b.width + m + rest.width) r := by
      simp only [Dp.outs, Dp.flat, Dp.width] at hK
      rw [show d + 1 + a.width + b.width + m + rest.width = d + (1 + a.width + b.width + m + rest.width) by omega]
      exact hK
    have hrest := ihr top _ fs _ (jez μ cd F c a b ctx d r) g K tail fr iz fz honr hK'
    simp only [Dp.items, Prog.out, Dp.run]
    by_cases hc : c.holds μ cd ctx r
    · have hw : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      rw [if_neg hw] at hz
      rw [if_pos hc]
      refine iha false _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ _ fa i0 f0 (fun ctx' q hx => ?_) ?_
      · rw [hon ctx' _ (x0.trans hx (Nat.le_succ _)), guard_den, hx.val (Nat.lt_succ_self d), hv0, if_neg hw]
        rfl
      · rw [items_off μ cd F r b _ fs _ (jea μ cd F c a ctx d r) _ _ fb ia fa' (fun ctx' q hx => by
            rw [hon ctx' _ (xa.trans hx (by omega)), guard_den,
              (x0a.trans hx (by omega)).val (Nat.lt_succ_self d), hv0, if_neg hw]
            rfl),
          lets_out, zipIte_length _ _ _ m la lb]
        show Outcome.of (rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd a.outs (jea μ cd F c a ctx d r) r)) (d + 1 + a.width + b.width + m) r (List Nat) K) = _
        rw [← hz]
        exact hrest
    · have hw : c.word.den μ cd ctx r = 0 := (word_den μ cd ctx r c).1.mpr hc
      rw [if_pos hw] at hz
      rw [if_neg hc]
      rw [items_off μ cd F r a _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ fa i0 f0 (fun ctx' q hx => by
          rw [hon ctx' _ (x0.trans hx (Nat.le_succ _)), guard_den, hx.val (Nat.lt_succ_self d), hv0, if_pos hw]
          rfl)]
      refine ihb false _ fs _ (jea μ cd F c a ctx d r) _ _ _ fb ia fa' (fun ctx' q hx => ?_) ?_
      · rw [hon ctx' _ (xa.trans hx (by omega)), guard_den,
          (x0a.trans hx (by omega)).val (Nat.lt_succ_self d), hv0, if_pos hw]
        rfl
      · rw [lets_out, zipIte_length _ _ _ m la lb]
        show Outcome.of (rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd b.outs (jeb μ cd F c a b ctx d r) r)) (d + 1 + a.width + b.width + m) r (List Nat) K) = _
        rw [← hz]
        exact hrest
  | loop count init ws cw cr body rest ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    exact ih top B fs _ _ g K tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
      (by rw [show d + init.length + rest.width = d + (init.length + rest.width) by omega]; exact hK)
  | forl count init ws cw cr body rest _ ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    obtain ⟨s, hs, hm⟩ := for_turns μ cd F body count init cw cr ctx r hi hfit.1.1 hfit.1.2
    simp only [Dp.items, Prog.out, Dp.run]
    rw [hs]
    show Outcome.of (rest.run μ cd F (puts ctx d (untup init.length s)) (d + init.length) r (List Nat) K) = _
    rw [hm]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => (body.bodyProg (init.length + cw.length + cr.length)).tupOf μ cd F init.length c
        (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    exact ih top B fs _ _ g K tail hfit.2 (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
      (by rw [show d + init.length + rest.width = d + (init.length + rest.width) by omega]; exact hK)
  | fore count init ws cw cr codes body rest _ ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨hsc, hcod⟩, hlen⟩, hbf⟩, hmark⟩, hrest⟩ := hfit
    have hlen := Nat.eq_of_beq_eq_true hlen
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    have x := Ext.puts d ctx (foreTup μ cd F count init cw cr codes body ctx r) (Nat.le_refl d)
    have hg : ∀ q, (g q).den μ cd (puts ctx d (foreTup μ cd F count init cw cr codes body ctx r)) r =
        q.den μ cd (puts ctx d (foreTup μ cd F count init cw cr codes body ctx r)) r := fun q => hon _ q x
    have hv : val (puts ctx d (foreTup μ cd F count init cw cr codes body ctx r)) d =
        nth (foreTup μ cd F count init cw cr codes body ctx r) 0 := by
      unfold val
      rw [get_puts, if_pos ⟨Nat.le_refl _, by unfold foreTup loopTup; rw [untup_length]; omega⟩, Nat.sub_self]
    simp only [Dp.items, Prog.out, Dp.run, List.length_cons]
    show Outcome.of (Except.bind _ _) = (posts g d codes 0 (rest.items g (d + (init.length + 1)) tail)).out μ cd F
      (puts ctx d (foreTup μ cd F count init cw cr codes body ctx r)) (d + (init.length + 1)) r
    rcases fore_turns μ cd F body count init cw cr codes ctx r hi hsc hcod hlen hbf hmark with
      ⟨s, hs, hL, hle⟩ | ⟨e, he, hlt, hc⟩
    · rw [hs]
      show Outcome.of (rest.run μ cd F
        (puts ctx d (nth (foreTup μ cd F count init cw cr codes body ctx r) 0 :: untup init.length s))
        (d + (init.length + 1)) r (List Nat) K) = _
      rw [← hL, posts_pass μ cd F r g d _ _ _ hg codes 0 (by rw [hv]; omega)]
      exact ih top B fs _ _ g K tail hrest (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
        (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
        (by rw [show d + (init.length + 1) + rest.width = d + (init.length + 1 + rest.width) by omega]; exact hK)
    · rw [he]
      show Outcome.reverts e = _
      rw [posts_hit μ cd F r g d _ _ _ hg codes 0 e hlt (by rw [hv, hc])]
  | call idx args m rest ih =>
    intro top B fs d ctx g K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    exact ih top B fs _ _ g K tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
      (by rw [show d + m + rest.width = d + (m + rest.width) by omega]; exact hK)

/-- DO. A `do` function's body that passes does what the body `Expr.lean`
    knows does: what is proved of that one's kernel is proved of the function. -/
theorem run_prog (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) (h : p.fits true .nil [] 0 = true) :
    Outcome.of (p.run μ cd F .nil 0 r (List Nat) fun outs c => .ok (denOuts μ cd outs c r)) = p.prog.out μ cd F .nil 0 r :=
  run_items μ cd F r p true .nil [] 0 .nil (fun q => q) _ _ h (fun _ _ hn => by cases hn)
    (fun _ _ hm => by cases hm) (fun _ _ _ => rfl) rfl

/-- info: 'Adder.run_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_prog

/-! ### With the functions it calls, and where it does not pass -/

/-- What each function of a list computes, the first defined first. -/
def fnsOf (μ : Nat) (cd : Call) : List (Nat × Nat × Prog) → Fns → Fns
  | [], F => F
  | (idx, k, body) :: l, F => fnsOf μ cd l (F.and idx fun xs => body.den μ cd F (puts .nil 0 xs) k 0)

/-- The body after the functions it calls: each its number, how many
    arguments it takes, and its own body. -/
def Dp.whole : List (Nat × Nat × Prog) → Dp → Prog
  | [], p => p.prog
  | (idx, k, body) :: l, p => .fn idx k body (Dp.whole l p)

theorem whole_out (μ : Nat) (cd : Call) (r : Nat) (p : Dp) : ∀ (l : List (Nat × Nat × Prog)) (F : Fns),
    (Dp.whole l p).out μ cd F .nil 0 r = p.prog.out μ cd (fnsOf μ cd l F) .nil 0 r
  | [], _ => rfl
  | (idx, k, body) :: l, F => by
      simp only [Dp.whole, Prog.out, fnsOf]
      exact whole_out μ cd r p l _

/-- DO, with functions: what `plain_kernel` states of a `do` function. -/
theorem run_whole (μ : Nat) (cd : Call) (l : List (Nat × Nat × Prog)) (p : Dp)
    (h : p.fits true .nil [] 0 = true) :
    Outcome.of (p.run μ cd (fnsOf μ cd l noFns) .nil 0 0 (List Nat) fun outs c => .ok (denOuts μ cd outs c 0)) = (Dp.whole l p).out μ cd noFns .nil 0 0 :=
  (run_prog μ cd _ 0 p h).trans (whole_out μ cd 0 p l noFns).symm

/-- info: 'Adder.run_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_whole

/-- The binding of the first of Nat's operations that `fits` refuses, for
    the reader to say which. -/
def Dp.unfit (top : Bool) : Dp → Trie Nat → List (E × E) → Nat → Option Nat
  | .ret _, _, _, _ => none
  | .let_ a b, B, fs, d => b.unfit top (bput B d (a.hi B)) fs (d + 1)
  | .nat o x a b rest, B, fs, d =>
    cond (natOk o x a b B fs) (rest.unfit top (B.put (d + 1) d (natHi o a b B)) fs (d + 1)) (some d)
  | .req c _ b, B, fs, d => cond top (b.unfit top (learnB c B d) (learnF c fs d) d) (b.unfit top B fs d)
  | .need c _ b, B, fs, d =>
    cond top (b.unfit top (learnB (.not c) B d) (learnF (.not c) fs d) d) (b.unfit top B fs d)
  | .join c a b m rest, B, fs, d =>
    let B0 := bput B d (c.word.hi B)
    let Ba := a.bnd B0 (d + 1)
    let Bb := b.bnd Ba (d + 1 + a.width)
    match a.unfit false B0 fs (d + 1), b.unfit false Ba fs (d + 1 + a.width) with
    | some i, _ => some i
    | none, some i => some i
    | none, none =>
      rest.unfit top (bindsB (zipIte (.var d) a.outs b.outs) Bb (d + 1 + a.width + b.width)) fs
        (d + 1 + a.width + b.width + m)
  | .loop _ init _ _ _ _ rest, B, fs, d => rest.unfit top B fs (d + init.length)
  | .forl count init _ cw cr body rest, B, fs, d =>
    match body.unfit false (forB count cw B init.length) (forF count cw init.length)
        (init.length + cw.length + cr.length) with
    | some i => some i
    | none => rest.unfit top B fs (d + init.length)
  | .fore count init _ cw cr _ body rest, B, fs, d =>
    match body.unfit false (forB count cw B (init.length + 1)) (forF count cw (init.length + 1))
        (init.length + 1 + cw.length + cr.length) with
    | some i => some i
    | none => rest.unfit top B fs (d + (init.length + 1))
  | .call _ _ m rest, B, fs, d => rest.unfit top B fs (d + m)

end Adder
