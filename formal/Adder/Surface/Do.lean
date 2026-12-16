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
  has a body that asks and stops (`Prog.loopE`, `Expr.lean`). A turn
  gives, before the next state, a word that is not zero where it breaks,
  and the body's requirements are the turn's own, each under the tests of
  the joins around it (`Dp.asks`). The kernel asks that the loop did not
  fail, under the test of the side the `for` is on where it is on one
  (`sideOn`), and `fore_turns` says the loop ends as `loopExc` of the
  body does: in the same state, or raising the same bytes.

What it does not do: a bound learned on a side of an `if` (a requirement
there, or the test itself) is not used for that side's arithmetic. A
`for`'s body holds no loop, and one that breaks or raises has a state: a
`for` that assigns nothing is not read.
-/
import Adder.Surface.Expr
import Adder.Surface.PlainProps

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
  | fore (count : E) (init : List E) (cw cr : List E) (body : Dp) (rest : Dp)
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
  | .fore _ init _ _ _ rest => init.length + rest.width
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
  | .fore _ _ _ _ _ rest => rest.outs
  | .call _ _ _ rest => rest.outs

/-! ### A `for` over a range

`for i in [0:n]` of a `do` function is, by `forIn_range` (`For.lean`),
`loopExc` of its body: as many turns as `n`, each told how many are left.
Its state is the variables the body assigns, a number or a tuple of them,
as `iterate`'s is. -/

/-- A `for`'s turns: `f` on the turns left and the state, until none is
    left, the body breaks or it raises. -/
def loopExc {ε : Type} {σ : Type u} (f : Nat → σ → Except ε (ForInStep σ)) : Nat → σ → Except ε σ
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

Its kernel loop has a body that asks and stops. The body gives, before
the next state, 1 where it breaks and 0 where it goes on, and its
requirements are the turn's: the turn's `Prog` returns that word, a word
for each requirement, zero where it fails, and the next state. -/

/-- A turn's requirements in the order they are asked, each a word that
    is zero where it fails, with what it raises. `g` is the tests of the
    joins around a requirement, `d` the first binding. -/
def Dp.asks (g : E → E) : Dp → Nat → List (E × List Nat)
  | .let_ _ b, d => b.asks g (d + 1)
  | .nat _ _ _ _ rest, d => rest.asks g (d + 1)
  | .req c data b, d => (g c.nword, data) :: b.asks g d
  | .need c data b, d => (g c.word, data) :: b.asks g d
  | .join _ a b m rest, d =>
    a.asks (fun q => g (guard (.var d) true q)) (d + 1) ++
      (b.asks (fun q => g (guard (.var d) false q)) (d + 1 + a.width) ++
        rest.asks g (d + 1 + a.width + b.width + m))
  | .call _ _ m rest, d => rest.asks g (d + m)
  | _, _ => []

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

/-- What a turn returns to the kernel's loop: whether it breaks, a word
    for each requirement, then the next state. `D` is its first binding. -/
def foreRet (body : Dp) (D : Nat) : List E :=
  match body.outs with
  | [] => []
  | m :: outs => m :: ((body.asks (fun q => q) D).map (·.1) ++ outs)

/-- The turn as the body of the kernel's loop, and what its requirements raise. -/
abbrev Dp.turnProg (body : Dp) (D : Nat) : Prog := body.pure D (.ret (foreRet body D))

abbrev Dp.datas (body : Dp) (D : Nat) : List (List Nat) := (body.asks (fun q => q) D).map (·.2)

/-- What a loop's failure is asked under on a side of a join whose test
    is `t`: `u`, what it is asked under around the join, and the test. -/
def sideOn (u : Option E) (t : E) (yes : Bool) : Option E :=
  match u, yes with
  | none, true => some t
  | none, false => some (.op1 .iszero t)
  | some w, true => some (.ite t w (.num 0))
  | some w, false => some (.ite t (.num 0) w)

/-- The body's bindings and requirements before `t`, the first binding
    being variable `d`. `g` is the tests of the joins around it: a
    requirement of a side is asked under them. -/
def Dp.items (g : E → E) (u : Option E) : Dp → Nat → Prog → Prog
  | .ret _, _, t => t
  | .let_ a b, d, t => .let_ a (b.items g u (d + 1) t)
  | .nat o x a b rest, d, t => .let_ (natE o x a b) (rest.items g u (d + 1) t)
  | .req c data b, d, t => .req (g c.nword) data (b.items g u d t)
  | .need c data b, d, t => .req (g c.word) data (b.items g u d t)
  | .join c a b m rest, d, t =>
    .let_ c.word (a.items (fun q => g (guard (.var d) true q)) (sideOn u (.var d) true) (d + 1)
      (b.items (fun q => g (guard (.var d) false q)) (sideOn u (.var d) false) (d + 1 + a.width)
        (lets (zipIte (.var d) a.outs b.outs) (rest.items g u (d + 1 + a.width + b.width + m) t))))
  | .loop count init ws cw cr body rest, d, t => .loop count init ws cw cr body (rest.items g u (d + init.length) t)
  | .forl count init ws cw cr body rest, d, t =>
    .loop count init ws cw cr
      (body.items (fun q => q) none (init.length + cw.length + cr.length) (.ret body.outs))
      (rest.items g u (d + init.length) t)
  | .fore count init cw cr body rest, d, t =>
    .loopE count init cw cr (body.datas (init.length + cw.length + cr.length)) u
      (body.turnProg (init.length + cw.length + cr.length)) (rest.items g u (d + init.length) t)
  | .call idx args m rest, d, t => .call idx args m (rest.items g u (d + m) t)

/-- The body as `Expr.lean` knows one. -/
def Dp.prog (p : Dp) : Prog := p.items (fun q => q) none 0 (.ret p.outs)

/-- A loop's body as `Expr.lean` knows one: its bindings from variable `d`
    on, then the state it leaves. -/
abbrev Dp.bodyProg (p : Dp) (d : Nat) : Prog := p.items (fun q => q) none d (.ret p.outs)

/-- How the kernel loop of a `for` that may break or raise ends. -/
def foreMay (μ : Nat) (cd : Call) (F : Fns) (count : E) (init cw cr : List E) (body : Dp)
    (ctx : Trie Nat) (r : Nat) : Except (List Nat) (List Nat) :=
  mayOf μ cd count init cw cr (body.datas (init.length + cw.length + cr.length))
    (fun c t => (body.turnProg (init.length + cw.length + cr.length)).den μ cd F c (init.length + cw.length + cr.length) t)
    ctx r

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
  | .fore count init cw cr body rest, F, ctx, d, r =>
    rest.flat μ cd F (puts ctx d (ended init.length (foreMay μ cd F count init cw cr body ctx r))) (d + init.length) r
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
  | .fore count init cw cr body rest, F, ctx, d, r, α, K =>
    Except.bind
      (loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
            (init.length + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => endOf μ cd init.length outs c (min t (count.den μ cd ctx r)))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r))
      fun s => rest.run μ cd F (puts ctx d (untup init.length s)) (d + init.length) r α K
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
  | .not => some (W - 1)
  | .clz => some 256
  | _ => none

def hiMin (hx hy : Option Nat) : Option Nat :=
  match hx, hy with
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

def hi2 (o : Op) (hx hy : Option Nat) : Option Nat :=
  match o with
  | .lt | .eq | .slt => some 1
  | .byte => some 255
  | .or | .xor =>
    match hx, hy with
    | some x, some y => if x < W ∧ y < W then some (W - 1) else none
    | _, _ => none
  | .add => some (match hx, hy with | some x, some y => min (x + y) (W - 1) | _, _ => W - 1)
  | .mul => some (match hx, hy with | some x, some y => min (x * y) (W - 1) | _, _ => W - 1)
  | .sub | .sdiv | .smod | .exp | .sar => some (W - 1)
  | .and | .mod => hiMin hx hy
  | .div => hx
  | .shl => some (W - 1)
  | .shr => hy
  | _ => none

/-- A number the expression does not pass, where the bounds `B` of the
    variables say one. -/
def E.hi (B : Trie Nat) : E → Option Nat
  | .var n => B.get n
  | .num c => some c
  | .arg _ | .read _ | .size | .value | .hash1 _ | .hash2 _ _ | .hashOf _ _ => some (W - 1)
  | .op1 o _ => hi1 o
  | .op2 o a b => hi2 o (a.hi B) (b.hi B)
  | .op3 _ _ _ m => m.hi B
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
  | .eq flag zero =>
    match flag, zero with
    | .op2 .lt a b, .num 0 => some (true, a, b)
    | .op1 .iszero (.op2 .lt b a), .num 0 => some (false, a, b)
    | _, _ => none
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
  | .fore _ init _ _ _ rest, B, d => rest.bnd B (d + init.length)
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
  | .fore count init cw cr body rest, B, fs, d =>
    body.scoped (init.length + cw.length + cr.length) && Nat.beq body.outs.length (init.length + 1)
      && body.fits false (forB count cw B init.length) (forF count cw init.length) (init.length + cw.length + cr.length)
      && rest.fits top B fs (d + init.length)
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
  rw [get_puts, ite_eq_right fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn hd) h.1)]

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
  all_goals have := Option.some.inj hh; subst this
  · show wiszero x ≤ 1
    unfold wiszero; split <;> decide
  · exact Nat.sub_le _ _
  · show clzW x ≤ 256
    unfold clzW; dsimp only; split <;> omega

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
  · -- sdiv
    have := Option.some.inj hh; subst this
    simp only [bin, sdivW, signed]
    split <;> (try split) <;> first | exact Nat.zero_le _ | exact mod_W_le _
  · -- mod
    have hxy : wmod x y ≤ min x y := by
      unfold wmod
      split
      · exact Nat.zero_le _
      · exact Nat.le_min.mpr ⟨Nat.mod_le _ _, Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›))⟩
    apply Nat.le_trans hxy
    cases hx with
    | none => exact Nat.le_trans (Nat.min_le_right _ _) (sy h hh)
    | some p =>
      cases hy with
      | none => have := Option.some.inj hh; subst this; exact Nat.le_trans (Nat.min_le_left _ _) (sx p rfl)
      | some q => have := Option.some.inj hh; subst this; exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (sx p rfl), Nat.le_trans (Nat.min_le_right _ _) (sy q rfl)⟩
  · -- smod
    have := Option.some.inj hh; subst this
    simp only [bin, smodW, signed]
    split <;> (try split) <;> first | exact Nat.zero_le _ | exact mod_W_le _
  · -- exp
    have := Option.some.inj hh; subst this
    exact mod_W_le _
  · -- lt
    have := Option.some.inj hh; subst this
    show wlt x y ≤ 1
    unfold wlt; split <;> decide
  · -- slt
    have := Option.some.inj hh; subst this
    simp only [bin, sltW]; split <;> (try split) <;> decide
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
  · -- or
    simp only [hi2] at hh
    split at hh <;> try contradiction
    split at hh <;> try contradiction
    rename_i p q hlt
    have := Option.some.inj hh; subst this
    exact le_pred_W (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (sx p rfl) hlt.1)
      (Nat.lt_of_le_of_lt (sy q rfl) hlt.2))
  · -- xor
    simp only [hi2] at hh
    split at hh <;> try contradiction
    split at hh <;> try contradiction
    rename_i p q hlt
    have := Option.some.inj hh; subst this
    exact le_pred_W (Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (sx p rfl) hlt.1)
      (Nat.lt_of_le_of_lt (sy q rfl) hlt.2))
  · -- shl
    have := Option.some.inj hh; subst this
    show wshl x y ≤ _
    unfold wshl
    split
    · exact mod_W_le _
    · exact Nat.zero_le _
  · -- shr
    show wshr x y ≤ h
    have hyq : y ≤ h := sy h hh
    unfold wshr
    split
    · exact Nat.le_trans (Nat.div_le_self _ _) hyq
    · exact Nat.zero_le _
  · -- sar
    have := Option.some.inj hh; subst this
    simp only [bin, sarW]
    split <;> (try split)
    · exact Nat.sub_le _ _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.div_le_self _ _) (le_pred_W
        (Nat.lt_trans (Nat.lt_of_not_ge ‹_›) (by decide : 2 ^ 255 < W)))
    · exact Nat.zero_le _
  · -- byte
    have := Option.some.inj hh; subst this
    simp only [bin, wbyte]; split
    · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide : 0 < 256))
    · exact Nat.zero_le _

theorem ter_le (o : Op) (a b m : Nat) : ter o a b m ≤ m := by
  cases o <;> first | exact Nat.zero_le _ | skip
  · show waddmod a b m ≤ m; unfold waddmod
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›))
  · show wmulmod a b m ≤ m; unfold wmulmod
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›))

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
  | hash1 _ _ | hash2 _ _ _ _ | hashOf _ _ _ =>
    intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | value => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | op1 o a _ => intro h hh; simp only [E.den]; exact hi1_sound o _ h hh
  | op3 o a b m _ _ ihm =>
    intro h hh
    simp only [E.den]
    exact Nat.le_trans (ter_le _ _ _ _) (ihm h hh)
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
      · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]; rfl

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
        simp only [Cnd.word, Cnd.nword, Cnd.holds, hz, Bool.cond_true, E.den, un, wiszero, isZero_den μ cd ctx r b hz]
        constructor <;> try split <;> simp [*]
        all_goals trivial
      | false =>
        simp only [Cnd.word, Cnd.nword, Cnd.holds, hz, Bool.cond_false, E.den, bin, un, weq, wiszero]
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
  | .eq flag zero, st, s, g, hf, hn => by
      simp only [Cnd.fails] at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
        rename_i s g; have h := Decidable.not_not.mp (mt (word_den μ cd ctx r (.lt s g)).1.mpr hn)
        exact ⟨fun _ => h, Nat.le_of_lt h⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
        rename_i g s; have h := Decidable.not_not.mp (mt (word_den μ cd ctx r (.le s g)).1.mpr hn)
        exact ⟨fun h => Bool.noConfusion h, h⟩
      · contradiction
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
      · simp only [hk, decide_true, Bool.cond_true]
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
      · simp only [hk, decide_false, Bool.cond_false]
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
      simp only [Bool.cond_true, List.mem_cons, Prod.mk.injEq] at hm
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
        · simp only [hlt, ite_true]
          rw [ite_eq_right (by decide)]
          exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)).symm
        · simp only [hlt, ite_false, ite_true]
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
    rw [hv]; simp only [E.den, Bool.cond_true]
  | false =>
    show (E.ite (.var d) (.num 1) q).den μ cd ctx r = _
    rw [hv]; simp only [E.den, Bool.cond_false]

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
  | fore count init cw cr body rest _ ih =>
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
    simp only [Dp.fits, Bool.cond_false] at hfit
    exact ih B fs d ctx hfit hi hf
  | need c data b ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, Bool.cond_false] at hfit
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
  | fore count init cw cr body rest _ ih =>
    intro B fs d ctx hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.bnd, Dp.flat, Dp.width]
    rw [← Nat.add_assoc]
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

/-! What a loop's failure is asked under, on a side of a join. -/

theorem sideOn_true (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) (u : Option E) (d : Nat) :
    onOf μ cd (sideOn u (.var d) true) ctx r = 0 ↔ onOf μ cd u ctx r = 0 ∨ val ctx d = 0 := by
  cases u with
  | none =>
    show (E.var d).den μ cd ctx r = 0 ↔ (1 : Nat) = 0 ∨ val ctx d = 0
    rw [evar_den]
    exact ⟨Or.inr, fun h => h.elim (fun h => absurd h (by decide)) id⟩
  | some w =>
    show (E.ite (.var d) w (.num 0)).den μ cd ctx r = 0 ↔ w.den μ cd ctx r = 0 ∨ val ctx d = 0
    have hv : (E.ite (.var d) w (.num 0)).den μ cd ctx r = if val ctx d = 0 then 0 else w.den μ cd ctx r := by
      simp only [E.den, choose]; rfl
    rw [hv]
    by_cases h : val ctx d = 0
    · rw [ite_eq_left h]; exact ⟨fun _ => Or.inr h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨Or.inl, fun h' => h'.elim id (fun h' => absurd h' h)⟩

theorem sideOn_false (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) (u : Option E) (d : Nat) :
    onOf μ cd (sideOn u (.var d) false) ctx r = 0 ↔ onOf μ cd u ctx r = 0 ∨ val ctx d ≠ 0 := by
  cases u with
  | none =>
    show (E.op1 .iszero (.var d)).den μ cd ctx r = 0 ↔ (1 : Nat) = 0 ∨ val ctx d ≠ 0
    have hv : (E.op1 .iszero (.var d)).den μ cd ctx r = wiszero (val ctx d) := by
      simp only [E.den, un]; rfl
    rw [hv, wiszero_zero]
    exact ⟨Or.inr, fun h => h.elim (fun h => absurd h (by decide)) id⟩
  | some w =>
    show (E.ite (.var d) (.num 0) w).den μ cd ctx r = 0 ↔ w.den μ cd ctx r = 0 ∨ val ctx d ≠ 0
    have hv : (E.ite (.var d) (.num 0) w).den μ cd ctx r = if val ctx d = 0 then w.den μ cd ctx r else 0 := by
      simp only [E.den, choose]; rfl
    rw [hv]
    by_cases h : val ctx d = 0
    · rw [ite_eq_left h]; exact ⟨Or.inl, fun h' => h'.elim id (fun h' => absurd h h')⟩
    · rw [ite_eq_right h]; exact ⟨fun _ => Or.inr h, fun _ => rfl⟩

/-- A loop that may fail does what follows it where it does not revert,
    and reverts with what it raises. -/
theorem loopE_none {μ : Nat} {cd : Call} {F : Fns} {count : E} {init cw cr : List E} {datas : List (List Nat)}
    {under : Option E} {body rest : Prog} {ctx : Trie Nat} {d r : Nat}
    (h : raised (mayOf μ cd count init cw cr datas
      (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) ctx r) (onOf μ cd under ctx r) = none) :
    (Prog.loopE count init cw cr datas under body rest).out μ cd F ctx d r =
      rest.out μ cd F (puts ctx d (ended init.length (mayOf μ cd count init cw cr datas
        (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) ctx r))) (d + init.length) r := by
  simp only [Prog.out, h]

theorem loopE_some {μ : Nat} {cd : Call} {F : Fns} {count : E} {init cw cr : List E} {datas : List (List Nat)}
    {under : Option E} {body rest : Prog} {ctx : Trie Nat} {d r : Nat} {data : List Nat}
    (h : raised (mayOf μ cd count init cw cr datas
      (fun c t => body.den μ cd F c (init.length + cw.length + cr.length) t) ctx r) (onOf μ cd under ctx r) = some data) :
    (Prog.loopE count init cw cr datas under body rest).out μ cd F ctx d r = .reverts data := by
  simp only [Prog.out, h]

/-- A loop asked about under a word that is zero reverts nothing. -/
theorem raised_off (may : Except (List Nat) (List Nat)) : raised may 0 = none := by
  cases may <;> rfl

/-- OFF. Under a test that does not take it, a side's requirements ask
    nothing: its items are its bindings. -/
theorem items_off (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (g : E → E) (u : Option E) (tail : Prog),
      p.fits false B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (∀ ctx' q, Ext d ctx ctx' → (g q).den μ cd ctx' r = 1 ∧ onOf μ cd u ctx' r = 0) →
      (p.items g u d tail).out μ cd F ctx d r = tail.out μ cd F (p.flat μ cd F ctx d r) (d + p.width) r := by
  induction p with
  | ret outs => intro B fs d ctx g u tail _ _ _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.put d ctx (a.den μ cd ctx r) (Nat.le_refl d)
    rw [ih _ fs (d + 1) _ g u tail hfit (bput_inv hi _ _ (hi_sound μ cd r hi a)) (hf.ext x (Nat.le_succ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_succ _))),
      show d + (1 + b.width) = d + 1 + b.width by omega]
  | nat o x a b rest ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [hn.1]
    have x := Ext.put d ctx (o.den (a.den μ cd ctx r) (b.den μ cd ctx r)) (Nat.le_refl d)
    rw [ih _ fs (d + 1) _ g u tail hfit.2
      (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
      (hf.ext x (Nat.le_succ _)) (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_succ _))),
      show d + (1 + rest.width) = d + 1 + rest.width by omega]
  | req c data b ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits, Bool.cond_false] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [(hoff ctx _ (Ext.refl d ctx)).1]
    show (if (1 : Nat) = 0 then _ else _) = _
    rw [ite_eq_right (by decide)]
    exact ih B fs d ctx g u tail hfit hi hf hoff
  | need c data b ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits, Bool.cond_false] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    rw [(hoff ctx _ (Ext.refl d ctx)).1]
    show (if (1 : Nat) = 0 then _ else _) = _
    rw [ite_eq_right (by decide)]
    exact ih B fs d ctx g u tail hfit hi hf hoff
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx g u tail hfit hi hf hoff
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
    rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ _ fa i0 f0
        (fun ctx' q hx => ⟨(hoff ctx' _ (x0.trans hx (Nat.le_succ _))).1,
          (sideOn_true μ cd ctx' r u d).mpr (Or.inl (hoff ctx' q (x0.trans hx (Nat.le_succ _))).2)⟩),
      ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) _ _ _ fb ia fa'
        (fun ctx' q hx => ⟨(hoff ctx' _ (xa.trans hx (by omega))).1,
          (sideOn_false μ cd ctx' r u d).mpr (Or.inl (hoff ctx' q (xa.trans hx (by omega))).2)⟩),
      lets_out, zipIte_length _ _ _ m la lb,
      ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) g u tail fr iz fz
        (fun ctx' q hx => hoff ctx' q (xz.trans hx (by omega))),
      show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
  | loop count init ws cw cr body rest ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    rw [show d + (init.length + rest.width) = d + init.length + rest.width by omega]
    exact ih B fs _ _ g u tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))
  | forl count init ws cw cr body rest _ ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => (body.bodyProg (init.length + cw.length + cr.length)).tupOf μ cd F init.length c
        (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    rw [show d + (init.length + rest.width) = d + init.length + rest.width by omega]
    exact ih B fs _ _ g u tail hfit.2 (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))
  | fore count init cw cr body rest _ ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.items, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (ended init.length (foreMay μ cd F count init cw cr body ctx r)) (Nat.le_refl d)
    have hr : raised (mayOf μ cd count init cw cr (body.datas (init.length + cw.length + cr.length))
        (fun c t => (body.turnProg (init.length + cw.length + cr.length)).den μ cd F c
          (init.length + cw.length + cr.length) t) ctx r) (onOf μ cd u ctx r) = none := by
      rw [(hoff ctx (.num 0) (Ext.refl d ctx)).2]; exact raised_off _
    rw [loopE_none hr, show d + (init.length + rest.width) = d + init.length + rest.width by omega]
    exact ih B fs _ _ g u tail hfit.2 (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hoff ctx' q (x.trans hx (Nat.le_add_right _ _)))
  | call idx args m rest ih =>
    intro B fs d ctx g u tail hfit hi hf hoff
    simp only [Dp.fits] at hfit
    simp only [Dp.items, Prog.out, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    rw [show d + (m + rest.width) = d + m + rest.width by omega]
    exact ih B fs _ _ g u tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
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
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (g : E → E) (u : Option E) (tail : Prog),
      p.plain = true → p.fits false B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (p.items g u d tail).tupOf μ cd F k ctx d r = tail.tupOf μ cd F k (p.flat μ cd F ctx d r) (d + p.width) r := by
  induction p with
  | ret outs => intro B fs d ctx g u tail _ _ _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx g u tail hp hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    rw [ih _ fs (d + 1) _ g u tail hp hfit (bput_inv hi _ _ (hi_sound μ cd r hi a))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + b.width) = d + 1 + b.width by omega]
  | nat o x a b rest ih =>
    intro B fs d ctx g u tail hp hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.plain] at hp
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    rw [hn.1, ih _ fs (d + 1) _ g u tail hp hfit.2
        (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + rest.width) = d + 1 + rest.width by omega]
  | req c data b _ => intro _ _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | need c data b _ => intro _ _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | join c a b m rest iha ihb ihr =>
    intro B fs d ctx g u tail hp hfit hi hf
    simp only [Dp.plain, Bool.and_eq_true] at hp
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨⟨⟨⟨fa, la⟩, _⟩, fb⟩, lb⟩, _⟩, fr⟩ := hfit
    have la := Nat.eq_of_beq_eq_true la
    have lb := Nat.eq_of_beq_eq_true lb
    obtain ⟨⟨i0, f0⟩, ⟨ia, fa'⟩, _, iz, fz⟩ := join_good μ cd F r c a b m hi hf fa la fb lb
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ _ hp.1.1 fa i0 f0,
      ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) _ _ _ hp.1.2 fb ia fa',
      lets_tupOf, zipIte_length _ _ _ m la lb,
      ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) g u tail hp.2 fr iz fz,
      show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | fore count init cw cr body rest _ _ =>
    intro _ _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | call idx args m rest ih =>
    intro B fs d ctx g u tail hp hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.plain] at hp
    simp only [Dp.items, Prog.tupOf, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    rw [ih B fs _ _ g u tail hp hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _)),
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
      rw [ite_eq_right hw] at hz
      rw [ite_eq_left hc, iha _ fs (d + 1) (jc0 μ cd c ctx d r) α _ hp.1.1 fa]
      show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
        (denOuts μ cd a.outs (jea μ cd F c a ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
      rw [← hz]
      exact hrest
    · have hw : c.word.den μ cd ctx r = 0 := (word_den μ cd ctx r c).1.mpr hc
      rw [ite_eq_left hw] at hz
      rw [ite_eq_right hc, ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) α _ hp.1.2 fb]
      show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
        (denOuts μ cd b.outs (jeb μ cd F c a b ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
      rw [← hz]
      exact hrest
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ _ hp; simp only [Dp.plain, Bool.false_eq_true] at hp
  | fore count init cw cr body rest _ _ =>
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
  rw [get_puts, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]

theorem findAtom_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) (c : E) (tl : List Nat) :
    ∀ (cw : List E) (j0 j : Nat), findAtom c cw j0 = some j →
      j0 ≤ j ∧ j - j0 < cw.length ∧ nth (denOuts μ cd cw ctx r ++ tl) (j - j0) = c.den μ cd ctx r
  | [], _, _, h => by simp only [findAtom, reduceCtorEq] at h
  | e :: es, j0, j, h => by
      cases hs : e.same c with
      | true =>
        simp only [findAtom, hs, Bool.cond_true] at h
        have := Option.some.inj h; subst this
        refine ⟨Nat.le_refl _, by simp only [Nat.sub_self, List.length_cons]; omega, ?_⟩
        rw [Nat.sub_self]
        show e.den μ cd ctx r = _
        exact same_den μ cd ctx r e c hs
      | false =>
        simp only [findAtom, hs, Bool.cond_false] at h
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
theorem loopExc_min {ε : Type} {σ : Type u} (g : Nat → σ → Except ε (ForInStep σ)) (n : Nat) :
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
        (body.items (fun q => q) none (init.length + cw.length + cr.length) (.ret body.outs)).tupOf μ cd F init.length
          (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
          (init.length + cw.length + cr.length) t
      rw [plain_tup μ cd F init.length t body _ _ _ _ (fun q => q) none _ hp hfit hI hF]
      rfl) _ _ (Nat.le_refl _))

/-! ### A `for` that may break or raise -/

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
    simp only [Dp.fits, Bool.cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · simp only [ite_eq_left hc]
    · simp only [ite_eq_right hc]; exact ih B fs d ctx α K hs.2 hfit
  | need c data b ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits, Bool.cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · simp only [ite_eq_left hc]; exact ih B fs d ctx α K hs.2 hfit
    · simp only [ite_eq_right hc]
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
      rw [ite_eq_right hw] at hz
      simp only [ite_eq_left hc]
      rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) α _ hs.1.1 fa]
      cases a.err μ cd F (jc0 μ cd c ctx d r) (d + 1) r with
      | some e => rfl
      | none =>
        show rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd a.outs (jea μ cd F c a ctx d r) r)) (d + 1 + a.width + b.width + m) r α K = _
        rw [← hz]
        exact hrest
    · have hw : c.word.den μ cd ctx r = 0 := (word_den μ cd ctx r c).1.mpr hc
      rw [ite_eq_left hw] at hz
      simp only [ite_eq_right hc]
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
  | fore count init cw cr body rest _ _ =>
    intro _ _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | call idx args m rest ih =>
    intro B fs d ctx α K hs hfit
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.run, Dp.outs, Dp.flat, Dp.err]
    exact ih B fs _ _ α K hs hfit

/-- The bytes of the first requirement whose word is zero. -/
def firstBad : List (Nat × List Nat) → Option (List Nat)
  | [] => none
  | (v, data) :: l => if v = 0 then some data else firstBad l

theorem firstBad_append : ∀ (l l' : List (Nat × List Nat)),
    firstBad (l ++ l') =
      match firstBad l with
      | some e => some e
      | none => firstBad l'
  | [], _ => rfl
  | (v, data) :: l, l' => by
      simp only [List.cons_append, firstBad]
      by_cases h : v = 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]; exact firstBad_append l l'

/-- The words of some requirements, where every binding of the turn is made. -/
def evAsks (μ : Nat) (cd : Call) (fin : Trie Nat) (r : Nat) (l : List (E × List Nat)) : List (Nat × List Nat) :=
  l.map fun q => (q.1.den μ cd fin r, q.2)

theorem evAsks_cons (μ : Nat) (cd : Call) (fin : Trie Nat) (r : Nat) (e : E) (data : List Nat) (l : List (E × List Nat)) :
    evAsks μ cd fin r ((e, data) :: l) = (e.den μ cd fin r, data) :: evAsks μ cd fin r l := rfl

theorem evAsks_append (μ : Nat) (cd : Call) (fin : Trie Nat) (r : Nat) (l l' : List (E × List Nat)) :
    evAsks μ cd fin r (l ++ l') = evAsks μ cd fin r l ++ evAsks μ cd fin r l' := by
  simp only [evAsks, List.map_append]

/-- Under a test that does not take it a side's requirements all pass. -/
theorem asks_off (μ : Nat) (cd : Call) (r : Nat) (fin : Trie Nat) (p : Dp) :
    ∀ (g : E → E) (d : Nat), (∀ q, (g q).den μ cd fin r = 1) →
      firstBad (evAsks μ cd fin r (p.asks g d)) = none := by
  induction p with
  | ret outs => intro g d _; rfl
  | let_ a b ih => intro g d h; simp only [Dp.asks]; exact ih g _ h
  | nat o x a b rest ih => intro g d h; simp only [Dp.asks]; exact ih g _ h
  | req c data b ih =>
    intro g d h
    simp only [Dp.asks, evAsks_cons, firstBad, h]
    rw [ite_eq_right (by decide)]; exact ih g d h
  | need c data b ih =>
    intro g d h
    simp only [Dp.asks, evAsks_cons, firstBad, h]
    rw [ite_eq_right (by decide)]; exact ih g d h
  | join c a b m rest iha ihb ihr =>
    intro g d h
    simp only [Dp.asks, evAsks_append, firstBad_append, iha _ _ (fun q => h _), ihb _ _ (fun q => h _), ihr g _ h]
  | loop count init ws cw cr body rest _ => intro g d _; rfl
  | forl count init ws cw cr body rest _ _ => intro g d _; rfl
  | fore count init cw cr body rest _ _ => intro g d _; rfl
  | call idx args m rest ih => intro g d h; simp only [Dp.asks]; exact ih g _ h

/-- The first of a turn's requirements whose word is zero is the first
    error the turn raises: read where every binding of the turn is made. -/
theorem asks_den (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (fin : Trie Nat) (p : Dp) :
    ∀ (g : E → E) (d : Nat) (ctx : Trie Nat), p.scoped d = true →
      Ext (d + p.width) (p.flat μ cd F ctx d r) fin → (∀ q, (g q).den μ cd fin r = q.den μ cd fin r) →
      firstBad (evAsks μ cd fin r (p.asks g d)) = p.err μ cd F ctx d r := by
  induction p with
  | ret outs => intro g d ctx _ _ _; rfl
  | let_ a b ih =>
    intro g d ctx hs hx hg
    simp only [Dp.scoped] at hs
    simp only [Dp.flat, Dp.width] at hx
    simp only [Dp.asks, Dp.err]
    exact ih g (d + 1) _ hs (by rw [show d + 1 + b.width = d + (1 + b.width) by omega]; exact hx) hg
  | nat o x a b rest ih =>
    intro g d ctx hs hx hg
    simp only [Dp.scoped] at hs
    simp only [Dp.flat, Dp.width] at hx
    simp only [Dp.asks, Dp.err]
    exact ih g (d + 1) _ hs (by rw [show d + 1 + rest.width = d + (1 + rest.width) by omega]; exact hx) hg
  | req c data b ih =>
    intro g d ctx hs hx hg
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.flat, Dp.width] at hx
    have hxc : Ext d ctx fin := (flat_ext μ cd F r b ctx d).trans hx (Nat.le_add_right _ _)
    have hden : (g c.nword).den μ cd fin r = c.nword.den μ cd ctx r := by
      rw [hg, (under_ext μ cd r hxc c.nword hs.1).1]
    simp only [Dp.asks, evAsks_cons, firstBad, Dp.err]
    rw [hden]
    by_cases hc : c.holds μ cd ctx r
    · rw [ite_eq_left hc, ite_eq_left ((word_den μ cd ctx r c).2.mpr hc)]
    · have hnz : c.nword.den μ cd ctx r ≠ 0 := fun h => hc ((word_den μ cd ctx r c).2.mp h)
      rw [ite_eq_right hc, ite_eq_right hnz]
      exact ih g d ctx hs.2 hx hg
  | need c data b ih =>
    intro g d ctx hs hx hg
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.flat, Dp.width] at hx
    have hxc : Ext d ctx fin := (flat_ext μ cd F r b ctx d).trans hx (Nat.le_add_right _ _)
    have hden : (g c.word).den μ cd fin r = c.word.den μ cd ctx r := by
      rw [hg, (under_ext μ cd r hxc c.word hs.1).1]
    simp only [Dp.asks, evAsks_cons, firstBad, Dp.err]
    rw [hden]
    by_cases hc : c.holds μ cd ctx r
    · have hnz : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      rw [ite_eq_left hc, ite_eq_right hnz]
      exact ih g d ctx hs.2 hx hg
    · rw [ite_eq_right hc, ite_eq_left ((word_den μ cd ctx r c).1.mpr hc)]
  | join c a b m rest iha ihb ihr =>
    intro g d ctx hs hx hg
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
    have hr := ihr g _ (jez μ cd F c a b ctx d r) hs.2 hx' hg
    simp only [Dp.asks, evAsks_append, firstBad_append, Dp.err]
    by_cases hc : c.holds μ cd ctx r
    · have hw : val fin d ≠ 0 := by rw [hv]; exact fun h => (word_den μ cd ctx r c).1.mp h hc
      rw [iha (fun q => g (guard (.var d) true q)) (d + 1) (jc0 μ cd c ctx d r) hs.1.1 xaf
          (fun q => by rw [hg, guard_den, ite_eq_right hw]; rfl),
        asks_off μ cd r fin b (fun q => g (guard (.var d) false q)) (d + 1 + a.width)
          (fun q => by rw [hg, guard_den, ite_eq_right hw]; rfl), hr]
      simp only [ite_eq_left hc]
    · have hw : val fin d = 0 := by rw [hv]; exact (word_den μ cd ctx r c).1.mpr hc
      rw [asks_off μ cd r fin a (fun q => g (guard (.var d) true q)) (d + 1)
          (fun q => by rw [hg, guard_den, ite_eq_left hw]; rfl),
        ihb (fun q => g (guard (.var d) false q)) (d + 1 + a.width) (jea μ cd F c a ctx d r) hs.1.2 xbf
          (fun q => by rw [hg, guard_den, ite_eq_left hw]; rfl), hr]
      simp only [ite_eq_right hc]
  | loop count init ws cw cr body rest _ => intro _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | forl count init ws cw cr body rest _ _ => intro _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | fore count init cw cr body rest _ _ => intro _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | call idx args m rest ih =>
    intro g d ctx hs hx hg
    simp only [Dp.scoped] at hs
    simp only [Dp.flat, Dp.width] at hx
    simp only [Dp.asks, Dp.err]
    exact ih g (d + m) _ hs (by rw [show d + m + rest.width = d + (m + rest.width) by omega]; exact hx) hg

/-- As the kernel's loop reads them: the words, then what each raises. -/
theorem firstZero_asks (μ : Nat) (cd : Call) (fin : Trie Nat) (r : Nat) : ∀ (l : List (E × List Nat)) (tl : List Nat),
    firstZero (denOuts μ cd (l.map (·.1)) fin r ++ tl) (l.map (·.2)) = firstBad (evAsks μ cd fin r l)
  | [], tl => firstZero_nil _
  | (e, data) :: l, tl => by
      simp only [List.map, denOuts, List.cons_append, firstZero, evAsks_cons, firstBad, firstZero_asks μ cd fin r l tl]

theorem denOuts_append (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (xs ys : List E),
    denOuts μ cd (xs ++ ys) ctx r = denOuts μ cd xs ctx r ++ denOuts μ cd ys ctx r
  | [], _ => rfl
  | x :: xs, ys => by simp only [List.cons_append, denOuts, denOuts_append μ cd ctx r xs ys]

theorem lets_den (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (t : Prog) : ∀ (es : List E) (ctx : Trie Nat) (d : Nat),
    (lets es t).den μ cd F ctx d r = t.den μ cd F (binds μ cd es ctx d r) (d + es.length) r
  | [], _, _ => rfl
  | e :: es, ctx, d => by
      simp only [lets, Prog.den, binds, List.length_cons]
      rw [lets_den μ cd F r t es, show d + 1 + es.length = d + (es.length + 1) by omega]

/-- The kernel's turn leaves the variables the body's bindings do. -/
theorem pure_den (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (tail : Prog),
      p.scoped d = true → p.fits false B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (p.pure d tail).den μ cd F ctx d r = tail.den μ cd F (p.flat μ cd F ctx d r) (d + p.width) r := by
  induction p with
  | ret outs => intro B fs d ctx tail _ _ _ _; rfl
  | let_ a b ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.pure, Prog.den, Dp.flat, Dp.width]
    rw [ih _ fs (d + 1) _ tail hs hfit (bput_inv hi _ _ (hi_sound μ cd r hi a))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + b.width) = d + 1 + b.width by omega]
  | nat o x a b rest ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    simp only [Dp.scoped] at hs
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.pure, Prog.den, Dp.flat, Dp.width]
    rw [hn.1, ih _ fs (d + 1) _ tail hs hfit.2
        (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
        (hf.ext (Ext.put d ctx _ (Nat.le_refl d)) (Nat.le_succ _)),
      show d + (1 + rest.width) = d + 1 + rest.width by omega]
  | req c data b ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits, Bool.cond_false] at hfit
    simp only [Dp.scoped, Bool.and_eq_true] at hs
    simp only [Dp.pure, Dp.flat, Dp.width]
    exact ih B fs d ctx tail hs.2 hfit hi hf
  | need c data b ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits, Bool.cond_false] at hfit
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
    simp only [Dp.pure, Prog.den, Dp.flat, Dp.width]
    rw [iha _ fs (d + 1) (jc0 μ cd c ctx d r) _ hs.1.1 fa i0 f0,
      ihb _ fs (d + 1 + a.width) (jea μ cd F c a ctx d r) _ hs.1.2 fb ia fa',
      lets_den, zipIte_length _ _ _ m la lb,
      ihr _ fs (d + 1 + a.width + b.width + m) (jez μ cd F c a b ctx d r) tail hs.2 fr iz fz,
      show d + (1 + a.width + b.width + m + rest.width) = d + 1 + a.width + b.width + m + rest.width by omega]
  | loop count init ws cw cr body rest _ => intro _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | forl count init ws cw cr body rest _ _ => intro _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | fore count init cw cr body rest _ _ => intro _ _ _ _ _ hs; simp only [Dp.scoped, Bool.false_eq_true] at hs
  | call idx args m rest ih =>
    intro B fs d ctx tail hs hfit hi hf
    simp only [Dp.fits] at hfit
    simp only [Dp.scoped] at hs
    simp only [Dp.pure, Prog.den, Dp.flat, Dp.width]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    rw [ih B fs _ _ tail hs hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _)),
      show d + (m + rest.width) = d + m + rest.width by omega]

/-- What a turn returns to the kernel's loop: whether it breaks, the
    words of its requirements, the next state. -/
theorem turn_den (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (D : Nat) {B : Trie Nat} {fs : List (E × E)} (m : E)
    (outs : List E) (hb : body.outs = m :: outs) (hs : body.scoped D = true) (hfit : body.fits false B fs D = true)
    (c : Trie Nat) (t : Nat) (hI : Inv B D c) (hF : FactsOk μ cd t fs D c) :
    (body.turnProg D).den μ cd F c D t =
      m.den μ cd (body.flat μ cd F c D t) t ::
        (denOuts μ cd ((body.asks (fun q => q) D).map (·.1)) (body.flat μ cd F c D t) t ++
          denOuts μ cd outs (body.flat μ cd F c D t) t) := by
  show (body.pure D (.ret (foreRet body D))).den μ cd F c D t = _
  rw [pure_den μ cd F t body _ _ _ _ _ hs hfit hI hF]
  simp only [Prog.den, foreRet, hb, denOuts, denOuts_append]

/-- The function's turn raises the first error, and else ends as the body says. -/
theorem raw_turn (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (k D : Nat) {B : Trie Nat} {fs : List (E × E)} (m : E)
    (outs : List E) (hb : body.outs = m :: outs) (hs : body.scoped D = true) (hfit : body.fits false B fs D = true)
    (c : Trie Nat) (t : Nat) :
    body.run μ cd F c D t (ForInStep (Tup k)) (fun outs c => endOf μ cd k outs c t) =
      match body.err μ cd F c D t with
      | some e => .error e
      | none => .ok (stepOf (m.den μ cd (body.flat μ cd F c D t) t) (denTup μ cd k outs (body.flat μ cd F c D t) t)) := by
  rw [scoped_run μ cd F t body B fs D _ _ _ hs hfit, hb]
  rfl

/-- MAY. A loop that may break or raise, and the kernel's: where each
    turn raises, goes on or breaks as the kernel's turn fails, goes on or
    stops, the two end the same. -/
theorem loopExc_may {k : Nat} (f : Nat → Tup k → Except (List Nat) (ForInStep (Tup k))) (datas : List (List Nat))
    (κ : List Nat) (step : Trie Nat → Nat → List Nat) (n : Nat)
    (h : ∀ (t : Nat) (s : Tup k), t ≤ n →
      (∃ e, f t s = .error e ∧ firstZero ((step (puts .nil 0 (untup k s ++ κ)) t).drop 1) datas = some e) ∨
      (∃ s', firstZero ((step (puts .nil 0 (untup k s ++ κ)) t).drop 1) datas = none ∧
        (step (puts .nil 0 (untup k s ++ κ)) t).drop (1 + datas.length) = untup k s' ∧
        ((f t s = .ok (.yield s') ∧ nth (step (puts .nil 0 (untup k s ++ κ)) t) 0 = 0) ∨
          (f t s = .ok (.done s') ∧ nth (step (puts .nil 0 (untup k s ++ κ)) t) 0 ≠ 0)))) :
    ∀ (j : Nat), j ≤ n → ∀ (s : Tup k),
      (∃ s', loopExc f j s = .ok s' ∧ loopMay datas κ step j (untup k s) = .ok (untup k s')) ∨
      (∃ e, loopExc f j s = .error e ∧ loopMay datas κ step j (untup k s) = .error e)
  | 0, _, s => Or.inl ⟨s, rfl, rfl⟩
  | j + 1, hj, s => by
      rcases h (j + 1) s hj with ⟨e, hf, hz⟩ | ⟨s', hz, hd, ⟨hf, h0⟩ | ⟨hf, h0⟩⟩
      · exact Or.inr ⟨e, by simp only [loopExc, hf], by simp only [loopMay, hz]⟩
      · rcases loopExc_may f datas κ step n h j (Nat.le_of_succ_le hj) s' with ⟨s'', h1, h2⟩ | ⟨e, h1, h2⟩
        · refine Or.inl ⟨s'', by simp only [loopExc, hf]; exact h1, ?_⟩
          simp only [loopMay, hz]
          rw [ite_eq_left h0, hd]; exact h2
        · refine Or.inr ⟨e, by simp only [loopExc, hf]; exact h1, ?_⟩
          simp only [loopMay, hz]
          rw [ite_eq_left h0, hd]; exact h2
      · refine Or.inl ⟨s', by simp only [loopExc, hf], ?_⟩
        simp only [loopMay, hz]
        rw [ite_eq_right h0, hd]

/-- FORE. The turns of a `for` that may break or raise, and the kernel
    loop's: where the function's end, the loop ends in their state, and
    where they raise, the loop fails with the same bytes. -/
theorem fore_turns (μ : Nat) (cd : Call) (F : Fns) (body : Dp) (count : E) (init cw cr : List E)
    {B : Trie Nat} {d : Nat} (ctx : Trie Nat) (r : Nat) (hi : Inv B d ctx)
    (hs : body.scoped (init.length + cw.length + cr.length) = true)
    (hlen : body.outs.length = init.length + 1)
    (hfit : body.fits false (forB count cw B init.length) (forF count cw init.length)
      (init.length + cw.length + cr.length) = true) :
    (∃ s : Tup init.length,
      loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
            (init.length + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => endOf μ cd init.length outs c (min t (count.den μ cd ctx r)))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r) = .ok s ∧
      foreMay μ cd F count init cw cr body ctx r = .ok (untup init.length s)) ∨
    (∃ e : List Nat,
      loopExc (fun t s =>
          body.run μ cd F (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)))
            (init.length + cw.length + cr.length) (min t (count.den μ cd ctx r)) (ForInStep (Tup init.length))
            fun outs c => endOf μ cd init.length outs c (min t (count.den μ cd ctx r)))
        (count.den μ cd ctx r) (denTup μ cd init.length init ctx r) = .error e ∧
      foreMay μ cd F count init cw cr body ctx r = .error e) := by
  cases hb : body.outs with
  | nil => rw [hb] at hlen; exact absurd hlen.symm (Nat.succ_ne_zero _)
  | cons m outs =>
    have hol : outs.length = init.length := by rw [hb] at hlen; simp only [List.length_cons] at hlen; omega
    have hgood : ∀ (s : Tup init.length) (t : Nat), t ≤ count.den μ cd ctx r →
        Inv (forB count cw B init.length) (init.length + cw.length + cr.length)
            (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) ∧
          FactsOk μ cd t (forF count cw init.length) (init.length + cw.length + cr.length)
            (puts .nil 0 (untup init.length s ++ (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r))) :=
      fun s t ht => turn_good μ cd count cw cr init.length s r t hi ht
    have hstart : denOuts μ cd init ctx r = untup init.length (denTup μ cd init.length init ctx r) := by
      rw [denTup_eq, untup_tup _ _ (denOuts_len μ cd ctx r init)]
    unfold foreMay mayOf
    rw [hstart]
    generalize denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r = κ at hgood ⊢
    generalize count.den μ cd ctx r = n at hgood ⊢
    generalize denTup μ cd init.length init ctx r = s0
    refine loopExc_may _ _ κ _ n (fun t s ht => ?_) n (Nat.le_refl n) s0
    obtain ⟨hI, hF⟩ := hgood s t ht
    have hraw := raw_turn μ cd F body init.length (init.length + cw.length + cr.length) m outs hb hs hfit
      (puts .nil 0 (untup init.length s ++ κ)) t
    have hden := turn_den μ cd F body (init.length + cw.length + cr.length) m outs hb hs hfit
      (puts .nil 0 (untup init.length s ++ κ)) t hI hF
    have hask := asks_den μ cd F t (body.flat μ cd F (puts .nil 0 (untup init.length s ++ κ))
        (init.length + cw.length + cr.length) t) body (fun q => q) (init.length + cw.length + cr.length)
      (puts .nil 0 (untup init.length s ++ κ)) hs (Ext.refl _ _) (fun _ => rfl)
    have hfz : firstZero (((body.turnProg (init.length + cw.length + cr.length)).den μ cd F
          (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) t).drop 1)
        (body.datas (init.length + cw.length + cr.length)) =
        body.err μ cd F (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) t := by
      rw [hden, List.drop_succ_cons, List.drop_zero, firstZero_asks, hask]
    have hdrop : ((body.turnProg (init.length + cw.length + cr.length)).den μ cd F
          (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) t).drop
          (1 + (body.datas (init.length + cw.length + cr.length)).length) =
        untup init.length (denTup μ cd init.length outs (body.flat μ cd F (puts .nil 0 (untup init.length s ++ κ))
          (init.length + cw.length + cr.length) t) t) := by
      rw [hden, Nat.add_comm 1, List.drop_succ_cons,
        List.drop_left' (by rw [denOuts_len, List.length_map, List.length_map]),
        denTup_eq, untup_tup _ _ (by rw [denOuts_len]; exact hol)]
    have h0 : nth ((body.turnProg (init.length + cw.length + cr.length)).den μ cd F
          (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) t) 0 =
        m.den μ cd (body.flat μ cd F (puts .nil 0 (untup init.length s ++ κ))
          (init.length + cw.length + cr.length) t) t := by
      rw [hden]; rfl
    have hf : body.run μ cd F (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) (min t n)
          (ForInStep (Tup init.length)) (fun outs c => endOf μ cd init.length outs c (min t n)) =
        match body.err μ cd F (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) t with
        | some e => .error e
        | none => .ok (stepOf (m.den μ cd (body.flat μ cd F (puts .nil 0 (untup init.length s ++ κ))
              (init.length + cw.length + cr.length) t) t)
            (denTup μ cd init.length outs (body.flat μ cd F (puts .nil 0 (untup init.length s ++ κ))
              (init.length + cw.length + cr.length) t) t)) := by
      rw [Nat.min_eq_left ht]; exact hraw
    rw [hfz, hdrop, h0]
    show (∃ e, body.run μ cd F (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) (min t n)
          (ForInStep (Tup init.length)) (fun outs c => endOf μ cd init.length outs c (min t n)) = .error e ∧ _) ∨ _
    rw [hf]
    cases body.err μ cd F (puts .nil 0 (untup init.length s ++ κ)) (init.length + cw.length + cr.length) t with
    | some e => exact Or.inl ⟨e, rfl, rfl⟩
    | none =>
      refine Or.inr ⟨_, rfl, rfl, ?_⟩
      cases m.den μ cd (body.flat μ cd F (puts .nil 0 (untup init.length s ++ κ))
          (init.length + cw.length + cr.length) t) t with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ v => exact Or.inr ⟨rfl, Nat.succ_ne_zero v⟩

/-- ON. Where the tests around it take it, a body does what its items do
    before `tail`, given that what follows it does what `tail` does. -/
theorem run_items (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) :
    ∀ (top : Bool) (B : Trie Nat) (fs : List (E × E)) (d : Nat) (ctx : Trie Nat) (g : E → E) (u : Option E)
      (K : List E → Trie Nat → May (List Nat)) (tail : Prog),
      p.fits top B fs d = true → Inv B d ctx → FactsOk μ cd r fs d ctx →
      (∀ ctx' q, Ext d ctx ctx' → (g q).den μ cd ctx' r = q.den μ cd ctx' r ∧ onOf μ cd u ctx' r ≠ 0) →
      Outcome.of (K p.outs (p.flat μ cd F ctx d r)) =
        tail.out μ cd F (p.flat μ cd F ctx d r) (d + p.width) r →
      Outcome.of (p.run μ cd F ctx d r (List Nat) K) = (p.items g u d tail).out μ cd F ctx d r := by
  induction p with
  | ret outs => intro top B fs d ctx g u K tail _ _ _ _ hK; exact hK
  | let_ a b ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    have x := Ext.put d ctx (a.den μ cd ctx r) (Nat.le_refl d)
    exact ih top _ fs (d + 1) _ g u K tail hfit (bput_inv hi _ _ (hi_sound μ cd r hi a)) (hf.ext x (Nat.le_succ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_succ _)))
      (by rw [show d + 1 + b.width = d + (1 + b.width) by omega]; exact hK)
  | nat o x a b rest ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    have hn := natE_den μ cd r hi hf o x a b hfit.1
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    rw [hn.1]
    have x := Ext.put d ctx (o.den (a.den μ cd ctx r) (b.den μ cd ctx r)) (Nat.le_refl d)
    exact ih top _ fs (d + 1) _ g u K tail hfit.2
      (bput_inv hi (some _) _ (fun h hh => by have := Option.some.inj hh; subst this; exact hn.2))
      (hf.ext x (Nat.le_succ _)) (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_succ _)))
      (by rw [show d + 1 + rest.width = d + (1 + rest.width) by omega]; exact hK)
  | req c data b ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    rw [(hon ctx _ (Ext.refl d ctx)).1]
    by_cases hc : c.holds μ cd ctx r
    · rw [ite_eq_left hc, (word_den μ cd ctx r c).2.mpr hc]
      rfl
    · have hnz : c.nword.den μ cd ctx r ≠ 0 := fun h => hc ((word_den μ cd ctx r c).2.mp h)
      rw [ite_eq_right hc]
      show _ = if _ = 0 then _ else _
      rw [ite_eq_right hnz]
      cases top with
      | true =>
        simp only [Bool.cond_true] at hfit
        exact ih true _ _ d ctx g u K tail hfit (learnB_inv μ cd r hi c hc) (learnF_ok μ cd r hf c hc) hon hK
      | false =>
        simp only [Bool.cond_false] at hfit
        exact ih false B fs d ctx g u K tail hfit hi hf hon hK
  | need c data b ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    rw [(hon ctx _ (Ext.refl d ctx)).1]
    by_cases hc : c.holds μ cd ctx r
    · have hnz : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      have hn : ¬ (Cnd.not c).holds μ cd ctx r := fun h => h hc
      rw [ite_eq_left hc]
      show _ = if _ = 0 then _ else _
      rw [ite_eq_right hnz]
      cases top with
      | true =>
        simp only [Bool.cond_true] at hfit
        exact ih true _ _ d ctx g u K tail hfit (learnB_inv μ cd r hi _ hn) (learnF_ok μ cd r hf _ hn) hon hK
      | false =>
        simp only [Bool.cond_false] at hfit
        exact ih false B fs d ctx g u K tail hfit hi hf hon hK
    · rw [ite_eq_right hc, (word_den μ cd ctx r c).1.mpr hc]
      rfl
  | join c a b m rest iha ihb ihr =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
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
        (g q).den μ cd ctx' r = q.den μ cd ctx' r ∧ onOf μ cd u ctx' r ≠ 0 := fun ctx' q hx => hon ctx' q (xz.trans hx (by omega))
    have hK' : Outcome.of (K rest.outs
          (rest.flat μ cd F (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m) r)) =
        tail.out μ cd F (rest.flat μ cd F (jez μ cd F c a b ctx d r) (d + 1 + a.width + b.width + m) r)
          (d + 1 + a.width + b.width + m + rest.width) r := by
      simp only [Dp.outs, Dp.flat, Dp.width] at hK
      rw [show d + 1 + a.width + b.width + m + rest.width = d + (1 + a.width + b.width + m + rest.width) by omega]
      exact hK
    have hrest := ihr top _ fs _ (jez μ cd F c a b ctx d r) g u K tail fr iz fz honr hK'
    simp only [Dp.items, Prog.out, Dp.run]
    by_cases hc : c.holds μ cd ctx r
    · have hw : c.word.den μ cd ctx r ≠ 0 := fun h => (word_den μ cd ctx r c).1.mp h hc
      rw [ite_eq_right hw] at hz
      rw [ite_eq_left hc]
      refine iha false _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ _ _ fa i0 f0 (fun ctx' q hx => ⟨?_, ?_⟩) ?_
      · rw [(hon ctx' _ (x0.trans hx (Nat.le_succ _))).1, guard_den, hx.val (Nat.lt_succ_self d), hv0, ite_eq_right hw]
        rfl
      · intro h
        rcases (sideOn_true μ cd ctx' r u d).mp h with h | h
        · exact (hon ctx' q (x0.trans hx (Nat.le_succ _))).2 h
        · rw [hx.val (Nat.lt_succ_self d), hv0] at h; exact hw h
      · rw [items_off μ cd F r b _ fs _ (jea μ cd F c a ctx d r) _ _ _ fb ia fa' (fun ctx' q hx => ⟨by
            rw [(hon ctx' _ (xa.trans hx (by omega))).1, guard_den,
              (x0a.trans hx (by omega)).val (Nat.lt_succ_self d), hv0, ite_eq_right hw]
            rfl,
            (sideOn_false μ cd ctx' r u d).mpr (Or.inr (by
              rw [(x0a.trans hx (by omega)).val (Nat.lt_succ_self d), hv0]; exact hw))⟩),
          lets_out, zipIte_length _ _ _ m la lb]
        show Outcome.of (rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd a.outs (jea μ cd F c a ctx d r) r)) (d + 1 + a.width + b.width + m) r (List Nat) K) = _
        rw [← hz]
        exact hrest
    · have hw : c.word.den μ cd ctx r = 0 := (word_den μ cd ctx r c).1.mpr hc
      rw [ite_eq_left hw] at hz
      rw [ite_eq_right hc]
      rw [items_off μ cd F r a _ fs (d + 1) (jc0 μ cd c ctx d r) _ _ _ fa i0 f0 (fun ctx' q hx => ⟨by
          rw [(hon ctx' _ (x0.trans hx (Nat.le_succ _))).1, guard_den, hx.val (Nat.lt_succ_self d), hv0, ite_eq_left hw]
          rfl,
          (sideOn_true μ cd ctx' r u d).mpr (Or.inr (by rw [hx.val (Nat.lt_succ_self d), hv0]; exact hw))⟩)]
      refine ihb false _ fs _ (jea μ cd F c a ctx d r) _ _ _ _ fb ia fa' (fun ctx' q hx => ⟨?_, ?_⟩) ?_
      · rw [(hon ctx' _ (xa.trans hx (by omega))).1, guard_den,
          (x0a.trans hx (by omega)).val (Nat.lt_succ_self d), hv0, ite_eq_left hw]
        rfl
      · intro h
        rcases (sideOn_false μ cd ctx' r u d).mp h with h | h
        · exact (hon ctx' q (xa.trans hx (by omega))).2 h
        · rw [(x0a.trans hx (by omega)).val (Nat.lt_succ_self d), hv0] at h; exact h hw
      · rw [lets_out, zipIte_length _ _ _ m la lb]
        show Outcome.of (rest.run μ cd F (puts (jeb μ cd F c a b ctx d r) (d + 1 + a.width + b.width)
          (denOuts μ cd b.outs (jeb μ cd F c a b ctx d r) r)) (d + 1 + a.width + b.width + m) r (List Nat) K) = _
        rw [← hz]
        exact hrest
  | loop count init ws cw cr body rest ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    have x := Ext.puts d ctx (loopTup init.length (count.den μ cd ctx r) (denTup μ cd init.length init ctx r)
      (denOuts μ cd cw ctx r ++ denOuts μ cd cr ctx r)
      fun c t => body.tupOf μ cd F init.length c (init.length + cw.length + cr.length) t) (Nat.le_refl d)
    exact ih top B fs _ _ g u K tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
      (by rw [show d + init.length + rest.width = d + (init.length + rest.width) by omega]; exact hK)
  | forl count init ws cw cr body rest _ ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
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
    exact ih top B fs _ _ g u K tail hfit.2 (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
      (by rw [show d + init.length + rest.width = d + (init.length + rest.width) by omega]; exact hK)
  | fore count init cw cr body rest _ ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits, Bool.and_eq_true] at hfit
    obtain ⟨⟨⟨hsc, hlen⟩, hbf⟩, hrest⟩ := hfit
    have hlen := Nat.eq_of_beq_eq_true hlen
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    have x := Ext.puts d ctx (ended init.length (foreMay μ cd F count init cw cr body ctx r)) (Nat.le_refl d)
    have hnz : onOf μ cd u ctx r ≠ 0 := (hon ctx (.num 0) (Ext.refl d ctx)).2
    simp only [Dp.items, Dp.run]
    rcases fore_turns μ cd F body count init cw cr ctx r hi hsc hlen hbf with ⟨s, hs, hm⟩ | ⟨e, he, hm⟩
    · have hend : ended init.length (foreMay μ cd F count init cw cr body ctx r) = untup init.length s := by
        rw [hm]; exact ended_ok (untup_length _ _)
      have hr : raised (mayOf μ cd count init cw cr (body.datas (init.length + cw.length + cr.length))
          (fun c t => (body.turnProg (init.length + cw.length + cr.length)).den μ cd F c
            (init.length + cw.length + cr.length) t) ctx r) (onOf μ cd u ctx r) = none := by
        show raised (foreMay μ cd F count init cw cr body ctx r) _ = none
        rw [hm]; rfl
      rw [hs, loopE_none hr]
      show Outcome.of (rest.run μ cd F (puts ctx d (untup init.length s)) (d + init.length) r (List Nat) K) = _
      rw [← hend]
      exact ih top B fs _ _ g u K tail hrest (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
        (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
        (by rw [show d + init.length + rest.width = d + (init.length + rest.width) by omega]; exact hK)
    · have hr : raised (mayOf μ cd count init cw cr (body.datas (init.length + cw.length + cr.length))
          (fun c t => (body.turnProg (init.length + cw.length + cr.length)).den μ cd F c
            (init.length + cw.length + cr.length) t) ctx r) (onOf μ cd u ctx r) = some e := by
        show raised (foreMay μ cd F count init cw cr body ctx r) _ = some e
        rw [hm]
        show (if onOf μ cd u ctx r = 0 then none else some e) = some e
        rw [ite_eq_right hnz]
      rw [he, loopE_some hr]
      rfl
  | call idx args m rest ih =>
    intro top B fs d ctx g u K tail hfit hi hf hon hK
    simp only [Dp.fits] at hfit
    simp only [Dp.outs, Dp.flat, Dp.width] at hK
    simp only [Dp.items, Prog.out, Dp.run]
    have x := Ext.puts d ctx (F idx (denOuts μ cd args ctx r)) (Nat.le_refl d)
    exact ih top B fs _ _ g u K tail hfit (hi.ext x (Nat.le_add_right _ _)) (hf.ext x (Nat.le_add_right _ _))
      (fun ctx' q hx => hon ctx' q (x.trans hx (Nat.le_add_right _ _)))
      (by rw [show d + m + rest.width = d + (m + rest.width) by omega]; exact hK)

/-- DO. A `do` function's body that passes does what the body `Expr.lean`
    knows does: what is proved of that one's kernel is proved of the function. -/
theorem run_prog (μ : Nat) (cd : Call) (F : Fns) (r : Nat) (p : Dp) (h : p.fits true .nil [] 0 = true) :
    Outcome.of (p.run μ cd F .nil 0 r (List Nat) fun outs c => .ok (denOuts μ cd outs c r)) = p.prog.out μ cd F .nil 0 r :=
  run_items μ cd F r p true .nil [] 0 .nil (fun q => q) none _ _ h (fun _ _ hn => by cases hn)
    (fun _ _ hm => by cases hm) (fun _ _ _ => ⟨rfl, Nat.one_ne_zero⟩) rfl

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
  | .fore count init cw cr body rest, B, fs, d =>
    match body.unfit false (forB count cw B init.length) (forF count cw init.length)
        (init.length + cw.length + cr.length) with
    | some i => some i
    | none => rest.unfit top B fs (d + init.length)
  | .call _ _ m rest, B, fs, d => rest.unfit top B fs (d + m)

end Adder
