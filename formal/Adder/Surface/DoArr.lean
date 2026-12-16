/-
A `do` function that keeps arrays, as the reader writes its body (`Ap`),
what the body means (`Ap.run`, which unfolds to the function's own term)
and the kernel of `Kernel.lean` it is (`Ap.kernel`). `ArrPlain.lean`
proves the kernel's outcome is the body's.

A value is a word or an array of words, Lean's own `Array Nat`:
`Array.replicate`, `a[i]!`, `a.set! i v`, `a.size` and the hash of
`arrBytes`. A `for` keeps words and arrays in its state, may break, and
its `i` is the count less the turns left; a function takes and gives
both. Each variable is named by the number the reader gave it.

What it does not do: field arithmetic and a hash of bytes of words are
not read here (`ecomp` refuses them). A call or loop that can fail
must be unconditional in its frame after
scheduling. Its turn may ask that an inner loop ran. A new array in
any frame needs a length below 2^256. An indexed loop needs the
same bound on its count.
-/
import Lean.Elab.Do.Basic
import Adder.Surface.Do
import Adder.KernelProps
import Adder.Surface.PreludeSpec
import Adder.Surface.SurfaceAbi

namespace Adder

/-- What a body gives: a word, or the array a variable names. -/
inductive Val where
  | w (e : E)
  | a (j : Nat)

/-- What a word is bound to. `idx x` is the `i` of a `for` whose count is
    variable `x`: the count less the turns left. -/
inductive WOp where
  | of (e : E)
  | aget (a : Nat) (i : E)
  | alen (a : Nat)
  | least (a b : E)
  | bpre (p : Precompile) (status : Bool) (a : Nat) (len : E) (lane : Nat)
  | apre (p : Precompile) (status : Bool) (a : Nat) (start count : E) (lane : Nat)
  | pre (p : Precompile) (status data : Bool) (args : E) (lane : Nat)
  | dhash (off len : E) (pref : Option E)
  | ahash (a : Nat) (s c : E) (w : Nat)
  | idx (x : Nat)
  | nat (o : NOp) (a b : E)

/-- What an array is bound to. -/
inductive AOp where
  | alit (table : List Nat)
  | anew (n v : E)
  | aset (a : Nat) (i v : E)

/-- The body of a `do` function that keeps arrays. `word` and `arr` bind
    variable `d`. `req` raises `data` where `c` holds, or with `orElse`
    where it does not. `join` runs `a` where `c` holds and `b` where it
    does not, and binds what they give, of kinds `ks` (an array where
    `true`), from variable `at_` on. `loop` is a `for`: its state is of
    kinds `ks` and starts as `init`; `body` has the state for variables 0
    up, then the words `cw`, the count where `wc`, and the arrays `ca`;
    it gives whether it breaks, a word, and then the next state. `call`
    is of function `f`. -/
inductive Ap where
  | ret (vals : List Val)
  | word (d : Nat) (o : WOp) (rest : Ap)
  | arr (d : Nat) (o : AOp) (rest : Ap)
  | req (orElse : Bool) (c : Cnd) (data : List Nat) (args : List E) (rest : Ap)
  | join (c : Cnd) (a b : Ap) (ks : List Bool) (at_ : Nat) (rest : Ap)
  | loop (count : E) (ks : List Bool) (init : List Val) (cw : List E) (wc : Bool) (ca : List Nat)
      (body : Ap) (at_ : Nat) (rest : Ap)
  | call (f : Nat) (args : List Val) (ks : List Bool) (at_ : Nat) (rest : Ap)

/-- What a body gives at its end. -/
def Ap.rets : Ap → List Val
  | .ret vals => vals
  | .word _ _ rest => rest.rets
  | .arr _ _ rest => rest.rets
  | .req _ _ _ _ rest => rest.rets
  | .join _ _ _ _ _ rest => rest.rets
  | .loop _ _ _ _ _ _ _ _ rest => rest.rets
  | .call _ _ _ _ rest => rest.rets

/-! ### What a body means -/

/-- The array a variable names: none where no binding names it. -/
def aval (ac : Trie (Array Nat)) (j : Nat) : Array Nat :=
  match ac.get j with
  | some a => a
  | none => #[]

def aputs (t : Trie (Array Nat)) : Nat → List (Array Nat) → Trie (Array Nat)
  | _, [] => t
  | d, v :: vs => aputs (t.put (d + 1) d v) (d + 1) vs

def WOp.den (μ : Nat) (cd : Call) : WOp → Trie Nat → Trie (Array Nat) → Nat → Nat
  | .of e, c, _, r => e.den μ cd c r
  | .aget a i, c, ac, r => (aval ac a)[i.den μ cd c r]!
  | .alen a, _, ac, _ => (aval ac a).size
  | .least a b, c, _, r => min (a.den μ cd c r) (b.den μ cd c r)
  | .bpre p status a n lane, c, ac, r =>
    Kernel.projectCall status (Kernel.preAt cd p (prefixBytes (aval ac a) (n.den μ cd c r)) lane)
  | .apre p status a s n lane, c, ac, r =>
    Kernel.projectCall status (Kernel.preAt cd p (arrBytes (aval ac a) (s.den μ cd c r) (n.den μ cd c r) 32) lane)
  | .pre p status data args lane, c, _, r =>
    let xs := args.dens μ cd c r
    Kernel.projectCall status (Kernel.preAt cd p
      (Kernel.callInput cd data xs) lane)
  | .dhash o n none, c, _, r => keccakBytes cd (dataBytes cd (o.den μ cd c r) (n.den μ cd c r))
  | .dhash o n (some x), c, _, r =>
    keccakBytes cd (wordBytes (x.den μ cd c r) ++ dataBytes cd (o.den μ cd c r) (n.den μ cd c r))
  | .ahash a s n w, c, ac, r => keccakBytes cd (arrBytes (aval ac a) (s.den μ cd c r) (n.den μ cd c r) w)
  | .nat o a b, c, _, r => o.den (a.den μ cd c r) (b.den μ cd c r)
  | .idx x, c, _, r => val c x - r

def AOp.den (μ : Nat) (cd : Call) : AOp → Trie Nat → Trie (Array Nat) → Nat → Array Nat
  | .alit table, _, _, _ => table.toArray
  | .anew n v, c, _, r => Array.replicate (n.den μ cd c r) (v.den μ cd c r)
  | .aset a i v, c, ac, r => (aval ac a).set! (i.den μ cd c r) (v.den μ cd c r)

/-- A value of a kind: a word, or an array where `true`. -/
def Ty : Bool → Type
  | false => Nat
  | true => Array Nat

/-- Values of these kinds as the function has them: one, or a tuple. -/
def StK : List Bool → Type
  | [] => Unit
  | [k] => Ty k
  | k :: k' :: ks => Ty k × StK (k' :: ks)

def Val.wd (μ : Nat) (cd : Call) : Val → Trie Nat → Nat → Nat
  | .w e, c, r => e.den μ cd c r
  | .a _, _, _ => 0

def Val.ad : Val → Trie (Array Nat) → Array Nat
  | .a j, ac => aval ac j
  | .w _, _ => #[]

def Val.ty (μ : Nat) (cd : Call) : (k : Bool) → Val → Trie Nat → Trie (Array Nat) → Nat → Ty k
  | false, v, c, _, r => v.wd μ cd c r
  | true, v, _, ac, _ => v.ad ac

def hdV : List Val → Val
  | [] => .w (.num 0)
  | v :: _ => v

/-- What a body gives, as the tuple the function has. -/
def packV (μ : Nat) (cd : Call) : (ks : List Bool) → List Val → Trie Nat → Trie (Array Nat) → Nat → StK ks
  | [], _, _, _, _ => ()
  | [k], vs, c, ac, r => Val.ty μ cd k (hdV vs) c ac r
  | k :: k' :: ks, vs, c, ac, r => (Val.ty μ cd k (hdV vs) c ac r, packV μ cd (k' :: ks) vs.tail c ac r)

/-- The words of a tuple, in order, and its arrays. -/
def wordsOf : (ks : List Bool) → StK ks → List Nat
  | [], _ => []
  | [false], s => [s]
  | [true], _ => []
  | false :: k' :: ks, s => s.1 :: wordsOf (k' :: ks) s.2
  | true :: k' :: ks, s => wordsOf (k' :: ks) s.2

def arrsOf : (ks : List Bool) → StK ks → List (Array Nat)
  | [], _ => []
  | [false], _ => []
  | [true], s => [s]
  | false :: k' :: ks, s => arrsOf (k' :: ks) s.2
  | true :: k' :: ks, s => s.1 :: arrsOf (k' :: ks) s.2

def ahd : List (Array Nat) → Array Nat
  | [] => #[]
  | a :: _ => a

/-- Words and arrays bound from variable `d` on, in the order of their kinds. -/
def bindL : List Bool → Nat → List Nat → List (Array Nat) → Trie Nat × Trie (Array Nat) → Trie Nat × Trie (Array Nat)
  | [], _, _, _, p => p
  | false :: ks, d, [], as, p => bindL ks (d + 1) [] as (p.1.put (d + 1) d 0, p.2)
  | false :: ks, d, w :: ws, as, p => bindL ks (d + 1) ws as (p.1.put (d + 1) d w, p.2)
  | true :: ks, d, ws, as, p => bindL ks (d + 1) ws as.tail (p.1, p.2.put (d + 1) d (ahd as))

/-- A word's variable is bound to the word itself, not to a place in the
    list: Lean's kernel, holding the function to its body, unfolds the
    taller of two terms first, and a lookup left standing is shorter than
    any arithmetic of the function's. -/
theorem bindL_word (ks : List Bool) (d : Nat) (ws : List Nat) (as : List (Array Nat))
    (p : Trie Nat × Trie (Array Nat)) :
    bindL (false :: ks) d ws as p = bindL ks (d + 1) ws.tail as (p.1.put (d + 1) d (nth ws 0), p.2) := by
  cases ws <;> rfl

/-- A tuple bound from variable `d` on. -/
def bindS (ks : List Bool) (d : Nat) (s : StK ks) (p : Trie Nat × Trie (Array Nat)) : Trie Nat × Trie (Array Nat) :=
  bindL ks d (wordsOf ks s) (arrsOf ks s) p

/-- The words among what a body gives, in order; its arrays; their kinds. -/
def wds (μ : Nat) (cd : Call) : List Val → Trie Nat → Nat → List Nat
  | [], _, _ => []
  | .w e :: vs, c, r => e.den μ cd c r :: wds μ cd vs c r
  | .a _ :: vs, c, r => wds μ cd vs c r

def ads : List Val → Trie (Array Nat) → List (Array Nat)
  | [], _ => []
  | .w _ :: vs, ac => ads vs ac
  | .a j :: vs, ac => aval ac j :: ads vs ac

def kinds : List Val → List Bool
  | [] => []
  | .w _ :: vs => false :: kinds vs
  | .a _ :: vs => true :: kinds vs

/-- What each function computes, by its number: its results, of the
    kinds asked, from its words and its arrays. -/
abbrev AFns := Nat → (ks : List Bool) → List Nat → List (Array Nat) → Except (List Nat) (StK ks)

def noAFns : AFns := fun _ ks _ _ => .ok (packV 0 ⟨fun _ => 0, 0, 0, {hash := fun _ => 0}⟩ ks [] .nil .nil 0)

/-- How a turn ends: the first it gives says whether it breaks, and the
    rest is the next state. -/
def endA (μ : Nat) (cd : Call) (ks : List Bool) (vals : List Val) (c : Trie Nat) (ac : Trie (Array Nat)) (t : Nat) :
    Except (List Nat) (ForInStep (StK ks)) :=
  .ok (stepOf ((hdV vals).wd μ cd c t) (packV μ cd ks vals.tail c ac t))

/-- The words a `for`'s body takes from outside: the count last, where it
    reads its `i`. -/
def cwAll (count : E) (cw : List E) (wc : Bool) : List E := cond wc (cw ++ [count]) cw

/-- What the body does, given what follows it: `K` of what it gives and
    the variables there. A requirement and a join are the function's own
    `if`, and a `for` its `loopExc`. -/
def Ap.run (μ : Nat) (cd : Call) (F : AFns) :
    Ap → Trie Nat → Trie (Array Nat) → Nat → (α : Type) →
      (List Val → Trie Nat → Trie (Array Nat) → Except (List Nat) α) → Except (List Nat) α
  | .ret vals, c, ac, _, _, K => K vals c ac
  | .word d o rest, c, ac, r, α, K => rest.run μ cd F (c.put (d + 1) d (o.den μ cd c ac r)) ac r α K
  | .arr d o rest, c, ac, r, α, K => rest.run μ cd F c (ac.put (d + 1) d (o.den μ cd c ac r)) r α K
  | .req true t data args rest, c, ac, r, α, K =>
    @_root_.ite _ (t.holds μ cd c r) (t.dec μ cd c r) (rest.run μ cd F c ac r α K) (.error (data ++ args.flatMap fun x => wordBytes (x.den μ cd c r)))
  | .req false t data args rest, c, ac, r, α, K =>
    @_root_.ite _ (t.holds μ cd c r) (t.dec μ cd c r) (.error (data ++ args.flatMap fun x => wordBytes (x.den μ cd c r))) (rest.run μ cd F c ac r α K)
  | .join t a b ks at_ rest, c, ac, r, α, K =>
    let K' := fun (vals : List Val) (c1 : Trie Nat) (a1 : Trie (Array Nat)) =>
      rest.run μ cd F (bindS ks at_ (packV μ cd ks vals c1 a1 r) (c, ac)).1
        (bindS ks at_ (packV μ cd ks vals c1 a1 r) (c, ac)).2 r α K
    @_root_.ite _ (t.holds μ cd c r) (t.dec μ cd c r) (a.run μ cd F c ac r α K') (b.run μ cd F c ac r α K')
  | .loop count ks init cw wc ca body at_ rest, c, ac, r, α, K =>
    Except.bind
      (loopExc (fun t s =>
          body.run μ cd F
            (bindS ks 0 s (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) c r),
              aputs .nil (ks.length + (cwAll count cw wc).length) (ca.map (aval ac)))).1
            (bindS ks 0 s (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) c r),
              aputs .nil (ks.length + (cwAll count cw wc).length) (ca.map (aval ac)))).2
            (min t (count.den μ cd c r)) (ForInStep (StK ks))
            fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t (count.den μ cd c r)))
        (count.den μ cd c r) (packV μ cd ks init c ac r))
      fun s => rest.run μ cd F (bindS ks at_ s (c, ac)).1 (bindS ks at_ s (c, ac)).2 r α K
  | .call f args ks at_ rest, c, ac, r, α, K =>
    Except.bind (F f ks (wds μ cd args c r) (ads args ac))
      fun s => rest.run μ cd F (bindS ks at_ s (c, ac)).1 (bindS ks at_ s (c, ac)).2 r α K

/-- The functions of a kernel, each its parameters' kinds and its body:
    function `i` is the first, and sees those before it. -/
def afnsOf (μ : Nat) (cd : Call) : List (List Bool × Ap) → Nat → AFns → AFns
  | [], _, F => F
  | (pk, body) :: l, i, F =>
    afnsOf μ cd l (i + 1) fun j ks ws as =>
      cond (Nat.beq j i)
        (body.run μ cd F (bindL pk 0 ws as (.nil, .nil)).1 (bindL pk 0 ws as (.nil, .nil)).2 0 (StK ks)
          fun vals c ac => .ok (packV μ cd ks vals c ac 0))
        (F j ks ws as)

/-! ### As a kernel

Each binding is a node and each variable the node it names. A choice is
`ite` or `aite` of what the two sides give. A `for` is a body whose state
is its words, then the words it takes from outside, and its arrays, then
those it takes; a node of the loop for each word and array it leaves.
The compiler says itself where it met what it does not compile (`ok`):
the proof is of a body it did not refuse. -/

/-- An expression as nodes, the first of them node `n`: whether it is
    compiled, the node that is its value, and the nodes. -/
structure EC where
  ok : Bool
  at_ : Nat
  nodes : List Kernel.Node

mutual
def ecomp : E → Trie Nat → Nat → Nat → EC
  | .var k, ci, _, n =>
    match ci.get k with
    | some i => ⟨true, i, []⟩
    | none => ⟨true, n, [.num 0]⟩
  | .arg o, _, _, n => ⟨true, n, [.word o]⟩
  | .num c, _, _, n => ⟨true, n, [.num c]⟩
  | .op1 o a, ci, sz, n =>
    let ra := ecomp a ci sz n
    ⟨ra.ok, n + ra.nodes.length, ra.nodes ++ [.op o [ra.at_]]⟩
  | .op2 o a b, ci, sz, n =>
    let ra := ecomp a ci sz n
    let rb := ecomp b ci sz (n + ra.nodes.length)
    ⟨ra.ok && rb.ok, n + ra.nodes.length + rb.nodes.length, ra.nodes ++ (rb.nodes ++ [.op o [ra.at_, rb.at_]])⟩
  | .op3 o a b c, ci, sz, n =>
    let ra := ecomp a ci sz n
    let rb := ecomp b ci sz (n + ra.nodes.length)
    let rc := ecomp c ci sz (n + ra.nodes.length + rb.nodes.length)
    ⟨ra.ok && rb.ok && rc.ok, n + ra.nodes.length + rb.nodes.length + rc.nodes.length,
      ra.nodes ++ (rb.nodes ++ (rc.nodes ++ [.op o [ra.at_, rb.at_, rc.at_]]))⟩
  | .ite c x y, ci, sz, n =>
    let rc := ecomp c ci sz n
    let rx := ecomp x ci sz (n + rc.nodes.length)
    let ry := ecomp y ci sz (n + rc.nodes.length + rx.nodes.length)
    ⟨rc.ok && rx.ok && ry.ok, n + rc.nodes.length + rx.nodes.length + ry.nodes.length,
      rc.nodes ++ (rx.nodes ++ (ry.nodes ++ [.ite rc.at_ rx.at_ ry.at_]))⟩
  | .read a, ci, sz, n =>
    let ra := ecomp a ci sz n
    ⟨ra.ok, n + ra.nodes.length, ra.nodes ++ [.read ra.at_]⟩
  | .size, _, _, n => ⟨true, n, [.size]⟩
  | .value, _, _, n => ⟨true, n, [.value]⟩
  | .turns, _, sz, n => ⟨true, n, [.wvar sz]⟩
  | .hash1 a, ci, sz, n =>
    let ra := ecomp a ci sz n
    ⟨ra.ok, n + ra.nodes.length, ra.nodes ++ [.keccak [ra.at_]]⟩
  | .hash2 a b, ci, sz, n =>
    let ra := ecomp a ci sz n
    let rb := ecomp b ci sz (n + ra.nodes.length)
    ⟨ra.ok && rb.ok, n + ra.nodes.length + rb.nodes.length, ra.nodes ++ (rb.nodes ++ [.keccak [ra.at_, rb.at_]])⟩
  | .hashOf parts cuts, ci, sz, n =>
    let rp := ecomps parts ci sz n
    ⟨rp.1, n + rp.2.2.length, rp.2.2 ++ [.hash rp.2.1 cuts]⟩
  | _, _, _, n => ⟨false, n, []⟩
termination_by structural e => e

/-- The words of a `hashOf` as nodes, one after another from node `n` on:
    whether each is compiled, the node of each, and the nodes. -/
def ecomps : E → Trie Nat → Nat → Nat → Bool × List Nat × List Kernel.Node
  | .more a rest, ci, sz, n =>
    let ra := ecomp a ci sz n
    let rr := ecomps rest ci sz (n + ra.nodes.length)
    (ra.ok && rr.1, ra.at_ :: rr.2.1, ra.nodes ++ rr.2.2)
  | _, _, _, _ => (true, [], [])
termination_by structural e => e
end

/-- What a body gives as nodes: those of its words, in order, and those of
    its arrays. -/
structure VC where
  ok : Bool
  ws : List Nat
  as : List Nat
  nodes : List Kernel.Node

def vcomp : List Val → Trie Nat → Trie Nat → Nat → Nat → VC
  | [], _, _, _, _ => ⟨true, [], [], []⟩
  | .w e :: vs, ci, ai, sz, n =>
    let re := ecomp e ci sz n
    let rv := vcomp vs ci ai sz (n + re.nodes.length)
    ⟨re.ok && rv.ok, re.at_ :: rv.ws, rv.as, re.nodes ++ rv.nodes⟩
  | .a j :: vs, ci, ai, sz, n =>
    let rv := vcomp vs ci ai sz n
    match ai.get j with
    | some i => ⟨rv.ok, rv.ws, i :: rv.as, rv.nodes⟩
    | none => ⟨false, rv.ws, rv.as, rv.nodes⟩

/-- A word's binding as nodes. The `i` of a `for` is read where `cnt`
    names the variable that holds its count. -/
def wcomp (B : Trie Nat) (cnt : Option Nat) (ci ai : Trie Nat) (sz n : Nat) : WOp → EC
  | .of e => ecomp e ci sz n
  | .aget a i =>
    let ri := ecomp i ci sz n
    match ai.get a with
    | some x => ⟨ri.ok, n + ri.nodes.length, ri.nodes ++ [.aget x ri.at_]⟩
    | none => ⟨false, n, []⟩
  | .alen a =>
    match ai.get a with
    | some x => ⟨true, n, [.alen x]⟩
    | none => ⟨false, n, []⟩
  | .least a b => ecomp (.ite (.op2 .lt a b) a b) ci sz n
  | .bpre p status a len lane =>
    let rl := ecomp len ci sz n
    match ai.get a with
    | some x => ⟨rl.ok, n + rl.nodes.length, rl.nodes ++ [.pre p status [.bytePrefix x rl.at_] lane]⟩
    | none => ⟨false, n, []⟩
  | .pre p status data args lane =>
    let rp := ecomps args ci sz n
    ⟨rp.1, n + rp.2.2.length, rp.2.2 ++ [.pre p status (Kernel.callParts data rp.2.1) lane]⟩
  | .dhash a b none =>
    let ra := ecomp a ci sz n
    let rb := ecomp b ci sz (n + ra.nodes.length)
    ⟨ra.ok && rb.ok, n + ra.nodes.length + rb.nodes.length,
      ra.nodes ++ (rb.nodes ++ [.hashOf [.data ra.at_ rb.at_]])⟩
  | .dhash b c (some a) =>
    let ra := ecomp a ci sz n
    let rb := ecomp b ci sz (n + ra.nodes.length)
    let rc := ecomp c ci sz (n + ra.nodes.length + rb.nodes.length)
    ⟨ra.ok && rb.ok && rc.ok, n + ra.nodes.length + rb.nodes.length + rc.nodes.length,
      ra.nodes ++ (rb.nodes ++ (rc.nodes ++ [.hashOf [.word ra.at_ 0 32, .data rb.at_ rc.at_]]))⟩
  | .apre p status a s c lane =>
    let rs := ecomp s ci sz n
    let rc := ecomp c ci sz (n + rs.nodes.length)
    match ai.get a with
    | some x => ⟨rs.ok && rc.ok, n + rs.nodes.length + rc.nodes.length,
        rs.nodes ++ (rc.nodes ++ [.pre p status [.arr x rs.at_ rc.at_ 32] lane])⟩
    | none => ⟨false, n, []⟩
  | .ahash a s c w =>
    let rs := ecomp s ci sz n
    let rc := ecomp c ci sz (n + rs.nodes.length)
    match ai.get a with
    | some x => ⟨rs.ok && rc.ok, n + rs.nodes.length + rc.nodes.length,
        rs.nodes ++ (rc.nodes ++ [.hashOf [.arr x rs.at_ rc.at_ w]])⟩
    | none => ⟨false, n, []⟩
  | .nat o a b =>
    let rc := ecomp (natE o false a b) ci sz n
    { rc with ok := natOk o false a b B [] && rc.ok }
  | .idx x =>
    match ci.get x with
    | some i => ⟨decide (cnt = some x), n + 1, [.wvar sz, .op .sub [i, n]]⟩
    | none => ⟨false, n, []⟩

/-- An expression has a bound below 2^256. -/
def hiBelow (B : Trie Nat) (e : E) : Bool :=
  match e.hi B with
  | some h => decide (h < W)
  | none => false

/-- Array bindings are pure even in a branch or a turn. A new array
    still needs a word-sized length. Physical placement is checked later. -/
def acomp (_top : Bool) (B : Trie Nat) (ci ai : Trie Nat) (sz n : Nat) : AOp → EC
  | .alit table =>
    ⟨decide (table.length < 2^32) && table.all (fun x => decide (x < W)), n, [.alit table]⟩
  | .anew m v =>
    let rm := ecomp m ci sz n
    let rv := ecomp v ci sz (n + rm.nodes.length)
    ⟨hiBelow B m && rm.ok && rv.ok && hiBelow B v, n + rm.nodes.length + rv.nodes.length,
      rm.nodes ++ (rv.nodes ++ [.anew rm.at_ rv.at_])⟩
  | .aset a i v =>
    let ri := ecomp i ci sz n
    let rv := ecomp v ci sz (n + ri.nodes.length)
    match ai.get a with
    | some x => ⟨ri.ok && rv.ok && hiBelow B v, n + ri.nodes.length + rv.nodes.length,
        ri.nodes ++ (rv.nodes ++ [.aset x ri.at_ rv.at_])⟩
    | none => ⟨false, n, []⟩

def WOp.hi (B : Trie Nat) : WOp → Option Nat
  | .of e => e.hi B
  | .least a b => hiMin (a.hi B) (b.hi B)
  | .nat o a b => some (natHi o a b B)
  | .alen _ | .idx _ | .dhash .. | .ahash .. | .apre .. | .bpre .. | .pre .. => some (W - 1)
  | .aget .. => some (W - 1)

/-- One bit per *word*. Unknown siblings need not invalidate a length. -/
def fitMask (B : Trie Nat) : List Val → List Bool
  | [] => []
  | .a _ :: vs => fitMask B vs
  | .w e :: vs => hiBelow B e :: fitMask B vs

def fitVals (B : Trie Nat) : List Val → List Bool → Bool
  | [], _ => true
  | .a _ :: vs, m => fitVals B vs m
  | .w e :: vs, m => (!m.headD false || hiBelow B e) && fitVals B vs m.tail

def fitBind : List Bool → Nat → Trie Nat → List Bool → Trie Nat
  | [], _, B, _ => B
  | true :: ks, d, B, m => fitBind ks (d + 1) B m
  | false :: ks, d, B, m =>
    fitBind ks (d + 1) (bput B d (if m.headD false then some (W - 1) else none)) m.tail

/-- Read each capture in the enclosing environment, never in the frame
    being built. -/
def captureB (B : Trie Nat) : List E → Nat → Trie Nat → Trie Nat
  | [], _, C => C
  | e :: es, d, C => captureB B es (d+1) (bput C d (e.hi B))

/-- Propose a loop invariant. Compilation checks the proposal against
    the actual output bounds, including nested frames and captures. -/
def Ap.fits : Ap → List Bool → Trie Nat → Nat → List Bool → Bool
  | .ret vs, ks, B, _, m => decide (kinds vs = ks) && fitVals B vs m
  | .word d o rest, ks, B, tp, m =>
    decide (tp ≤ d) && rest.fits ks (bput B d (o.hi B)) (d + 1) m
  | .arr _ _ rest, ks, B, tp, m | .req _ _ _ _ rest, ks, B, tp, m => rest.fits ks B tp m
  | .join _ a b js d rest, ks, B, tp, m =>
    let all := List.replicate js.length true
    decide (tp ≤ d) && a.fits js B tp all && b.fits js B tp all && rest.fits ks (fitBind js d B all) (d + js.length) m
  | .loop _ js _ _ _ _ _ d rest, ks, B, tp, m | .call _ _ js d rest, ks, B, tp, m =>
    decide (tp ≤ d) && rest.fits ks (fitBind js d B (List.replicate js.length true)) (d + js.length) m

def coversFit : List Bool → List Bool → Bool
  | [], _ => true
  | b :: bs, m => (!b || m.headD false) && coversFit bs m.tail

def preservesFit (ks : List Bool) (body : Ap) (m : List Bool) : Bool :=
  body.fits (false :: ks) (fitBind ks 0 .nil m) ks.length (false :: m)

def fitLoop (ks : List Bool) (init : List Val) (body : Ap) (B : Trie Nat) : List Bool :=
  let m := fitMask B init
  if m.contains true && preservesFit ks body m then m else []

def withFit (on : List Bool) (ks : List Bool) (d : Nat) (B : Trie Nat) : Trie Nat :=
  if on = [] then B else fitBind ks d B on

/-- How many words kinds name, and how many arrays. -/
def nF : List Bool → Nat
  | [] => 0
  | false :: ks => nF ks + 1
  | true :: ks => nF ks

def nT : List Bool → Nat
  | [] => 0
  | false :: ks => nT ks
  | true :: ks => nT ks + 1

/-- Nodes bound from variable `d` on, in the order of their kinds. -/
def bindI : List Bool → Nat → List Nat → List Nat → Trie Nat × Trie Nat → Trie Nat × Trie Nat
  | [], _, _, _, p => p
  | false :: ks, d, ws, as, p => bindI ks (d + 1) ws.tail as (p.1.put (d + 1) d (nth ws 0), p.2)
  | true :: ks, d, ws, as, p => bindI ks (d + 1) ws as.tail (p.1, p.2.put (d + 1) d (nth as 0))

/-- A body's parameters as its first nodes: its words, then its arrays. -/
def prelude (nW nA : Nat) : List Kernel.Node :=
  (List.range' 0 nW).map .wvar ++ (List.range' 0 nA).map .avar

def ites (c : Nat) : List Nat → List Nat → List Kernel.Node
  | x :: xs, y :: ys => .ite c x y :: ites c xs ys
  | _, _ => []

def aites (c : Nat) : List Nat → List Nat → List Kernel.Node
  | x :: xs, y :: ys => .aite c x y :: aites c xs ys
  | _, _ => []

/-- Whether a turn says it goes on with the number 0 as written: its
    loop then has no node that stops it. -/
def zeroFlag : List Val → Bool
  | .w e :: _ => e.isZero
  | _ => false

/-- A function of the kernel: its body's number, the kinds of its
    parameters and of its results. -/
abbrev FnTable := List (Nat × List Bool × List Bool × List Bool × Bool)

def fnAt : FnTable → Nat → Option (Nat × List Bool × List Bool × List Bool × Bool)
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => fnAt l i

/-- What a body asks. Where `run` is none, that node `k` is not zero, and
    `data` where it is. Else that a loop did not fail: `k` is a node of
    it, and `run` its body, its count and what it starts from. -/
structure AReq where
  k : Nat
  data : List Nat
  args : List Nat
  run : Option (Nat × Option Nat × List Nat × List Nat)

-- Missing or non-variable operands fail the node bound check.
def errIndex (ci : Trie Nat) (n : Nat) : E → Nat
  | .var k => (ci.get k).getD n
  | _ => n

def AReq.req (q : AReq) : Kernel.Req :=
  match q.run with
  | none => .nonzero q.k q.data q.args
  | some _ => .ran q.k

/-- Each requirement of a loop names a node of that loop. -/
def ransOk (g : List Kernel.Node) : List AReq → Bool
  | [] => true
  | q :: l =>
    (match q.run with
      | none => true
      | some (b, none, i, a) =>
        match Kernel.nodeAt g q.k with
        | some (.call b' i' a' _) => decide (b' = b) && decide (i' = i) && decide (a' = a)
        | _ => false
      | some (b, some c, i, a) =>
        match Kernel.nodeAt g q.k with
        | some (.loop b' c' i' a' _) => decide (b' = b) && decide (c' = c) && decide (i' = i) && decide (a' = a)
        | _ => false) && ransOk g l

/-- A requirement under the tests of the `if`s around it, the innermost
    first, each with the side taken: node `cur` where each test is as its
    side says, and else node `one`, which is 1. The nodes, the first of
    them node `pos`, and the node that is asked. -/
def gchain (one : Nat) : List (Nat × Bool) → Nat → Nat → List Kernel.Node × Nat
  | [], cur, _ => ([], cur)
  | (c, y) :: g, cur, pos =>
    ((cond y (Kernel.Node.ite c cur one) (Kernel.Node.ite c one cur)) :: (gchain one g pos (pos + 1)).1,
      (gchain one g pos (pos + 1)).2)

/-- The same from node `n` on, the 1 first; nothing where no test is around. -/
def gcomp (gd : List (Nat × Bool)) (q n : Nat) : List Kernel.Node × Nat :=
  match gd with
  | [] => ([], q)
  | _ :: _ => (.num 1 :: (gchain n gd q (n + 1)).1, (gchain n gd q (n + 1)).2)

/-- A body as nodes: whether it is compiled, the nodes, the bodies of its
    loops, what it asks, and the nodes of what it gives. -/
structure AFlat where
  ok : Bool
  nodes : List Kernel.Node
  bodies : List Kernel.Body
  reqs : List AReq
  ws : List Nat
  as : List Nat
  /-- Per-word bounds available even on speculative paths off the top. -/
  fit : List Bool

/-- A check-only loop has no state to project. Give `ran` a node of
    its own, projecting the first carried word. Nothing reads its value. -/
def loopWitness (ks : List Bool) (node : Kernel.Out → Kernel.Node) : List Kernel.Node :=
  if ks.isEmpty then [node (.word 0)] else []

/-- `gd`: the tests of the `if`s around, the innermost first, each with
    the side this is on. `top`: unconditional in the main body or a turn.
    `cnt`: the variable that holds the count of the `for` this is a turn
    of, where it reads its `i`. `B`: what bounds the variables. `tp`:
    every variable bound so far is below it. `nb`: the number of the next
    body. `ci`, `ai`: the nodes of the words and of the arrays. `sz`: the
    parameter that is the turns left. `n`: the number of the next node.

    A requirement on a side of an `if` is asked under the tests around it
    (`gcomp`), and a bound is learned only from one outside every `if`. A
    `for` whose turn asks is a loop that may fail: its body has the
    turn's requirements, and the kernel asks that it ran, outside every
    `if` and kept function. -/
def Ap.comp (fm : FnTable) :
    Ap → List (Nat × Bool) → Bool → Option Nat → Trie Nat → Nat → Nat → Trie Nat → Trie Nat → Nat → Nat → AFlat
  | .ret vals, _, _, _, B, _, _, ci, ai, sz, n =>
    let rv := vcomp vals ci ai sz n
    ⟨rv.ok, rv.nodes, [], [], rv.ws, rv.as, fitMask B vals⟩
  | .word d o rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n =>
    let ro := wcomp B cnt ci ai sz n o
    let f := rest.comp fm gd top cnt (bput B d (o.hi B)) (d + 1) nb (ci.put (d + 1) d ro.at_) ai sz (n + ro.nodes.length)
    ⟨decide (tp ≤ d) && ro.ok && f.ok, ro.nodes ++ f.nodes, f.bodies, f.reqs, f.ws, f.as, f.fit⟩
  | .arr d o rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n =>
    let ro := acomp top B ci ai sz n o
    let f := rest.comp fm gd top cnt B tp nb ci (ai.put (d + 1) d ro.at_) sz (n + ro.nodes.length)
    ⟨ro.ok && f.ok, ro.nodes ++ f.nodes, f.bodies, f.reqs, f.ws, f.as, f.fit⟩
  | .req orElse t data args rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n =>
    let rc := ecomp (cond orElse t.word t.nword) ci sz n
    let gc := gcomp gd rc.at_ (n + rc.nodes.length)
    let f := rest.comp fm gd top cnt (cond top (learnB (cond orElse (.not t) t) B tp) B) tp nb ci ai sz
      (n + rc.nodes.length + gc.1.length)
    ⟨((!top || gd.isEmpty) && (args.map (errIndex ci n)).all (· < n)) && rc.ok && f.ok && decide (rc.at_ < n + rc.nodes.length),
      rc.nodes ++ (gc.1 ++ f.nodes), f.bodies, ⟨gc.2, data, args.map (errIndex ci n), none⟩ :: f.reqs, f.ws, f.as, f.fit⟩
  | .join t a b ks at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n =>
    let rc := ecomp t.word ci sz n
    let fa := a.comp fm ((rc.at_, true) :: gd) false cnt B tp nb ci ai sz (n + rc.nodes.length)
    let fb := b.comp fm ((rc.at_, false) :: gd) false cnt B tp (nb + fa.bodies.length) ci ai sz
      (n + rc.nodes.length + fa.nodes.length)
    let n3 := n + rc.nodes.length + fa.nodes.length + fb.nodes.length
    let p := bindI ks at_ (List.range' n3 (nF ks)) (List.range' (n3 + nF ks) (nT ks)) (ci, ai)
    let f := rest.comp fm gd top cnt (withFit (List.zipWith (· && ·) fa.fit fb.fit) ks at_ B)
      (at_ + ks.length) (nb + fa.bodies.length + fb.bodies.length) p.1 p.2 sz
      (n3 + nF ks + nT ks)
    ⟨decide (tp ≤ at_) && rc.ok && fa.ok && fb.ok && decide (rc.at_ < n + rc.nodes.length) &&
        decide (kinds a.rets = ks) && decide (kinds b.rets = ks) && f.ok,
      rc.nodes ++ (fa.nodes ++ (fb.nodes ++ ((ites rc.at_ fa.ws fb.ws ++ aites rc.at_ fa.as fb.as) ++ f.nodes))),
      fa.bodies ++ (fb.bodies ++ f.bodies), fa.reqs ++ (fb.reqs ++ f.reqs), f.ws, f.as, f.fit⟩
  | .loop count ks init cw wc ca body at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n =>
    let cws := cwAll count cw wc
    let rc := ecomp count ci sz n
    let ri := vcomp init ci ai sz (n + rc.nodes.length)
    let rw := vcomp (cws.map .w) ci ai sz (n + rc.nodes.length + ri.nodes.length)
    let ra := vcomp (ca.map .a) ci ai sz 0
    let nW := nF ks + cws.length
    let nA := nT ks + ca.length
    let pb := bindI ks 0 (List.range' 0 (nF ks)) (List.range' nW (nT ks))
      (puts .nil ks.length (List.range' (nF ks) cws.length),
        puts .nil (ks.length + cws.length) (List.range' (nW + nT ks) ca.length))
    let fb := body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B cws ks.length (withFit (fitLoop ks init body B) ks 0 .nil))
      (ks.length + cws.length + ca.length) nb pb.1 pb.2 nW (nW + nA)
    let bd : Kernel.Body :=
      ⟨prelude nW nA ++ fb.nodes, fb.ws.tail ++ List.range' (nF ks) cws.length,
        fb.as ++ List.range' (nW + nT ks) ca.length, fb.reqs.map AReq.req,
        cond (zeroFlag body.rets) none (some (nth fb.ws 0))⟩
    let b := nb + fb.bodies.length
    let n4 := n + rc.nodes.length + ri.nodes.length + rw.nodes.length
    let p := bindI ks at_ (List.range' n4 (nF ks)) (List.range' (n4 + nF ks) (nT ks)) (ci, ai)
    let extra := loopWitness ks (Kernel.Node.loop b rc.at_ (ri.ws ++ rw.ws) (ri.as ++ ra.as))
    let f := rest.comp fm gd top cnt (withFit (fitLoop ks init body B) ks at_ B) (at_ + ks.length) (b + 1) p.1 p.2 sz (n4 + nF ks + nT ks + extra.length)
    let ask : List AReq :=
      cond fb.reqs.isEmpty [] [⟨n4, [], [], some (b, some rc.at_, ri.ws ++ rw.ws, ri.as ++ ra.as)⟩]
    ⟨decide (tp ≤ at_) && rc.ok && ri.ok && rw.ok && ra.ok && fb.ok && coversFit (fitLoop ks init body B) fb.fit.tail &&
        (ransOk bd.nodes fb.reqs && decide (fb.ws.tail.length = nF ks) && (fb.reqs.isEmpty || (top && gd.isEmpty && decide (0 < nF ks + nT ks + cws.length)))) &&
        decide (kinds init = ks) && decide (kinds body.rets = false :: ks) && (!wc || hiBelow B count) && f.ok,
      rc.nodes ++ (ri.nodes ++ (rw.nodes ++
        (((List.range' 0 (nF ks)).map (fun j => Kernel.Node.loop b rc.at_ (ri.ws ++ rw.ws) (ri.as ++ ra.as) (.word j)) ++
          (List.range' 0 (nT ks)).map (fun j => Kernel.Node.loop b rc.at_ (ri.ws ++ rw.ws) (ri.as ++ ra.as) (.arr j))) ++
            (extra ++ f.nodes)))),
      fb.bodies ++ (bd :: f.bodies), ask ++ f.reqs, f.ws, f.as, f.fit⟩
  | .call g args ks at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n =>
    let ra := vcomp args ci ai sz n
    let n1 := n + ra.nodes.length
    let p := bindI ks at_ (List.range' n1 (nF ks)) (List.range' (n1 + nF ks) (nT ks)) (ci, ai)
    match fnAt fm g with
    | some (b, pk, rk, mask, free) =>
      let f := rest.comp fm gd top cnt (withFit mask ks at_ B) (at_ + ks.length) nb p.1 p.2 sz (n1 + nF ks + nT ks)
      ⟨decide (tp ≤ at_) && ra.ok && decide (kinds args = pk) && decide (ks = rk) && (free || (top && gd.isEmpty)) && fitVals B args (List.replicate (nF pk) true) && f.ok,
        ra.nodes ++ (((List.range' 0 (nF ks)).map (fun j => Kernel.Node.call b ra.ws ra.as (.word j)) ++
          (List.range' 0 (nT ks)).map (fun j => Kernel.Node.call b ra.ws ra.as (.arr j))) ++ f.nodes),
        f.bodies, (cond free [] [⟨n1, [], [], some (b, none, ra.ws, ra.as)⟩]) ++ f.reqs, f.ws, f.as, f.fit⟩
    | none => ⟨false, [], [], [], [], [], []⟩

/-- The functions as bodies of the kernel, each after those of its own
    loops: the table of them, the bodies, and whether all were compiled. -/
def fnsComp : List (List Bool × Ap) → FnTable → List Kernel.Body → Bool → FnTable × List Kernel.Body × Bool
  | [], fm, Bs, ok => (fm, Bs, ok)
  | (pk, body) :: l, fm, Bs, ok =>
    let p := bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) (.nil, .nil)
    let fb := body.comp fm [] true none (fitBind pk 0 .nil (List.replicate (nF pk) true)) pk.length Bs.length p.1 p.2 (nF pk) (nF pk + nT pk)
    fnsComp l (fm ++ [(Bs.length + fb.bodies.length, pk, kinds body.rets, fb.fit, fb.reqs.isEmpty)])
      (Bs ++ (fb.bodies ++ [⟨prelude (nF pk) (nT pk) ++ fb.nodes, fb.ws, fb.as, fb.reqs.map AReq.req, none⟩]))
      (ok && fb.ok && ransOk (prelude (nF pk) (nT pk) ++ fb.nodes) fb.reqs)

/-- The body after its functions, compiled. -/
def Ap.flat (fns : List (List Bool × Ap)) (p : Ap) : AFlat :=
  p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 0

/-- The kernel of a `do` function that keeps arrays. -/
def Ap.kernel (μ : Nat) (fns : List (List Bool × Ap)) (p : Ap) : Kernel.Compiled :=
  ⟨(p.flat fns).nodes, (p.flat fns).ws, (fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies,
    (p.flat fns).reqs.map AReq.req, μ⟩

/-- The compiler refused nothing, the body gives words, and what it asks
    of a loop names the loop. -/
def Ap.checked (fns : List (List Bool × Ap)) (p : Ap) : Bool :=
  (fnsComp fns [] [] true).2.2 && (p.flat fns).ok && (p.flat fns).as.isEmpty &&
    ransOk (p.flat fns).nodes (p.flat fns).reqs

end Adder

namespace Adder.Surface

-- A frame can allocate a private buffer even when only a word escapes.
open Lean Elab Do in
private partial def callsAllocator (stx : Syntax) : DoElabM Bool := do
  if !stx.isIdent then return ← stx.getArgs.anyM callsAllocator
  if ((← getLCtx).findFromUserName? stx.getId).isSome then return false
  let env ← getEnv
  for (n, _) in ← resolveGlobalName stx.getId (enableLog := false) do
    unless (Adder.Read.plainFnLabels.getState env).contains n do continue
    let some (.defnInfo f) := env.find? n | continue
    if f.value.getUsedConstants.contains ``Array.replicate then return true
  return false

-- Lean expands an omitted else to an internal skip. Its ordinary do
-- elaborator can introduce a join whose two calls the reader inlines.
-- Finish each conditional write in a zero- or one-turn loop. Inspect
-- the assigned variables so helpers and multiple writes work as well as
-- set!. Never capture a break, continue or return from the enclosing block.
open Lean Elab Do Lean.Parser.Term.InternalSyntax in
@[scoped doElem_elab Lean.Parser.Term.doIf]
def joinWrite : DoElab := fun stx cont => do
  let .nonDuplicable := cont.kind | throwUnsupportedSyntax
  -- A value-producing if (let x ← if …) must return its branch value.
  unless (← instantiateMVars cont.resultType).isConstOf ``Unit do throwUnsupportedSyntax
  let `(doElem| if $c then $body:doSeq else $alt:doSeq) := stx | throwUnsupportedSyntax
  let info := (← inferControlInfoSeq body).alternative (← inferControlInfoSeq alt)
  if info.breaks || info.continues || info.returnsEarly then throwUnsupportedSyntax
  let ctx ← getLCtx
  let writesArray ← info.reassigns.toList.anyM fun a => do
    let some decl := ctx.findFromUserName? a | return false
    return (← instantiateMVars decl.type).isAppOf ``Array
  unless writesArray || (← callsAllocator body) || (← callsAllocator alt) do throwUnsupportedSyntax
  if let `(doSeq| skip) := alt then
    return ← elabDoElem (← `(doElem| for _ in [0:(if $c then 1 else 0)] do $body:doSeq)) cont
  -- An unconditional throw has no next loop state. Leave the failing
  -- arm in the ordinary join so the reader can handle it as a check.
  for arm in [body, alt] do
    if let some last := (Lean.Parser.Term.getDoElems arm).back? then
      if let `(doElem| throw $_) := last then throwUnsupportedSyntax
  -- Snapshot the condition before either arm can change its operands.
  -- Separate turns let both arms reuse the same region in sequence.
  elabDoSeq (← `(doSeq|
    let takeFirst : Nat := if $c then 1 else 0
    for _ in [0:takeFirst] do $body:doSeq
    for _ in [0:(if takeFirst = 0 then 1 else 0)] do $alt:doSeq)) cont

end Adder.Surface

namespace Adder.Prelude
attribute [scoped doElem_elab Lean.Parser.Term.doIf] Adder.Surface.joinWrite
end Adder.Prelude
