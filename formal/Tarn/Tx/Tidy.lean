/- What the way to a point says of the words there, used to leave out checks
   that hold, masks that change nothing, and shifts and sums with zero. A
   packed word that is overwritten field by field needs none of the masks
   that kept what the later fields take.

   The simpler entry is a proposal. `tidyOk` follows both entries side by
   side and holds for each node that the first one uses which node of the
   second has its value. `tidy_eval` proves that no run changes. What it
   goes by: how many bits each node can have, which tests came out how on
   this way, and which words are equal since. A fact ends with its arm. In a
   loop stays what was known before it, with the test of the turn. Where the
   arms of a `branch` meet, what was known before its test stays, and the
   words that every arm names there are whole words. -/
import Tarn.Tx.Fuse
import Tarn.Tx.Bounds

namespace Tarn.Tx.DAG
open Kernel

/-- The bytes are the end of the call: what stands after them never runs. -/
def Out.ends : Out → Bool
  | .ret | .revert => true
  | _ => false

/-! ### What is known -/

/-- Bit `n` of a set of nodes. -/
def bit (m n : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

def mark (m n : Nat) : Nat := Nat.lor m (Nat.shiftLeft 1 n)

/-- All bits of `a` are bits of `m`. -/
def inside (a m : Nat) : Bool := Nat.beq (Nat.land a m) a

/-- A mask over every number up to `m`. -/
def ones (m : Nat) : Nat := cond (Nat.beq m 0) 0 (2^(Nat.log2 m+1)-1)

/-- The two graphs, the node of `b` for each node of `a` that is used, and
    the bits a node of `a` can have where those are fewer than a word's. -/
structure Match where
  a : Ctx
  b : Ctx
  to : Trie Nat
  bits : Trie Nat

/-- What is known at a point. Nodes of `a` are below `top` and those of `b`
    below `tip`, so that no later word changes one. -/
structure Seen where
  /-- Nodes of `a` whose bits are checked. -/
  seen : Nat := 0
  /-- Full operand walks in the current buffer context. This memo never
      establishes a range or an equality. -/
  walked : Nat := 0
  /-- Nodes of `a` that are worth what their node of `b` is. -/
  done : Nat := 0
  top : Nat := 0
  tip : Nat := 0
  yes : List Nat := []
  no : List Nat := []
  caps : List (Nat × Nat) := []
  same : List (Nat × Nat) := []

namespace Match

variable (m : Match) (st : Seen)

def at_ (x : Nat) : Nat := (m.to.get x).getD 0

def claim (x : Nat) : Nat := (m.bits.get x).getD (W-1)

def capped (x : Nat) : List (Nat × Nat) → Nat → Nat
  | [],r => r
  | p::ps,r => capped x ps (cond (Nat.beq p.1 x) (Nat.land r p.2) r)

/-- The bits node `x` can have here. -/
def reach (x : Nat) : Nat := capped x st.caps (m.claim x)

def number (c : Ctx) (x : Nat) : Option Nat :=
  match c.node x with
  | some (.num v) => some v
  | _ => none

/-- A constant, or zero for what is none. -/
def least (x : Nat) : Nat := (number m.a x).getD 0

/-- The bits an operation leaves of words with such bits. -/
def range : Tarn.Op → List Nat → Nat
  | .and,[x,y] => Nat.land (m.reach st x) (m.reach st y)
  | .or,[x,y] | .xor,[x,y] => Nat.lor (m.reach st x) (m.reach st y)
  | .lt,[_,_] | .eq,[_,_] | .iszero,[_] => 1
  | .add,[x,y] => let t := m.reach st x + m.reach st y; cond (Nat.blt t W) (ones t) (W-1)
  | .mul,[x,y] => let t := m.reach st x * m.reach st y; cond (Nat.blt t W) (ones t) (W-1)
  | .div,[x,_] | .mod,[x,_] => ones (m.reach st x)
  | .shl,[k,x] => match number m.a k with
    | some s => Nat.land (Nat.shiftLeft (m.reach st x) s) (W-1)
    | none => W-1
  | .shr,[k,x] => match number m.a k with
    | some s => Nat.shiftRight (m.reach st x) s
    | none => W-1
  | _,_ => W-1

/-- The same for a node, where its operands are seen. -/
def own (x : Nat) : Option Nat :=
  match m.a.node x with
  | some (.num v) => cond (Nat.blt v W) (some v) none
  | some (.op o xs) => cond (allBelowB x xs && xs.all (bit st.seen) && Nat.beq xs.length o.arity)
      (some (m.range st o xs)) none
  | some (.ite c a b) => cond (allBelowB x [c,a,b] && bit st.seen a && bit st.seen b) (some (W-1)) none
  | some (.read y) => cond (Nat.blt y x) (some (W-1)) none
  | some (.keccak xs) | some (.hash xs _) => cond (allBelowB x xs) (some (W-1)) none
  | some (.word _) | some .size | some .value => some (W-1)
  | _ => none

/-- Node `x` of `a`, or one that is equal here, has the value of node `t`. -/
def like (x t : Nat) : Bool :=
  (bit st.done x && Nat.beq (m.at_ x) t) || st.same.any fun p =>
    (Nat.beq p.1 x && bit st.done p.2 && Nat.beq (m.at_ p.2) t) ||
    (Nat.beq p.2 x && bit st.done p.1 && Nat.beq (m.at_ p.1) t)

def among (x : Nat) (xs : List Nat) : Bool :=
  bit st.done x && xs.any fun y => bit st.done y && Nat.beq (m.at_ y) (m.at_ x)

def nonzero (x : Nat) : Bool :=
  !Nat.beq (m.least x) 0 || (bit st.done x && !Nat.beq ((number m.b (m.at_ x)).getD 0) 0) || m.among st x st.yes

def zero (x : Nat) : Bool :=
  (bit st.seen x && Nat.beq (m.reach st x) 0) ||
    (bit st.done x && Nat.beq ((number m.b (m.at_ x)).getD 1) 0) || m.among st x st.no

/-- Nodes `x` and `y` are one, or have one image. -/
def twins (x y : Nat) : Bool := Nat.beq x y || m.among st x [y]

/-- An operation with one value here. -/
def told : Tarn.Op → List Nat → Option Nat
  | .lt,[x,y] => cond (Nat.blt (m.reach st x) (m.least y)) (some 1) <|
      cond (Nat.ble (m.reach st y) (m.least x)) (some 0) <|
      match m.a.node x with
      | some (.op .add [u,v]) => cond (Nat.blt u x && Nat.blt v x && bit st.seen u && bit st.seen v &&
          (m.twins st u y || m.twins st v y) && Nat.blt (m.reach st u + m.reach st v) W) (some 0) none
      | _ => none
  | .iszero,[x] => cond (m.zero st x) (some 1) (cond (m.nonzero st x) (some 0) none)
  | _,_ => none

/-- An operation that leaves one of its operands, whose value `t` has. -/
def leaves (t : Nat) : Tarn.Op → List Nat → Bool
  | .and,[x,y] => (inside (m.reach st x) (m.least y) && m.like st x t) ||
      (inside (m.reach st y) (m.least x) && m.like st y t)
  | .or,[x,y] | .xor,[x,y] | .add,[x,y] => (Nat.beq (m.reach st y) 0 && m.like st x t) ||
      (Nat.beq (m.reach st x) 0 && m.like st y t)
  | .shl,[k,x] | .shr,[k,x] => Nat.beq (m.reach st k) 0 && m.like st x t
  | .eq,[x,y] => (Nat.beq (m.least x) 1 && Nat.ble (m.reach st y) 1 && m.like st y t) ||
      (Nat.beq (m.least y) 1 && Nat.ble (m.reach st x) 1 && m.like st x t)
  | _,_ => false

/-- The word that `x` is another name of. -/
def named (x : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | p::ps => cond (Nat.beq p.1 x) (some p.2) (named x ps)

/-- Node `t` is worth the bits of node `x` that are in `k`. -/
def cut : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | n+1,x,k,t => bit st.seen x && (
    (inside (m.reach st x) k && m.like st x t) ||
    (Nat.beq (Nat.land (m.reach st x) k) 0 && (match m.b.node t with | some (.num v) => Nat.beq v 0 | _ => false)) ||
    (match m.a.node x with
      | some (.op .and [p,q]) => Nat.blt p x && Nat.blt q x && match number m.a q with
        | some v => cut n p (Nat.land k v) t
        | none => match number m.a p with
          | some v => cut n q (Nat.land k v) t
          | none => false
      | some (.op .or [p,q]) => Nat.blt p x && Nat.blt q x && bit st.seen p && bit st.seen q && (
          (Nat.beq (Nat.land (m.reach st p) k) 0 && cut n q k t) ||
          (Nat.beq (Nat.land (m.reach st q) k) 0 && cut n p k t) ||
          match m.b.node t with
          | some (.op .or [u,v]) => Nat.blt u t && Nat.blt v t && cut n p k u && cut n q k v
          | _ => false)
      | some (.wvar _) => match named x st.same with
        | some y => cut n y k t
        | none => false
      | _ => false) ||
    (match m.b.node t with
      | some (.op .and [u,v]) => Nat.blt u t && Nat.blt v t && m.like st x u && match number m.b v with
        | some c => Nat.beq (Nat.land (m.reach st x) c) (Nat.land (m.reach st x) k)
        | none => false
      | _ => false))

/-- Node `t` of `b` is worth what node `i` of `a` is. -/
def pair (i t : Nat) : Bool :=
  match m.a.node i,m.b.node t with
  | some (.num v),some (.num w) | some (.word v),some (.word w) => Nat.beq v w
  | some .size,some .size | some .value,some .value => true
  | some (.ite c x y),some (.ite d a b) => allBelowB i [c,x,y] && allBelowB t [d,a,b] &&
      m.like st c d && m.like st x a && m.like st y b
  | some (.read x),some (.read y) => Nat.blt x i && Nat.blt y t && m.like st x y
  | some (.read x),some (.word off) =>
    Nat.blt x i && bit st.done x && (number m.b (m.at_ x)).any (Nat.beq off)
  | some (.keccak xs),some (.keccak ys) => allBelowB i xs && allBelowB t ys && Kernel.all2 (m.like st) xs ys
  | some (.hash xs c),some (.hash ys d) => decide (c = d) && allBelowB i xs && allBelowB t ys &&
      Kernel.all2 (m.like st) xs ys
  | some (.op o xs),some y => allBelowB i xs && ((match y with
      | .op o' ys => decide (o = o') && allBelowB t ys &&
        (Kernel.all2 (m.like st) xs ys || (o.comm && decide (xs.length = o.arity) &&
          Kernel.all2 (m.like st) (Kernel.swap2 xs) ys))
      | .num v => xs.all (bit st.seen) && (m.told st o xs).any (Nat.beq v)
      | _ => false) || (xs.all (bit st.seen) && m.leaves st t o xs) ||
      (bit st.seen i && m.cut st 24 i (W-1) t))
  | _,_ => false

/-- The bits of node `i` are what the match claims. -/
def see (i : Nat) (st : Seen) : Seen :=
  match m.own st i with
  | some v => cond (inside v (m.claim i)) {st with seen := mark st.seen i, top := max st.top (i+1)} st
  | none => st

def visit (i : Nat) (st : Seen) : Seen :=
  let st := m.see i st
  match m.to.get i with
  | some t => cond (m.pair st i t) {st with done := mark st.done i, top := max st.top (i+1), tip := max st.tip (t+1)} st
  | none => st

def visits : Nat → Nat → Seen → Seen
  | 0,_,st => st
  | n+1,i,st => visits n (i+1) (m.visit i st)

/-- What follows from node `x` being zero or not. -/
def know : Nat → Bool → Nat → Seen → Seen
  | 0,_,_,st => st
  | n+1,true,x,st => cond (bit st.seen x) (
      let st := {st with yes := x::st.yes}
      match m.a.node x with
      | some (.op o xs) => cond (allBelowB x xs) (match o,xs with
        | .iszero,[y] => know n false y st
        | .and,[p,q] | .mul,[p,q] => know n true q (know n true p st)
        | .lt,[p,q] => cond (bit st.seen p && bit st.seen q) {st with caps := (p,ones (m.reach st q))::st.caps} st
        | .eq,[p,q] => cond (bit st.seen p && bit st.seen q)
            {st with same := (p,q)::st.same, caps := (p,m.reach st q)::(q,m.reach st p)::st.caps} st
        | _,_ => st) st
      | _ => st) st
  | n+1,false,x,st => cond (bit st.seen x) (
      let st := {st with no := x::st.no}
      match m.a.node x with
      | some (.op o xs) => cond (allBelowB x xs) (match o,xs with
        | .iszero,[y] => know n true y st
        | .or,[p,q] => know n false q (know n false p st)
        | .shr,[k,y] => match number m.a k with
          | some d => cond (Nat.blt d 256 && bit st.seen y) {st with caps := (y,2^d-1)::st.caps} st
          | none => st
        | .lt,[p,q] => cond (bit st.seen p && bit st.seen q) {st with caps := (q,ones (m.reach st p))::st.caps} st
        | _,_ => st) st
      | _ => st) st

/-- Word `j` of `a` is bound, to a value with bits in `v`. -/
def one (v j : Nat) : Option Seen :=
  cond (Nat.ble st.top j && decide (m.a.node j = some (.wvar j)) && inside v (m.claim j) && inside v (W-1))
    (some {st with seen := mark st.seen j, top := j+1}) none

/-- The same with the word of `b` for it. -/
def both (v j : Nat) : Option Seen :=
  match m.to.get j with
  | some t => cond (Nat.ble st.tip t && decide (m.b.node t = some (.wvar t)))
      ((m.one st v j).map fun st => {st with done := mark st.done j, tip := t+1}) none
  | none => none

/-- The same with a word of `b` that can have another value. -/
def apart (v j : Nat) : Option Seen :=
  match m.to.get j with
  | some t => cond (Nat.ble st.tip t && decide (m.b.node t = some (.wvar t)))
      ((m.one st v j).map fun st => {st with tip := t+1}) none
  | none => none

/-- Whole words, one after another. -/
def boths : List Nat → Seen → Option Seen
  | [],st => some st
  | j::js,st => (m.both st (W-1) j).bind (boths js)

end Match

def Seen.has (st : Seen) (xs : List Nat) : Bool := xs.all (bit st.done)

/-- `n` nodes from `i` on. -/
def marks : Nat → Nat → Nat → Nat
  | 0,_,s => s
  | n+1,i,s => marks n (i+1) (mark s i)

/-- Those of `n` words from `i` on that the second entry has too, and the
    first of its nodes after them, or `t`. -/
def Match.kept (m : Match) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,s,t => (s,t)
  | n+1,i,s,t => match m.to.get i with
    | some x => kept m n (i+1) (mark s i) (x+1)
    | none => kept m n (i+1) s t

/-- What is known where the arms of a `branch` meet: what `st` says from
    before the test, and `n` words from `lo` on that every arm names. The
    second entry can leave out one that nothing reads after. Then only the
    first has it, and no fact of the second is about it. -/
def Match.meet (m : Match) (st : Seen) (n lo : Nat) : Seen :=
  let k := m.kept n lo st.done (m.at_ (lo-1)+1)
  {st with seen := marks n lo st.seen, done := k.1, top := lo+n, tip := k.2}

/-- All of `r` is known where `st` is. -/
def Seen.under (r st : Seen) : Bool :=
  inside r.seen st.seen && inside r.done st.done && Nat.ble st.top r.top && Nat.ble st.tip r.tip &&
  decide (st.yes.drop (st.yes.length-r.yes.length) = r.yes ∧ st.no.drop (st.no.length-r.no.length) = r.no ∧
    st.caps.drop (st.caps.length-r.caps.length) = r.caps ∧ st.same.drop (st.same.length-r.same.length) = r.same)

/-! ### The operands of an effect -/

def Read.map (f : Nat → Nat) : Read → Read
  | .slot k => .slot (f k)
  | .temp k => .temp (f k)
  | .blockhash k => .blockhash (f k)
  | .blobhash k => .blobhash (f k)
  | .data xs k => .data xs (f k)
  | q => q

/-- The bits a read can give. -/
def Read.width : Read → Nat
  | .caller | .address => 2^160-1
  | _ => W-1

def Ask.map (f : Nat → Nat) : Ask → Ask
  | .call a x g => .call (f a) (f x) (f g)
  | .callcode a x g => .callcode (f a) (f x) (f g)
  | .delegate a g => .delegate (f a) (f g)
  | .static a g => .static (f a) (f g)

def Look.map (f : Nat → Nat) : Look → Look
  | .gas => .gas
  | .balance a => .balance (f a)
  | .codeSize a => .codeSize (f a)
  | .codeHash a => .codeHash (f a)

def Input.args : Input → List Nat
  | .words xs => xs
  | .typed s xs => s::xs
  | .whole n => [n]
  | .tail s xs off len stop size => [s,off,len,stop,size] ++ xs

def Input.map (f : Nat → Nat) : Input → Input
  | .words xs => .words (xs.map f)
  | .typed s xs => .typed (f s) (xs.map f)
  | .whole n => .whole (f n)
  | .tail s xs off len stop size => .tail (f s) (xs.map f) (f off) (f len) (f stop) (f size)

def Init.args : Init → List Nat
  | .plain x => x.args
  | .image xs => xs

def Init.map (f : Nat → Nat) : Init → Init
  | .plain x => .plain (x.map f)
  | .image xs => .image (xs.map f)

def Lead.map (f : Nat → Nat) (l : Lead) : Lead := ⟨l.sel.map f,l.xs.map f⟩

def Lead.args (l : Lead) : List Nat := l.sel.toList ++ l.xs

def Out.args : Out → List Nat
  | .ret | .revert | .hash _ | .close => []
  | .log ts => ts
  | .ask q _ => q.args

def Tidying.args : Kernel.Node → List Nat
  | .op _ xs | .keccak xs | .hash xs _ => xs
  | .read x => [x]
  | .ite c x y => [c,x,y]
  | _ => []

/-! ### The steps of an open buffer

Both flows take the same steps, apart from guards proved on the way. This is all that is asked of
them: the checker of the code goes by the ends of the buffer that the second
one names. `follow` and `mirror` each have their own way to say what is known,
and `Pairing` is what the steps need of it. -/

/-- `at_` is the node of `b` for one of `a`, and `has` says that both are worth
    the same. `learn` adds a node and its image if it can, and `both` binds a
    word of each flow. -/
structure Pairing (σ : Type) where
  a : Ctx
  b : Ctx
  has : σ → Nat → Bool
  at_ : σ → Nat → Nat
  learn : σ → Nat → Nat → σ
  /-- How far to walk paired arguments before learning a node. A
      pairing with a fixed map already visits the source DAG in learn. -/
  searchDepth : Nat := 64
  both : σ → Nat → Nat → Option σ
  /-- Binds both words, which can differ. -/
  apart : σ → Nat → Nat → Option σ

  /-- A guard that already holds, and what is learned in one arm or turn. -/
  proved : σ → Nat → Bool := fun _ _ => false
  arm : σ → Bool → Nat → σ := fun st _ _ => st
  body : σ → Head → σ := fun st _ => st

namespace Pairing
variable {σ : Type} (c : Pairing σ)

/-- Node `y` for node `x`, after what they read. -/
def want : Nat → Nat → Nat → σ → σ
  | 0,_,_,st => st
  | n+1,x,y,st => cond (c.has st x && Nat.beq (c.at_ st x) y) st
      (c.learn (match c.a.node x,c.b.node y with
        | some p,some q => ((Tidying.args p).zip (Tidying.args q)).foldl (fun st z => want n z.1 z.2 st) st
        | _,_ => st) x y)

def wants (xs ys : List Nat) (st : σ) : σ := (xs.zip ys).foldl (fun st z => c.want c.searchDepth z.1 z.2 st) st

def boths : List Nat → List Nat → σ → Option σ
  | [],[],st => some st
  | j::js,q::qs,st => (c.both st j q).bind (boths js qs)
  | _,_,_ => none

/-- With how many first words two loops start that are not the same. They are
    where the lists end in memory, and those of both loops need not lie in one
    place. -/
def freed : List Nat → List Nat → σ → Nat
  | x::xs,y::ys,st => cond (c.has st x && Nat.beq (c.at_ st x) y) 0 (freed xs ys st + 1)
  | _,_,_ => 0

/-- The words of a turn, of which the first `free` can differ. -/
def turns : Nat → List Nat → List Nat → σ → Option σ
  | n+1,j::js,q::qs,st => (c.apart st j q).bind (turns n js qs)
  | _+1,_,_,_ => none
  | 0,js,qs,st => c.boths js qs st

/-- Prefer matching the next guard when its test is still present. -/
def skips (st : σ) (i : Nat) (b : Grow) : Bool :=
  c.proved st i && !(match b with
    | .require j _ _ => let st := c.wants [i] [j] st; c.has st i && Nat.beq (c.at_ st i) j
    | _ => false)

end Pairing

/-- The words that have to be the same. -/
def besides (free : Nat) (xs : List Nat) : List Nat := xs.drop free

/-- The same words before the bytes, and the same instruction takes them. `fin`
    checks what follows. -/
def Pairing.hands {σ : Type} (c : Pairing σ) (fin : σ → Bool) (l l' : Lead) (o o' : Out) (st : σ) : Bool :=
  let st := c.wants (l.args ++ o.args) (l'.args ++ o'.args) st
  decide (l' = l.map (c.at_ st)) && (l.args ++ o.args).all (c.has st) && match o,o' with
    | .ret,.ret | .revert,.revert => true
    | .log ts,.log ts' => decide (ts' = ts.map (c.at_ st)) && fin st
    | .hash j,.hash j' => (c.both st j j').any fin
    | .ask q j,.ask q' j' => decide (q' = q.map (c.at_ st)) && (c.both st j j').any fin
    | .close,.close => fin st
    | _,_ => false

/-- `turn` has the words that a turn of the loop around ends with and how many
    of the first can differ, and `fin` checks what follows the last step. -/
def Grow.copies {σ : Type} (c : Pairing σ) (fin : σ → Bool) :
    Grow → Grow → Option (Nat × List Nat × List Nat) → σ → Bool
  | .done _,b,turn,st => match b with
    | .done _ => turn.isNone && fin st
    | _ => false
  | .read q j p,b,turn,st => match b with
    | .read q' j' p' =>
      let st := c.wants q.args q'.args st
      decide (q' = q.map (c.at_ st)) && q.args.all (c.has st) && (c.both st j j').any (copies c fin p p' turn)
    | _ => false
  | .look q j p,b,turn,st => match b with
    | .look q' j' p' =>
      let st := c.wants q.args q'.args st
      decide (q' = q.map (c.at_ st)) && q.args.all (c.has st) && (c.both st j j').any (copies c fin p p' turn)
    | _ => false
  | .said off j p,b,turn,st => match b with
    | .said off' j' p' =>
      let st := c.wants [off] [off'] st
      decide (off' = c.at_ st off) && c.has st off && (c.both st j j').any (copies c fin p p' turn)
    | _ => false
  | .require i d p,b,turn,st =>
    if c.skips st i b then copies c fin p b turn st else match b with
    | .require i' d' p' =>
      let st := c.wants [i] [i'] st
      decide (i' = c.at_ st i ∧ d' = d) && c.has st i && copies c fin p p' turn (c.arm st true i)
    | _ => false
  | .fork i p q,b,turn,st => match b with
    | .fork i' p' q' =>
      let st := c.wants [i] [i'] st
      decide (i' = c.at_ st i) && c.has st i && copies c fin p p' turn (c.arm st true i) && copies c fin q q' turn (c.arm st false i)
    | _ => false
  | .put x _ p,b,turn,st => match b with
    | .put x' _ p' =>
      let st := c.wants [x] [x'] st
      decide (x' = c.at_ st x) && c.has st x && copies c fin p p' turn st
    | _ => false
  | .under x _ p,b,turn,st => match b with
    | .under x' _ p' =>
      let st := c.wants [x] [x'] st
      decide (x' = c.at_ st x) && c.has st x && copies c fin p p' turn st
    | _ => false
  | .write t x y p,b,turn,st => match b with
    | .write t' x' y' p' =>
      let st := c.wants [x,y] [x',y'] st
      decide (t' = t ∧ x' = c.at_ st x ∧ y' = c.at_ st y) && c.has st x && c.has st y && copies c fin p p' turn st
    | _ => false
  | .peek d i n _ j p,b,turn,st => match b with
    | .peek d' i' n' _ j' p' =>
      let st := c.wants [i,n] [i',n'] st
      decide (d' = d ∧ i' = c.at_ st i ∧ n' = c.at_ st n) && c.has st i && (c.both st j j').any (copies c fin p p' turn)
    | _ => false
  | .poke d i n _ x p,b,turn,st => match b with
    | .poke d' i' n' _ x' p' =>
      let st := c.wants [i,x,n] [i',x',n'] st
      decide (d' = d ∧ i' = c.at_ st i ∧ x' = c.at_ st x ∧ n' = c.at_ st n) && c.has st i && c.has st x && copies c fin p p' turn st
    | _ => false
  | .bytes off len _ _ p,b,turn,st => match b with
    | .bytes off' len' _ _ p' =>
      let st := c.wants [off,len] [off',len'] st
      decide (off' = c.at_ st off ∧ len' = c.at_ st len) && c.has st off && c.has st len && copies c fin p p' turn st
    | _ => false
  | .raw off len _ p,b,turn,st => match b with
    | .raw off' len' _ p' =>
      let st := c.wants [off,len] [off',len'] st
      decide (off' = c.at_ st off ∧ len' = c.at_ st len) && c.has st off && c.has st len && copies c fin p p' turn st
    | _ => false
  | .part n x _ _ p,b,turn,st => match b with
    | .part n' x' _ _ p' =>
      let st := c.wants [x] [x'] st
      decide (n' = n ∧ x' = c.at_ st x) && c.has st x && copies c fin p p' turn st
    | _ => false
  | .reply full len _ _ p,b,turn,st => match b with
    | .reply full' len' _ _ p' =>
      let st := c.wants [len] [len'] st
      decide (full' = full ∧ len' = c.at_ st len) && c.has st len && copies c fin p p' turn st
    | _ => false
  | .loop h _ _ p q,b,turn,st => match b with
    | .loop h' _ _ p' q' =>
      let st := c.wants (h.count::h.xs) (h'.count::h'.xs) st
      let free := c.freed h.xs h'.xs st
      decide (h'.count = c.at_ st h.count ∧ besides free h'.xs = (besides free h.xs).map (c.at_ st) ∧ h.js.Nodup ∧
        h'.js.Nodup ∧ h.js.length = h'.js.length) && c.has st h.count && (besides free h.xs).all (c.has st) &&
        ((c.both st h.i h'.i).bind (c.turns free h.js h'.js)).any fun st =>
          copies c fin p p' (some (free,h.js,h'.js)) (c.body st h) && copies c fin q q' turn st
    | _ => false
  | .built _ _ wide p l o q,b,turn,st => match b with
    | .built _ _ wide' p' l' o' q' => l'.across == l.across && Bool.beq wide'.isSome wide.isSome && copies c (c.hands (copies c fin q q' turn) l.lead l'.lead o o') p p' none st
    | _ => false
  | .take l _ o p,b,turn,st => match b with
    | .take l' _ o' p' =>
      let xs := l.extra.map Prod.fst
      let ys := l'.extra.map Prod.fst
      let st := c.wants xs ys st
      decide (l'.span = l.span ∧ ys = xs.map (c.at_ st)) && xs.all (c.has st) &&
        c.hands (copies c fin p p' turn) l.lead l'.lead o o' st
    | _ => false
  | .relay ok,b,_,_ => match b with
    | .relay ok' => decide (ok' = ok)
    | _ => false
  | .clear _ p,b,turn,st => match b with
    | .clear _ p' => copies c fin p p' turn st
    | _ => false
  | .next js ys,b,turn,st => match b,turn with
    | .next js' ys',some (free,us,vs) =>
      let st := c.wants ys ys' st
      decide (besides free ys' = (besides free ys).map (c.at_ st) ∧ js = us ∧ js' = vs ∧ ys.length = js.length ∧
        ys'.length = js'.length) && (besides free ys).all (c.has st)
    | _,_ => false
  | .leave js ys,b,turn,st => match b,turn with
    | .leave js' ys',some (free,us,vs) =>
      let st := c.wants ys ys' st
      decide (besides free ys' = (besides free ys).map (c.at_ st) ∧ js = us ∧ js' = vs ∧ ys.length = js.length ∧
        ys'.length = js'.length) && (besides free ys).all (c.has st)
    | _,_ => false

/-- The same with the words below the buffer and what takes the bytes. -/
def Pairing.built {σ : Type} (c : Pairing σ) (fin : σ → Bool) (s s' : Grow) (l l' : Lead) (o o' : Out) (st : σ) : Bool :=
  s.copies c (c.hands fin l l' o o') s' none st

/-- The first `n` nodes leave words, none by an array. -/
def allWords (c : Ctx) : Nat → Bool
  | 0 => true
  | n+1 => (match c.node n with | some x => wordy x | none => false) && allWords c n

/-- Whether some way writes bytes of any length. -/
def Flow.buffered : Flow → Bool
  | .built .. => true
  | .choose _ a b | .loop _ a b => a.buffered || b.buffered
  | .branch _ a b p => a.buffered || b.buffered || p.buffered
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .ask _ _ _ p | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => p.buffered
  | _ => false

/-- What `follow` takes for granted at a buffer: that all nodes of both graphs
    leave words. That is checked once for an entry `a` and not at each buffer. -/
def Match.worded (m : Match) (a : Flow) : Bool :=
  !a.buffered || allWords m.a m.a.nodes && allWords m.b m.b.nodes

namespace Match
variable (m : Match)

/-- A removed operand has no matching target. Record its visit locally
    without claiming the equality that `Seen.done` would certify. -/
def prepareAux : Nat → Nat → Seen × Nat → Seen × Nat
  | 0,_,s => s
  | n+1,i,s => if bit s.2 i then s else
    match m.a.node i with
    | some a =>
      let r := (Tidying.args a).foldl (fun t x => prepareAux n x t) s
      (m.visit i r.1,mark r.2 i)
    | none => s

/-- An identity can lose an operand, so visit the source even where the
    target has no corresponding child. -/
def prepare (n i : Nat) (st : Seen) : Seen :=
  (m.prepareAux n i (st,Nat.land st.seen st.done)).1

/-- Keep visits across consecutive writes, including removed subexpressions
    with no target ID. Reconsider operands after a binding or a new fact. -/
def learn (i : Nat) (st : Seen) : Seen :=
  let (r,walked) := m.prepareAux (i+1) i (st,st.walked ||| (st.seen &&& st.done))
  {r with walked}

/-- Refine the bit bound by the arithmetic that produced the word.
    Only checked operands can supply ranges. -/
def interval (st : Seen) : Nat → Nat → Bounds
  | 0,i => ⟨m.least i,m.reach st i⟩
  | k+1,i =>
    let made := match m.a.node i with
      | some (.op o [x]) => cond (Nat.blt x i && bit st.seen x)
          (Bounds.one o (interval st k x)) .any
      | some (.op o [x,y]) => cond (Nat.blt x i && Nat.blt y i && bit st.seen x && bit st.seen y)
          (Bounds.two o (interval st k x) (interval st k y)) .any
      | _ => .any
    ⟨Bounds.most (m.least i) made.lo,Bounds.least (m.reach st i) made.hi⟩

/-- The test can have a fresh number even when its two operands are
    the same as those of the loop test. -/
def earlier (st : Seen) (x y t : Nat) : Bool :=
  match m.a.node t with
  | some (.op .lt [u,v]) => Nat.blt u t && Nat.blt v t && m.twins st x u && m.twins st y v
  | _ => false

def proved (st : Seen) (i : Nat) : Bool :=
  let st := m.prepare 32 i st
  m.nonzero st i || match m.a.node i with
    | some (.op .lt [x,y]) => Nat.blt x i && Nat.blt y i &&
      (st.yes.any (m.earlier st x y) || (bit st.seen x && bit st.seen y &&
        Nat.blt (m.interval st 4 x).hi (m.interval st 4 y).lo))
    | _ => false

/-- A turn runs with the counter below the original count. Check that
    binding the carried words cannot change either operand. -/
def body (st : Seen) (h : Head) : Seen :=
  cond (decide (m.a.node h.i = some (.wvar h.i) ∧ m.a.node h.test = some (.op .lt [h.i,h.count])) &&
      Nat.blt h.i h.test && Nat.blt h.count h.i && h.js.all (Nat.blt h.i))
    (m.know 4 true h.test (m.visit h.test st)) st

end Match

def Match.pairing (m : Match) : Pairing Seen where
  a := m.a
  b := m.b
  has st x := bit st.done x && bit st.seen x
  at_ _ x := m.at_ x
  -- The map is known. A dependency of x always has a smaller index
  -- in a checked graph. Include x itself and visit shared nodes once.
  searchDepth := 1
  learn st x _ := m.learn x st
  proved := m.proved
  arm st y i := m.know 16 y i {st with walked := 0}
  body st h := m.body {st with walked := 0} h
  both st j q := cond (Nat.beq q (m.at_ j)) (m.both {st with walked := 0} (W-1) j) none
  apart st j q := cond (Nat.beq q (m.at_ j)) (m.apart {st with walked := 0} (W-1) j) none

/-! ### Side by side -/

/-- For each step of the first entry: the nodes before it, from `lo` on and
    below `hi`, and whether the second leaves the step out. The `other` of a
    `branch` has the words its arms name, then the other arm and the rest. That
    of a buffer has the nodes to look at again after it. -/
inductive Plan where
  | done
  | step (lo hi : Nat) (skip : Bool) (next other : Plan)

namespace Plan

def isDone : Plan → Bool | .done => true | _ => false
def lo : Plan → Nat | .step a .. => a | _ => 0
def size : Plan → Nat | .step a b .. => b-a | _ => 0
def skip : Plan → Bool | .step _ _ s .. => s | _ => false
def next : Plan → Plan | .step _ _ _ p _ => p | _ => .done
def other : Plan → Plan | .step _ _ _ _ p => p | _ => .done

end Plan

/-- Where a flow may end but goes on: at the end of a turn, with these words
    of both entries, or where arms meet, with this much known. -/
inductive Goal where
  | turn (js js' : List Nat)
  | join (st : Seen)

/-- What `follow` asks of the heads of two loops. -/
def Match.heads (m : Match) (st : Seen) (h h' : Head) : Bool :=
  decide (h'.i = m.at_ h.i ∧ h'.js = h.js.map m.at_ ∧ h'.xs = h.xs.map m.at_ ∧ h'.count = m.at_ h.count ∧ h'.quits = h.quits ∧
    h.i ∉ h.js ∧ h.js.Nodup ∧ h'.js.Nodup ∧ h.js.length = h.xs.length ∧
    m.a.node h.test = some (.op .lt [h.i,h.count])) &&
  st.has (h.count::h.xs) && bit st.seen h.count && Nat.blt h.i h.test && Nat.blt h.count h.test

/-- What is known in a turn, or after the last one. A turn that leaves says
    nothing of the count. -/
def Match.turn (m : Match) (yes : Bool) (h : Head) (st : Seen) : Seen :=
  cond (!yes && h.quits) st <|
  let st := m.know 4 yes h.test st
  cond (!yes && bit st.seen h.i && bit st.seen h.count) {st with same := (h.i,h.count)::st.same} st

/-- The false arm of a checked operation can be an explicit typed revert.
    Only literal Panic codes for arithmetic and division are eligible. -/
def Match.panic (m : Match) : Flow → Option Nat
  | .revert (.typed s [x]) =>
    match number m.a x with
    | some n => if number m.a s = some 0x4e487b71 ∧ (n = 17 ∨ n = 18) then some n else none
    | _ => none
  | _ => none

def panicBytes (n : Nat) := callData 0x4e487b71 [n]

/-- Either polarity of an ISZERO instruction witnesses opposite truth values. -/
def opposite (c : Ctx) (x y : Nat) : Bool :=
  Nat.blt x y && decide (c.node y = some (.op .iszero [x])) ||
  Nat.blt y x && decide (c.node x = some (.op .iszero [y]))

/-- The target rejects when either test fails. The suffix is checked only
    with the facts available after the first test succeeds. -/
def Match.combined (m : Match) (st : Seen) (i t suffix : Nat) : Bool :=
  bit st.done i && match m.b.node t with
  | some (.op .iszero [u]) => Nat.blt u t && match m.b.node u with
    | some (.op .or [x,y]) => allBelowB u [x,y] && opposite m.b (m.at_ i) x && opposite m.b suffix y
    | _ => false
  | _ => false

/-- Only constant-cost word arithmetic may run early on a failing call.
    In particular, neither the selector nor a dynamic load is such a word. -/
def Match.straight (m : Match) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,i => (match m.a.node i with
      | some (.num _) => true
      | some (.word off) => Nat.ble 4 off
      | some (.op op _) => op != .exp
      | _ => false) && m.straight n (i+1)

/-- A skipped step with a suffix in the side plan consumes one conjunct
    of the target guard. An ordinary check consumes the whole guard. -/
def Match.remaining (m : Match) (st : Seen) (pl : Plan) (i t : Nat) (d : List Nat) (p : Flow) : Option Flow :=
  if pl.skip then match pl.other with
    | .step suffix .. => if (d == panicBytes 17 || d == panicBytes 18) &&
        m.straight pl.next.size pl.next.lo && m.combined st i t suffix then
        some (.require suffix d p) else none
    | _ => none
  else if m.like st i t then some p else none

/-- An absolute difference used only to test whether two words are
    adjacent. The two aliases name the same join column. -/
def Match.adjacent (m : Match) (i : Nat) (p q : Flow) : Option (Nat × Nat × Nat) :=
  match p,q,m.a.node i with
  | .alias a j .pass,.alias b k .pass,some (.op .iszero [e]) => match m.a.node e with
    | some (.op .eq [l,z]) => match m.a.node l with
      | some (.op .lt [x,y]) =>
        if j = k ∧ e < i ∧ l < e ∧ z < e ∧ x < l ∧ y < l ∧ m.a.node z = some (.num 0) ∧
          x < a ∧ y < a ∧ x < b ∧ y < b ∧ m.a.node a = some (.op .sub [y,x]) ∧
          m.a.node b = some (.op .sub [x,y]) ∧ m.a.node (j+1) = some (.num 2) ∧
          m.a.node (j+2) = some (.op .lt [j,j+1]) then some (x,y,j) else none
      | _ => none
    | _ => none
  | _,_,_ => none

/-- Below x, adding one to the wrapped difference gives zero precisely
    at x-1. At and above x the bias is zero. -/
def Match.biased (m : Match) (x y t : Nat) : Bool :=
  match m.b.node t with
  | some (.op .lt [s,c]) => match m.b.node s with
    | some (.op .add [a,b]) =>
      let u := m.at_ x
      let v := m.at_ y
      decide (s < t ∧ c < t ∧ a < s ∧ b < s ∧ u < a ∧ v < a ∧ u < b ∧ v < b ∧
        m.b.node c = some (.num 2) ∧ m.b.node a = some (.op .sub [v,u]) ∧
        m.b.node b = some (.op .lt [v,u]))
    | _ => false
  | _ => false

def Match.distance (m : Match) (st : Seen) (i : Nat) (p q : Flow) : Option Seen :=
  (m.adjacent i p q).bind fun (x,y,j) =>
    if bit st.seen x && bit st.done x && bit st.done y && m.biased x y (m.at_ (j+2)) then
      (m.one st (W-1) j).map fun st =>
        {st with done := mark st.done (j+2), top := max st.top (j+3), tip := max st.tip (m.at_ (j+2)+1)}
    else none

/-- `b` does what `a` does up to `js`. -/
def follow (m : Match) (js : Goal) : Flow → Plan → Seen → Flow → Bool
  | .read q j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    cond pl.skip ((m.one st q.width j).any fun st => follow m js p pl.next st b) <| match b with
      | .read q' j' p' => decide (q' = q.map m.at_) && st.has q.args && Nat.beq j' (m.at_ j) &&
          (m.both st q.width j).any fun st => follow m js p pl.next st p'
      | _ => false
  | .write t x y p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .write t' x' y' p' => t == t' && m.like st x x' && m.like st y y' && follow m js p pl.next st p'
    | _ => false
  | .log d ts p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .log d' ts' p' => decide (d' = d.map m.at_ ∧ ts' = ts.map m.at_) && st.has d && st.has ts &&
        follow m js p pl.next st p'
    | _ => false
  | .require i d p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    cond (pl.skip && pl.other.isDone) (m.nonzero st i && follow m js p pl.next st b) <| match b with
      | .require i' d' p' => decide (d = d') &&
          (m.remaining st pl i i' d p').any (follow m js p pl.next (m.know 16 true i st))
      | _ => false
  | .revert x,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    decide (b = .revert (x.map m.at_)) && st.has x.args
  | .choose i p q,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    cond (pl.skip && pl.other.isDone) (m.nonzero st i && follow m js p pl.next st b) <| match b with
    | .choose i' p' q' => m.like st i i' && follow m js p pl.next (m.know 16 true i st) p' &&
        follow m js q pl.other (m.know 16 false i st) q'
    | .require t d r => (m.panic q).any fun n => decide (d = panicBytes n) &&
        (m.remaining st pl i t d r).any (follow m js p pl.next (m.know 16 true i st))
    | _ => false
  | .method p,pl,st,b => match b with
    | .method p' => follow m js p pl.next st p'
    | _ => false
  | .buffer dyn xs,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    decide (b = .buffer dyn (xs.map m.at_)) && st.has xs
  | .finish xs,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    decide (b = .finish (xs.map m.at_)) && st.has xs
  | .deploy xs,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    decide (b = .deploy (xs.map m.at_)) && st.has xs
  | .destroys x,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    decide (b = .destroys (m.at_ x)) && st.has [x]
  | .relay ok,_,_,b => decide (b = .relay ok)
  | .arg i j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .arg i' j' p' => Nat.beq i i' && Nat.beq j' (m.at_ j) &&
        (m.both st (W-1) j).any fun st => follow m js p pl.next st p'
    | _ => false
  | .closed pc xs j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .closed pc' xs' j' p' => decide (pc' = pc ∧ xs' = xs.map m.at_) && st.has xs && Nat.beq j' (m.at_ j) &&
        (m.both st (W-1) j).any fun st => follow m js p pl.next st p'
    | _ => false
  | .ask q x j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .ask q' x' j' p' => decide (q' = q.map m.at_ ∧ x' = x.map m.at_) && st.has q.args && st.has x.args &&
        Nat.beq j' (m.at_ j) && (m.both st 1 j).any fun st => follow m js p pl.next st p'
    | _ => false
  | .look q j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .look q' j' p' => decide (q' = q.map m.at_) && st.has q.args && Nat.beq j' (m.at_ j) &&
        (m.both st (W-1) j).any fun st => follow m js p pl.next st p'
    | _ => false
  | .code x off ids p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .code x' off' ids' p' => decide (ids' = ids.map m.at_) && Nat.beq x' (m.at_ x) && Nat.beq off' (m.at_ off) &&
        st.has [x,off] && (m.boths ids st).any fun st => follow m js p pl.next st p'
    | _ => false
  | .create x salt init j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .create x' salt' init' j' p' => decide (salt' = salt.map m.at_ ∧ init' = init.map m.at_) &&
        Nat.beq x' (m.at_ x) && st.has [x] && st.has salt.toList && st.has init.args && Nat.beq j' (m.at_ j) &&
        (m.both st (2^160-1) j).any fun st => follow m js p pl.next st p'
    | _ => false
  | .reply off j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .reply off' j' p' => m.like st off off' && Nat.beq j' (m.at_ j) &&
        (m.both st (W-1) j).any fun st => follow m js p pl.next st p'
    | _ => false
  | .alias y j p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    bit st.seen y && cond pl.skip
      ((m.one st (m.reach st y) j).any fun st => follow m js p pl.next
        (let st := {st with same := (j,y)::st.same}
         cond (bit st.done y && Nat.beq (m.at_ j) (m.at_ y)) {st with done := mark st.done j} st) b) (match b with
      | .alias y' j' p' => m.like st y y' && Nat.beq j' (m.at_ j) && (m.both st (m.reach st y) j).any fun st =>
          follow m js p pl.next {st with same := (j,y)::st.same} p'
      | _ => false)
  | .loop h p q,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .loop h' p' q' =>
      m.heads st h h' &&
        (m.both st (ones (m.reach st h.count)) h.i).any fun st => (m.boths h.js st).any fun st =>
        let st := m.visits (h.test+1-h.i) h.i st
        follow m (.turn h.js h'.js) p pl.next (m.turn true h st) p' && follow m js q pl.other (m.turn false h st) q'
    | _ => false
  | .next js' ys,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match js,b with
    | .turn is is',.next js'' ys' => decide (js' = is ∧ js'' = is' ∧ ys' = ys.map m.at_ ∧ ys.length = js'.length ∧
        js'.length = js''.length ∧ js'.Nodup ∧ js''.Nodup) && st.has ys
    | _,_ => false
  | .branch i p q r,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    cond pl.skip ((m.distance st i p q).any fun on => follow m js r pl.next on b) <| match b with
    | .branch i' p' q' r' =>
      let on := m.meet st pl.other.size pl.other.lo
      m.like st i i' && follow m (.join on) p pl.next (m.know 16 true i st) p' &&
        follow m (.join on) q pl.other.next (m.know 16 false i st) q' && follow m js r pl.other.other on r'
    | _ => false
  | .built _ _ s l o p,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    match b with
    | .built _ _ s' l' o' p' =>
        m.pairing.built (fun st => follow m js p pl.next (m.visits pl.other.size pl.other.lo st) p') s s' l l' o o' st
    | _ => false
  | .pass,_,st,b => match js,b with
    | .join on,.pass => on.under st
    | _,_ => false

/-- What shows that one entry does what another does. -/
structure Tidy where
  to : List (Option Nat)
  bits : List (Nat × Nat)
  plan : Plan

/-- A trie with nothing where the list has none. -/
def sparse (xs : List (Option Nat)) : Trie Nat :=
  (xs.foldl (fun (t : Trie Nat × Nat) a => (match a with | some a => t.1.put (t.2+1) t.2 a | none => t.1,t.2+1)) (.nil,0)).1

def Tidy.paired (t : Tidy) (a b : Entry) : Match :=
  ⟨bare a.nodes,bare b.nodes,sparse t.to,t.bits.foldl (fun t p => t.put (p.1+1) p.1 p.2) .nil⟩

def tidyOk (a b : Entry) (t : Tidy) : Bool :=
  a.plain && b.plain && (t.paired a b).worded a.body && follow (t.paired a b) (.turn [] []) a.body t.plan {} b.body

/-- `b` runs as `a` does, whatever follows the code. -/
def Entry.Same (b a : Entry) : Prop := ∀ image args, b.runWith image args = a.runWith image args

end Tarn.Tx.DAG
