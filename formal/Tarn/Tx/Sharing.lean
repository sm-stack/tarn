/- Finds steps that several ways through an entry share and makes a region of
   them. Nothing here is trusted: `Mirror` compares each
   entry with the one before it, and `Regions` puts the calls back.

   There are three steps. `rejoin` gives a `choose` whose arms both go on
   with a copy of the rest that rest once, after a `branch`, so that a part is
   the same whether what follows it was copied or not. `tidied` simplifies the
   entry as it does without a region. `split` then takes the shared steps out.

   A region starts at a step and has whole steps of one way, a `branch` with
   all of its arms among them. It ends where the last one goes on. Its
   parameters are the words and the hashes from before it. What else it reads
   it computes again. A counted loop can move as a whole. Bytes of any
   length stay in their method, and what
   comes before and after them can be shared. -/
import Tarn.Tx.Mirror
import Tarn.Tx.Tidying
import Tarn.Tx.Parts
import Tarn.Tx.NodeText

namespace Tarn.Tx.DAG
open Kernel

/-- What follows a step that has one way on is `p` now. -/
def Flow.then_ : Flow → Flow → Flow
  | .read q j _,p => .read q j p
  | .write t x y _,p => .write t x y p
  | .log d ts _,p => .log d ts p
  | .branch i a b _,p => .branch i a b p
  | .require i d _,p => .require i d p
  | .method _,p => .method p
  | .arg i j _,p => .arg i j p
  | .closed pc xs j _,p => .closed pc xs j p
  | .ask q x j _,p => .ask q x j p
  | .look q j _,p => .look q j p
  | .code a off js _,p => .code a off js p
  | .create a salt x j _,p => .create a salt x j p
  | .reply off j _,p => .reply off j p
  | .alias y j _,p => .alias y j p
  | .built b i s l o _,p => .built b i s l o p
  | .loop h a _,p => .loop h a p
  | f,_ => f

namespace Sharing

/-- A flow and where its nodes stand. The nodes that a step has for itself
    start at `lo`, and `at_` is the one of its effect. -/
inductive Tree where
  /-- One step, with a `pass` in `f` for what follows it, and `more` words
      right after its own. -/
  | step (lo at_ more : Nat) (f : Flow) (rest : Tree)
  /-- An end, or the words of a join and a `pass`. -/
  | last (lo at_ : Nat) (f : Flow)
  | mark (rest : Tree)
  | fork (lo hi i : Nat) (yes no : Tree) (at_ : Nat)
  | meet (lo hi i : Nat) (yes no : Tree) (at_ words : Nat) (rest : Tree)
  /-- Where an arm goes on after a `branch` that the source does not have. -/
  | hole
  /-- Bytes of any length. The nodes up to `more` after `at_` are theirs, and so
      are `closes`, the choices of their loops, which stand after the rest. -/
  | bytes (lo at_ more : Nat) (closes : List Nat) (f : Flow) (rest : Tree)
  /-- They were the end. -/
  | shut
  /-- A loop with the effect of its head, a turn and what follows the last one.
      `at_` is the choice between them. -/
  | loop (lo head : Nat) (h : Head) (turn rest : Tree) (at_ : Nat)
  /-- The end of a turn, whose last effect is `at_`. -/
  | next (lo at_ : Nat) (f : Flow)
  /-- A region with these arguments, in the place of the nodes in between. -/
  | call (lo hi : Nat) (args : List Nat) (rest : Tree)
  deriving Inhabited

namespace Tree

def unmark : Tree → Tree
  | .mark t => t.unmark
  | t => t

/-- The flow alone. -/
def flow : Tree → Flow
  | .bytes _ _ _ _ f t => f.then_ t.flow
  | .shut => .pass
  | .loop _ _ h a t _ => .loop h a.flow t.flow
  | .next _ _ f => f
  | .step _ _ _ f t => f.then_ t.flow
  | .last _ _ f => f
  | .mark t => .method t.flow
  | .fork _ _ i a b _ => .choose i a.flow b.flow
  | .meet _ _ i a b _ _ t => .branch i a.flow b.flow t.flow
  | .hole => .pass
  | .call _ _ _ t => t.flow

/-- The effect of the first step. -/
def first : Tree → Option Nat
  | .step _ at_ .. | .meet _ _ _ _ _ at_ .. | .loop _ at_ .. => some at_
  | _ => none

/-- Where its nodes start. -/
def low : Tree → Nat
  | .step lo .. | .last lo .. | .fork lo .. | .meet lo .. | .call lo .. | .bytes lo .. | .loop lo .. | .next lo .. => lo
  | .mark t => t.low
  | .hole | .shut => 0

/-- What follows the first `n` steps. -/
def past : Nat → Tree → Tree
  | 0,t => t
  | n+1,.step _ _ _ _ t | n+1,.meet _ _ _ _ _ _ _ t | n+1,.loop _ _ _ _ t _ => t.past n
  | _,t => t

/-- The first node after the first step. -/
def after : Tree → Nat
  | .step _ at_ more .. => at_+more+1
  | .meet _ _ _ _ _ at_ words _ => at_+words+1
  | .loop _ _ _ _ t _ => t.low
  | t => t.low

end Tree

private abbrev Parse := StateT Nat (Except String)

/-- The flow of `src` with the places of its nodes. -/
private partial def parse (src : Array Kernel.Node) : Flow → Parse Tree
  | p => do
    let lo ← get
    let next : Parse Nat := do
      let mut k ← get
      while !(src[k]? matches some (.wvar _) | none) do k := k+1
      if src.size ≤ k then throw "an effect is missing"
      set (k+1)
      return k
    let ahead (more : Nat) (rest : Flow) : Parse Tree := do
      let k ← next
      set (k+1+more)
      return .step lo k more (p.then_ .pass) (← parse src rest)
    let on := ahead 0
    match p with
    | .read _ _ r | .write _ _ _ r | .log _ _ r | .require _ _ r | .arg _ _ r | .closed _ _ _ r | .ask _ _ _ r
    | .look _ _ r | .create _ _ _ _ r | .reply _ _ r => on r
    | .code _ _ js r => ahead js.length r
    | .method r => return .mark (← parse src r)
    | .loop h a b => do
      for j in h.i::h.js do unless (← next) == j do throw "a loop has other words"
      let head ← next
      modify (max (h.test+1))
      let a ← parse src a
      let b ← parse src b
      return .loop lo head h a b (← next)
    | .next _ ys => do
      for _ in [0:ys.length+1] do discard next
      return .next lo (← next) p
    | .built _ _ s _ o r => do
      let k ← next
      let mut last := k
      for _ in [0:s.lines + cond s.goes 1 0] do last ← next
      let rest ← if o.ends then pure .shut else parse src r
      let closes ← (List.range s.loops).mapM fun _ => next
      return .bytes lo k (last-k) closes (p.then_ .pass) rest
    | .choose i a b => do
      let hi := max lo (i+1)
      set hi
      let a ← parse src a
      let b ← parse src b
      return .fork lo hi i a b (← next)
    | .branch i a b r => do
      let hi := max lo (i+1)
      set hi
      let (x,y) := (← parse src a,← parse src b)
      let k ← next
      let words := (a.binds ++ b.binds).foldl (fun n j => max n (j-k)) 0
      set (k+1+words)
      return .meet lo hi i x y k words (← parse src r)
    | _ => return .last lo (← next) p

def treeOf (a : Entry) : Except String Tree := do
  let (t,n) ← (parse a.nodes.toArray a.body).run 0
  unless n == a.nodes.length do throw s!"{a.nodes.length-n} nodes after the last effect"
  return t

/-! ### An entry from a tree -/

private structure Out where
  nodes : Array Kernel.Node := #[]
  lines : Array String := #[]
  /-- The node of the source of each one. -/
  orig : Array (Option Nat) := #[]
  last : Option Nat := none
  /-- Where each node of the source is now. -/
  to : Array (Option Nat) := #[]

/-- What an entry is made from. `lines` is its text, or nothing where none is
    asked for. `live` has the nodes that a call leaves in its place, and
    `glue` the flow of one. -/
private structure Source where
  nodes : Array Kernel.Node
  lines : Array String
  live : Array Bool := #[]
  glue : List Nat → Flow → Flow := fun _ p => p

private abbrev Emit := ReaderT Source (StateT Out (Except String))

private def push (n : Kernel.Node) (line : String) (orig : Option Nat) : Emit Nat := modifyGet fun o =>
  (o.nodes.size,{o with nodes := o.nodes.push n, lines := o.lines.push line, orig := o.orig.push orig,
                        to := match orig with | some i => o.to.set! i (some o.nodes.size) | none => o.to})

private def moved (x : Nat) : Emit Nat := do
  let some y := ((← get).to[x]?).join | throw s!"node {x} is gone"
  return y

private def words (xs : List Nat) : String := String.join (xs.map (s!" {·}"))

/-- An effect with a line of its own. -/
private def effect (op : String) (xs : List Nat) (orig : Option Nat := none) : Emit Nat := do
  let o ← get
  let j ← push (.wvar o.nodes.size) s!"effect {op} {(o.last.map toString).getD "-"}{words xs}" orig
  modify ({· with last := some j})
  return j

/-- That of node `i` of the source. -/
private def told (i : Nat) : Emit Nat := do
  let some line := (← readThe Source).lines[i]? | effect "" [] (some i)
  let "effect"::op::_::xs := line.splitOn " " | throw s!"line {i} is no effect"
  effect op (← xs.mapM fun x => do
    let some x := x.toNat? | throw s!"line {i} has the operand {x}"
    moved x) (some i)

/-- A line in the middle of others that go together. It follows the one that it
    followed in the source. -/
private def within_ (i : Nat) : Emit Unit := do
  let some line := (← readThe Source).lines[i]? | discard <| told i
  let "effect"::_::prev::_ := line.splitOn " " | throw s!"line {i} is no effect"
  let some prev := prev.toNat? | throw s!"line {i} follows nothing"
  let prev ← moved prev
  modify ({· with last := some prev})
  discard <| told i

private def pure_ (i : Nat) : Emit Unit := do
  let some n := (← readThe Source).nodes[i]? | throw "a node is missing"
  if n matches .wvar _ then throw s!"word {i} is read where it is not bound"
  for x in Tidying.args n do discard <| moved x
  let to := (← get).to
  let n := Tidying.rename (fun x => (to[x]?.join).getD 0) n
  discard <| push n (← liftM (exportKernelNode n)) (some i)

private def range (lo hi : Nat) : Emit Unit := do for i in [lo:hi] do pure_ i

/-- Node `i` and what it reads, if it has no place yet. -/
private partial def need (i : Nat) : Emit Unit := do
  if ((← get).to[i]?).join.isSome then return
  let some n := (← readThe Source).nodes[i]? | throw "a node is missing"
  for x in Tidying.args n do need x
  pure_ i

/-- The step itself with the numbers that its nodes have now. The words of a
    join have none yet in its arms. -/
private def renamed (f : Flow) : Emit Flow := do
  let to := (← get).to
  return Tidying.Flow.map (fun x => ((to[x]?).join).getD (W+x)) f

/-- What a step reads, of a loop before its first turn. -/
def reads : Flow → List Nat
  | .loop h _ _ => h.start::h.count::h.xs
  | .next _ ys => ys
  | f =>
    let js := f.binds
    (Tidying.named (f.then_ .pass)).1.filter (!js.contains ·)

/-- Whether nodes are taken as they stand, or each when it is read. -/
private partial def emit (stands : Bool) : (n : Option Nat) → Tree → Emit (Nat × Flow)
  | n,t => do
    let before (lo hi : Nat) (xs : List Nat) : Emit Unit := if stands then range lo hi else xs.forM need
    let arm (t : Tree) : Emit (Nat × Flow) := do
      let o ← get
      let r ← emit stands none t
      modify fun u => {u with last := o.last, to := if stands then u.to else o.to}
      return r
    if n == some 0 then return (← effect "Back" [],.pass)
    let next := emit stands (n.map (· - 1))
    match t with
    | .step lo at_ more f r => do
      before lo at_ (reads f)
      for k in [0:more+1] do discard <| told (at_+k)
      let f ← renamed f
      let (e,p) ← next r
      return (e,f.then_ p)
    | .bytes lo at_ more closes f r => do
      unless stands do throw "bytes of any length in a region"
      range lo at_
      discard <| told at_
      for i in [at_+1:at_+more+1] do
        if (← readThe Source).nodes[i]? matches some (.wvar _) then within_ i else pure_ i
      let f ← renamed f
      let (e,p) ← next r
      closes.forM within_
      return (← (closes.getLast?.map moved).getD (pure e),f.then_ p)
    | .loop lo head h a b at_ => do
      unless stands do
        for i in reads (.loop h .pass .pass) do
          if i < lo then need i
      let through (lo hi : Nat) : Emit Unit := do for i in [lo:hi] do
        if (← readThe Source).nodes[i]? matches some (.wvar _) then discard <| told i else pure_ i
      through lo (max (head+1) (h.test+1))
      let f ← renamed (.loop h .pass .pass)
      let test ← moved h.test
      let (x,p) ← arm a
      let (y,q) ← if n.isNone then arm b else do
        let o ← get
        let result ← next b
        modify fun u => {u with last := o.last}
        pure result
      let .loop h _ _ := f | throw "no loop"
      return (← effect "Select" [test,x,y] (some at_),.loop h p q)
    | .next lo at_ f => do
      unless stands do
        for i in reads f do
          if i < lo then need i
      for i in [lo:at_+1] do
        if (← readThe Source).nodes[i]? matches some (.wvar _) then discard <| told i else pure_ i
      return (← moved at_,← renamed f)
    | .shut => do
      let some e := (← get).last | throw "nothing before an end"
      return (e,.pass)
    | .last lo at_ f => do
      before lo at_ (reads f)
      let e ← told at_
      return (e,← renamed f)
    | .mark r => do
      let (e,p) ← next r
      return (e,.method p)
    | .hole => return (← effect "Pass" [],.pass)
    | .fork lo hi i a b at_ => do
      before lo hi [i]
      let i ← moved i
      let (x,p) ← arm a
      let (y,q) ← arm b
      return (← effect "Select" [i,x,y] (some at_),.choose i p q)
    | .meet lo hi i a b at_ more r => do
      before lo hi [i]
      let i ← moved i
      let (x,p) ← arm a
      let (y,q) ← arm b
      discard <| effect "Join" [i,x,y] (some at_)
      for k in [0:more] do discard <| effect "Joined" [] (some (at_+1+k))
      let to := (← get).to
      let real (x : Nat) := if x < W then x else (to[x-W]?.join).getD 0
      let (e,r) ← next r
      return (e,.branch i (Tidying.Flow.map real p) (Tidying.Flow.map real q) r)
    | .call lo hi args r => do
      args.forM need
      let xs ← args.mapM moved
      discard <| effect "Enter" xs
      let s ← readThe Source
      for i in [lo:hi] do
        if s.live.getD i false && ((← get).to[i]?).join.isNone then pure_ i
      let (e,p) ← next r
      return (e,s.glue xs p)

/-- An entry, its text, and the node of the source of each. -/
structure Drawn where
  entry : Entry
  lines : Array String
  orig : Array (Option Nat)

private def draw (s : Source) (t : Tree) : Except String Drawn := do
  let ((_,p),o) ← ((emit true none t).run s).run {to := .replicate s.nodes.size none}
  return ⟨⟨o.nodes.toList,p⟩,o.lines,o.orig⟩

/-! ### The rest once -/

/-- Whether `a` is a copy of `b`, node for node. -/
private partial def copies (src : Array Kernel.Node) (a b : Tree) : Bool :=
  let (la,lb) := (a.unmark.low,b.unmark.low)
  let f (x : Nat) := if la ≤ x then x-la+lb else x
  let rec go (a b : Tree) : Bool :=
    let nodes (x hx y hy : Nat) := f x == y && hx-x == hy-y && (List.range (hx-x)).all fun k =>
      (src[x+k]?).map (Tidying.rename f) == src[y+k]?
    match a.unmark,b.unmark with
    | .step x i m p t,.step y j n q u => nodes x i y j && m == n && Tidying.Flow.map f p == q && go t u
    | .last x i p,.last y j q => nodes x i y j && Tidying.Flow.map f p == q
    | .fork x hx i s t _,.fork y hy j u v _ => nodes x hx y hy && f i == j && go s u && go t v
    | .meet x hx i s t _ m r,.meet y hy j u v _ n r' => nodes x hx y hy && f i == j && m == n && go s u && go t v && go r r'
    | .hole,.hole | .shut,.shut => true
    | _,_ => false
  go a b

/-- `t` with a `hole` for each copy of `rest`, and how many there are. -/
private partial def pierce (src : Array Kernel.Node) (rest : Tree) (t : Tree) : Tree × Nat :=
  if copies src t rest then (.hole,1) else match t with
    | .step lo i m f t => let (t,n) := pierce src rest t; (.step lo i m f t,n)
    | .meet lo hi i a b j m t => let (t,n) := pierce src rest t; (.meet lo hi i a b j m t,n)
    | .mark t => pierce src rest t
    | .bytes lo i m c f t => let (t,n) := pierce src rest t; (.bytes lo i m c f t,n)
    | .fork lo hi i a b j =>
      let (a,m) := pierce src rest a
      let (b,n) := pierce src rest b
      (.fork lo hi i a b j,m+n)
    | t => (t,0)

/-- No rest: an arm that fails, or that goes on already. -/
private def fails (t : Tree) : Bool :=
  match t.unmark with
  | .last _ _ (.revert _) | .last _ _ (.relay _) | .last _ _ (.alias ..) | .last _ _ .pass | .hole => true
  | _ => false

/-- The marks inside a `choose` that is a `branch` now go: no method starts
    there. -/
private def plain : Tree → Tree
  | .bytes lo i m c f t => .bytes lo i m c f (plain t)
  | .loop lo k h a t j => .loop lo k h a (plain t) j
  | .step lo i m f t => .step lo i m f (plain t)
  | .meet lo hi i a b j m t => .meet lo hi i a b j m (plain t)
  | .fork lo hi i a b j => .fork lo hi i (plain a) (plain b) j
  | .mark t => plain t
  | t => t

/-- A `choose` where one arm is what the other goes on with becomes a `branch`,
    if `pick` has its node. -/
private partial def rejoin (src : Array Kernel.Node) (pick : Nat → Bool) : Tree → Tree
  | .step lo i m f t => .step lo i m f (rejoin src pick t)
  | .meet lo hi i a b j m t => .meet lo hi i a b j m (rejoin src pick t)
  | .mark t => .mark (rejoin src pick t)
  | .bytes lo i m c f t => .bytes lo i m c f (rejoin src pick t)
  | .loop lo k h a t j => .loop lo k h a (rejoin src pick t) j
  | .fork lo hi i a b j =>
    let one (rest other : Tree) (build : Tree → Tree) : Option Tree :=
      if !pick j || fails rest || !rest.flow.deaf then none else
        let (t,n) := pierce src rest other
        if n == 0 then none else
          some (.meet lo hi i (build (rejoin src pick (plain t))) .hole j 0 (rejoin src pick (plain rest)))
    let swap : Tree → Tree
      | .meet lo hi i a b j m t => .meet lo hi i b a j m t
      | t => t
    match one b a id,one a b id with
    | some t,_ => t
    | none,some t => swap t
    | none,none => .fork lo hi i (rejoin src pick a) (rejoin src pick b) j
  | t => t

/-- The nodes of the `branch`es that `rejoin` made. -/
private def madeIn : Tree → List Nat
  | .step _ _ _ _ t | .mark t | .call _ _ _ t | .bytes _ _ _ _ _ t | .loop _ _ _ _ t _ => madeIn t
  | .meet _ _ _ a b j _ t => (if a matches .hole then [j] else if b matches .hole then [j] else []) ++ madeIn a ++ madeIn b ++ madeIn t
  | .fork _ _ _ a b _ => madeIn a ++ madeIn b
  | _ => []

/-! ### Steps that are the same -/

/-- The steps of one way between two forks. Each has what follows it. -/
private def runs : Tree → (steps : Array Tree) → List (Array Tree)
  | t,xs => match t with
    | .step _ _ _ _ r | .meet _ _ _ _ _ _ _ r | .loop _ _ _ _ r _ => runs r (xs.push t)
    | .fork _ _ _ a b _ => xs :: runs a #[] ++ runs b #[]
    | .mark r | .bytes _ _ _ _ _ r => xs :: runs r #[]
    | _ => [xs]

/-- A step without its nodes. -/
private def shape (t : Tree) : Flow :=
  Tidying.Flow.map (fun _ => 0) (match t with
    | .step _ _ _ f _ => f
    | .meet _ _ i a b _ _ _ => .branch i a.flow b.flow .pass
    | .loop _ _ h a _ _ => .loop h a.flow .pass
    | t => t.flow)

/-- What is found of a region while its steps are compared at all of its
    places. A tuple has a node for each of them. -/
private structure Found where
  bound : List (List Nat) := []
  params : Array (List Nat) := #[]
  seen : List (List Nat) := []

private def hashes : Kernel.Node → Bool
  | .keccak _ | .hash .. => true
  | _ => false

private def across (xss : List (List Nat)) : Except String (List (List Nat)) := do
  let n := (xss.head?.map List.length).getD 0
  unless xss.all (·.length == n) do throw "steps with other operands"
  return (List.range n).map fun k => xss.map fun xs => xs.getD k 0

/-- The nodes of a tuple are worth the same, but for the parameters. -/
private partial def visit (src : Array Kernel.Node) (starts : List Nat) (xs : List Nat) : StateT Found (Except String) Unit := do
  let f ← get
  if f.seen.contains xs || f.bound.contains xs || f.params.contains xs then return
  let nodes := xs.map fun x => src.getD x (.num 0)
  let outer := (xs.zip starts).all fun (x,s) => x < s
  if nodes.all (· matches .wvar _) || nodes.all hashes then
    if outer then
      if (f.params.toList.zip (List.range f.params.size)).any fun (ys,_) => ys.head? == xs.head? then
        throw "one node stands for two parameters"
      set {f with params := f.params.push xs}
      return
    if nodes.all (· matches .wvar _) then throw "a word of another place"
  let blank := nodes.map (Tidying.rename fun _ => 0)
  unless blank.all (some · == blank.head?) do throw "steps over other nodes"
  for ys in ← across (nodes.map Tidying.args) do visit src starts ys
  modify fun f => {f with seen := xs :: f.seen}

private partial def alongside (src : Array Kernel.Node) (starts : List Nat) (n : Option Nat) (ts : List Tree) :
    StateT Found (Except String) Unit := do
  if n == some 0 then return
  let see (fs : List Flow) := do for xs in ← across (fs.map reads) do visit src starts xs
  let bind (fs : List Flow) := do
    let js ← across (fs.map (·.binds))
    modify fun f => {f with bound := js ++ f.bound}
  let on := alongside src starts (n.map (· - 1))
  match ts.head? with
  | some (.step ..) => do
    let steps ← ts.mapM fun | .step _ _ _ f r => pure (f,r) | _ => throw "other steps"
    see (steps.map (·.1)); bind (steps.map (·.1)); on (steps.map (·.2))
  | some (.loop ..) => do
    let loops ← ts.mapM fun | .loop _ _ h a b _ => pure (h,a,b) | _ => throw "other steps"
    let heads := loops.map fun (h,_,_) => Flow.loop h .pass .pass
    see heads
    bind heads
    alongside src starts none (loops.map (·.2.1))
    on (loops.map (·.2.2))
  | some (.last ..) | some (.next ..) => do
    let ends ← ts.mapM fun | .last _ _ f | .next _ _ f => pure f | _ => throw "other steps"
    see ends; bind ends
  | some (.fork ..) => do
    let forks ← ts.mapM fun | .fork _ _ i a b _ => pure (i,a,b) | _ => throw "other steps"
    visit src starts (forks.map (·.1))
    alongside src starts none (forks.map (·.2.1)); alongside src starts none (forks.map (·.2.2))
  | some (.meet ..) => do
    let meets ← ts.mapM fun | .meet _ _ i a b _ _ r => pure (i,a,b,r) | _ => throw "other steps"
    visit src starts (meets.map (·.1))
    alongside src starts none (meets.map (·.2.1)); alongside src starts none (meets.map (·.2.2.1))
    on (meets.map (·.2.2.2))
  | some (.hole) => unless ts.all (· matches .hole) do throw "other steps"
  | _ => throw "no steps for a region"

/-- Where a region is: the effects of its first step at each place, and how many
    steps it has. -/
structure Sites where
  starts : List Nat
  steps : Nat
  deriving Repr, BEq

/-- Each place with the steps from it on. -/
private partial def places (starts : List Nat) : Tree → List Tree
  | t => (if t.first.any starts.contains then [t] else []) ++ match t with
    | .step _ _ _ _ r | .meet _ _ _ _ _ _ _ r | .mark r | .bytes _ _ _ _ _ r | .loop _ _ _ _ r _ => places starts r
    | .fork _ _ _ a b _ => places starts a ++ places starts b
    | _ => []

private def parameters (src : Array Kernel.Node) (ts : List Tree) (n : Nat) : Except String (Array (List Nat)) := do
  let (_,f) ← (alongside src (ts.map (·.low)) (some n) ts).run {}
  return f.params

/-- A region is a call, and so are its arguments. It has to have this many steps
    at this many places. -/
private def fewest := 3

/-- The steps to share: around a `branch` that as many ways have as can be, with
    all steps beside it that are the same there. Of several the one that saves
    most. -/
private def choose (src : Array Kernel.Node) (t : Tree) : Option Sites := Id.run do
  let anchor (step : Tree) := step matches .meet .. | .loop ..
  let all := (runs t #[]).toArray.filter (·.any anchor)
  let mut groups : Array (Flow × Array (Array Tree × Nat)) := #[]
  for r in all do
    for i in [0:r.size] do
      if anchor (r.getD i .hole) then
        let s := shape (r.getD i .hole)
        match groups.findIdx? (·.1 == s) with
        | some k => groups := groups.modify k fun (s,xs) => (s,xs.push (r,i))
        | none => groups := groups.push (s,#[(r,i)])
  let mut best : Option (Nat × Sites) := none
  for (_,xs) in groups do
    if xs.size < fewest then continue
    let same (k : Int) : Bool :=
      let at_ := xs.map fun (r,i) => if (i : Int)+k < 0 then none else (r[((i : Int)+k).toNat]?).map shape
      at_.all fun s => s.isSome && s == at_.getD 0 none
    let mut back := 0
    while same (-((back+1 : Nat) : Int)) do back := back+1
    let mut on := 0
    while same ((on+1 : Nat) : Int) do on := on+1
    let mut found : Option (Sites × Nat) := none
    for b in (List.range (back+1)).reverse do
      for f in (List.range (on+1)).reverse do
        if found.isNone then
          let ts := xs.toList.map fun (r,i) => r.getD (i-b) .hole
          let n := b+f+1
          let s : Sites := ⟨ts.filterMap Tree.first,n⟩
          -- One call at most on a way.
          let apart := ts.all fun t => (places s.starts (t.past 1)).isEmpty
          if apart && (parameters src ts n).toOption.isSome then found := some (s,b)
    if let some (s,b) := found then
      let size := ((xs.toList.head?.map fun (r,i) => (List.range s.steps).foldl
        (fun k j => k + Flow.steps (shape (r.getD (i-b+j) .hole))) 0).getD 0)
      let saved := (xs.size-1)*size
      if size < fewest then continue
      if best.all (·.1 < saved) then best := some (saved,s)
  return best.map (·.2)

/-! ### A region -/

/-- The nodes that are read outside of the places. -/
private def readBy (src : Array Kernel.Node) (t : Tree) : Array Bool := Id.run do
  let rec go : Tree → List Nat
    | .step _ _ _ f r | .bytes _ _ _ _ f r => reads f ++ go r
    | .last _ _ f | .next _ _ f => reads f
    | .loop _ _ h a r _ => h.test::h.up::reads (.loop h .pass .pass) ++ go a ++ go r
    | .mark r => go r
    | .fork _ _ i a b _ => i :: go a ++ go b
    | .meet _ _ i a b _ _ r => i :: go a ++ go b ++ go r
    | .hole | .shut => []
    | .call _ _ xs r => xs ++ go r
  let mut live := Array.replicate src.size false
  for x in go t do live := live.setIfInBounds x true
  for k in [0:src.size] do
    let i := src.size-1-k
    if live.getD i false then for x in Tidying.args (src.getD i (.num 0)) do live := live.setIfInBounds x true
  return live

private partial def withCalls (s : Sites) (args : List (Nat × List Nat)) : Tree → Tree
  | t => match t.first.bind (args.lookup ·) with
    | some xs => .call t.low (t.past (s.steps-1)).after xs (withCalls s args (t.past s.steps))
    | none => match t with
      | .step lo i m f r => .step lo i m f (withCalls s args r)
      | .meet lo hi i a b j m r => .meet lo hi i a b j m (withCalls s args r)
      | .mark r => .mark (withCalls s args r)
      | .bytes lo i m c f r => .bytes lo i m c f (withCalls s args r)
      | .loop lo k h a r j => .loop lo k h a (withCalls s args r) j
      | .fork lo hi i a b j => .fork lo hi i (withCalls s args a) (withCalls s args b) j
      | t => t

/-- An entry that has its shared steps at each call, over nodes that all calls
    have in common. The nodes from `base` on are those of the region, and the
    first ones its parameters. -/
structure Split where
  entry : Entry
  base : Nat
  params : Nat
  /-- The steps of the region, which end in one `pass`. -/
  body : Flow
  steps : Nat
  /-- The places of the return addresses, in the order of the calls. -/
  enters : List Nat
  /-- The node of the other entry of each node before `base`. -/
  orig : Array (Option Nat)
  main : Array String
  region : Array String

def split (a : Entry) (lines : Array String) (s : Sites) : Except String Split := do
  let src := a.nodes.toArray
  let t ← treeOf a
  let ts := places s.starts t
  unless ts.length == s.starts.length do throw "a place of the region is missing"
  let some one := ts.head? | throw "no place for a region"
  let params ← parameters src ts s.steps
  let args := ts.zipIdx.filterMap fun (t,k) => t.first.map fun i => (i,params.toList.map (·.getD k 0))
  -- The region, from its first place.
  let region : Emit (Nat × Flow) := do
    for xs in params do
      let j ← effect s!"Param({(← get).nodes.size})" [] xs.head?
      discard <| pure j
    emit false (some s.steps) one
  let source : Source := {nodes := src, lines}
  let ((_,body),r) ← (region.run source).run {to := .replicate src.size none}
  let tree := withCalls s args t
  let live := readBy src tree
  for t in ts do
    for i in [t.low:(t.past (s.steps-1)).after] do
      if live.getD i false && (src.getD i (.num 0) matches .wvar _) then throw "a word of the region is read after it"
  let base := (← draw {source with live} tree).entry.nodes.length
  let shift := Tidying.Flow.map (· + base) body
  let glue (xs : List Nat) (p : Flow) := aliased (base+xs.length) ((List.range xs.length).map (base + ·)) xs (shift.splice p)
  let d ← draw {source with live, glue} tree
  let nodes := r.nodes.toList.map fun | .wvar j => .wvar (j+base) | n => Tidying.rename (· + base) n
  -- The last one is where the region goes back, which no flow names.
  let enters := (List.range d.orig.size).filter fun i => (d.orig.getD i none).isNone
  return {entry := ⟨d.entry.nodes ++ nodes,d.entry.body⟩, base, params := params.size, body := shift, steps := s.steps,
          enters, orig := d.orig, main := d.lines, region := r.lines}

/-! ### How the entries go together -/

/-- Whether a call is what `p` starts with: only the region and the names of
    its parameters have nodes from `base` on. -/
def begins (base : Nat) : Flow → Bool
  | .loop h _ _ => base ≤ h.i
  | .choose .. | .method _ => false
  | p => let (xs,ys) := Tidying.named (p.then_ .pass); (xs ++ ys).any (base ≤ ·)

private abbrev Pairs := Array (Nat × Nat)

/-- What `see` has to be told before node `y` is known to be worth `x`. -/
private partial def want (m : Match) (x y : Nat) (ps : Pairs) (st : Twin) : Option (Pairs × Twin) := do
  if st.like x y then return (ps,st)
  let (a,b) := (← m.a.node x,← m.b.node y)
  let (xs,ys) := (Tidying.args a,Tidying.args b)
  _root_.guard (xs.length == ys.length && !(a matches .wvar _))
  let mut (ps,st) := (ps,st)
  for (x,y) in xs.zip ys do (ps,st) ← want m x y ps st
  return (ps.push (x,y),← Twin.run m x y 1 st)

private def wants (m : Match) (xs ys : List Nat) (ps : Pairs) (st : Twin) : Option (Pairs × Twin) := do
  _root_.guard (xs.length == ys.length)
  (xs.zip ys).foldlM (fun (ps,st) (x,y) => want m x y ps st) (ps,st)

private def told_ (ps : Pairs) (t : Track) : Track :=
  let runs := ps.foldl (init := (#[] : Array (Nat × Nat × Nat))) fun rs (x,y) => match rs.back? with
    | some (i,j,n) => if x == i+n && y == j+n then rs.set! (rs.size-1) (i,j,n+1) else rs.push (x,y,1)
    | none => rs.push (x,y,1)
  if runs.isEmpty then t else .see runs.toList t

/-- The words that the arms of a `branch` leave at the join. -/
private partial def left : Flow → List Nat
  | .alias _ j p => j :: left p
  | .choose _ a b => left a ++ left b
  | p => match p.onto true with
    | q => if q == p then [] else left q

private def said (p : Flow) : String := (toString (repr (Tidying.Flow.map id (match p with
  | .choose i _ _ => .choose i .pass .pass
  | .branch i _ _ _ => .branch i .pass .pass .pass
  | p => p.then_ .pass)))).take 200 |>.toString

/-- How `mirror` gets along both flows, and what it knows at the end. `orig`
    has for a node of the second one of the first, for the parameters, and the
    region has the nodes from `base` on. -/
private partial def track (m : Match) (orig : Array (Option Nat)) (base : Option Nat) : Twin → List Flow → Flow → Flow →
    Except String (Track × Nat × Nat)
  | st,ks,a,b => do
    -- What is known at the call is known again after it.
    if st.kept.isEmpty && base.any (begins · b) then
      let (t,n) ← track m orig base {st with kept := [st.toImages]} ks a b
      return (.hold t,n)
    let again (why : String) : Except String (Track × Nat × Nat) := match st.kept with
      | k::kept => do
        if base.any (begins · b) then throw s!"{why} in the region: {said a} and {said b}"
        let (t,n) ← track m orig base ⟨k,kept⟩ ks a b
        return (.drop t,n)
      | [] => throw s!"{why}: {said a} and {said b}"
    let ends (_ : Unit) : Except String (Track × Nat × Nat) := match wants m (reads a) (reads b) #[] st with
      | some (ps,st) => if st.ends a b then return (told_ ps .stop,st.top,st.tip) else again "two ends"
      | none => again "an end reads other nodes"
    match a,b with
    | .method p,.method q => do
      let (t,n) ← track m orig base st ks p q
      return (.step t,n)
    | .method p,b => do
      let (t,n) ← track m orig base st ks p b
      return (.skip t,n)
    | .pass,.pass => if ks.isEmpty then return (.stop,st.top,st.tip) else throw "an arm ends early"
    | a,.pass => match ks with
      | r::ks => do
        let (t,n) ← track m orig base st ks a r
        return (.back t,n)
      | [] => throw s!"the second flow ends before {said a}"
    | .choose i p q,.choose i' p' q' => match want m i i' #[] st with
      | none => again "another choice"
      | some (ps,st) => do
        let (t,x,y) ← track m orig base st ks p p'
        let (u,z,w) ← track m orig base st ks q q'
        return (told_ ps (.fork t u),max x z,max y w)
    | .choose i p q,.branch i' p' q' r => match want m i i' #[] st with
      | none => again "another choice"
      | some (ps,st) => do
        let (t,x,y) ← track m orig base st (r::ks) p p'
        let (u,z,w) ← track m orig base st (r::ks) q q'
        return (told_ ps (.fork t u),max x z,max y w)
    | .branch i p q r,.branch i' p' q' r' => match want m i i' #[] st with
      | none => again "another branch"
      | some (ps,st) => do
        let (t,x,y) ← track m orig none {st with kept := []} [] p p'
        let (u,z,w) ← track m orig none {st with kept := []} [] q q'
        let on := ((left p).zip (left p') ++ (left q).zip (left q')).eraseDups
        let (top,tip) := (max st.top (max x z),max st.tip (max y w))
        let (v,n) ← track m orig base (Meet.twin ⟨on,top,tip⟩ st) ks r r'
        return (told_ ps (.meet on top tip t u v),n)
    | .built _ _ s l o p,.built _ _ s' l' o' p' => do
      let some st := (m.mirrors.past s s' l l' o o' st).or (cond o.ends (some st) none) | throw "a buffer reads other nodes"
      let (t,n) ← if o.ends then pure (.stop,st.top,st.tip) else track m orig base st ks p p'
      return (.fill t,n)
    | .loop h p q,.loop h' p' q' => match wants m (reads a) (reads b) #[] st with
      | none => again "another loop"
      | some (ps,st) => do
        let some st := (st.both m h.i h'.i).bind (Twin.boths m h.js h'.js) | throw "a loop binds its words out of order"
        let (t,_) ← track m orig none {st with kept := []} [] p p'
        let (u,n) ← track m orig base st ks q q'
        return (told_ ps (.turns t u),n)
    | .next .. ,.next .. => match wants m (reads a) (reads b) #[] st with
      | none => throw "a turn ends with other words"
      | some (ps,st) => return (told_ ps .stop,st.top,st.tip)
    | a,.alias y q b' =>
      if a matches .alias .. then match (wants m (reads a) (reads b) #[] st).bind fun (ps,st) => (st.along m a b).map (ps,·) with
        | some (ps,st,a,b) => do
          let (t,n) ← track m orig base st ks a b
          return (told_ ps (.step t),n)
        | none => again "another word at a join"
      else do
        let some x := (orig[y]?).join | throw s!"argument {y} is no node of the source"
        let some (ps,st) := want m x y #[] st | throw s!"argument {y} is not node {x}"
        let some st := st.alone m x q | throw s!"parameter {q} is bound out of order"
        let (t,n) ← track m orig base st ks a b'
        return (told_ ps (.param x t),n)
    | a,b => match (wants m (reads a) (reads b) #[] st).bind fun (ps,st) => (st.along m a b).map (ps,·) with
      | some (ps,st,a,b) => do
        let (t,n) ← track m orig base st ks a b
        return (told_ ps (.step t),n)
      | none => if a.rest?.isNone then ends () else again "another step"

/-- That `b` does what `a` does, checked here already. -/
def follow_ (a b : Entry) (orig : Array (Option Nat) := #[]) (base : Option Nat := none) : Except String Track := do
  let m : Match := ⟨bare a.nodes,bare b.nodes,.nil,.nil⟩
  let (t,_) ← track m orig base {} [] a.body b.body
  unless mirror m t {} none [] a.body b.body do throw "the entries do not go together"
  return t

/-! ### All of it -/

/-- What a witness has of a region besides its blocks. All else follows from
    the source: `joins` are the `choose`s of `read` that `rejoin` makes one, by
    their node, `forms` the addresses of calls whose bits the checker cannot see
    past a block, and `rets` the return addresses. `more` are nodes for what
    the callers have on the stack besides. -/
structure Regions where
  joins : List Nat
  forms : List Nat
  /-- Where its buffers start at least, in their order. -/
  under : List Nat := []
  sites : Sites
  rets : List Nat := []
  more : Nodes := []

/-- The entries on the way from `read` to the one with a region. -/
structure Made where
  regions : Regions
  /-- `read` with the rest once, where that differs. -/
  joined : Option Drawn
  tidied : Tidying.Result
  split : Split

/-- `read` with the rest once, or none if nothing changes. -/
def rejoined (a : Entry) (lines : Array String) (joins : List Nat) : Except String (Option Drawn) := do
  if joins.isEmpty then return none
  let src := a.nodes.toArray
  return some (← draw {nodes := src, lines} (rejoin src joins.contains (← treeOf a)))

/-- The text of the effects that a simpler entry has. -/
private def retold (r : Tidying.Result) (lines : Array String) : Except String (Array String) :=
  let old := lines.map (·.splitOn " ")
  let before := r.follows old
  if lines.isEmpty then return #[] else r.lines.mapM fun
    | none => return ""
    | some j => r.tell old before (fun x => pure (((x.toNat?.bind fun x => r.moved.getD x none).map toString).getD "?")) j

/-- The entries for a region that is known. Without `lines` they have no text. -/
def make (a : Entry) (lines : Array String) (r : Regions) (tidied : Option Tidying.Result := none) : Except String Made := do
  let j ← rejoined a lines r.joins
  let t ← match tidied with
    | some t => pure t
    | none => Tidying.find ((j.map (·.entry)).getD a) r.forms r.under
  return ⟨r,j,t,← split t.entry (← retold t ((j.map (·.lines)).getD lines)) r.sites⟩

/-- The entry of a region with the numbers that the code gives. -/
def Split.placed (s : Split) (rets : List Nat) (more : Nodes) : Entry :=
  let nodes := (s.enters.zip rets).foldl (fun g (i,r) => g.set i (.num r)) s.entry.nodes
  ⟨nodes ++ more,s.entry.body⟩

/-- Whether a call is on some way through `p`. -/
partial def calls (base : Nat) : Flow → Bool
  | .choose _ a b => calls base a || calls base b
  | p => begins base p || p.rest?.any (calls base)

/-- `t` with a mark after so many steps. -/
private def fence : Nat → Tree → Flow
  | 0,t => .method t.flow
  | n+1,.step _ _ _ f r => f.then_ (fence n r)
  | n+1,.meet _ _ i a b _ _ r => .branch i a.flow b.flow (fence n r)
  | n+1,.loop _ _ h a r _ => .loop h a.flow (fence n r)
  | _,t => t.flow

/-- A flow with a mark wherever a block starts, since what is known of the bits
    of a word ends there. -/
private def fenced (s : Sites) (t : Tree) : Bool × Flow :=
  let begun (t : Tree) (other : Bool × Flow) : Bool × Flow :=
    if t.first.any s.starts.contains then (true,.method (fence s.steps t)) else other
  match t with
  | .step lo i m f r => let (x,p) := fenced s r; begun (.step lo i m f r) (x,f.then_ p)
  | .meet lo hi i a b j m r => let (x,p) := fenced s r; begun (.meet lo hi i a b j m r) (x,.branch i a.flow b.flow p)
  | .mark r => let (x,p) := fenced s r; (x,.method p)
  | .bytes _ _ _ _ f r => let (x,p) := fenced s r; (x,f.then_ p)
  | .loop lo k h a r j => let (x,p) := fenced s r; begun (.loop lo k h a r j) (x,.loop h a.flow p)
  | .fork _ _ i a b _ =>
    let ((x,p),(y,q)) := (fenced s a,fenced s b)
    if x || y then (true,.choose i (.method p) (.method q)) else (false,.choose i p q)
  | t => begun t (false,t.flow)

/-- The nodes of all `choose`s that `rejoin` takes. -/
def every (a : Entry) : List Nat := match treeOf a with
  | .ok t => madeIn (rejoin a.nodes.toArray (fun _ => true) t)
  | .error _ => []

/-- A region for the entry, or none. `lines` is the text of `a`. -/
partial def find (a : Entry) (lines : Array String) (under : List Nat := []) : Except String (Option Made) := do
  let rec go (joins forms : List Nat) : Nat → Except String (Option Made)
    | 0 => throw "no region that stays"
    | n+1 => do
      let j ← rejoined a lines joins
      let e := (j.map (·.entry)).getD a
      let r ← Tidying.find e forms under
      let t ← treeOf r.entry
      let some s := choose r.entry.nodes.toArray t | return none
      -- Only the `branch`es in the region are wanted.
      let inside := (places s.starts t).flatMap fun t =>
        let rec made : Nat → Tree → List Nat
          | n+1,.step _ _ _ _ r | n+1,.loop _ _ _ _ r _ => made n r
          | n+1,.meet _ _ _ a b k _ r => k :: all a ++ all b ++ made n r
          | _,_ => []
        made s.steps t
      let used := inside.filterMap fun k => do
        let l ← (r.lines[k]?).join
        match j with
        | some d => (d.orig[l]?).join
        | none => some l
      let kept := joins.filter used.contains
      if kept != joins then return ← go kept [] n
      let near := Tidying.near r.entry.nodes (fenced s t).2 []
      let wide := ((Tidying.calls e.body).zip near).filterMap fun (x,ok) => if ok || forms.contains x then none else some x
      if !wide.isEmpty then return ← go joins (forms ++ wide.eraseDups) n
      return some (← make a lines {joins, forms, under, sites := s} (some r))
  go (every a) [] 8
where
  all : Tree → List Nat
    | .step _ _ _ _ r | .mark r | .bytes _ _ _ _ _ r | .loop _ _ _ _ r _ => all r
    | .fork _ _ _ a b _ => all a ++ all b
    | .meet _ _ _ a b k _ r => k :: all a ++ all b ++ all r
    | _ => []

/-! ### The blocks -/

/-- What comes before the first place where `stop` holds, with a `pass` there,
    and what stands there. -/
partial def _root_.Tarn.Tx.DAG.Flow.until (stop : Flow → Bool) : Flow → Option (Flow × Flow)
  | .choose i a b => if stop (.choose i a b) then some (.pass,.choose i a b) else none
  | .method p => p.until stop
  | p => if stop p then some (.pass,p) else do
    let (x,d) ← (← p.rest?).until stop
    return (p.then_ x,d)

/-- A block ends at a call, and at a `choose` that leads to one or to a method. -/
def Split.cuts (s : Split) : Flow → Bool
  | .choose _ a b => !(a.methods.isEmpty && b.methods.isEmpty) || calls s.base a || calls s.base b
  | p => begins s.base p

/-- What follows a call: the steps after those of the region. -/
def Split.after (s : Split) (p : Flow) : Flow := (List.range (s.params+s.steps)).foldl (fun p _ => p.onto true) p

/-- The caller graph before placement. Labels count blocks from the end.
    Label zero is the shared procedure. It takes just its source arguments.
    The physical program may specialize its return stack at each depth. -/
private partial def Split.caller (s : Split) (p : Flow) (below : Nat) : List Block :=
  match p.until s.cuts with
  | some (body,.choose i a b) =>
    let no := s.caller b below
    let yes := s.caller a (below + no.length)
    let left := below + no.length
    ⟨body,.branch i (left + yes.length - 1) (left - 1)⟩ :: yes ++ no
  | some (body,q) =>
    let args := (List.range s.params).filterMap fun k =>
      match (List.range k).foldl (fun p _ => Flow.onto true p) q with
      | .alias x _ _ => some x
      | _ => none
    let params := (List.range s.params).map (s.base + ·)
    let rest := s.caller (s.after q) below
    ⟨body,.call 0 (below + rest.length - 1) params args⟩ :: rest
  | none => [⟨p.splice .pass,.stop⟩]

def Split.program (s : Split) : Program :=
  if s.steps == 0 then s.entry.program else
  ⟨s.entry.nodes,s.caller s.entry.body 1 ++ [⟨s.body,.back⟩]⟩

/-- `Flow.bodies` where blocks end at calls as well. The blocks of the region
    come last. -/
partial def Split.bodies (s : Split) (p : Flow) (xs : List Exit) : List Flow × List Exit :=
  match xs with
  | [] => ([],[])
  | x::xs => match x,p.until s.cuts with
    | .branch _ _ _,some (body,.choose _ a b) =>
      let (yes,xs) := s.bodies a xs
      let (no,xs) := s.bodies b xs
      (body :: yes ++ no,xs)
    | .call _ _ _ _,some (body,q) =>
      let (rest,xs) := s.bodies (s.after q) xs
      (body :: rest,xs)
    | _,_ => ([p.splice .pass],xs)

/-- `Flow.marks` for those blocks. -/
partial def Split.marks (s : Split) (p : Flow) (xs : List Exit) (k := 0) : List (Nat × Bool) :=
  let inside (n : Nat) : List (Nat × Bool) := match p with
    | .method _ => (k,true) :: .replicate (n-1) (k,false)
    | _ => .replicate n (k,false)
  match xs with
  | [] => []
  | x::rest => match x,p.until s.cuts with
    | .branch _ _ _,some (_,.choose _ a b) =>
      let (yes,later) := s.bodies a rest
      let (x,y) := (s.marks a rest (k+1),s.marks b later (k+1+yes.length))
      inside (p.methods.length-x.length-y.length) ++ x ++ y
    | .call _ _ _ _,some (_,q) =>
      let x := s.marks (s.after q) rest (k+1)
      inside (p.methods.length-x.length) ++ x
    | _,_ => inside p.methods.length

/-- The blocks with these exits. -/
def Split.blocks (s : Split) (xs : List Exit) : List Block :=
  let (main,region) := s.bodies s.entry.body xs
  (main.zip xs ++ region.map fun x => (s.body,x)).map fun (p,x) => ⟨p,x⟩

end Sharing
end Tarn.Tx.DAG
