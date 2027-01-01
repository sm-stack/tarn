/- Finds the entry that `tidyOk` compares with what `fuse` leaves, and what
   shows that it does the same. Nothing here is trusted. It walks the
   entry with the checker's own functions, gives each node the simplest one
   that they accept, and then drops what nothing reads any more. An entry
   for which the check fails stays as `fuse` leaves it, and the trace of the
   build names the reason. -/
import Tarn.Tx.Tidy
import Std.Data.HashSet

namespace Tarn.Tx.DAG
open Kernel

namespace Tidying

/-- A buffer that may start higher than in the source: the line that opens it,
    where it started and starts, and for each node of the source that was both the
    end of the region and how many bytes it has, the node for the second. -/
structure Raise where
  line : Nat
  base : Nat
  to : Nat
  counts : List (Nat × Nat) := []

/-- A replacement panic at source line `line`. Where that line was a
    revert, the success arm occupies [start,line) in the original text. -/
structure CheckLine where
  line : Nat
  start : Nat
  test : Nat
  code : Nat

/-- The second entry so far. `lines` has the source node of each effect. -/
private structure Work where
  m : Match
  src : Array Kernel.Node
  /-- How many read a node, by whichever name. -/
  uses : Array Nat
  /-- Nodes that keep their form. -/
  form : List Nat
  /-- Lengths and counts of which a test has to say that they are below 2^160,
      whatever else is known of them. -/
  sized : List Nat
  /-- Nodes that are one with an equal node before them, or all. -/
  merged : Option (List Nat)
  /-- Those of them that a length or its test reads. They are one while a buffer
      is open as well. -/
  lengths : List Nat
  /-- Nodes that a fact was found by. -/
  asked : List Nat := []
  /-- Constants that a test came down to. The checker goes by them even
      where no node reads them. -/
  held : List Nat := []
  /-- The last effect. -/
  run : Nat := 0
  nodes : Array Kernel.Node := #[]
  lines : Array (Option Nat) := #[]
  bits : Array (Nat × Nat) := #[]
  pos : Nat := 0
  /-- The least base of each buffer that is still to come. -/
  under : List Nat := []
  raised : Array Raise := #[]
  checks : List CheckLine := []

/-- What a path knows, and the nodes it can use again. -/
private structure Path where
  st : Seen := {}
  table : List (Kernel.Node × Nat × Nat) := []
  live : Bool := false
  /-- Nodes that a test on this way left below 2^160. -/
  low : List Nat := []

private abbrev Walk := StateT Work (Except String)

private def push (n : Kernel.Node) (line : Option Nat := none) : Walk Nat := do
  let w ← get
  let t := w.nodes.size
  set {w with nodes := w.nodes.push n, lines := w.lines.push line,
              m := {w.m with b := {w.m.b with graph := w.m.b.graph.put (t+1) t n, nodes := t+1}}}
  return t

private def node (n : Kernel.Node) (p : Path) : Walk (Nat × Path) := do
  if let some (_,t,_) := p.table.find? (·.1 == n) then return (t,p)
  let t ← push n
  return (t,{p with table := (n,t,(← get).run)::p.table})

/-- The image of node `i` of the source. Of two that are equal with no effect
    between them the optimizer sees both, unless they are to be merged. -/
private def own (i : Nat) (n : Kernel.Node) (p : Path) : Walk (Nat × Path) := do
  let w ← get
  if w.merged.all (·.contains i) then return ← node n p
  if let some (_,t,_) := p.table.find? fun (m,_,run) => run != w.run && m == n then return (t,p)
  let t ← push n
  return (t,{p with table := (n,t,w.run)::p.table})

/-- Node `x` was tested on this way as another node with the same image. -/
private def told (x : Nat) (st : Seen) : Walk Unit := modify fun w =>
  let xs := (st.yes ++ st.no).filter fun y => y != x && w.m.at_ y == w.m.at_ x
  if xs.isEmpty then w else {w with asked := x :: xs ++ w.asked}

private def send (i t : Nat) : Walk Unit := modify fun w => {w with m := {w.m with to := w.m.to.put (i+1) i t}}

private def bound (i v : Nat) : Walk Unit := do
  if v < W-1 then modify fun w => {w with m := {w.m with bits := w.m.bits.put (i+1) i v}, bits := w.bits.push (i,v)}

/-- The image of node `x`, or of one that is equal here and came first. -/
private def image (m : Match) (st : Seen) (x : Nat) : Nat :=
  st.same.foldl (fun t p => if p.1 == x then min t (m.at_ p.2) else if p.2 == x then min t (m.at_ p.1) else t) (m.at_ x)

def rename (f : Nat → Nat) : Kernel.Node → Kernel.Node
  | .op o xs => .op o (xs.map f)
  | .ite c x y => .ite (f c) (f x) (f y)
  | .read x => .read (f x)
  | .keccak xs => .keccak (xs.map f)
  | .hash xs cs => .hash (xs.map f) cs
  | n => n

/-- The bits of node `x` in `k`, by the rules of `Match.cut`. A word that
    others read too is not taken apart. -/
private def keep : Nat → Bool → Nat → Nat → Path → Walk (Nat × Path)
  | 0,_,x,_,_ => throw s!"node {x} is too deep"
  | n+1,first,x,k,p => do
    let w ← get
    let r := w.m.reach p.st x
    if r &&& k == 0 then return ← node (.num 0) p
    if let some y := Match.named x p.st.same then
      if w.src[x]? matches some (.wvar _) then return ← keep n first y k p
    if !first && inside r k && w.uses.getD x 0 != 1 then return (w.m.at_ x,p)
    if first || w.uses.getD x 0 == 1 then
      match w.src[x]? with
      | some (.op .and [a,b]) =>
        if let some v := Match.number w.m.a b then return ← keep n false a (k &&& v) p
        if let some v := Match.number w.m.a a then return ← keep n false b (k &&& v) p
      | some (.op .or [a,b]) =>
        if w.m.reach p.st a &&& k == 0 then return ← keep n false b k p
        if w.m.reach p.st b &&& k == 0 then return ← keep n false a k p
        let (u,p) ← keep n false a k p
        let (v,p) ← keep n false b k p
        return ← node (.op .or [u,v]) p
      | _ => pure ()
    if inside r k then return (w.m.at_ x,p)
    let (c,p) ← node (.num k) p
    node (.op .and [w.m.at_ x,c]) p

/-- Node `i`, which no effect makes. `plain` keeps its form. -/
private def pure_ (i : Nat) (plain : Bool) (p : Path) : Walk Path := do
  let w ← get
  let plain := plain || w.form.contains i
  let some n := w.src[i]? | throw "a node is missing"
  if n matches .wvar _ then return p
  if let some v := w.m.own p.st i then bound i v
  let m := (← get).m
  let named := rename (if plain then m.at_ else image m p.st) n
  -- Reuse a commuted operation only if it dominates this use. Never
  -- change the ordered operand list of a node kept for a later rule.
  let preferred := match named with
    | .op op args =>
      let other := Kernel.Node.op op (Kernel.swap2 args)
      if !plain && op.comm && args.length == op.arity &&
          p.table.any (·.1 == other) then other else named
    | _ => named
  let same ← own i preferred p
  let mut found := same
  -- Two loads of the same literal offset need one name: a witness for
  -- the second read would already be consumed by the first CALLDATALOAD.
  if let .read x := n then unless plain do
    if let some off := Match.number m.b (m.at_ x) then
      -- The optimizer encodes a direct word offset as a u32.
      if off < 2^32 then
        found ← node (.word off) p
        modify fun w => {w with held := m.at_ x :: w.held}
  if let .op o xs := n then unless plain do
    let zero := m.own p.st i == some 0
    if let some v := if zero then some 0 else m.told p.st o xs then
      if o matches .iszero then xs.forM (told · p.st)
      -- A sum is compared with one of its own operands, by whichever name.
      if let (.lt,[x,y]) := (o,xs) then if let some (.op .add ys) := w.src[x]? then
        modify fun w => {w with asked := y :: ys ++ w.asked}
      found ← node (.num v) p
      let t := found.1
      modify fun w => {w with held := t :: w.held}
    else if let some x := xs.find? fun x => m.leaves p.st (m.at_ x) o xs then found := (m.at_ x,p)
    else if o matches .and | .or then
      let seen := {p with st := m.visit i p.st}
      let (t,q) ← keep 24 true i (W-1) seen
      found := (t,{q with st := p.st})
  let m := (← get).m
  let after := (m.visit i p.st)
  let (t,q) := if m.pair after i found.1 then found else same
  send i t
  return {q with st := (← get).m.visit i p.st}

private def upTo (hi : Nat) (plain : List Nat) (p : Path) : Walk Path := do
  let mut p := p
  for i in [(← get).pos:hi] do p ← pure_ i (plain.contains i) p
  modify fun w => {w with pos := max w.pos hi}
  return p

/-- The next effect of the text. -/
private def ahead : Walk Nat := do
  let w ← get
  let some j := (List.range (w.src.size - w.pos)).findSome? fun k =>
    if w.src[w.pos+k]? matches some (.wvar _) then some (w.pos+k) else none | throw "an effect is missing"
  return j

/-- It, and the nodes before it. -/
private def effect (p : Path) : Walk (Nat × Path) := do
  let j ← ahead
  let p ← upTo j [] p
  modify fun w => {w with pos := j+1, run := j}
  return (j,p)

/-- Its line in the second graph. -/
private def line (j : Nat) : Walk Nat := do
  let t ← push (.wvar (← get).nodes.size) (some j)
  send j t
  return t

/-- Node `t` is worth what node `n` of the source is where the buffer opened last
    is where it was there. -/
private def counted_ (n t : Nat) : Walk Unit := modify fun w =>
  {w with raised := w.raised.modify (w.raised.size-1) fun r => {r with counts := (n,t) :: r.counts}}

private def bind (v j : Nat) (p : Path) : Walk (Nat × Path) := do
  bound j v
  let t ← line j
  let some st := (← get).m.both p.st v j | throw s!"word {j} is bound out of order"
  return (t,{p with st})

def _root_.Tarn.Tx.DAG.Out.map (f : Nat → Nat) : Out → Out
  | .ret => .ret
  | .revert => .revert
  | .log ts => .log (ts.map f)
  | .hash j => .hash (f j)
  | .ask q j => .ask (q.map f) (f j)
  | .close => .close

def _root_.Tarn.Tx.DAG.Front.map (f : Nat → Nat) (l : Front) : Front :=
  {l with
    lead := l.lead.map f, places := l.places.map f, off := f l.off
    extra := l.extra.map fun (x,p) => (f x,f p)}

def _root_.Tarn.Tx.DAG.Pace.map (f : Nat → Nat) : Pace → Pace
  | .words l => .words (f l)
  | .bytes n => .bytes n

def _root_.Tarn.Tx.DAG.Wide.map (f : Nat → Nat) (w : Wide) : Wide := ⟨f w.roof,w.each,f w.count⟩

def _root_.Tarn.Tx.DAG.Grow.map (f : Nat → Nat) : Grow → Grow
  | .done n => .done (f n)
  | .read q j p => .read (q.map f) (f j) (p.map f)
  | .look q j p => .look (q.map f) (f j) (p.map f)
  | .said off j p => .said (f off) (f j) (p.map f)
  | .write t x y p => .write t (f x) (f y) (p.map f)
  | .require i d p => .require (f i) d (p.map f)
  | .fork i a b => .fork (f i) (a.map f) (b.map f)
  | .put x s p => .put (f x) (f s) (p.map f)
  | .under x s p => .under (f x) (f s) (p.map f)
  | .peek d i n a j p => .peek d (f i) (f n) (f a) (f j) (p.map f)
  | .poke d i n a x p => .poke d (f i) (f n) (f a) (f x) (p.map f)
  | .bytes o n l s p => .bytes (f o) (f n) (f l) (f s) (p.map f)
  | .raw o n s p => .raw (f o) (f n) (f s) (p.map f)
  | .part n x y s p => .part n (f x) (f y) (f s) (p.map f)
  | .reply full n l s p => .reply full (f n) (f l) (f s) (p.map f)
  | .loop h a l b p => .loop ⟨f h.i,f h.start,f h.test,f h.up,f h.count,h.js.map f,h.xs.map f,h.quits⟩ (f a) (l.map f) (b.map f) (p.map f)
  | .next js ys => .next (js.map f) (ys.map f)
  | .leave js ys => .leave (js.map f) (ys.map f)
  | .built i n w b l o p => .built (f i) n (w.map (·.map f)) (b.map f) (l.map f) (o.map f) (p.map f)
  | .take l n o p => .take (l.map f) (f n) (o.map f) (p.map f)
  | .clear s p => .clear (f s) (p.map f)
  | .relay ok => .relay ok

/-- Nodes and words with other numbers. -/
def Flow.map (f : Nat → Nat) : Flow → Flow
  | .read q j p => .read (q.map f) (f j) (Flow.map f p)
  | .write t x y p => .write t (f x) (f y) (Flow.map f p)
  | .log d ts p => .log (d.map f) (ts.map f) (Flow.map f p)
  | .branch i a b p => .branch (f i) (Flow.map f a) (Flow.map f b) (Flow.map f p)
  | .require i d p => .require (f i) d (Flow.map f p)
  | .revert x => .revert (x.map f)
  | .choose i a b => .choose (f i) (Flow.map f a) (Flow.map f b)
  | .method p => .method (Flow.map f p)
  | .pass => .pass
  | .buffer dyn xs => .buffer dyn (xs.map f)
  | .finish xs => .finish (xs.map f)
  | .arg i j p => .arg i (f j) (Flow.map f p)
  | .deploy xs => .deploy (xs.map f)
  | .closed pc xs j p => .closed pc (xs.map f) (f j) (Flow.map f p)
  | .ask q x j p => .ask (q.map f) (x.map f) (f j) (Flow.map f p)
  | .look q j p => .look (q.map f) (f j) (Flow.map f p)
  | .code a off js p => .code (f a) (f off) (js.map f) (Flow.map f p)
  | .create a salt x j p => .create (f a) (salt.map f) (x.map f) (f j) (Flow.map f p)
  | .destroys x => .destroys (f x)
  | .reply off j p => .reply (f off) (f j) (Flow.map f p)
  | .relay ok => .relay ok
  | .loop h a b => .loop ⟨f h.i,f h.start,f h.test,f h.up,f h.count,h.js.map f,h.xs.map f,h.quits⟩ (Flow.map f a) (Flow.map f b)
  | .next js ys => .next (js.map f) (ys.map f)
  | .alias y j p => .alias (f y) (f j) (Flow.map f p)
  | .built b i s l o p => .built b (f i) (s.map f) (l.map f) (o.map f) (Flow.map f p)

/-- What the end of an arm calls word `j` of the join, whose line comes only
    after both arms. -/
private def later (j : Nat) : Nat := W+j

/-- The names that `f` gives to words of the join before it passes. -/
private def names (at_ : Nat → Nat) : Flow → Option (Flow × Plan)
  | .alias y j p => (names at_ p).map fun (b,pl) => (.alias (at_ y) (later j) b,.step 0 0 false pl .done)
  | .pass => some (.pass,.done)
  | _ => none

def _root_.Tarn.Tx.DAG.Out.names : Out → List Nat
  | .ret | .revert | .close => []
  | .log ts => ts
  | .hash j => [j]
  | .ask q j => j :: q.args

def _root_.Tarn.Tx.DAG.Front.names (l : Front) : List Nat := l.lead.words ++ l.extra.flatMap (fun (x,p) => [x,p]) ++ cond (l.places.isEmpty && l.span == (0,0)) [] (l.off::l.places)

/-- The nodes that the steps of an open buffer name. -/
def _root_.Tarn.Tx.DAG.Grow.names : Grow → List Nat
  | .done n => [n]
  | .read q j p => q.args ++ j :: p.names
  | .look q j p => q.args ++ j :: p.names
  | .said off j p => off :: j :: p.names
  | .write _ x y p => x :: y :: p.names
  | .require i _ p => i :: p.names
  | .fork i a b => i :: a.names ++ b.names
  | .put x s p | .under x s p => x :: s :: p.names
  | .peek _ i n a x p | .poke _ i n a x p => i :: n :: a :: x :: p.names
  | .bytes o n l s p => o :: n :: l :: s :: p.names
  | .raw o n s p => o :: n :: s :: p.names
  | .part _ x y s p => x :: y :: s :: p.names
  | .reply _ n l s p => n :: l :: s :: p.names
  | .loop h a l b p => h.i :: h.start :: h.test :: h.up :: h.count :: a :: l.last a :: (h.js ++ h.xs ++ b.names ++ p.names)
  | .next js ys | .leave js ys => js ++ ys
  | .built i _ w b l o p => i :: (w.elim [] fun w => [w.roof,w.count]) ++ (b.names ++ l.names ++ o.names ++ p.names)
  | .take l n o p => n :: (l.names ++ o.names ++ p.names)
  | .clear s p => s :: p.names
  | .relay _ => []

/-- The nodes that say where a region or a part of one ends, or where words in
    front of it lie. -/
def _root_.Tarn.Tx.DAG.Grow.ends : Grow → List Nat
  | .done _ | .next .. | .leave .. | .relay _ => []
  | .read _ _ p | .look _ _ p | .said _ _ p | .write _ _ _ p | .require _ _ p => p.ends
  | .fork _ a b => a.ends ++ b.ends
  | .put _ s p | .under _ s p | .raw _ _ s p | .part _ _ _ s p | .clear s p => s :: p.ends
  | .peek _ _ _ a _ p | .poke _ _ _ a _ p => a :: p.ends
  | .bytes _ _ l s p | .reply _ _ l s p => l :: s :: p.ends
  | .loop _ a l b p => a :: l.last a :: (b.ends ++ p.ends)
  | .built i _ w b l _ p => i :: (w.map (·.roof)).toList ++ (b.ends ++ over l ++ p.ends)
  | .take l _ _ p => over l ++ p.ends
where over (l : Front) : List Nat := l.extra.map (·.2) ++ cond (l.places.isEmpty && l.span == (0,0)) [] (l.off::l.places)

/-- How many bytes are handed over, by `f`. -/
def _root_.Tarn.Tx.DAG.Grow.sizes (f : Nat → Nat) : Grow → Grow
  | .done n => .done (f n)
  | .read q j p => .read q j (p.sizes f)
  | .look q j p => .look q j (p.sizes f)
  | .said off j p => .said off j (p.sizes f)
  | .write t x y p => .write t x y (p.sizes f)
  | .require i d p => .require i d (p.sizes f)
  | .fork i a b => .fork i (a.sizes f) (b.sizes f)
  | .put x s p => .put x s (p.sizes f)
  | .under x s p => .under x s (p.sizes f)
  | .peek d i n a j p => .peek d i n a j (p.sizes f)
  | .poke d i n a x p => .poke d i n a x (p.sizes f)
  | .bytes o n l s p => .bytes o n l s (p.sizes f)
  | .raw o n s p => .raw o n s (p.sizes f)
  | .part n x y s p => .part n x y s (p.sizes f)
  | .reply full n l s p => .reply full n l s (p.sizes f)
  | .loop h a l b p => .loop h a l (b.sizes f) (p.sizes f)
  | .built i n w b l o p => .built i n w (b.sizes f) l o (p.sizes f)
  | .take l n o p => .take l (f n) o (p.sizes f)
  | .clear s p => .clear s (p.sizes f)
  | p => p

/-- The nodes for how many bytes are handed over. -/
def _root_.Tarn.Tx.DAG.Grow.counts : Grow → List Nat
  | .done n => [n]
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p
  | .part _ _ _ _ p | .reply _ _ _ _ p | .clear _ p => p.counts
  | .fork _ a b | .loop _ _ _ a b | .built _ _ _ a _ _ b => a.counts ++ b.counts
  | .take _ n _ p => n :: p.counts
  | .next .. | .leave .. | .relay _ => []

/-- The index and size of each table access. The address and its test
    must use these very nodes, even when a path equates two indices. -/
private def cells : Grow → List (Nat × Nat × Nat)
  | .peek _ i n a _ p | .poke _ i n a _ p => (i,n,a) :: cells p
  | .fork _ a b | .loop _ _ _ a b | .built _ _ _ a _ _ b => cells a ++ cells b
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p
  | .put _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .reply _ _ _ _ p | .take _ _ _ p | .clear _ p => cells p
  | .done _ | .next .. | .leave .. | .relay _ => []

/-- Preserve both additions in each literal displacement made by
    cellAddress. In particular, eliminating an index's zero addend or
    replacing it by an equal variable would break the matching address. -/
private def displaced (src : Array Kernel.Node) (fuel i a : Nat) : List Nat :=
  match src[i]?,src[a]?,fuel with
  -- cellAddress allocates this absolute address separately from
  -- the index. It moves even at the end of a four-addition chain.
  | some (.num _),some (.num _),_ => [a]
  | some (.op .add [j,d]),some (.op .add [prev,step]),fuel+1 =>
    match src[d]?,src[step]? with
    | some (.num n),some (.num b) =>
      if b == wshl 5 n then i :: a :: displaced src fuel j prev else []
    | _,_ => []
  | _,_,_ => []

/-- Whether what takes the bytes follows, and not only ways out. -/
def _root_.Tarn.Tx.DAG.Grow.goes : Grow → Bool
  | .done _ => true
  | .next .. | .leave .. | .relay _ => false
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p
  | .part _ _ _ _ p | .reply _ _ _ _ p | .clear _ p | .loop _ _ _ _ p => p.goes
  | .fork _ a b => a.goes || b.goes
  | .built _ _ _ _ _ o p | .take _ _ o p => !o.ends && p.goes

/-- How many loops and tests the steps have but for those in a turn or on a way
    out. The choice that ends each stands after all that follows it. -/
def _root_.Tarn.Tx.DAG.Grow.loops : Grow → Nat
  | .loop _ _ _ _ p => p.loops+1
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p
  | .part _ _ _ _ p | .reply _ _ _ _ p | .take _ _ _ p | .clear _ p => p.loops
  | .built _ _ _ b _ _ p => b.loops + p.loops
  | .fork _ a b => cond a.goes (a.loops+1) (cond b.goes (b.loops+1) 0)
  | .next .. | .leave .. | .done _ | .relay _ => 0

/-- Closing a frame emits neither prefix writes nor a consumer. -/
private def handLines (o : Out) (writes : Nat) : Nat :=
  if o == .close then 0 else writes + 1

/-- How many effects the text has for the steps, but for those choices. -/
def _root_.Tarn.Tx.DAG.Grow.lines : Grow → Nat
  | .done _ => 0
  | .relay _ => 1
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p
  | .part _ _ _ _ p | .reply _ _ _ _ p => p.lines+1
  | .fork _ a b => a.lines + cond a.goes 0 a.loops + b.lines + cond b.goes 0 b.loops + cond (a.goes || b.goes) 0 1
  | .loop h _ _ a p => h.js.length + 2 + a.lines + a.loops + p.lines
  | .next _ ys => ys.length + 2
  | .leave _ ys => ys.length + 1
  | .built _ _ _ b l o p => b.lines + cond b.goes (handLines o l.places.length + p.lines) 0
  | .take l _ _ p => l.places.length + l.extra.length + 1 + p.lines
  | .clear _ p => p.lines

/-- What `hands` knows after the instruction that takes the bytes. -/
def _root_.Tarn.Tx.DAG.Pairing.after {σ : Type} (c : Pairing σ) (l l' : Lead) (o o' : Out) (st : σ) : Option σ :=
  let st := c.wants (l.args ++ o.args) (l'.args ++ o'.args) st
  match o,o' with
  | .hash j,.hash j' | .ask _ j,.ask _ j' => c.both st j j'
  | _,_ => some st

/-- What `copies` knows after the last step, on the first way to it. -/
def _root_.Tarn.Tx.DAG.Grow.past {σ : Type} (c : Pairing σ) : Grow → Grow → σ → Option σ
  | .done _,_,st => some st
  | .read q j p,.read q' j' p',st => (c.both (c.wants q.args q'.args st) j j').bind (past c p p')
  | .look q j p,.look q' j' p',st => (c.both (c.wants q.args q'.args st) j j').bind (past c p p')
  | .said off j p,.said off' j' p',st => (c.both (c.wants [off] [off'] st) j j').bind (past c p p')
  | .write _ x y p,.write _ x' y' p',st => past c p p' (c.wants [x,y] [x',y'] st)
  | .require i _ p,b,st =>
    if c.skips st i b then past c p b st else match b with
    | .require i' _ p' => past c p p' (c.arm (c.wants [i] [i'] st) true i)
    | _ => none
  | .fork i p q,.fork i' p' q',st =>
    let st := c.wants [i] [i'] st
    (past c p p' (c.arm st true i)).or (past c q q' (c.arm st false i))
  | .put x _ p,.put x' _ p',st | .under x _ p,.under x' _ p',st | .part _ x _ _ p,.part _ x' _ _ p',st | .reply _ x _ _ p,.reply _ x' _ _ p',st =>
    past c p p' (c.wants [x] [x'] st)
  | .peek d i n _ j p,.peek d' i' n' _ j' p',st => cond (d == d') ((c.both (c.wants [i,n] [i',n'] st) j j').bind (past c p p')) none
  | .poke d i n _ x p,.poke d' i' n' _ x' p',st => cond (d == d') (past c p p' (c.wants [i,x,n] [i',x',n'] st)) none
  | .bytes off len _ _ p,.bytes off' len' _ _ p',st | .raw off len _ p,.raw off' len' _ p',st =>
    past c p p' (c.wants [off,len] [off',len'] st)
  | .loop h _ _ _ p,.loop h' _ _ _ p',st =>
    let st := c.wants (h.count::h.xs) (h'.count::h'.xs) st
    ((c.both st h.i h'.i).bind (c.turns (c.freed h.xs h'.xs st) h.js h'.js)).bind (past c p p')
  | .built _ _ _ b l o p,.built _ _ _ b' l' o' p',st =>
    cond o.ends none (((past c b b' st).bind (c.after l.lead l'.lead o o')).bind (past c p p'))
  | .take l _ o p,.take l' _ o' p',st =>
    let st := c.wants (l.extra.map Prod.fst) (l'.extra.map Prod.fst) st
    cond o.ends none ((c.after l.lead l'.lead o o' st).bind (past c p p'))
  | .clear _ p,.clear _ p',st => past c p p' st
  | _,_,_ => none

/-- And after the instruction that takes the bytes. -/
def _root_.Tarn.Tx.DAG.Pairing.past {σ : Type} (c : Pairing σ) (s s' : Grow) (l l' : Lead) (o o' : Out) (st : σ) : Option σ :=
  (s.past c s' st).bind (c.after l l' o o')

/-- The nodes that a flow names, and the words only a read binds. -/
def named : Flow → List Nat × List Nat
  -- The probe binds a fixed group of reply words. Even unused projections
  -- keep their graph positions when the live nodes are renumbered.
  | .read (.padded _) j p => on [j] p
  | .read q j p => let (a,b) := named p; (q.args ++ a,j::b)
  | .write _ x y p => on [x,y] p
  | .log d ts p => on (d ++ ts) p
  | .branch i a b p => both (both (on [i] a) (named b)) (named p)
  | .require i _ p => on [i] p
  | .revert x => (x.args,[])
  | .choose i a b => both (on [i] a) (named b)
  | .method p => named p
  | .pass | .relay _ => ([],[])
  | .buffer _ xs | .finish xs | .deploy xs => (xs,[])
  | .arg _ j p => on [j] p
  | .closed _ xs j p => on (j::xs) p
  | .ask q x j p => on (j::q.args ++ x.args) p
  | .look q j p => on (j::q.args) p
  | .code a off js p => on (a::off::js) p
  | .create a salt x j p => on (a::j::salt.toList ++ x.args) p
  | .destroys x => ([x],[])
  | .reply off j p => on [off,j] p
  | .loop h a b => both (on (h.i::h.start::h.test::h.up::h.count::h.js ++ h.xs) a) (named b)
  | .next js ys => (js ++ ys,[])
  | .alias y j p => on [y,j] p
  | .built _ i s l o p => on (i :: s.names ++ l.words ++ o.names) p
where
  on (xs : List Nat) (p : Flow) := let (a,b) := named p; (xs ++ a,b)
  both (x y : List Nat × List Nat) := (x.1 ++ y.1,x.2 ++ y.2)

/-- Where the nodes that are computed before a fork end, its test the last of
    those before `lo`. A word that the source names there is a node that `fs`,
    what the first arm does not run, read as well. -/
private def before (src : Array Kernel.Node) (lo hi : Nat) (fs : List Flow) : Nat := Id.run do
  let mut live := Array.replicate src.size false
  for f in fs do for x in (named f).1 do live := live.setIfInBounds x true
  for k in [0:src.size-lo] do
    let i := src.size-1-k
    if live.getD i false then for x in args (src.getD i (.num 0)) do live := live.setIfInBounds x true
  for k in [0:hi-lo] do if live.getD (hi-1-k) false then return hi-k
  return lo

/-- The nodes that the checker knows to be below 2^160 once a buffer is full,
    where `fs` are those before it. Of a `fork` it has what either way says. -/
def _root_.Tarn.Tx.DAG.Grow.low (c : Ctx) : Grow → List Nat → List Nat
  | .require i _ p,fs => p.low c (learn c 16 true i fs)
  | .fork i a b,fs => b.low c (learn c 16 false i (a.low c (learn c 16 true i fs)))
  | .peek _ _ _ _ _ p,fs | .poke _ _ _ _ _ p,fs | .read _ _ p,fs | .look _ _ p,fs | .said _ _ p,fs | .write _ _ _ p,fs | .put _ _ p,fs | .under _ _ p,fs | .bytes _ _ _ _ p,fs | .raw _ _ _ p,fs | .part _ _ _ _ p,fs
  | .reply _ _ _ _ p,fs | .clear _ p,fs | .loop _ _ _ _ p,fs | .built _ _ _ _ _ _ p,fs | .take _ _ _ p,fs => p.low c fs
  | .next .. ,fs | .leave ..,fs | .done _,fs | .relay _,fs => fs

/-- Walk the effects in the same order as `Grow.lines`. Only the body sees
    the loop test, and each arm starts from the path before the fork. -/
private partial def simplify (words copy : Nat → Path → Walk Path) : Grow → Path → Walk (Grow × Path)
  | .require i d p,path => do
    let j ← ahead
    let path ← words j path
    let w ← get
    -- The memory checker needs an actual comparison of these nodes.
    -- An interval alone cannot replace the test before a table access.
    let needsTest := match p with
      | .peek _ x n _ _ _ | .poke _ x n _ _ _ => !isBelow w.m.a path.st.yes x n
      | _ => false
    if !needsTest && !w.form.contains i && w.m.proved path.st i then
      -- As for a guard outside the buffer, advance past its line without
      -- emitting an effect. Result.follows reconnects the successor.
      modify fun w => {w with pos := j+1, run := j}
      told i path.st
      simplify words copy p path
    else
      let path ← copy 1 path
      let (p,path) ← simplify words copy p {path with st := w.m.know 16 true i path.st}
      return (.require i d p,path)
  | .fork i a b,path => do
    let path ← words (i+1) path
    let m := (← get).m
    let st := path.st
    let arm (yes : Bool) (s : Grow) := do
      let (u,last) ← simplify words copy s {path with st := m.know 16 yes i st}
      unless s.goes do discard <| copy s.loops last
      return u
    -- Export emits the way out first and the handover last. Keep the
    -- logical order of the fork independent of that order in the graph.
    let (u,v) ← if a.goes && !b.goes then do
      let v ← arm false b
      pure (← arm true a,v)
    else do
      let u ← arm true a
      pure (u,← arm false b)
    let path ← if a.goes || b.goes then pure path else copy 1 path
    return (.fork i u v,path)
  | .loop h t pace a p,path => do
    -- Both headOk and filledFacts require the exact loop comparison.
    -- Do not replace it with an earlier word equated by a guard.
    let w ← get
    if (w.src[h.count]? matches some (.num _)) &&
        w.src[h.test]? == some (.op .lt [h.i,h.count]) &&
        image w.m path.st h.count != w.m.at_ h.count then
      modify fun w => {w with form := h.test :: w.form}
    let path ← copy (h.js.length+2) path
    let (u,body) ← simplify words copy a {path with st := (← get).m.body path.st h}
    discard <| copy a.loops body
    let (v,path) ← simplify words copy p path
    return (.loop h t pace u v,path)
  | .built i n w b l o p,path => do
    let (u,path) ← simplify words copy b path
    if !b.goes then return (.built i n w u l o p,path)
    let (v,path) ← simplify words copy p (← copy (handLines o l.places.length) path)
    return (.built i n w u l o v,path)
  | .take l n o p,path => do
    let (p,path) ← simplify words copy p (← copy (l.places.length + l.extra.length + 1) path)
    return (.take l n o p,path)
  | .clear s p,path => do
    let (p,path) ← simplify words copy p path
    return (.clear s p,path)
  | .read q j p,path => step (.read q j) p path
  | .look q j p,path => step (.look q j) p path
  | .said i j p,path => step (.said i j) p path
  | .write t x y p,path => step (.write t x y) p path
  | .put x s p,path => step (.put x s) p path
  | .under x s p,path => step (.under x s) p path
  | .peek d i n a j p,path => step (.peek d i n a j) p path
  | .poke d i n a x p,path => step (.poke d i n a x) p path
  | .bytes o n l s p,path => step (.bytes o n l s) p path
  | .raw o n s p,path => step (.raw o n s) p path
  | .part n x y s p,path => step (.part n x y s) p path
  | .reply full n l s p,path => step (.reply full n l s) p path
  | s,path => do return (s,← copy s.lines path)
where
  step (f : Grow → Grow) (p : Grow) (path : Path) : Walk (Grow × Path) := do
    let (p,path) ← simplify words copy p (← copy 1 path)
    return (f p,path)

/-- The same arithmetic error occurs as a check or as a branch to a
    typed Panic. Other failures, including ABI checks, end a run. -/
private def arithmetic (m : Match) : Flow → Option (Nat × Nat × Flow × Bool)
  | .require i d p =>
    if d == panicBytes 17 then some (i,17,p,false)
    else if d == panicBytes 18 then some (i,18,p,false) else none
  | .choose i p q => (m.panic q).map fun code => (i,code,p,true)
  | _ => none

private def failure (i : Nat) : Walk Nat := do
  if let some (.op .iszero [x]) := (← get).nodes[i]? then return x
  push (.op .iszero [i])

/-- Collect just the straight arithmetic before the next effect. Each
    source step keeps its own interval and its own success facts. -/
private def checks (code : Nat) (f : Flow) (p : Path) :
    Walk (Flow × Path × Nat × Option Nat × Option Nat × (Plan → Plan)) := do
  let mut rest := f
  let mut path := p
  let mut arms := 0
  let mut last := none
  let mut tests := []
  repeat
    let w ← get
    let some (i,n,r,arm) := arithmetic w.m rest | break
    if n != code then break
    let hi ← if arm then pure (max w.pos (i+1)) else ahead
    if !tests.isEmpty && (!w.m.straight (hi-w.pos) w.pos || w.form.contains i) then break
    path ← upTo hi [] path
    if arm then
      arms := arms + 1
      last := none
    else
      modify fun w => {w with pos := hi+1, run := hi}
      last := some hi
    let m := (← get).m
    let low := learn m.a 16 true i path.low
    let needed := w.sized.any fun x => low.any (twin m.a 16 x) && !path.low.any (twin m.a 16 x)
    if m.nonzero path.st i && !needed then
      told i path.st
      tests := (w.pos,hi,none)::tests
    else
      tests := (w.pos,hi,some (m.at_ i))::tests
      path := {path with st := m.know 16 true i path.st, low}
    rest := r
  let mut build := fun (pl : Plan) => pl
  let mut test := none
  for (lo,hi,x) in tests do
    let tail := build
    match x,test with
    | none,_ => build := fun pl => .step lo hi true (tail pl) .done
    | some t,none =>
      test := some t
      build := fun pl => .step lo hi false (tail pl) .done
    | some t,some suffix =>
      let bad ← push (.op .or [← failure t,← failure suffix])
      test := some (← push (.op .iszero [bad]))
      -- Both original polarities remain available to the checker, even
      -- when the runtime needs only their opposite.
      modify fun w => {w with held := t :: suffix :: w.held}
      build := fun pl => .step lo hi true (tail pl) (.step suffix suffix false .done .done)
  return (rest,path,arms,last,test,build)

private partial def walk (c : Ctx) (n : Nat) : Flow → Path → Walk (Flow × Plan)
  | f,p => do
    let lo := (← get).pos
    let one (k : Nat → Path → Walk (Path × (Flow → Flow) × Bool)) (rest : Flow) (live := p.live) : Walk (Flow × Plan) := do
      let (j,p) ← effect p
      let (p,g,skip) ← k j p
      let (b,pl) ← walk c n rest {p with live}
      return (if skip then b else g b,.step lo j skip pl .done)
    let last (g : (Nat → Nat) → Flow) : Walk (Flow × Plan) := do
      let (j,_) ← effect p
      discard <| line j
      return (g (← get).m.at_,.step lo j false .done .done)
    let reads (v : Nat) (g : (Nat → Nat) → Nat → Flow → Flow) := one fun j p => do
      let f := (← get).m.at_
      let (t,p) ← bind v j p
      return (p,g f t,false)
    let writes (g : (Nat → Nat) → Flow → Flow) (rest : Flow) := one (fun j p => do
      discard <| line j
      return (p,g (← get).m.at_,false)) rest true
    if let some (_,code,_,_) := arithmetic (← get).m f then
      let (rest,path,arms,last,test,plan) ← checks code f p
      let start := (← get).pos
      let slot := (← get).nodes.size
      if test.isSome then
        discard <| push (.wvar slot) last
        if let some j := last then send j slot
      let (b,pl) ← walk c n rest path
      -- A typed failure and its Select follow the entire success arm in
      -- the source. The new guard precedes the arm and its result is the
      -- result of that arm. Use the old revert line to identify the guard.
      let mut line := last
      for _ in [0:arms] do
        let j ← ahead
        modify fun w => {w with pos := j+1}
        if test.isSome && line.isNone then
          line := some j
          modify fun w => {w with lines := w.lines.set! slot (some j)}
        let k ← ahead
        send k ((← get).nodes.size-1)
        modify fun w => {w with pos := k+1}
      let some test := test | return (b,plan pl)
      let some j := line | throw "arithmetic guard has no line"
      modify fun w => {w with checks := {line := j, start, test, code} :: w.checks}
      return (.require test (panicBytes code) b,plan pl)
    match f with
    | .read q _ r => reads q.width (fun f => .read (q.map f)) r
    | .arg i _ r => reads (W-1) (fun _ => .arg i) r
    | .closed pc xs _ r => reads (W-1) (fun f => .closed pc (xs.map f)) r
    | .ask q x _ r => reads 1 (fun f => .ask (q.map f) (x.map f)) r
    | .look q _ r => reads (W-1) (fun f => .look (q.map f)) r
    | .create a salt x _ r => reads (2^160-1) (fun f => .create (f a) (salt.map f) (x.map f)) r
    | .reply off _ r => reads (W-1) (fun f => .reply (f off)) r
    | .write t x y r => do
      if covered c n t x p.live r then
        -- `fuse` left it out: the text has its line and the flow has none.
        let (_,p) ← effect p
        let (b,pl) ← walk c n r p
        return (b,match pl with | .step _ hi s a b => .step lo hi s a b | .done => .done)
      writes (fun f => .write t (f x) (f y)) r
    | .log d ts r => writes (fun f => .log (d.map f) (ts.map f)) r
    | .require i d r => one (rest := r) fun j p => do
        let m := (← get).m
        let low := learn c 16 true i p.low
        -- The checker of the code learns a length from its test alone.
        let said := (← get).sized.any fun x => low.any (twin c 16 x) && !p.low.any (twin c 16 x)
        if m.nonzero p.st i && !said then
          told i p.st
          return (p,id,true)
        discard <| line j
        return ({p with st := m.know 16 true i p.st, low},.require (m.at_ i) d,false)
    | .alias y k r => do
      if (← ahead) != k then
        let (j,_) ← effect p
        discard <| line j
        let some (b,pl) := names (← get).m.at_ f | throw s!"word {k} has no line"
        return (b,.step lo j false pl.next .done)
      one (rest := r) fun j p => do
        let m := (← get).m
        let v := m.reach p.st y
        bound j v
        send j (m.at_ y)
        let some st := (← get).m.one p.st v j | throw s!"alias {j} is bound out of order"
        return ({p with st := {st with done := mark st.done j, same := (j,y)::st.same}},id,true)
    | .built base i s l o r => do
      -- Keep the form of the buffer addresses. Where the buffer starts
      -- higher, the numbers among those are higher too.
      let (j,p) ← effect p
      let hi := j
      let more := ((← get).under.headD 0) - base
      modify fun w => {w with under := w.under.tail, raised := w.raised.push {line := j, base, to := base+more}}
      let src : Array Kernel.Node := (← get).src
      let accesses := cells s
      let tables := accesses.map fun (x,n,_) => (x,n)
      let offsets := Std.HashSet.ofList (accesses.flatMap fun (x,_,a) => displaced src 4 x a)
      let structural : Kernel.Node → Bool
        | .op .shl [_,x] => tables.any fun (i,n) => x == i || x == n
        | .op .lt [x,y] => tables.contains (x,y)
        | _ => false
      let fixed := i :: s.ends ++ s.counts
      let ends := if more == 0 then [] else i :: s.ends
      let counts := if more == 0 then [] else s.counts
      let offs := counts.filterMap fun (n : Nat) => match src[n]? with
        | some (Kernel.Node.op .sub [a,b]) => if ends.contains a && !ends.contains b then some b else none
        | _ => none
      let words (j : Nat) (path : Path) : Walk Path := do
        let mut path := path
        let w ← get
        for k in [w.pos:j] do
          let some n := w.src[k]? | throw "a node is missing"
          -- The checker recognizes fill exits and ROM bounds by their
          -- position. Keep these comparisons even without runtime users.
          let keepFact := match n with
            | .op .iszero [test] => k == test+1 && (w.src[test]? matches some (.op .lt _))
            | .op .lt [read,limit] => limit == read+1 && k == limit+1 &&
                (w.src[limit]? matches some (.num _)) && w.src[read]? == some (.wvar read)
            | _ => false
          if !keepFact && !fixed.contains k && !w.lengths.contains k && !offs.contains k && n matches .op .. then
            path ← pure_ k (offsets.contains k || structural n) path
            continue
          let at_ := (← get).m.at_
          let moved := ends.contains k || offs.contains k ||
            (more != 0 && offsets.contains k && (n matches .num _))
          let n' := match n with
            | .num v => .num (cond moved (v+more) v)
            | n => rename at_ n
          -- A length and its test can be two nodes here too.
          let (t,q) ← if w.lengths.contains k && !(moved && n matches .num _) then node n' path else pure (← push n',path)
          path := q
          send k t
          if keepFact then modify fun w => {w with held := t :: w.held}
          let m := (← get).m
          if let some v := m.own path.st k then bound k v
          path := {path with st := (← get).m.visit k path.st}
          if ends.contains k && counts.contains k then
            let t ← match n with
              | .num v => push (.num v)
              | _ => push (.op .sub [t,← push (.num more)])
            counted_ k t
        modify fun w => {w with pos := max w.pos j}
        return path
      let copy (j : Nat) (path : Path) : Walk Path := do
        let path ← words j path
        discard <| line j
        let m := (← get).m
        let path := {path with st := (m.both path.st (W-1) j).getD path.st}
        if ends.contains j && counts.contains j then
          let t ← push (.op .sub [(← get).m.at_ j,← push (.num more)])
          counted_ j t
        modify fun w => {w with pos := j+1, run := j}
        return path
      let many (n : Nat) (path : Path) : Walk Path := do
        let mut path := path
        for _ in [0:n] do path ← copy (← ahead) path
        return path
      let (steps,path) ← simplify words many s (← copy j p)
      let mut path ← many (cond s.goes (handLines o 0) 0) path
      let w ← get
      let f := w.m.at_
      let count t := (((w.raised.back?.map (·.counts)).getD []).find? fun (n,_) => f n == t).elim t (·.2)
      let (s',l',o') := (cond (more == 0) (steps.map f) ((steps.map f).sizes count),l.map f,o.map f)
      let made := Flow.built (base+more) (f i) s' l' o'
      if o.ends then
        for _ in [0:s.loops] do path ← copy (← ahead) path
        return (made .pass,.step lo hi false .done .done)
      let some st := w.m.pairing.past s s' l l' o o' p.st | throw "an open buffer is not followed"
      let live := p.live || o matches .log _
      let (r,pl) ← walk c n r {p with st := w.m.visits (w.pos-hi) hi st, live, low := s.low c p.low}
      for _ in [0:s.loops] do path ← copy (← ahead) path
      return (made r,.step lo hi false pl (.step hi w.pos false .done .done))
    | .method r => do
      let (b,pl) ← walk c n r p
      return (.method b,.step lo lo false pl .done)
    | .choose i a b => do
      let p ← upTo (i+1) [] p
      let p ← upTo (before (← get).src (← get).pos (← ahead) [b]) [] p
      let m := (← get).m
      let hi := (← get).pos
      let (a,pa) ← walk c n a {p with st := m.know 16 true i p.st, low := learn c 16 true i p.low}
      let (b,pb) ← walk c n b {p with st := (← get).m.know 16 false i p.st, low := learn c 16 false i p.low}
      let (j,_) ← effect p
      discard <| line j
      return (.choose (m.at_ i) a b,.step lo hi false pa pb)
    | .code a off ids r => do
      let (j,p) ← effect p
      discard <| line j
      let f := (← get).m.at_
      let mut p := p
      for id in ids do
        let (k,q) ← effect p
        unless k == id do throw "a copied word is missing"
        p := (← bind (W-1) id q).2
      let (b,pl) ← walk c n r p
      return (.code (f a) (f off) (ids.map (← get).m.at_) b,.step lo j false pl .done)
    | .loop h a b => do
      let (i,p) ← effect p
      unless i == h.i do throw "a loop starts at its index"
      let xs := h.xs.map (← get).m.at_
      let count := (← get).m.at_ h.count
      let some one := (← get).src[h.up]?.bind (fun | .op .add [_,u] => some u | _ => none) | throw "a loop has no next index"
      let (_,p) ← bind (ones ((← get).m.reach p.st h.count)) i p
      -- The checker sees the nodes between the words after all of them.
      let mut p := p
      let mut between := #[]
      for j in h.js do
        for k in [(← get).pos:j] do between := between.push k
        let q := p
        for k in between do
          if (← get).m.to.get k |>.isNone then
            let t ← push (rename (← get).m.at_ (((← get).src[k]?).getD (.num 0)))
            send k t
        modify fun w => {w with pos := j+1}
        p := (← bind (W-1) j q).2
      p ← if h.js.isEmpty then upTo (h.up+1) [one,h.up] p else pure p
      let (head,p') ← effect p
      p := p'
      discard <| line head
      p ← upTo (h.test+1) [h.test] p
      let w ← get
      p := {p with st := w.m.visits (h.test+1-h.i) h.i p.st}
      let hi := i
      let h' : Head := ⟨w.m.at_ h.i,w.m.at_ h.start,w.m.at_ h.test,w.m.at_ h.up,count,h.js.map w.m.at_,xs,h.quits⟩
      let (a,pa) ← walk c n a {p with st := w.m.know 4 true h.test p.st}
      let m := (← get).m
      let st := m.know 4 false h.test p.st
      let st := if bit st.seen h.i && bit st.seen h.count then {st with same := (h.i,h.count)::st.same} else st
      let (b,pb) ← walk c n b {p with st}
      let (j,_) ← effect p
      discard <| line j
      return (.loop h' a b,.step lo hi false pa pb)
    | .next js ys => do
      let mut p := p
      let mut hi := lo
      for _ in [0:ys.length+2] do
        let (j,q) ← effect p
        if hi == lo then hi := j
        discard <| line j
        p := q
      let f := (← get).m.at_
      return (.next (js.map f) (ys.map f),.step lo hi false .done .done)
    | .buffer dyn xs => last fun f => .buffer dyn (xs.map f)
    | .finish xs => last fun f => .finish (xs.map f)
    | .deploy xs => last fun f => .deploy (xs.map f)
    | .destroys x => last fun f => .destroys (f x)
    | .relay ok => last fun _ => .relay ok
    | .revert x => last fun f => .revert (x.map f)
    | .pass => last fun _ => .pass
    | .branch i a b r => do
      let p ← upTo (i+1) [] p
      let p ← upTo (before (← get).src (← get).pos (← ahead) [b,r]) [] p
      let m := (← get).m
      let hi := (← get).pos
      -- The join can disappear only when its sole reader is this
      -- comparison. Its result, not the distance, gets an image.
      let w ← get
      if let some (x,y,j) := m.adjacent i a b then
        if w.uses.getD j 0 == 1 && bit p.st.seen x && bit p.st.done x && bit p.st.done y then
          let d ← push (.op .sub [m.at_ y,m.at_ x])
          let bias ← push (.op .lt [m.at_ y,m.at_ x])
          let sum ← push (.op .add [d,bias])
          let two ← push (.num 2)
          let t ← push (.op .lt [sum,two])
          send (j+1) two
          send (j+2) t
          let some st := (← get).m.distance p.st i a b | throw "distance test cannot replace the join"
          modify fun w => {w with pos := j+3, held := t :: w.held}
          let (r,pr) ← walk c n r {p with st}
          return (r,.step lo hi true pr .done)
      let (a,pa) ← walk c n a {p with st := m.know 16 true i p.st, low := learn c 16 true i p.low}
      let (b,pb) ← walk c n b {p with st := (← get).m.know 16 false i p.st, low := learn c 16 false i p.low}
      let j ← ahead
      unless j == (← get).pos do throw "a join has no line"
      discard <| line j
      let words := (a.binds ++ b.binds).foldl (fun k x => max k (x-W-j)) 0
      for k in [0:words] do discard <| line (j+1+k)
      modify fun w => {w with pos := j+1+words}
      let m := (← get).m
      let real (x : Nat) := if x < W then x else m.at_ (x-W)
      let (r,pr) ← walk c n r {p with st := m.meet p.st words (j+1)}
      return (.branch (m.at_ i) (Flow.map real a) (Flow.map real b) r,
        .step lo hi false pa (.step (j+1) (j+1+words) false pb pr))

/-- Leaves out the reads whose word nothing uses, and the names of such a
    word of a join. -/
private partial def drop (move : Nat → Nat) (dead : Nat → Bool) : Flow → Plan → Flow × Plan
  | b,.step lo hi true p (.step t _ false .done .done) =>
    let (b,p) := drop move dead b p
    (b,.step lo hi true p (.step (move t) (move t) false .done .done))
  | b,.step lo hi true p q => let (b,p) := drop move dead b p; (b,.step lo hi true p q)
  | .read q j r,.step lo hi false p o =>
    let (r,p) := drop move dead r p
    if dead j && !(q matches .padded _) then (r,.step lo hi true p o) else (.read q j r,.step lo hi false p o)
  | .alias y j r,.step lo hi false p o =>
    let (r,p) := drop move dead r p
    if dead j then (r,.step lo hi true p o) else (.alias y j r,.step lo hi false p o)
  | .choose i a b,.step lo hi s p q =>
    let (a,p) := drop move dead a p; let (b,q) := drop move dead b q; (.choose i a b,.step lo hi s p q)
  | .loop h a b,.step lo hi s p q =>
    let (a,p) := drop move dead a p; let (b,q) := drop move dead b q; (.loop h a b,.step lo hi s p q)
  | .branch i a b r,.step lo hi s p (.step from_ to t q o) =>
    let (a,p) := drop move dead a p; let (b,q) := drop move dead b q; let (r,o) := drop move dead r o
    (.branch i a b r,.step lo hi s p (.step from_ to t q o))
  | b,.step lo hi s p q =>
    let on (r : Flow) (g : Flow → Flow) := let (r,p) := drop move dead r p; (g r,Plan.step lo hi s p q)
    match b with
    | .write t x y r => on r (.write t x y)
    | .log d ts r => on r (.log d ts)
    | .require i d r => on r (.require i d)
    | .method r => on r .method
    | .arg i j r => on r (.arg i j)
    | .closed pc xs j r => on r (.closed pc xs j)
    | .ask x y j r => on r (.ask x y j)
    | .look x j r => on r (.look x j)
    | .code a off js r => on r (.code a off js)
    | .create a salt x j r => on r (.create a salt x j)
    | .reply off j r => on r (.reply off j)
    | .built b i s l o r => on r (.built b i s l o)
    | b => (b,.step lo hi s p q)
  | b,.done => (b,.done)

/-- The words that are another name for a node, each with that node. -/
private def aliases : Flow → List (Nat × Nat)
  | .alias y j p => (j,y) :: aliases p
  | .choose _ a b | .loop _ a b => aliases a ++ aliases b
  | .branch _ a b p => aliases a ++ aliases b ++ aliases p
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .ask _ _ _ p | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .built _ _ _ _ _ p => aliases p
  | _ => []

/-- For each node how often it is read. Another name counts for the word. -/
private def counted (g : Array Kernel.Node) (p : Flow) : Array Nat := Id.run do
  -- What more than one arm names is a word of its own.
  let all := aliases p
  let mut arms := Array.replicate g.size 0
  for (j,_) in all do arms := arms.modify j (· + 1)
  let (once,joined) := all.partition fun (j,_) => arms.getD j 0 == 1
  let mut root := Array.range g.size
  for (j,y) in once do root := root.setIfInBounds j (root.getD y y)
  let mut n := Array.replicate g.size 0
  let names := (named p).1
  for x in names do n := n.modify (root.getD x x) (· + 1)
  for (_,y) in once do
    n := n.modify (root.getD y y) (· - 2)
  for (j,_) in joined do n := n.modify j (· - 1)
  for nd in g do for x in args nd do n := n.modify (root.getD x x) (· + 1)
  return n

structure Result where
  entry : Entry
  tidy : Tidy
  /-- The number each node has now, or none. -/
  moved : Array (Option Nat)
  /-- The source node of each effect that is left, by its number now. -/
  lines : Array (Option Nat)
  /-- The nodes that a fact was found by, with what they read. -/
  asked : List Nat
  raised : Array Raise
  checks : List CheckLine

/-- What the effect of each line follows now, where `old` is the text of the
    source and `p` what it followed there. What followed an effect that is gone
    follows what was before it. -/
def Result.follows (r : Result) (old : Array (List String)) : String → String :=
  let now := Id.run do
    let mut now : Array (Option Nat) := Array.replicate old.size none
    for j in r.lines, i in [0:r.lines.size] do if let some j := j then now := now.setIfInBounds j (some i)
    return now
  let rec before (n : Nat) (p : String) : String := match n,p.toNat? with
    | n+1,some j => match now.getD j none,old[j]? with
      | some i,_ => toString i
      | none,some ("effect"::_::p::_) => before n p
      | _,_ => p
    | _,_ => p
  before old.size

/-- The text of line `j` of the source, `old`, for the entry. `before` is what
    `follows` gives, and `move` the text of a node. -/
def Result.tell (r : Result) (old : Array (List String)) (before : String → String) (move : String → Except String String)
    (j : Nat) : Except String String := do
  let "effect"::op::prev::xs := old.getD j [] | throw s!"line {j} is no effect"
  -- Redirect each entry edge of a former success arm through the
  -- guard. The innermost such arm has the last matching start.
  let prior := before prev
  let prev := (r.checks.foldl (fun edge check =>
    if check.start ≤ j && j < check.line && before ((old.getD check.line []).getD 2 "") == prior then
      before (toString check.line) else edge) prior)
  if let some check := r.checks.find? (·.line == j) then
    return s!"effect Panic({check.code}) {prev} {check.test}"
  let some b := (r.raised.filter (·.line ≤ j)).back? | return " ".intercalate ("effect"::op::prev::(← xs.mapM move))
  if j == b.line then return " ".intercalate ("effect"::s!"Open({b.to})"::prev::(← xs.mapM move))
  let (was,is) := (s!"Bytes({b.base},",s!"Bytes({b.to},")
  if (op.splitOn was).length == 1 then return " ".intercalate ("effect"::op::prev::(← xs.mapM move))
  let xs ← xs.mapM fun x => match b.counts.find? (toString ·.1 == x) with
    | some (_,t) => pure (toString t)
    | none => move x
  return " ".intercalate ("effect"::op.replace was is::prev::xs)

/-- Nodes `xs` and what they read. -/
private def within (src : Array Kernel.Node) (xs : List Nat) : List Nat := Id.run do
  let mut some_ := Array.replicate src.size false
  for x in xs do some_ := some_.setIfInBounds x true
  for k in [0:src.size] do
    let i := src.size-1-k
    if some_.getD i false then for x in args (src.getD i (.num 0)) do some_ := some_.setIfInBounds x true
  return (List.range src.size).filter (some_.getD · false)

/-- Unused self-selections after the terminal effect record parameter
    rows in the raw graph. They are ordinary well-formed pure nodes, with
    no consumers, discarded by liveness. This lets independent proof
    replay recover the same proposals from Entry alone. -/
def parameterMark (i : Nat) : Kernel.Node := .ite i i i

private def markedParameters (src : Array Kernel.Node) : Array Nat := Id.run do
  let mut ids := #[]
  for k in [:src.size] do
    let some (.ite i x y) := src[src.size-1-k]? | break
    unless i == x && i == y do break
    ids := ids.push i
  return ids

private def propose (a : Entry) (src : Array Kernel.Node) (form : List Nat) (merged : Option (List Nat))
    (sized under : List Nat) (arity : Nat) (parameters : Array Nat) : Except String Result := do
  unless a.plain do throw "words have other numbers than their nodes"
  let c := bare a.nodes
  let n := a.nodes.length
  let first := forward c n [] a.body
  -- The source has a node for each place where it says a length. That and its
  -- test have to read one, and the test keeps its form.
  let is x := sized.any (twin c 16 x)
  let all := if sized.isEmpty then [] else List.range n
  let lengths := within src (all.filter is)
  let merged := merged.map (lengths ++ ·)
  let form := form ++ all.filter fun x => (learn c 16 true x []).any is || (learn c 16 false x []).any is
  let start : Work := {m := ⟨c,⟨.nil,0,.nil,0,[],[]⟩,.nil,.nil⟩, src, uses := counted src a.fuse.body, form, sized, merged, lengths, under}
  -- Parameter slots are effects supplied by the caller. Keep even
  -- unused slots in order so that the calling convention is stable.
  let beginBody : Walk (Flow × Plan) := do
    let mut path : Path := {}
    for slot in [0:arity] do
      let (j,p) ← effect path
      unless j == slot do throw "procedure parameters must precede the body"
      let (_,p) ← bind (W-1) j p
      path := p
    walk c n first path
  let ((b,plan),w) ← beginBody.run start
  -- What nothing reads goes, from the last node to the first. An arm reads
  -- what it names for the join only if something reads the word of the join.
  let (names,reads) := named b
  let joined := aliases b
  let mut of := Array.replicate w.nodes.size []
  let mut count := Array.replicate w.nodes.size 0
  for x in names do count := count.modify x (· + 1)
  for (j,y) in joined do
    of := of.modify j (y :: ·)
    count := (count.modify j (· - 1)).modify y (· - 1)
  let mut live := count.map (· != 0)
  for x in parameters do
    if let some j := w.m.to.get x then live := live.setIfInBounds j true
  for x in w.held do live := live.setIfInBounds x true
  for i in [0:w.nodes.size] do
    if w.lines[i]?.join.isSome && !reads.contains i && (of.getD i []).isEmpty then live := live.setIfInBounds i true
  for k in [0:w.nodes.size] do
    let i := w.nodes.size-1-k
    if live.getD i false then
      for x in of.getD i [] ++ args (w.nodes.getD i (.num 0)) do live := live.setIfInBounds x true
  let mut next := 0
  let mut moved := #[]
  for i in [0:w.nodes.size] do
    moved := moved.push (if live.getD i false then some next else none)
    if live.getD i false then next := next+1
  let f x := (moved.getD x none).getD 0
  let mut nodes := #[]
  let mut lines := #[]
  for i in [0:w.nodes.size] do
    if live.getD i false then
      nodes := nodes.push (match w.nodes.getD i (.num 0) with | .wvar j => .wvar (f j) | n => rename f n)
      lines := lines.push (w.lines.getD i none)
  let (b,plan) := drop f (fun j => !live.getD j false) b plan
  let to := (List.range n).map fun i => (w.m.to.get i).bind fun t => moved.getD t none
  return ⟨⟨nodes.toList,Flow.map f b⟩,⟨to,w.bits.toList,plan⟩,to.toArray,lines,within src w.asked,
    w.raised.map fun r => {r with counts := r.counts.map fun (n,t) => (n,f t)},
    w.checks.map fun check => {check with test := f check.test}⟩

/-- Treat a held literal as an independent unknown word in the proposal,
    including when its bits reach a loop index or a guard indirectly.
    Offsets above every input and the direct-read range are fresh names
    only. Restore the exact literal before returning a graph or checking
    the proposal. Neither the proof nor the exported code has these reads. -/
def guess (a : Entry) (form : List Nat := []) (merged : Option (List Nat) := none) (sized : List Nat := [])
    (under : List Nat := []) (arity : Nat := 0) (parameters : Array Nat := #[]) : Except String Result := do
  let src := a.nodes.toArray
  let parameters := if parameters.isEmpty then markedParameters src else parameters
  if parameters.isEmpty then return ← propose a src form merged sized under arity parameters
  let fresh := src.foldl (init := 2^32) fun off n => match n with
    | .word i => max off (i+1)
    | _ => off
  let mut symbolic := src
  for j in parameters do
    if src[j]? matches some (.num _) then symbolic := symbolic.set! j (.word (fresh+j))
  let r ← propose {a with nodes := symbolic.toList} symbolic form merged sized under arity parameters
  let nodes ← r.entry.nodes.mapM fun n => do
    if let .word off := n then
      if off ≥ fresh then
        let some (.num x) := src[off-fresh]? | throw "missing parameter literal"
        return Kernel.Node.num x
    return n
  return {r with entry := {r.entry with nodes}}

def _root_.Tarn.Tx.DAG.Out.near (c : Ctx) (fs : List Nat) : Out → List Bool
  | .ask q _ => [narrow c q.addr || fs.contains q.addr]
  | _ => []

def _root_.Tarn.Tx.DAG.Out.calls : Out → List Nat
  | .ask q _ => [q.addr]
  | _ => []

/-- `near` while a buffer is open. -/
def _root_.Tarn.Tx.DAG.Grow.near (g : Nodes) : Grow → List Nat → List Bool
  | .read _ j p,fs | .look _ j p,fs | .said _ j p,fs | .peek _ _ _ _ j p,fs => p.near g (kept g [j] fs)
  | .require i _ p,fs => p.near g (learn (bare g) 16 true i fs)
  | .fork i a b,fs => a.near g (learn (bare g) 16 true i fs) ++ b.near g (learn (bare g) 16 false i fs)
  | .write _ _ _ p,fs | .put _ _ p,fs | .poke _ _ _ _ _ p,fs | .under _ _ p,fs | .bytes _ _ _ _ p,fs | .raw _ _ _ p,fs | .part _ _ _ _ p,fs | .reply _ _ _ _ p,fs
  | .clear _ p,fs => p.near g fs
  | .loop h _ _ a p,fs => a.near g (kept g h.ids fs) ++ p.near g (kept g h.ids fs)
  | .built _ _ _ b _ o p,fs =>
    let after := kept g b.binds fs
    b.near g fs ++ o.near (bare g) after ++ p.near g (kept g o.binds after)
  | .take _ _ o p,fs => o.near (bare g) fs ++ p.near g (kept g o.binds fs)
  | .next .. ,_ | .leave ..,_ | .done _,_ | .relay _,_ => []

def _root_.Tarn.Tx.DAG.Grow.calls : Grow → List Nat
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .reply _ _ _ _ p | .clear _ p => p.calls
  | .fork _ a b | .loop _ _ _ a b => a.calls ++ b.calls
  | .built _ _ _ b _ o p => b.calls ++ o.calls ++ p.calls
  | .take _ _ o p => o.calls ++ p.calls
  | .next .. | .leave .. | .done _ | .relay _ => []

/-- For the address of each call whether the checker of the code sees that
    it is below 2^160. -/
def near (g : Nodes) (f : Flow) (fs : List Nat) : List Bool :=
  let c := bare g
  match f with
  | .ask q _ j p => (narrow c q.addr || fs.contains q.addr) :: near g p (kept g [j] fs)
  | .require i _ p => near g p (learn c 16 true i fs)
  | .built _ _ s _ o p => s.near g fs ++ o.near c fs ++ near g p (kept g o.binds fs)
  | .choose i a b => near g a (learn c 16 true i fs) ++ near g b (learn c 16 false i fs)
  | .branch i a b p => near g a (learn c 16 true i fs) ++ near g b (learn c 16 false i fs) ++
      near g p (kept g (a.binds ++ b.binds) fs)
  | .method p => near g p []
  | .write _ _ _ p | .log _ _ p => near g p fs
  | .read q j p => near g p (cond q.narrow (address c j (kept g [j] fs)) (kept g [j] fs))
  | .create _ _ _ j p => near g p (address c j (kept g [j] fs))
  | .code _ _ js p => near g p (kept g js fs)
  | .loop h a b => near g a [] ++ near g b (kept g h.ids fs)
  | .arg _ j p | .closed _ _ j p | .look _ j p | .reply _ j p | .alias _ j p => near g p (kept g [j] fs)
  | _ => []

def calls : Flow → List Nat
  | .ask q _ _ p => q.addr :: calls p
  | .built _ _ s _ o p => s.calls ++ o.calls ++ calls p
  | .choose _ a b | .loop _ a b => calls a ++ calls b
  | .branch _ a b p => calls a ++ calls b ++ calls p
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => calls p
  | _ => []

/-- `lengths` while a buffer is open. -/
def _root_.Tarn.Tx.DAG.Grow.lengths (g : Nodes) (same : Nat → Nat → Bool) : Grow → List Nat → List (Nat × Bool)
  | .read _ j p,fs | .look _ j p,fs | .said _ j p,fs | .peek _ _ _ _ j p,fs => p.lengths g same (kept g [j] fs)
  | .require i _ p,fs => p.lengths g same (learn (bare g) 16 true i fs)
  | .fork i a b,fs => a.lengths g same (learn (bare g) 16 true i fs) ++ b.lengths g same (learn (bare g) 16 false i fs)
  | .bytes _ x _ _ p,fs | .raw _ x _ p,fs | .reply _ x _ _ p,fs => (x,fs.any (same x)) :: p.lengths g same fs
  | .write _ _ _ p,fs | .put _ _ p,fs | .poke _ _ _ _ _ p,fs | .under _ _ p,fs | .part _ _ _ _ p,fs | .clear _ p,fs => p.lengths g same fs
  | .loop h _ _ a p,fs => (h.count,fs.any (same h.count)) :: a.lengths g same (kept g h.ids fs) ++ p.lengths g same (kept g h.ids fs)
  | .built _ _ w b _ o p,fs => (w.elim [] fun w => [(w.count,fs.any (same w.count))]) ++ b.lengths g same fs ++ p.lengths g same (kept g (b.binds ++ o.binds) fs)
  | .take _ _ o p,fs => p.lengths g same (kept g o.binds fs)
  | .next .. ,_ | .leave ..,_ | .done _,_ | .relay _,_ => []

/-- The length of all bytes that are copied and the count of each loop that
    writes a list, with whether the checker of the code has seen a test that
    leaves it below 2^160. Not even a mask says that to it. A `method` mark
    is in no block, so what was known goes on past it. -/
def lengths (g : Nodes) (same : Nat → Nat → Bool) : Flow → List Nat → List (Nat × Bool)
  | .ask _ x j p,fs => (match x with | .tail _ _ _ n _ _ => [(n,fs.any (same n))] | _ => []) ++ lengths g same p (kept g [j] fs)
  | .require i _ p,fs => lengths g same p (learn (bare g) 16 true i fs)
  | .built _ _ s _ o p,fs => s.lengths g same fs ++ lengths g same p (kept g (s.binds ++ o.binds) (s.low (bare g) fs))
  | .choose i a b,fs => lengths g same a (learn (bare g) 16 true i fs) ++ lengths g same b (learn (bare g) 16 false i fs)
  | .branch i a b p,fs => lengths g same a (learn (bare g) 16 true i fs) ++ lengths g same b (learn (bare g) 16 false i fs) ++
      lengths g same p (kept g (a.binds ++ b.binds) fs)
  | .loop h a b,fs => lengths g same a (kept g h.ids fs) ++ lengths g same b (kept g h.ids fs)
  | .method p,fs | .write _ _ _ p,fs | .log _ _ p,fs => lengths g same p fs
  | .code _ _ js p,fs => lengths g same p (kept g js fs)
  | .read _ j p,fs | .create _ _ _ j p,fs | .arg _ j p,fs | .closed _ _ j p,fs | .look _ j p,fs | .reply _ j p,fs
  | .alias _ j p,fs => lengths g same p (kept g [j] fs)
  | _,_ => []

/-- The simpler entry for `a`. The nodes `fixed` keep their form as well.
    Its buffers start at `under` or higher, in their order. -/
def find (a : Entry) (fixed : List Nat := []) (under : List Nat := []) : Except String Result := do
  let wide (r : Result) := ((calls a.body).zip (near r.entry.nodes r.entry.body [])).filterMap fun (x,ok) =>
    if ok then none else some x
  -- Those that a test bounds in `a` and none in the simpler entry.
  let said := lengths a.nodes (twin (bare a.nodes) 16) a.body []
  let short (r : Result) := (said.zip (lengths r.entry.nodes (· == ·) r.entry.body [])).filterMap
    fun ((x,was),(_,ok)) => if was && !ok then some x else none
  -- Equal nodes are one at first, so that a test is found again. Then only
  -- those that led to something are, and the optimizer decides on the others.
  let first ← guess a (under := under)
  let mut form := fixed ++ wide first
  let mut sized := short first
  let mut r ← guess a form first.asked sized under
  for _ in [0:3] do
    let (more,longer) := (wide r,short r)
    if more.all form.contains && longer.all sized.contains then break
    (form,sized) := (more ++ form,longer ++ sized)
    r ← guess a form first.asked sized under
  let source := a.fuse
  let m := r.tidy.paired source r.entry
  unless source.plain do throw "tidyOk: a.plain failed on the fused source"
  unless r.entry.plain do throw "tidyOk: b.plain failed on the simpler entry"
  unless m.worded source.body do throw "tidyOk: worded failed for a buffered entry"
  unless follow m (.turn [] []) source.body r.tidy.plan {} r.entry.body do
    throw "tidyOk: follow failed"
  return r

end Tidying

/-- How many buffers it opens. -/
def Flow.buffers : Flow → Nat
  | .built _ _ _ _ _ p => p.buffers + 1
  | .choose _ a b | .loop _ a b => a.buffers + b.buffers
  | .branch _ a b p => a.buffers + b.buffers + p.buffers
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .ask _ _ _ p | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => p.buffers
  | _ => 0

/-- The entry that is lowered: a simpler one, or what `fuse` leaves with a
    line for the trace that says why. -/
def Entry.tidied (a : Entry) (under : List Nat := []) : Entry × Option String :=
  match Tidying.find a (under := under) with
  | .ok r => (r.entry,none)
  | .error why => (a.fuse,some s!"tidy skipped: {why}")

end Tarn.Tx.DAG
