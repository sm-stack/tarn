/- Cuts an entry into a router and its facets and writes them down as Lean
   sources of their own. `Split.takes_ok` and `Split.split_ok` refuse a wrong
   cut, so nothing here is proved or trusted.

   The router has the table of the source, where the arm of a method that moved
   sends the call on. A facet has a table of the methods that it takes. The
   modules that the generator writes give each a `read` and a `stdCore`, as the
   reader gives a source, so that `tx_segments` proves their code. -/
import Tarn.Tx.Split
import Tarn.Tx.Generate

namespace Tarn.Tx.DAG.Split
open Kernel
open _root_.Tarn.Tx.DAG.Asking

/-- What the build has to know of a method: whether a facet can have it, or
    else why not, and how many steps it takes. -/
structure Known where
  selector : Nat
  steps : Nat
  /-- The selector of the first method with this body. -/
  like : Nat
  stays : Option String
deriving Inhabited, Repr

/-- Whether a buffer that is written reads a table. -/
private def Grow.tables : Grow → Bool
  | .read (.data ..) _ _ => true
  | .fork _ a b | .loop _ _ _ a b => tables a || tables b
  | .built _ _ _ b _ _ p => tables b || tables p
  | .require _ _ p | .read _ _ p | .look _ _ p | .said _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .reply _ _ _ _ p | .clear _ p | .take _ _ _ p => tables p
  | .done _ | .next _ _ | .leave _ _ | .relay _ => false

/-- Why no facet can have this arm. -/
def staysFor (p : Flow) : Option String :=
  let q := p.swap fun _ _ q => q
  if !p.hands true then some "it goes on after its end"
  else if !p.tame then some (if (ends p) then "it can end in SELFDESTRUCT" else "it can return a reply of any length")
  else if !q.free then some "it reads what follows the router's code"
  else if tables p then some "it reads a table of constants, which lies in the router's code"
  else none
where
  ends : Flow → Bool
    | .destroys _ => true
    | .branch _ a b p => ends a || ends b || ends p
    | .choose _ a b | .loop _ a b => ends a || ends b
    | .built _ _ _ _ _ p => ends p
    | .read _ _ p | .write _ _ _ p | .log _ _ p | .method p | .arg _ _ p | .recover _ _ p | .ask _ _ _ p | .look _ _ p
    | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p | .require _ _ p => ends p
    | _ => false
  -- `EVM.marks` takes no CODECOPY: a facet's code is proved before its stub is in it.
  tables : Flow → Bool
    | .read (.data ..) _ _ => true
    | .branch _ a b p => tables a || tables b || tables p
    | .choose _ a b | .loop _ a b => tables a || tables b
    | .built _ _ b _ _ p => Grow.tables b || tables p
    | .read _ _ p | .write _ _ _ p | .log _ _ p | .method p | .arg _ _ p | .recover _ _ p | .ask _ _ _ p | .look _ _ p
    | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p | .require _ _ p => tables p
    | _ => false

/-- The parts of an entry's table. -/
private structure Opened where
  /-- `receive` with where its lines end, its test and its arm. -/
  door : Option (Nat × Nat × Flow)
  rows : Array Row
  miss : Row
  /-- Where the table starts and the node of the selector. -/
  start : Nat
  key : Nat

/-- A table with the mark around its last method, which the lowering leaves
    out where that one ends in a choice. -/
def closed : Nat → Flow → Flow
  | 1,.require i [] p | 1,.method (.require i [] p) => .method (.require i [] p)
  | n+1,.choose i a p => .choose i a (closed n p)
  | n,.method p => .method (closed n p)
  | _,p => p

private def opened (a : Entry) (g : Tarn.Graph) (first : Bool) (methods : Nat) : Except String Opened := do
  let (nodes,lines) := (a.nodes.toArray,g.nodes.toArray)
  let [out] := g.outs | throw "an entry has one end"
  let (door,start,last,p) ← if !first then pure (none,0,out,a.body) else do
    let .choose i r p := (marked a.body).1 | throw "no receive"
    let (x,y,z) ← select lines out
    unless x == i && z+1 == out do throw "receive is another choice"
    pure (some (i,y,(marked r).1),y+1,z,p)
  let some (.op _ (k::_)) := (test? p).bind (nodes[·]?) | throw "a test of the table compares nothing"
  let (rows,from_,stop,q) ← rowsOf nodes lines methods start last (closed methods p)
  return {door, rows := rows.toArray, miss := ⟨0,from_,stop,q⟩, start, key := k}

private def line (n : Kernel.Node) : Lay Nat := do
  let i := (← get).nodes.size
  let line ← liftM (exportKernelNode n)
  modify fun s => {s with nodes := s.nodes.push n, lines := s.lines.push line}
  return i

/-- The arm that `sends` reads: the whole call to `addr`, and its reply. -/
private def forward (addr : Nat) (prev : String) : Lay Flow := do
  let (n,a,gas) := (← line .size,← line (.num addr),← line (.num (W-1)))
  let st ← effect "Delegate(Whole)" prev [a,gas,n]
  let z ← effect "ReturnDataSize" (toString st) []
  let one ← line (.op .eq [z,← line (.num 1)])
  let quiet ← effect "Revert" (toString z) []
  let ok ← effect "Relay" (toString z) []
  let ends ← effect "Select" (toString z) [one,quiet,ok]
  let loud ← effect "Bubble" (toString z) []
  let far ← line (.num (W-1))
  let w ← effect "ReplyWord" (toString z) [far]
  let none_ ← effect "Revert" (toString w) []
  let failed ← effect "Select" (toString z) [z,loud,none_]
  discard <| effect "Select" (toString z) [st,ends,failed]
  return .ask (.delegate a gas) (.whole n) st (.read .retSize z (.choose st (.choose one (.revert (.words [])) (.relay true))
    (.choose z (.relay false) (.reply far w (.revert (.words []))))))

/-- What the source has once for all and a table twice. -/
structure Cut where
  entry : Entry
  graph : Tarn.Graph
  moves : List (Option Moves)

/-- Whether the arms of two rows are the same steps over nodes that stand the
    same way, as those of two methods with one body do. -/
private def twins (nodes : Array Kernel.Node) (lines : Array String) (a b : Row) : Bool :=
  let f : Moves := [(0,0,a.body),(a.body,b.body,a.stop+1-a.body)]
  let there (word : String) : String := match word.toNat? with
    | some x => toString (f.at_ x)
    | none => word
  a.stop - a.body == b.stop - b.body && Tidying.Flow.map f.at_ a.arm == b.arm &&
    (List.range (a.stop+1-a.body)).all fun i => match nodes[a.body+i]?,nodes[b.body+i]? with
      | some (.wvar _),some (.wvar _) => match (lines.getD (a.body+i) "").splitOn " ",(lines.getD (b.body+i) "").splitOn " " with
        -- What stands before an arm is the end of another one.
        | "effect"::o::p::xs,"effect"::o'::p'::ys => o == o' && xs.map there == ys &&
          (there p == p' || (p.toNat?.all (· < a.body) && p'.toNat?.all (· < b.body)))
        | _,_ => false
      | some x,some y => Tidying.rename f.at_ x == y
      | _,_ => false

/-- The methods of a table, in the order of the source. -/
def methods (a : Entry) (g : Tarn.Graph) (first : Bool) (n : Nat) : Except String (List Known) := do
  let t ← opened a g first n
  let like (r : Row) := ((t.rows.find? (twins a.nodes.toArray g.nodes.toArray · r)).map (·.selector)).getD r.selector
  return t.rows.toList.map fun r => ⟨r.selector,r.arm.steps,like r,staysFor r.arm⟩

/-- Rows that can share an arm by `alike`, each group where its first stands. -/
private def grouped (alike : Nat → Nat → Bool) (order : List Nat) : List (List Nat) :=
  order.foldl (init := []) fun out m =>
    let has (g : List Nat) := g.head?.any (alike · m)
    if out.any has then out.map fun g => if has g then g ++ [m] else g else out ++ [[m]]

/-- An arm of the source again, and where its nodes are. -/
private def again (nodes : Array Kernel.Node) (lines : Array String) (front : Moves) (r : Row) (prev : String) : Lay Flow := do
  let f ← Asking.copy nodes lines front r.body r.stop prev
  modify fun s => {s with moves := s.moves.push (some f)}
  return Tidying.Flow.map f.at_ r.arm

/-- One arm for rows that are `twins`, laid out for the first. -/
private def sharing (rs : List Row) (put : Row → Lay Flow) : Lay Flow := do
  let some r := rs.head? | throw "an empty group"
  let p ← put r
  let some (some f) := (← get).moves.back? | throw "an arm without its moves"
  for x in rs.drop 1 do
    let f := f.map fun (i,j,n) => (if i < r.body then i else i-r.body+x.body,j,n)
    modify fun s => {s with moves := s.moves.push (some f)}
  return p

/-- A table with an arm for each group, and `more` after them or else what
    the source does with any other selector. One that asks for more selectors
    than one has an `or` of their tests. -/
private def groupTable (nodes : Array Kernel.Node) (lines : Array String) (put : List Row → String → Lay Flow) (front : Moves) (key : Nat)
    (miss : Row) (more : Option (Lay (Flow × Nat))) : List (List Row) → Lay (Flow × Nat)
  | [] => do
    if let some more := more then return ← more
    let f ← Asking.copy nodes lines front miss.body miss.stop
    modify fun s => {s with moves := s.moves.push (some f)}
    return (Tidying.Flow.map f.at_ miss.arm,(← get).nodes.size-1)
  | ms::rest => do
    let tests ← ms.toArray.mapM fun r => compare .eq key r.selector
    let some first := tests[0]? | throw "an empty group"
    let t ← (tests.toList.drop 1).foldlM (fun a b => line (.op .or [a,b])) first
    -- An error is a way out of the arm that it is in.
    let ends := rest.isEmpty && more.isNone && miss.arm == fails
    let prev ← if ends then toString <$> effect "Check" "-" [t] else pure "-"
    let arm ← put ms prev
    let a := (← get).nodes.size-1
    if ends then return (.method (.require t [] arm),a)
    let (p,b) ← groupTable nodes lines put front key miss more rest
    return (.choose t (.method arm) p,← effect "Select" "-" [t,a,b])

/-- A table in the order `asks`, whose methods `groups` puts together. A
    fallback stands once, so a table with one has no fork. -/
private partial def treeTable (nodes : Array Kernel.Node) (lines : Array String) (put : List Row → String → Lay Flow) (front : Moves) (key : Nat)
    (miss : Row) (groups : List Nat → List (List Row)) (asks : Asks) : Lay (Flow × Nat) := do
  let (ms,rest) := asks.chain
  let more : Option (Lay (Flow × Nat)) := match rest with
    | .fork pivot low high => some do
      unless miss.arm == fails do throw "a fork in a table with a fallback"
      let t ← compare .lt key pivot
      let (p,a) ← treeTable nodes lines put front key miss groups low
      let (q,b) ← treeTable nodes lines put front key miss groups high
      return (.choose t p q,← effect "Select" "-" [t,a,b])
    | _ => none
  groupTable nodes lines put front key miss more (groups ms)

/-- The selectors as `treeTable` asks for them. -/
private partial def asked (groups : List Nat → List (List Row)) (asks : Asks) : List Nat :=
  let (ms,rest) := asks.chain
  (groups ms).flatten.map (·.selector) ++ match rest with
    | .fork _ low high => asked groups low ++ asked groups high
    | _ => []

/-- How many tests a way of such a table has at most, and just as many
    where a fallback follows them. -/
private def ways (groups : List Nat → List (List Row)) (asks : Asks) : Nat :=
  let (ms,rest) := asks.chain
  if rest matches .fork .. then asks.order.length else (groups ms).length

/-- Whether something but a revert with no data follows the methods. -/
def fallback (a : Entry) (g : Tarn.Graph) (first : Bool) (n : Nat) : Except String Bool :=
  return (← opened a g first n).miss.arm != fails

/-- The router: `to` gives the account of the facet that has a method, by its
    place in the source. The table has the order `asks`, where the methods of
    one facet that follow each other share an arm. -/
def router (a : Entry) (g : Tarn.Graph) (first : Bool) (n : Nat) (asks : Asks) (to : Nat → Option Nat) : Except String (Cut × Routed) := do
  let (nodes,lines) := (a.nodes.toArray,g.nodes.toArray)
  let t ← opened a g first n
  let run : Lay (Flow × Routed) := do
    let (front,door) ← match t.door with
      | none => pure ([],none)
      | some (i,y,r) => do
        let front ← Asking.copy nodes lines [] 0 i
        let f ← Asking.copy nodes lines front (i+1) y
        pure (front,some (i,f,Tidying.Flow.map f.at_ r,(← get).nodes.size-1))
    let front ← Asking.copy nodes lines front t.start t.key
    let alike (x y : Nat) := match to x,to y with
      | none,none => (t.rows[x]?).any fun x => (t.rows[y]?).any (twins nodes lines x)
      | some x,some y => x == y
      | _,_ => false
    let groups (ms : List Nat) := (grouped alike ms).map (·.filterMap (t.rows[·]?))
    let put (ms : List Row) (prev : String) : Lay Flow :=
      match ms.head?.bind fun r => (t.rows.findIdx? (·.selector == r.selector)).bind to with
      | some addr => do
        let p ← forward addr prev
        modify fun s => {s with moves := s.moves ++ (ms.map fun _ => (none : Option Moves)).toArray}
        return p
      | none => sharing ms fun r => again nodes lines front r prev
    let (p,b) ← treeTable nodes lines put front (front.at_ t.key) t.miss groups asks
    let miss := ((← get).moves.back?.bind id).getD []
    let p ← match door with
      | none => pure p
      | some (i,_,r,a) => do
        discard <| effect "Select" "-" [i,a,b]
        pure (Flow.choose i (.method r) p)
    return (p,⟨n,ways groups asks,t.key,front.at_ t.key,front,door.map (·.2.1),miss⟩)
  let ((p,o),s) ← run.run {}
  return (⟨⟨s.nodes.toList,p⟩,{g with nodes := s.lines.toList, outs := [s.lines.size-1]},s.moves.toList.take n⟩,o)

/-- `copy` with the immutable words from the end of the router's code, which
    has `base` bytes before them. -/
private def copyFar (nodes : Array Kernel.Node) (lines : Array String) (front : Moves) (r : Row) (prev : String) (base words : Nat) : Lay Flow := do
  let word (i : Nat) : Option Nat := do
    let "effect"::op::_ := (lines.getD i "").splitOn " " | none
    ((← op.dropPrefix? "CodeArg(").dropSuffix? ")").bind fun x => x.toString.toNat?
  let mut (f,lo,here) := (front,r.body,(← get).nodes.size)
  for i in [r.body:r.stop+1] do
    if (word i).isSome then
      if lo < i then f := f ++ [(lo,here,i-lo)]
      (here,lo) := (here+(i-lo)+3,i)
  f := f ++ [(lo,here,r.stop+1-lo)]
  let mut from_ := r.body
  for i in [r.body:r.stop+1] do
    let some k := word i | continue
    if from_ < i then discard <| part f from_ (i-1)
    let off ← line (.num (base+32*k))
    let "effect"::_::before::_ := (lines.getD i "").splitOn " " | throw "no line"
    let a ← effect "Address" (← follows f before) []
    let c ← effect "CodeCopy(1)" (toString a) [a,off]
    discard <| effect "CodeWord(0)" (toString c) []
    from_ := i+1
  if from_ ≤ r.stop then part f from_ r.stop
  modify fun s => {s with moves := s.moves.push (some f)}
  return (Tidying.Flow.map f.at_ r.arm).swap (ofRouter (bare (← get).nodes.toList) f base words)
where
  follows (f : Moves) (before : String) : Lay String := match before.toNat? with
    | some x => if x < r.body then pure prev else match f.find x with
      | some y => pure (toString y)
      | none => throw s!"node {x} of another part of the table"
    | none => pure prev
  part (f : Moves) (start stop : Nat) : Lay Unit := do
    for i in [start:stop+1] do
      let some n := nodes[i]? | throw s!"no node {i}"
      let own := (← get).nodes.size
      unless f.find i == some own do throw s!"node {i} does not come next"
      match n with
      | .wvar _ => do
        let "effect"::op::before::xs := (lines.getD i "").splitOn " " | throw s!"line {i} is no effect"
        let xs ← xs.mapM fun x => match x.toNat?.bind f.find with
          | some y => pure (toString y)
          | none => throw s!"line {i} names {x}"
        let text := " ".intercalate ("effect"::op::(← follows f before)::xs)
        modify fun s => {s with nodes := s.nodes.push (.wvar own), lines := s.lines.push text}
      | n => discard <| line (Tidying.rename f.at_ n)

/-- A facet of the methods in `asks`, by their places in the source. `base` is
    the length of the router's code and `words` how many immutable words
    follow it. -/
def facet (a : Entry) (g : Tarn.Graph) (first : Bool) (n : Nat) (asks : Asks) (base words : Nat) : Except String (Cut × Held) := do
  let (nodes,lines) := (a.nodes.toArray,g.nodes.toArray)
  let t ← opened a g first n
  let run : Lay (Flow × Held) := do
    let front ← match t.door with
      | none => pure []
      | some (i,_) => Asking.copy nodes lines [] 0 i
    let front ← Asking.copy nodes lines front t.start t.key
    let alike (x y : Nat) := (t.rows[x]?).any fun x => (t.rows[y]?).any (twins nodes lines x)
    let groups (ms : List Nat) := (grouped alike ms).map (·.filterMap (t.rows[·]?))
    let put (rs : List Row) (prev : String) := sharing rs fun r => copyFar nodes lines front r prev base words
    let (p,_) ← treeTable nodes lines put front (front.at_ t.key) {t.miss with arm := fails} groups asks
    return (p,⟨n,ways groups asks,t.key,front.at_ t.key,asked groups asks,front⟩)
  let ((p,o),s) ← run.run {}
  return (⟨⟨s.nodes.toList,p⟩,{g with nodes := s.lines.toList, outs := [s.lines.size-1]},s.moves.toList.take asks.order.length⟩,o)

/-- What `split_ok` checks of a router, for a build to say before any proof
    what is wrong. `to` are the facets with their selectors. -/
def Cut.routes (r : Cut) (o : Routed) (a : Entry) (to : List (Nat × List Nat)) : Except String Unit := do
  let m : Match := ⟨bare a.nodes,bare r.entry.nodes,.nil,.nil⟩
  let some xs := o.pairs m a.body r.entry.body | throw "the router has another table"
  unless xs.length == r.moves.length do throw s!"{xs.length} arms and {r.moves.length} places"
  for x in xs, f in r.moves do
    unless keeps m to f x do throw s!"the arm for {x.1} is not that of the source"

/-- The same of a facet and `takes_ok`. -/
def Cut.serves (r : Cut) (o : Held) (a : Entry) (first : Bool) (base words : Nat) : Except String Unit := do
  let m : Match := ⟨bare a.nodes,bare r.entry.nodes,.nil,.nil⟩
  let some p := table first a.body | throw "no receive"
  let some xs := o.pairs m p r.entry.body | throw "the facet has another table"
  unless xs.length == r.moves.length do throw s!"{xs.length} arms and {r.moves.length} places"
  for x in xs, f in r.moves, s in o.takes do
    unless f.any (carries m base words · x.2) do throw s!"the arm for {s} is not that of the source"

/-! ### As Lean text -/

/-- The definitions so far, each before what names it. -/
private abbrev Text := StateM (Array String)

private def leaf {α : Type} [Repr α] (x : α) : String := (reprPrec x 1024).pretty 1000000

/-- `p` with each `most` steps in a definition of their own. -/
private partial def flowText (name : String) (p : Flow) (deep : Nat := 0) (most := 40) : Text String := do
  if most ≤ deep then
    let text ← flowText name p 0
    let id := s!"{name}_{(← get).size}"
    modify (·.push s!"def {id} : Flow := {text}\n")
    return id
  let go (q : Flow) := flowText name q (deep+1)
  let list (xs : List Nat) := toString xs
  match p with
  | .read q j p => return s!"(.read {leaf q} {j} {← go p})"
  | .write t x y p => return s!"(.write {t} {x} {y} {← go p})"
  | .log d ts p => return s!"(.log {list d} {list ts} {← go p})"
  | .branch i a b p => return s!"(.branch {i} {← go a} {← go b} {← go p})"
  | .require i d p => return s!"(.require {i} {list d} {← go p})"
  | .choose i a b => return s!"(.choose {i} {← go a} {← go b})"
  | .method p => return s!"(.method {← go p})"
  | .arg i j p => return s!"(.arg {i} {j} {← go p})"
  | .recover xs j p => return s!"(.recover {list xs} {j} {← go p})"
  | .ask q x j p => return s!"(.ask {leaf q} {leaf x} {j} {← go p})"
  | .look q j p => return s!"(.look {leaf q} {j} {← go p})"
  | .code a off js p => return s!"(.code {a} {off} {list js} {← go p})"
  | .create a salt x j p => return s!"(.create {a} {leaf salt} {leaf x} {j} {← go p})"
  | .reply off j p => return s!"(.reply {off} {j} {← go p})"
  | .loop h a p => return s!"(.loop {leaf h} {← go a} {← go p})"
  | .alias y j p => return s!"(.alias {y} {j} {← go p})"
  | .built b s g l o p => return s!"(.built {b} {s} {leaf g} {leaf l} {leaf o} {← go p})"
  | p => return leaf p

/-- `n` as `size` bytes in hex. -/
def hexOf (size n : Nat) : String :=
  "0x" ++ String.join ((List.range (2*size)).reverse.map fun k => String.ofList [Nat.digitChar (n / 16^k % 16)])

/-- How many nodes a list of `entryText` has, and how many of those lists one
    declaration looks up in the trie. -/
private def most := 128
private def lists := 8

/-- A trie, with each part `deep` steps down in a definition of its own. -/
private partial def trieText (name : String) (deep : Nat) : Trie Kernel.Node → Text String
  | .nil => return ".nil"
  | .node v l r => do
    let value := match v with
      | none => "none"
      | some n => s!"(some ({Gen.node n}))"
    let text := s!"(.node {value} {← trieText name (deep-1) l} {← trieText name (deep-1) r})"
    unless deep == 1 do return text
    let id := s!"{name}{(← get).size}"
    modify (·.push s!"def {id} : Trie Kernel.Node := {text}\n")
    return id

/-- The nodes of the entry `<name>` as the trie `<name>.graph` and that it holds
    them, `<name>.valid`, as the reader makes both of a source. `tx_segments`
    checks a large entry in parts only where it finds these. -/
private def graphText (name : String) (a : Entry) : String := Id.run do
  let (size,stretch) := (a.nodes.length,most*lists)
  let (trie,defs) := (trieText s!"{name}.trie" 6 (index a.nodes)).run #[]
  let mut out := String.join defs.toList ++ s!"def {name}.graph : Tarn.Tx.DAG.Graph := ⟨{trie},{size}⟩\n"
  let last := (size - 1) / stretch
  let rest (i : Nat) := s!"{name}Nodes{i*lists}"
  let holds := s!"{name}.graph.nodes.holds"
  out := out ++ s!"theorem {name}.last : ({holds} {rest last} {last*stretch} && Nat.beq ({last*stretch} + {rest last}.length) {name}.graph.size) = true := by decide +kernel\n"
  let mut proof := s!"(lists_last {name}.last)"
  for i in (List.range last).reverse do
    out := out ++ s!"kernel_rfl {name}.next{i} : {rest i}.drop {stretch} = {rest (i+1)}\n" ++
      s!"theorem {name}.part{i} : {holds} ({rest i}.take {stretch}) {i*stretch} = true := by decide +kernel\n"
    proof := s!"(lists_next {stretch} {name}.next{i} {name}.part{i} (by decide +kernel) {proof})"
  return out ++ s!"theorem {name}.valid : {name}.graph.Valid {name}.nodes := graph_of (x := {name}.graph) (g := {rest 0}) {proof}\n"

/-- An entry as `<name>`, with its nodes in lists of `most`. -/
def entryText (name : String) (a : Entry) : String := Id.run do
  let nodes := a.nodes.toArray
  let count := (nodes.size + most - 1) / most
  let mut out := ""
  for i in (List.range count).reverse do
    let rest := if i+1 == count then "[]" else s!"{name}Nodes{i+1}"
    let some_ := (nodes.extract (i*most) ((i+1)*most)).toList.map fun n => s!"({Gen.node n})"
    out := out ++ s!"def {name}Nodes{i} : Nodes := {" :: ".intercalate some_} :: {rest}\n"
  let (p,defs) := (flowText (name ++ "Flow") a.body).run #[]
  return out ++ String.join defs.toList ++ s!"def {name} : Entry := ⟨{name}Nodes0,{p}⟩\n"


private def limits := "set_option Elab.async false\nset_option maxRecDepth 131072\nset_option maxHeartbeats 4000000\n"

/-- Check the rewrite, the facts and the pairing in separate stretches.
    A fact can refer to every one before it. -/
private def runtimeUpper (body : String) (nodes facts : Nat) : String := Id.run do
  if max nodes facts ≤ 512 then
    return s!"theorem upperCheck : Valid {body}.nodes witness := upper_ok (by decide +kernel)\n"
  let mut out := s!"def tries := witness.tries {body}.nodes\n"
  let mut proofs := ""
  for (name,what,size,step) in [("rewrite","Stretch.rewrite",nodes,512),
      ("facts","Stretch.facts",facts,48),("pairs",s!"Stretch.pairs {facts}",nodes,512)] do
    let mut proof := "rfl"
    for i in [:(size+step-1)/step] do
      let lo := i*step
      let n := min step (size-lo)
      let id := s!"{name}Check{lo}"
      out := out ++ s!"theorem {id} : ({what}).ok tries witness {lo} {n} = true := by decide +kernel\n"
      proof := if lo == 0 then id else s!"(Stretch.join (lo := 0) (m := {lo}) (n := {n}) _ {proof} {id})"
    proofs := proofs ++ " " ++ proof
  return out ++ s!"theorem upperCheck : Valid {body}.nodes witness := valid_of tries (n := {nodes}) (m := {facts}) (by decide +kernel) (index_ok _) (index_ok _) (index_ok _) rfl{proofs}\n"

/-- A runtime with a known suffix. The source and its order are checked as
    for a router. Only the outer methods are separate proof obligations. -/
def runtimeText (space read : String) (a : Entry) (order : Option Arranged) (data facts : Nat) (bytes : List Nat) : String := Id.run do
  let (b,why) := a.tidied
  let (body,same) := if why.isSome then ("fused","fuses") else ("tidied","tidies")
  let mut out := s!"\nnamespace {space}\nopen Tarn Tarn.Tx Tarn.Tx.DAG\n{limits}"
  if let some r := order then
    let o := r.tables
    out := out ++ entryText "ordered" a ++ graphText "ordered" a ++
      s!"def tables : Asking.Tables := ⟨{o.first},{o.methods},{o.key},{o.key'},{o.front}⟩\n" ++
      s!"def beside : Match := ⟨bare {read}.nodes,bare ordered.nodes,.nil,.nil⟩\n" ++
      s!"def moves : List Asking.Moves := {r.moves}\n" ++
      s!"theorem orderedSame : ordered.Same {read} := Asking.asked_same (m := beside) (o := tables) (n := {r.moves.length}) (bare_ok _) (bare_ok _) (by decide +kernel) (by decide +kernel) (Asking.alikes_more (fs := moves) Asking.alikes_none (by decide +kernel) rfl)\n"
  else
    out := out ++ s!"def ordered := {read}\ntheorem orderedSame : ordered.Same {read} := fun _ _ => rfl\n"
  let chunks := (bytes.length+159)/160
  for i in (List.range chunks).reverse do
    let tail := if i+1 == chunks then "[]" else s!"codeList{i+1}"
    let bs := (bytes.drop (i*160)).take 160
    out := out ++ s!"def codeList{i} : List Nat := {" :: ".intercalate (bs.map toString)} :: {tail}\n"
  out := out ++ "kernel_rfl codeListed : codeList0 = code\n"
  out := out ++ s!"tx_tidied ordered\n" ++
    runtimeUpper body b.nodes.length facts ++
    s!"def methods := Runtime.arms ({body}.body.methods.zip states) 0\n" ++
    s!"theorem dispatchCheck : checkWith (some methods) {body}.nodes witness cuts codeList0 {body}.body (cut 0 []) none = true := by decide +kernel\n"
  let count := (Runtime.arms (b.body.methods.map (·,DAG.cut 0 [])) 0).length
  let check := s!"Runtime.method {body}.nodes witness cuts codeList0 {data}"
  out := out ++ s!"theorem noMore : (methods.drop {count}).all ({check}) = true := by decide +kernel\n"
  let mut proof := "noMore"
  for i in (List.range count).reverse do
    for yes in [true,false] do
      out := out ++ s!"theorem method{i}_{yes} : ((methods.drop {i}).take 1).all (Runtime.side {body}.nodes witness cuts codeList0 {data} {yes}) = true := by decide +kernel\n"
    proof := s!"(Runtime.next (Runtime.both method{i}_true method{i}_false) {proof})"
  return out ++ s!"theorem allMethods : (methods.drop 0).all ({check}) = true := {proof}\n" ++
    s!"theorem runtimeChecked : Runtime.Checked {read} code cuts.image {data} :=\n" ++
    s!"  @Runtime.checked {read} ordered {body} witness cuts codeList0 {data} methods code codeListed orderedSame {same} upperCheck dispatchCheck (by simpa only [List.drop_zero] using allMethods)\nend {space}\n"

/-- How a source runs: with the initcode `image` after its code and `words`
    immutable words after that. -/
structure Form where
  image : Option String
  words : Option Nat

def Form.run : Form → String → String
  | ⟨none,none⟩,read => s!"{read}.run"
  | ⟨none,some n⟩,read => s!"{read}.runData {n}"
  | ⟨some i,none⟩,read => s!"{read}.runWith {i} []"
  | ⟨some i,some n⟩,read => s!"{read}.runBoth {i} {n}"

/-- The entry as the source `<space>.source`, which reads what it runs as. -/
def sourceText (space : String) (r : Cut) (f : Form) : String :=
  s!"namespace {space}\n{limits}{entryText "source.read" r.entry}{graphText "source.read" r.entry}@[irreducible] def source : Tx (List Nat) := {f.run "source.read"}\n" ++
  s!"theorem source.stdCore : source = {f.run "source.read"} := by unfold source; rfl\nend {space}\n"

/-- The code of that source, a block at a time. `code` is the namespace of the
    witness. -/
def runsText (space code : String) (r : Cut) : String :=
  let blocks := (List.range r.entry.tidied.1.body.methods.length).map fun i => s!"part{i}"
  s!"namespace {space}\n{limits}tx_segments {space}.source {code}.code {code}.witness {code}.cuts {code}.states [{", ".intercalate blocks}]\nend {space}\n"

/-- That `size` arms are right, about 80 steps in a declaration. `check` is a
    test of the arms from one on, for a list of what stands beside them. -/
private def checksText (size : Nat) (steps : List Nat) (rows : List String) (type none_ more : String) (check : Nat → String → String) :
    String × String := Id.run do
  let mut (out,proof) := ("",none_)
  let mut (lo,sum,now,i) := (0,0,#[],0)
  for n in steps, row in rows, k in [1:size+1] do
    (now,sum) := (now.push row,sum+n)
    if sum < 80 && k < size then continue
    out := out ++ s!"def moves{i} : List {type} := [{", ".intercalate now.toList}]\n" ++
      s!"theorem check{i} : {check lo s!"moves{i}"} = true := by decide +kernel\n"
    proof := s!"({more} (k := {k}) {proof} check{i} rfl)"
    (lo,sum,now,i) := (k,0,#[],i+1)
  return (out,proof)

private def matchText (read : String) : String :=
  s!"noncomputable def beside : Match := ⟨{read}.graph.bare,source.read.graph.bare,.nil,.nil⟩\n"

/-- That the deployed code `runtime` of a facet, which is the proved `code` with
    its marks, takes its methods. `read` is the entry of the source under the
    name with `graph` and `valid` below it. -/
def takesText (r : Cut) (o : Held) (source read : String) (first : Bool) (image : String) (base words : Nat) (code marked : List Nat) :
    String :=
  let steps := (r.entry.body.methods.map Flow.steps)
  let steps := r.moves.zipIdx.map fun (_,i) => (steps[i]?).getD 80
  let rows := r.moves.map fun f => toString (f.getD [])
  let (checks,proof) := checksText r.moves.length steps rows "Asking.Moves" "Split.carried_none" "Split.carried_more" fun lo fs =>
    s!"Split.carried beside {base} {words} ((held.pairs beside table source.read.body).getD []) {lo} {fs}"
  limits ++ matchText read ++
  s!"def held : Split.Held := ⟨{o.methods},{o.arms},{o.key},{o.key'},{o.takes},{o.front}⟩\n" ++
  s!"noncomputable def table : Flow := (Split.table {first} {source}.read.body).getD .pass\n" ++ checks ++
  s!"@[irreducible] def runtime : List Nat := Tarn.bytesOf {marked.length} {hexOf marked.length (marked.foldl (256 * · + ·) 0)}\n" ++
  s!"theorem isMarked : runtime = EVM.mark {code.length/256} {code.length%256} code 0 0 := by decide +kernel\n" ++
  s!"theorem takes : ∀ s ∈ held.takes, Split.Takes {source}.read {first} held.key {image} {base} {words} (EVM.mark {code.length/256} {code.length%256} code 0 0) s :=\n" ++
  s!"  Split.takes_ok (m := beside) (a := {source}.read) (b := source.read) (src := source) (code := code) (k := {r.moves.length}) ⟨{read}.valid,rfl⟩ ⟨source.read.valid,rfl⟩ (show Split.table {first} {source}.read.body = some table by decide +kernel)\n" ++
  s!"    (by decide +kernel) {proof} source.stdCore bytecode (by decide +kernel) (by decide +kernel) (by decide) (by decide)\n"

def address (n : Nat) : String := hexOf 20 n

/-- The arms of the router and the theorem of the bundle. A facet is its
    namespace, its account and its selectors, and `base` the length of the
    router's code with its image. The theorem is in the namespace `space`,
    and the witness in `code`. -/
def bundleText (space code : String) (r : Cut) (o : Routed) (source read : String) (f : Form) (base : Nat) (facets : List (String × Nat × List Nat)) : String :=
  let router := space ++ ".Router"
  let steps := (r.moves.map fun | none => 10 | some f => (f.map (·.2.2)).sum / 4)
  let rows := r.moves.map fun | none => "none" | some f => s!"some {f}"
  let (checks,proof) := checksText r.moves.length steps rows "(Option Asking.Moves)" "Split.kept_none" "Split.kept_more" fun lo fs =>
    s!"Split.kept beside to ((routed.pairs beside {source}.read.body source.read.body).getD []) {lo} {fs}"
  let door := match o.door with | none => "none" | some f => s!"(some {f})"
  let to := facets.map fun (_,addr,takes) => s!"({address addr},{takes})"
  let image := f.image.getD "[]"
  let front := if f.image.isSome then s!"{code}.code ++ {image}" else s!"{code}.code"
  let whole := if f.words.isSome then front ++ " ++ data" else front
  let data := match f.words with | none => "" | some n => s!"(data : List Nat) (size : data.length = 32*{n}) "
  let own := if f.words.isSome then s!"    (own : cd.chain.codeAt (cd.self % 2^160) = {whole})\n" else ""
  let known := facets.zipIdx.map fun ((ns,_,_),i) => s!"    (at{i} : cd.chain.codeAt {ns}.address = {ns}.runtime)\n"
  let rule := match f with
    | ⟨none,none⟩ => "split_plain" | ⟨none,some _⟩ => "split_data" | ⟨some _,none⟩ => "split_image" | ⟨some _,some _⟩ => "split_both"
  let runs := if f.words.isSome then s!"({router}.bytecode data size cd pre own)" else s!"({router}.bytecode cd pre)"
  let ready := facets.zipIdx.map fun ((ns,_,_),i) =>
    s!"  · rw [front]; exact Split.ready_ok (by decide +kernel) (by decide +kernel) at{i} {ns}.isMarked {ns}.takes\n"
  s!"namespace {router}\n{limits}{matchText read}" ++
  s!"def routed : Split.Routed := ⟨{o.methods},{o.arms},{o.key},{o.key'},{o.front},{door},{o.miss}⟩\n" ++
  s!"def to : List (Nat × List Nat) := [{", ".intercalate to}]\n" ++ checks ++ s!"end {router}\n\nnamespace {space}\n" ++
  s!"/-- The contract is the router, called with facets that hold these codes. -/\n" ++
  s!"theorem bytecode {data}(cd : TxCall) (pre : Own) (real : cd.Padded)\n{own}{String.join known}    :" ++
  s!" RunsBundle cd pre ({whole}) ({source} cd pre) := by\n" ++
  s!"  have front : ({front}).length = {base} := by decide +kernel\n" ++
  s!"  refine Split.{rule} (m := {router}.beside) (b := {router}.source.read) (o := {router}.routed) (to := {router}.to) (k := {r.moves.length})\n" ++
  s!"    ⟨{read}.valid,rfl⟩ ⟨{router}.source.read.valid,rfl⟩ (by decide +kernel) {proof.replace " check" s!" {router}.check"} (by decide +kernel) {source}.stdCore {router}.source.stdCore" ++
  s!" {if f.words.isSome then "size real own" else "real"} ?_ {runs}\n" ++
  s!"  intro t mem\n  simp only [{router}.to,List.mem_cons,List.not_mem_nil,or_false] at mem\n" ++
  s!"  {if facets.length == 1 then "obtain rfl := mem" else s!"rcases mem with {" | ".intercalate (facets.map fun _ => "rfl")}"}\n" ++
  String.join ready ++ s!"end {space}\n"

end Tarn.Tx.DAG.Split
