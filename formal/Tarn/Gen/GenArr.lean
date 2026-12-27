/-
The generator for a kernel that keeps arrays: from the kernel, in
`Kernel.lean`'s language, and what the optimizer wrote of its code (the
bytes, the plan, the copy of the kernel it lowered with its arrays, the
lines of the facts that say what each position of the optimizer's own
graph is in that copy and what each node of the kernel is in it), the
artifact file. The file's checks are two layers: those of `Region.lean`
and `ArrLoop.lean`, of the code against the copy, and those of
`RefineArr.lean`, of the copy against the kernel. There is no kernel of
words between.

An entry read or written with no test of its index is checked with the
bounds the optimizer found (`Facts.lean`), which the facts carry as
lines: this file finds none. It copies each certificate, naming what the
certificate takes as known by its place among the bounds of the path
(`Cert.over`), and states what the rules ask: a stretch of code under
bounds (`fsegOk`, `withinOk`), a loop's bounds where it is entered, kept
by a turn and after it (`entryOwes`, `roundOwes`, `exitOwes`), a
function's (`entryOwes`, `backOwes`).

A loop of the kernel that the copy has as one `acopy` has no code of its
own: its body is checked as one that copies the call's data, with the
offset this file reads in it (`copyOkB`), and the CALLDATACOPY is a step
of the stretch it lies in, its witness the `acopy` (`copy` in the facts).

A slice has one hash witness. Split the stretch at its instructions
and use Slice's block rule with the reserved tail of memory. A body
that hashes calldata carries the tail address after its array lengths.

A turn may ask on a side. At a join we keep the requirements proved on
both ways. A failed turn proves the first failure of the enclosing loop.

What it does not do: a requirement in a called function, a jump by a table, a
function that writes at an address it is given, an access with no test
in the last stretch of a kernel. Nothing here is trusted: whatever it
writes, the kernel checks.
-/
import Tarn.Proof.StepProof
import Lean.Elab.Command
import Tarn.Proof.Columns
import Tarn.Gen.GenHandoff
import Tarn.Proof.PackLow
import Tarn.Gen.Gen
import Tarn.Proof.WideProof
import Tarn.Proof.HeapRegion
import Tarn.Surface.ArrayJoin
import Tarn.Proof.Carried
import Tarn.Proof.Select
import Tarn.Proof.PrefixHash
import Tarn.Proof.WindowHash
import Tarn.Surface.Export
import Tarn.Proof.ArrLoop
import Tarn.Proof.RefineArr
import Tarn.Proof.SatelliteArray

namespace Tarn.Kernel.GenArr

open Tarn.Kernel.Gen

/-! ### What a position of the optimizer's graph is -/

/-- What the facts say of a position: the kernel's node it computes, or
    the part it has in reaching an entry of an array. Each is the words
    of the witness the checker takes at the instruction. -/
inductive Wit where
  | is (s : Nat)
  | inside (x a : Nat)
  | off (x : Nat)
  | size (a : Nat)
  | plain
  | mask (y : Nat)
  | read (r : Nat)
  | forwarded (r : Nat)
  | store (r : Nat)
  | hash (r : Nat)
  | put (r y : Nat)
  | copy (r : Nat)
  | skip

def Wit.words : Wit → List Nat
  | .is s => [s]
  | .inside x a => [x, a]
  | .off x => [x]
  | .size a => [a]
  | .plain => []
  | .mask y => [y]
  | .read r | .forwarded r => [r]
  | .store r => [r]
  | .hash r => [r]
  | .put r y => [r, y]
  | .copy r => [r]
  | .skip => []

/-- The kernel's word node the position is, if it is one. -/
def Wit.node : Wit → Option Nat
  | .is s => some s
  | .read r | .forwarded r => some r
  | .hash r => some r
  | _ => none

/-- The lines `A <unit> <position> <kind> ...` of the facts: unit 0 is
    the kernel, unit `b + 1` body `b`. -/
def parseWits (text : String) : List (Nat × Nat × Wit) :=
  (text.splitOn "\n").filterMap fun line =>
    match words line with
    | "A" :: u :: p :: kind :: rest =>
      let n := rest.filterMap String.toNat?
      let w : Option Wit := match kind, n with
        | "is", [s] => some (.is s)
        | "inside", [x, a] => some (.inside x a)
        | "off", [x] => some (.off x)
        | "size", [a] => some (.size a)
        | "plain", [] => some .plain
        | "mask", [y] => some (.mask y)
        | "forward", [r] => some (.forwarded r)
        | "read", [r] => some (.read r)
        | "store", [r] => some (.store r)
        | "hash", [r] => some (.hash r)
        | "put", [r, y] => some (.put r y)
        | "copy", [r] => some (.copy r)
        | "none", [] => some .skip
        | _, _ => none
      match u.toNat?, p.toNat?, w with
      | some u, some p, some w => some (u, p, w)
      | _, _, _ => none
    | _ => none

/-! ### Printing -/

def nums (ns : List Nat) : String := list (ns.map toString)

def outText : Out → String
  | .res j => s!"(.res {j})"
  | .word j => s!"(.word {j})"
  | .arr j => s!"(.arr {j})"

def partText : Part → String
  | .word x start len => s!".word {x} {start} {len}"
  | .data off len => s!".data {off} {len}"
  | .bytePrefix a n => s!".bytePrefix {a} {n}"
  | .arr a start count width => s!".arr {a} {start} {count} {width}"

/-- A node of `Kernel.lean` as Lean text. -/
def anode : Node → String
  | .loop b count init ainit out => s!".loop {b} {count} {nums init} {nums ainit} {outText out}"
  | .call f args aargs out => s!".call {f} {nums args} {nums aargs} {outText out}"
  | .anew n v => s!".anew {n} {v}"
  | .alit table => s!".alit {list (table.map hex)}"
  | .amk xs => s!".amk {nums xs}"
  | .aset a i v => s!".aset {a} {i} {v}"
  | .apush a v => s!".apush {a} {v}"
  | .aite c x y => s!".aite {c} {x} {y}"
  | .avar j => s!".avar {j}"
  | .acopy a off => s!".acopy {a} {off}"
  | .aget a i => s!".aget {a} {i}"
  | .alen a => s!".alen {a}"
  | .pre p status ps lane => s!".pre ({repr p}) {status} {list (ps.map partText)} {lane}"
  | .hashOf parts => s!".hashOf {list (parts.map partText)}"
  | n => node n

def nodesText (ns : List Node) : String := "[\n  " ++ ",\n  ".intercalate (ns.map anode) ++ "]"

def boolText (b : Bool) : String := if b then "true" else "false"

/-! ### The copy the optimizer lowered -/

def parseOut (kind j : String) : Option Out :=
  match kind with
  | "r" => j.toNat?.map .res
  | "w" => j.toNat?.map .word
  | "a" => j.toNat?.map .arr
  | _ => none

/-- A node from the graph text of a kernel that keeps arrays
    (`Export.lean`: `exportArrayNode`). -/
def parseArrNode (line : String) : Option Node :=
  -- The words of a state or of arguments, `|`, then the arrays.
  let sides (l : List String) : Option (List Nat × List Nat) := do
    return (← (l.takeWhile (· ≠ "|")).mapM String.toNat?, ← ((l.dropWhile (· ≠ "|")).drop 1).mapM String.toNat?)
  match words line with
  | "XL" :: b :: count :: kind :: j :: rest => do
    let (init, ainit) ← sides rest
    return .loop (← b.toNat?) (← count.toNat?) init ainit (← parseOut kind j)
  | "xcall" :: f :: kind :: j :: rest => do
    let (args, aargs) ← sides rest
    return .call (← f.toNat?) args aargs (← parseOut kind j)
  | "alit" :: xs => some (.alit (xs.map hexNat))
  | ["anew", n, v] => do return .anew (← n.toNat?) (← v.toNat?)
  | ["aset", a, i, v] => do return .aset (← a.toNat?) (← i.toNat?) (← v.toNat?)
  | ["aite", c, x, y] => do return .aite (← c.toNat?) (← x.toNat?) (← y.toNat?)
  | ["AV", j] => j.toNat?.map .avar
  | ["acopy", a, off] => do return .acopy (← a.toNat?) (← off.toNat?)
  | ["aget", a, i] => do return .aget (← a.toNat?) (← i.toNat?)
  | ["alen", a] => a.toNat?.map .alen
  | ["pre", addr, status, "3", a, n] => do
    let p ← Precompile.ofAddr (← addr.toNat?)
    let i ← status.toNat?
    guard (1 ≤ i && i ≤ 9)
    return .pre p (i == 1) [.bytePrefix (← a.toNat?) (← n.toNat?)] (i-1)
  | ["pre", addr, status, "2", a, start, count] => do
    let p ← Precompile.ofAddr (← addr.toNat?)
    let i ← status.toNat?
    guard (i ≤ 9)
    return .pre p (status == "1") [.arr (← a.toNat?) (← start.toNat?) (← count.toNat?) 32] (i-1)
  | "pre" :: addr :: status :: data :: args => do
    let p ← Precompile.ofAddr (← addr.toNat?)
    let i ← status.toNat?
    guard (i ≤ 9 && ["0","1"].contains data)
    return .pre p (status == "1") (callParts (data == "1") (← args.mapM String.toNat?)) (i-1)
  | ["hdata", o, n] => do return .hashOf [.data (← o.toNat?) (← n.toNat?)]
  | ["hdata", o, n, p] => do return .hashOf [.word (← p.toNat?) 0 32, .data (← o.toNat?) (← n.toNat?)]
  | ["harr", a, start, count, width] => do
    return .hashOf [.arr (← a.toNat?) (← start.toNat?) (← count.toNat?) (← width.toNat?)]
  | _ => parseNode line

/-- The copy of a kernel that keeps arrays, from its graph text
    (`<name>.low`): each body first, with its arrays after a turn on an
    `AN` line before its `N`. -/
def parseLow (μ : Nat) (text : String) : Except String Kernel.Compiled := do
  let mut nodes : List Node := []
  let mut outs : List Nat := []
  let mut asks : List Req := []
  let mut bodies : List Body := []
  let mut anext : List Nat := []
  let mut stop : Option Nat := none
  for line in (text.splitOn "\n").filter (· ≠ "") do
    if line = "B" then
      if !nodes.isEmpty then throw "a loop body after the copy's nodes"
    else if line.startsWith "P " then pure ()
    else if line.startsWith "AN" then anext := (words line).filterMap String.toNat?
    else if line.startsWith "N" then
      bodies := bodies ++ [⟨nodes, (words line).filterMap String.toNat?, anext, asks, stop⟩]
      asks := []
      nodes := []
      anext := []
      stop := none
    else if line.startsWith "O" then outs := (words line).filterMap String.toNat?
    else if line.startsWith "Q" then
      asks := ((words line).drop 1).filterMap parseAsk
    else if line.startsWith "stop" then stop := ((words line).drop 1).head?.bind String.toNat?
    else match parseArrNode line with
      | some n => nodes := nodes ++ [n]
      | none => throw s!"the copy has a line that is no node: {line}"
  return ⟨nodes, outs, bodies, asks, μ⟩

/-- The lines `M <unit> <node or -> ...` of the facts: for each node of
    the kernel (unit 0) or of body `b` (unit `b + 1`), the node of the
    copy it is, where the copy kept it. -/
def parseMaps (text : String) : List (Nat × List (Option Nat)) :=
  (text.splitOn "\n").filterMap fun line =>
    match words line with
    | "M" :: u :: rest => u.toNat?.map (·, rest.map String.toNat?)
    | _ => none

/-- A map as the trie the upper check looks nodes up in. -/
def mapTrie (m : List (Option Nat)) : Trie Nat :=
  (m.zip (List.range m.length)).foldl (fun t (w, s) =>
    match w with
    | some w => set 64 t s w
    | none => t) .nil

/-! ### Bounds

The lines of the facts that start `BI`, `BG`, `BE`, `BR`, `BX` and `BK`
(`bounds.rs`): the bounds a body starts with, and what each access with
no test, each entry, turn, exit and return is owed from. A certificate
names the bounds it starts from by what they say; here they become
places among the bounds the path has. -/

deriving instance BEq for Qty
deriving instance BEq for Side
deriving instance BEq for Bound

structure Cert where
  hyps : List Bound
  whys : List Why
  uses : List (List (Nat × Nat))

def parseQty (t : String) : Option Qty :=
  match t.toList with
  | 'n' :: r => (String.ofList r).toNat?.map .node
  | 'l' :: r => (String.ofList r).toNat?.map .len
  | 'g' :: r => (String.ofList r).toNat?.map .ghost
  | _ => none

def parseSide (t : String) : Option Side :=
  match t.splitOn "," with
  | k :: ts => do
    let ts ← ts.mapM fun term =>
      match term.splitOn ":" with
      | [a, q] => do return (← parseQty q, ← a.toNat?)
      | _ => none
    return ⟨ts, ← k.toNat?⟩
  | [] => none

def parseBound (t : String) : Option Bound :=
  match t.splitOn "/" with
  | [l, r] => do return .le (← parseSide l) (← parseSide r)
  | _ =>
    match t.toList, t.splitOn ":" with
    | 's' :: _, [x, nz] => do return .sign (← (String.ofList (x.toList.drop 1)).toNat?) (nz == "1")
    | _, _ => none

def parseUses (t : String) : Option (List (Nat × Nat)) :=
  if t == "-" then some []
  else (t.splitOn ".").mapM fun u =>
    match u.splitOn "*" with
    | [i, n] => do return (← i.toNat?, ← n.toNat?)
    | _ => none

/-- A reason; the fuel of `known` is set where it is used. -/
def parseWhy (t : String) : Option Why :=
  match t.splitOn ":" with
  | ["known", x] => do return .known (← x.toNat?) 0
  | ["flip", i] => i.toNat?.map .flip
  | ["neither", i, f] => do return .neither (← i.toNat?) (f == "1")
  | ["fixed", x, b] => do return .fixed (← x.toNat?) (b == "1")
  | ["size", x] => x.toNat?.map .size
  | ["sizeWord", x] => x.toNat?.map .sizeWord
  | ["same", i, d] => do return .same (← i.toNat?) (d == "1")
  | ["strict", i, u] => do return .strict (← i.toNat?) (← parseUses u)
  | ["below", i] => i.toNat?.map .below
  | ["num", x, up] => do return .num (← x.toNat?) (up == "1")
  | ["turns", x] => x.toNat?.map .turns
  | ["sizeDown", x, u] => do return .sizeDown (← x.toNat?) (← parseUses u)
  | ["subUp", x, u] => do return .subUp (← x.toNat?) (← parseUses u)
  | ["subDown", x, u, w] => do return .subDown (← x.toNat?) (← parseUses u) (← parseUses w)
  | ["addUp", x] => x.toNat?.map .addUp
  | ["addDown", x, w] => do return .addDown (← x.toNat?) (← parseUses w)
  | ["mulDown", x, w] => do return .mulDown (← x.toNat?) (← parseUses w)
  | ["shlBound", x, k, u] => do return .shlBound (← x.toNat?) (← k.toNat?) (← parseUses u)
  | ["shlUp", x] => x.toNat?.map .shlUp
  | ["mulUp", x] => x.toNat?.map .mulUp
  | ["mulRight", x] => x.toNat?.map .mulRight
  | ["shrShlLe", x, s, y, a] => do return .shrShlLe (← x.toNat?) (← s.toNat?) (← y.toNat?) (← a.toNat?)
  | ["alignedStepUp", x, s, y, a, d, one, k, u, v] => do return .alignedStepUp (← x.toNat?) (← s.toNat?) (← y.toNat?) (← a.toNat?) (← d.toNat?) (← one.toNat?) (← k.toNat?) (← parseUses u) (← parseUses v)
  | ["shrBound", x, s, a, k, u, v] => do return .shrBound (← x.toNat?) (← s.toNat?) (← a.toNat?) (← k.toNat?) (← parseUses u) (← parseUses v)
  | ["shrUp", x] => x.toNat?.map .shrUp
  | ["literal", a] => a.toNat?.map .literal
  | ["maskVar", x, m] => do return .maskVar (← x.toNat?) (← m.toNat?)
  | ["divUp", x] => x.toNat?.map .divUp
  | ["mask", x, m] => do return .mask (← x.toNat?) (← m.toNat?)
  | ["made", a, up] => do return .made (← a.toNat?) (up == "1")
  | ["long", a, b] => do return .long (← a.toNat?) (← b.toNat?)
  | ["pick", i, x, up] => do return .pick (← i.toNat?) (← x.toNat?) (up == "1")
  | _ => none

def qtyText : Qty → String
  | .node x => s!".node {x}"
  | .lit k => s!".lit {k}"
  | .len a => s!".len {a}"
  | .ghost i => s!".ghost {i}"

def sideText (s : Side) : String := s!"⟨{list (s.ts.map fun (q, a) => s!"({qtyText q}, {a})")}, {s.k}⟩"

def boundText : Bound → String
  | .le l r => s!".le {sideText l} {sideText r}"
  | .sign x nz => s!".sign {x} {boolText nz}"

def boundsText (bs : List Bound) : String := s!"({list (bs.map boundText)} : List Bound)"

def usesText (u : List (Nat × Nat)) : String := list (u.map fun (i, n) => s!"({i}, {n})")

def usesList (us : List (List (Nat × Nat))) : String := s!"({list (us.map usesText)} : List (List (Nat × Nat)))"

def whyText : Why → String
  | .known x fuel => s!".known {x} {fuel}"
  | .flip i => s!".flip {i}"
  | .neither i f => s!".neither {i} {boolText f}"
  | .fixed x b => s!".fixed {x} {boolText b}"
  | .size x => s!".size {x}"
  | .sizeWord x => s!".sizeWord {x}"
  | .same i d => s!".same {i} {boolText d}"
  | .strict i u => s!".strict {i} {usesText u}"
  | .below i => s!".below {i}"
  | .num x up => s!".num {x} {boolText up}"
  | .turns x => s!".turns {x}"
  | .sizeDown x u => s!".sizeDown {x} {usesText u}"
  | .subUp x u => s!".subUp {x} {usesText u}"
  | .subDown x u w => s!".subDown {x} {usesText u} {usesText w}"
  | .addUp x => s!".addUp {x}"
  | .addDown x w => s!".addDown {x} {usesText w}"
  | .mulDown x w => s!".mulDown {x} {usesText w}"
  | .shlBound x k u => s!".shlBound {x} {k} {usesText u}"
  | .shlUp x => s!".shlUp {x}"
  | .mulUp x => s!".mulUp {x}"
  | .mulRight x => s!".mulRight {x}"
  | .shrShlLe x s y a => s!".shrShlLe {x} {s} {y} {a}"
  | .alignedStepUp x s y a d one k u v => s!".alignedStepUp {x} {s} {y} {a} {d} {one} {k} {usesText u} {usesText v}"
  | .shrBound x s a k u v => s!".shrBound {x} {s} {a} {k} {usesText u} {usesText v}"
  | .shrUp x => s!".shrUp {x}"
  | .literal a => s!".literal {a}"
  | .maskVar x m => s!".maskVar {x} {m}"
  | .divUp x => s!".divUp {x}"
  | .mask x m => s!".mask {x} {m}"
  | .made a up => s!".made {a} {boolText up}"
  | .long a b => s!".long {a} {b}"
  | .pick i x up => s!".pick {i} {x} {boolText up}"

def whysText (ws : List Why) : String := s!"({list (ws.map whyText)} : List Why)"

def qtysText (qs : List Qty) : String := s!"({list (qs.map qtyText)} : List Qty)"

def pairsText (F : List (Nat × Nat)) : String := s!"({list (F.map fun (x, a) => s!"({x}, {a})")} : List (Nat × Nat))"

def optText : Option Nat → String
  | some n => s!"(some {n})"
  | none => "none"

/-- Nodes as a key of the facts writes them. -/
def keyNums (ns : List Nat) : String := if ns.isEmpty then "-" else ",".intercalate (ns.map toString)

/-- The places of a certificate among the bounds `P` of a path: a bound
    it starts from is where `P` has it, and one it gives comes after
    `P` and the `shift` given before it. -/
def Cert.over (c : Cert) (fuel : Nat) (P : List Bound) (shift : Nat) :
    Except String (List Why × List (List (Nat × Nat))) := do
  let hs ← c.hyps.mapM fun b =>
    match P.findIdx? (· == b) with
    | some i => pure i
    | none => throw s!"a bound is owed from one the path does not have there: {boundText b}"
  let n := c.hyps.length
  let at_ (i : Nat) : Nat := if i < n then hs.getD i 0 else i - n + P.length + shift
  let us (u : List (Nat × Nat)) : List (Nat × Nat) := u.map fun (i, k) => (at_ i, k)
  let whys := c.whys.map fun
    | .known x _ => .known x fuel
    | .flip i => .flip (at_ i)
    | .neither i f => .neither (at_ i) f
    | .same i d => .same (at_ i) d
    | .strict i u => .strict (at_ i) (us u)
    | .below i => .below (at_ i)
    | .sizeDown x u => .sizeDown x (us u)
    | .subUp x u => .subUp x (us u)
    | .alignedStepUp x s y a d one k u v => .alignedStepUp x s y a d one k (us u) (us v)
    | .shrBound x s a k u v => .shrBound x s a k (us u) (us v)
    | .shlBound x k u => .shlBound x k (us u)
    | .subDown x u w => .subDown x (us u) (us w)
    | .addDown x w => .addDown x (us w)
    | .mulDown x w => .mulDown x (us w)
    | .pick i x up => .pick (at_ i) x up
    | y => y
  return (whys, c.uses.map us)

/-- Several certificates as one: the reasons one after another. -/
def mergeCerts (fuel : Nat) (P : List Bound) (cs : List Cert) : Except String (List Why × List (List (Nat × Nat))) :=
  cs.foldlM (fun (acc : List Why × List (List (Nat × Nat))) c => do
    let (w, u) ← c.over fuel P acc.1.length
    pure (acc.1 ++ w, acc.2 ++ u)) ([], [])

/-- The bounds the facts write. A loop or a call is named by its unit,
    its body and the nodes it starts from. -/
structure BoundLines where
  inv : List (Nat × List Bound) := []
  /-- BZ names the guard. Each BP pays for progress on a continuing path. -/
  zero : List (Nat × Nat × Cert) := []
  progress : List (Nat × Option (Nat × Bool) × Cert) := []
  given : List (Nat × Nat × Nat × Cert) := []
  /-- BH: the unit, start, count and array of a hash inside the array. -/
  windows : List (Nat × (Nat × Nat × Nat) × Cert) := []
  entry : List (String × List Qty × Cert) := []
  /-- A turn's bounds: the body, the way it ends, and where they are
      shown a side of a test at a time, the node tested and how. -/
  round : List (Nat × String × Option (Nat × Bool) × Cert) := []
  out : List (String × List Bound × List Bound × Cert) := []

def parseBounds (text : String) : Except String BoundLines := do
  let mut out : BoundLines := {}
  for line in text.splitOn "\n" do
    let parts := (line.splitOn " ; ").map words
    let cert (h w u : List String) : Except String Cert :=
      match h.mapM parseBound, w.mapM parseWhy, u.mapM parseUses with
      | some h, some w, some u => .ok ⟨h, w, u⟩
      | _, _, _ => .error s!"the facts have bounds that are not read: {line}"
    let bounds (l : List String) : Except String (List Bound) :=
      match l.mapM parseBound with
      | some bs => .ok bs
      | none => .error s!"the facts have bounds that are not read: {line}"
    let sideOf : List String → Except String (Option (Nat × Bool))
      | [] => .ok none
      | [s] => do
        let [t, value] := s.splitOn ":" | throw s!"no side of a test: {line}"
        let some t := t.toNat? | throw s!"no test: {line}"
        unless value == "0" || value == "1" do throw s!"no sign: {line}"
        return some (t, value == "1")
      | _ => .error s!"too many sides of a test: {line}"
    match parts with
    | ["BP" :: b :: side, h, w, us] =>
      let some b := b.toNat? | throw s!"no body: {line}"
      out := { out with progress := out.progress ++ [(b, ← sideOf side, ← cert h w us)] }
    | [["BZ", b, lt], h, w, us] =>
      let (some b, some lt) := (b.toNat?, lt.toNat?) | throw s!"no comparison: {line}"
      out := { out with zero := out.zero ++ [(b, lt, ← cert h w us)] }
    | [["BI", b], inv] =>
      let some b := b.toNat? | throw s!"no body: {line}"
      out := { out with inv := out.inv ++ [(b, ← bounds inv)] }
    | [["BG", u, x, a], h, w, us] =>
      let (some u, some x, some a) := (u.toNat?, x.toNat?, a.toNat?) | throw s!"no access: {line}"
      out := { out with given := out.given ++ [(u, x, a, ← cert h w us)] }
    | [["BH", u, s, n, a], h, w, us] =>
      let (some u, some s, some n, some a) := (u.toNat?, s.toNat?, n.toNat?, a.toNat?) | throw s!"no window: {line}"
      out := { out with windows := out.windows ++ [(u, (s, n, a), ← cert h w us)] }
    | [["BE", u, b, init, ainit], ghosts, h, w, us] =>
      let some ghosts := ghosts.mapM parseQty | throw s!"no quantities: {line}"
      out := { out with entry := out.entry ++ [(s!"{u} {b} {init} {ainit}", ghosts, ← cert h w us)] }
    | ["BR" :: b :: way :: side, h, w, us] =>
      let some b := b.toNat? | throw s!"no body: {line}"
      out := { out with round := out.round ++ [(b, way, ← sideOf side, ← cert h w us)] }
    | [["BX", u, b, init, ainit], outs, vias, h, w, us] | [["BK", u, b, init, ainit], outs, vias, h, w, us] =>
      out := { out with out := out.out ++ [(s!"{u} {b} {init} {ainit}", ← bounds outs, ← bounds vias, ← cert h w us)] }
    | _ => pure ()
  return out

/-! ### Following the plan -/

/-- Fixed layouts name the initial environment or an AState that carries it.
    In a heap frame, local reservations can change the layout within a single
    segment. Project it from the current state, keeping the entry for facts. -/
inductive ProofEnv where
  | root
  | state (proof : String)
  | scratch (entry : String)

def ProofEnv.term (env : ProofEnv) (h : String) : String :=
  match env with
  | .root => "env cd"
  | .state st => s!"WordCopy.layoutOf {st}"
  | .scratch _ => s!"WordCopy.layoutOf {h}"

def ProofEnv.entryTerm (env : ProofEnv) : String :=
  match env with
  | .root => "env cd"
  | .state st | .scratch st => env.term st

/-- What a check is run against and how the file names it: the kernel,
    or a body; and the bounds the path has there, the name of their
    list, the term that they hold, and of a turn the place of the turns
    left with the term that they are not 0. -/
structure View where
  env : ProofEnv
  c : Ctx
  name : String
  /-- The unit of the facts: 0, or the body's number and one. -/
  id : Nat
  nodes : List Node
  body : Option Nat
  bounds : List Bound := []
  bname : String := "([] : List Bound)"
  hb : String := "(bounds_nil (ρ := fun _ => 0))"
  /-- Bounds fixed by the caller before any local allocation. A satellite
      entry starts with polymorphic empty bounds instead. -/
  frameBounds : Bool := false
  /-- Project each returned capacity at its original allocation, even
      when several nested calls forward the same heap cursor. -/
  sizes : List (Nat × String) := []
  ctr : Option Nat := none
  ctrH : String := "(fun _ h => False.elim (Option.some_ne_none _ (Eq.symm h)))"
  /-- In a turn whose bounds are kept a side of a test at a time: the
      term that the next turn has them, once the path has passed a test
      that settles the side. -/
  round : Option String := none
  /-- Loop nodes known to have finished without a failure. -/
  ran : List (Nat × String) := []
  /-- Successful inner loops in this scope, before their arrays were renamed. -/
  prior : List (CState × String × String) := []
  depth : Nat := 0
  carried : Option (Nat × Nat × String) := none
  parents : List (Ctx × String × List (CState × String × String)) := []
  allocation : Option (Ctx × List Nat × List (CState × String × String)) := none

def View.ok (v : View) : String := s!"{v.name}_ok"

/-- A separately proved block can subsume several optimizer branches,
    e.g. the saturating arithmetic before a packed hash. The cuts only
    guide generation. The named theorem must take a Back proof and the
    actual incoming AState and supply the outgoing AState to its
    continuation, in the same environment, graph and deployed code. -/
structure ForkBlock where
  unit : Nat
  condition : Nat
  before : Nat
  beforeWitnesses : Nat
  moreForks : Nat
  consumed : Nat
  witnesses : Nat
  input : CState
  output : CState
  lemmaName : Lean.Name

/-- Cut a two-clamp packed slice at the first instruction after KECCAK.
    Count decoded instructions, including the packing loop just once.
    This permits PUSH widths, stack schedules and the hash suffix to
    change without reusing a stale segment count. The caller supplies
    the proof of the clamps, scratch frame and exact stack transition. -/
def ForkBlock.packed (c : Ctx) (unit condition joinPC witnesses : Nat)
    (input output : CState) (lemmaName : Lean.Name) : Except String ForkBlock := do
  unless input.pc < joinPC && joinPC < output.pc && output.pc ≤ c.stop &&
      c.dest joinPC do throw "bad packed slice join"
  let mut pc := joinPC
  for count in [:output.pc - joinPC] do
    let some (op, width) := c.instr pc | throw "missing instruction in packed slice"
    if let some (.push w, _) := c.instr (pc+18) then
      if PackLow.check c pc w then
        for suffix in [PackLow.lightFinish, PackLow.finish] do
          if Rom.trace c suffix (pc+38) == some output.pc then
            let body := PackLow.setup pc ++ [.jump] ++ PackLow.row w ++ PackLow.test pc ++
              [.jumpi,.pop,.pop,.pop]
            -- The straight suffix starts at the joining JUMPDEST.
            return ⟨unit,condition,0,0,1,count + body.length + suffix.length,
              witnesses,input,output,lemmaName⟩
    if op == .keccak then break
    pc := pc + width
  throw "no checked packed hash at this cut"

def ForkBlock.resume (block : ForkBlock) (rest : Plan) : Except String Plan := do
  let mut next := rest
  for _ in [:block.moreForks] do
    let .fork _ _ _ _ _ _ _ tail _ := next | throw "expected another branch in composite block"
    next := tail
  let cut (n : Nat) (w : List Nat) : Except String (Nat × List Nat) := do
    unless block.consumed ≤ n && block.witnesses ≤ w.length do
      throw "composite block crosses end of segment"
    return (n - block.consumed, w.drop block.witnesses)
  match next with
  | .back n w => do let (m, ws) ← cut n w; return .back m ws
  | .seg n w tail => do let (m, ws) ← cut n w; return .seg m ws tail
  | _ => throw "expected a straight segment after composite block"

structure Remote where
  number : Nat
  satellite : Nat
  addr : Nat
  pc : Nat
  route : String

structure Job where
  μ : Nat
  /-- The copy the optimizer lowered: what the code is checked against. -/
  k : Kernel.Compiled
  /-- The kernel the theorem is of. -/
  src : Kernel.Compiled
  /-- For each unit, the node of the copy each source node is. -/
  maps : List (Nat × List (Option Nat))
  /-- For each body, the arrays every turn of it leaves as they were;
      and the bodies that copy the call's data, each with its offset. -/
  keeps : Keeps
  /-- How many loops an array is read back through, at most. -/
  fuel : Nat
  code : List Nat
  table : Trie (Instr × Nat)
  stop : Nat
  wits : List (Nat × Nat × Wit)
  fns : List FnPlan
  /-- Where region 0 starts. -/
  lo : Nat
  /-- The bounds the optimizer found. -/
  bnd : BoundLines
  /-- Literal scratch words to retain at loop heads (body, offset). -/
  seeds : List (Nat × Nat)
  pool : List Nat
  heap : Bool
  blocks : List ForkBlock := []
  share : Bool := false
  satellite : Bool := false
  remotes : List Remote := []
  rom : Option (Nat × List Nat) := none
  reloads : List Nat := []
  mode : ReturnMode := .fixed

def Job.stepProof (j : Job) (term : String) : String :=
  if j.share then s!"tarn_step% ({term})" else term

/-- A constant pool is a hint. Every retained word must still have
    the same value in the symbolic memory of each predecessor. -/
def Job.poolWords (j : Job) (mem : List Seg) : List Seg :=
  j.pool.filterMap fun off =>
    match lookupWord mem off with
    | some (.lit x) => some (Seg.word off (.lit x))
    | _ => none

def usesArray (nodes : List Node) (i : Nat) : Bool :=
  nodes.any fun n => n.arefs.contains i

/-- The compiler reserves another window for each nested emitter.
    This only nominates slots. Each retained assertion is checked on
    entry and on every incoming edge of the relevant head or join. -/
def Job.inParkingWindow (j : Job) (depth off : Nat) : Bool :=
  let last := j.pool.foldl max 0
  j.reloads.contains off ||
  !j.pool.isEmpty && off > last && off ≤ last + (depth+1) * 128 * 32

/-- Candidate words outside the hash scratch and constant pool. A loop
    may borrow an invariant from the caller's spill area. Check its tag
    with the same relation that checks a stack slot on every edge. -/
def Job.parked (j : Job) (mem : List Seg) (rename : Nat → Tag → Option Tag) : List Seg := Id.run do
  let mut result := []
  for s in mem do
    let .lit off := s.place | continue
    if off < 32 || off + 32 > j.lo || j.pool.contains off || s.len != 32 ||
        result.any (fun (w : Seg) => w.place == .lit off) then continue
    let some a := lookupWord mem off | continue
    if let some t := rename off a then result := Seg.word off t :: result
  return result

/-- In dynamic layouts the compiler also reserves a header for each
    empty literal. Number those headers in graph order with the others. -/
def heapAllocations (nodes : List Node) : List (Nat × Nat) :=
  let zero := nodes.findIdx? (· == .num 0)
  -- Join reserves are witnessed by an appended zero, length, allocation
  -- triple. Schedule them at their owner, keeping all source indices stable.
  let rec suffix : List (Node × Nat) → List (Nat × Nat × Nat)
    | (.anew n z,w)::(.alen r,i)::(.num 0,j)::tail =>
      if n == i && z == j && (nodes[r]? matches some (.aite ..)) then
        (r,w,n)::suffix tail
      else []
    | _ => []
  let joins := suffix (indexed nodes).reverse
  ((indexed nodes).take (nodes.length - 3*joins.length)).filterMap fun
    | (.anew n _,r) => some (r,n)
    | (.alit [],r) => zero.map (r,·)
    | (.aite _ a b,r) => do
      if let some (_,w,n) := joins.find? (·.1 == r) then return (w,n)
      let .anew n _ ← nodes[a]? | none
      let .loop .. ← nodes[b]? | none
      return (a,n)
    | _ => none

def heapLengths (nodes : List Node) := (heapAllocations nodes).map Prod.snd

def Job.top (j : Job) : View :=
  let c : Ctx := ⟨ofList j.k.nodes, j.k.nodes.length, j.table, j.stop, j.code, j.k.outs⟩
  { c, env := .root, name := "ctx", id := 0, allocation := if j.heap then some (c,heapLengths j.k.nodes,[]) else none,
    nodes := j.k.nodes, body := none }

def Job.inside (j : Job) (b : Nat) (entry : String := "h") : Except String (View × Body) :=
  match bodyAt j.k.bodies b with
  | some B =>
    .ok ({ env := if j.heap then .scratch entry else .state entry,
           c := ⟨ofList B.nodes, B.nodes.length, j.table, j.stop, j.code, []⟩, name := s!"inside{b}", id := b + 1,
           nodes := B.nodes, body := some b }, B)
  | none => .error (atSite "the kernel has no loop" (unit := some (b + 1)))

def Job.wit (j : Job) (v : View) (p : Nat) : Except String Wit :=
  match j.wits.find? fun (u, q, _) => u == v.id && q == p with
  | some (_, _, w) => .ok w
  | none => .error (atSite s!"the facts do not say what position {p} is" (unit := v.id))

/-- The witness of a piece, in the kernel's nodes. -/
def Job.witness (j : Job) (v : View) (wit : List Nat) : Except String (List Nat) :=
  wit.foldrM (fun p acc => do return (← j.wit v p).words ++ acc) []

/-- What each word of a position's witness says, for a mutant's name. -/
def Wit.labels : Wit → List String
  | .is _ => ["the node an instruction computes"]
  | .inside _ _ => ["the index a test of an index is of", "the array a test of an index is of"]
  | .off _ => ["the index an offset is 32 times"]
  | .size _ => ["the array a size in bytes is of"]
  | .mask _ => ["the word a store under a test writes"]
  | .forwarded _ => ["the forwarded read"]
  | .read _ => ["the node a read of an entry is"]
  | .store _ => ["the array a store leaves"]
  | .hash _ => ["the node a hash of a region is"]
  | .put _ _ => ["the array a store with no test leaves", "the word a store with no test writes"]
  | .copy _ => ["the array a copy of the call's data is"]
  | _ => []

/-- The same for a piece's witness, word for word. -/
def Job.labels (j : Job) (v : View) (wit : List Nat) : Except String (List String) :=
  wit.foldrM (fun p acc => do return (← j.wit v p).labels ++ acc) []

def Job.node (j : Job) (v : View) (p : Nat) : Except String Nat := do
  match (← j.wit v p).node with
  | some s => pure s
  | none => throw (atSite s!"position {p} is no word node of the kernel" (unit := v.id))

def lift {α : Type} : Except String α → GenM α
  | .ok a => pure a
  | .error why => throw why

/-- A statement the kernel evaluates. -/
def addClaim (name claim : String) : GenM Unit :=
  modify fun w => { w with checks := w.checks ++ s!"theorem {name} : {claim} := by decide +kernel\n\n" }


/-- The checker refuses the instruction that `s` is at. What `src/site.rs`
    finds after `; state: ` is for who works on the compiler. -/
def refusedAt (c : Ctx) (s : CState) (w : List Nat) : String :=
  let op := (c.instr s.pc).map fun (op, _) => ((instr op).splitOn " ").headD ""
  let name := (op.getD "end of the code").replace "." ""
  atSite s!"the checker refuses the instruction {name.toUpper}; state: the witness left {nums (w.take 4)}, {state s}" (pc := s.pc)

/-- `n` steps of the checker with the rules for regions. -/
def run (μ : Nat) (c : Ctx) : Nat → CState → List Nat → Except String (CState × List Nat)
  | 0, s, w => .ok (s, w)
  | n + 1, s, w =>
    match astep μ c s w with
    | .next s' w' => run μ c n s' w'
    | .done => .error (atSite s!"the code returns, {n + 1} steps before the end of a piece" (pc := s.pc))
    | .fail =>
      .error (refusedAt c s w)

/-! ### Mutants

Beside each check the file states, the same rule is run on something
wrong: a state with one slot or one region read as another, a list with
a node changed, a witness with a word changed, a fact turned round.
What the checker refuses is kept, once for each thing changed in each
rule, and the tamper file states each `= false`. The code is the
artifact's in all of them, so its table is the artifact's. -/

/-- Keeps `claim`, a check of something wrong, where the checker refuses
    it and none is kept yet of this rule with this change. -/
def addMutant (rule what : String) (claim : Unit → String) (accepted : Unit → Bool) : GenM Unit := do
  let key := s!"{rule}: {what}"
  unless (← get).mutants.any (·.1 == key) do
    unless accepted () do
      modify fun w => { w with mutants := w.mutants ++ [(key, claim ())] }

/-- A state with one thing wrong, and what. -/
def wrongStates (s : CState) : List (String × CState) :=
  let slot (what : String) (f : Tag → Option Tag) : List (String × CState) :=
    match (indexed s.tags).findSome? fun (t, q) => (f t).map fun t' => (q, t') with
    | some (q, t') => [(what, { s with tags := s.tags.set q t' })]
    | none => []
  let held (what : String) (f : Seg → Option Seg) : List (String × CState) :=
    match (indexed s.mem).findSome? fun (g, q) => (f g).map fun g' => (q, g') with
    | some (q, g') => [(what, { s with mem := s.mem.set q g' })]
    | none => []
  [("another offset in the code", { s with pc := s.pc + 1 })] ++
    slot "a slot read as the node after the one it is" (fun | .is x => some (.is (x + 1)) | _ => none) ++
    slot "a length read as the length of another array" (fun | .len a => some (.len (a + 1)) | _ => none) ++
    slot "the start of a region read as the start of the next" (fun | .addr r => some (.addr (r + 1)) | _ => none) ++
    slot "a slot kept from below read as the one under it" (fun | .kept q => some (.kept (q + 1)) | _ => none) ++
    slot "a slot nothing is known of read as a node" (fun | .any => some (.is 0) | _ => none) ++
    held "a saved entry at the next scratch word" (fun g =>
      match g.place, g.tag with
      | .lit off, .entry _ _ => some { g with place := .lit (off + 32) }
      | _, _ => none) ++
    held "a suspended array attributed to another caller slot" (fun g =>
      match g.place, g.tag with
      | .region _ _, .kept q => some { g with tag := .kept (q + 2) }
      | _, _ => none) ++
    held "a region said to hold another array" (fun g =>
      match g.tag with
      | .arr x => some { g with tag := .arr (x + 1) }
      | _ => none) ++
    held "a region nothing is known of said to hold an array" (fun g =>
      match g.place, g.tag with
      | .region _ _, .lit _ => some { g with tag := .arr 0 }
      | _, _ => none)

def stateText (s : CState) : String := s!"(({state s}) : CState)"

/-- The mutants of a rule in one of its states: `ok` runs the rule with
    the state given, `text` writes that check. -/
def mutate (rule : String) (s : CState) (ok : CState → Bool) (text : String → String) : GenM Unit := do
  for (what, s') in wrongStates s do
    addMutant rule what (fun _ => text (stateText s')) (fun _ => ok s')

/-- A list of nodes with its first changed. -/
def wrongNats : List Nat → List (List Nat)
  | x :: rest => [(x + 1) :: rest]
  | [] => []

/-- The mutants of a rule in one of its lists of nodes. -/
def mutateNats (rule what : String) (l : List Nat) (ok : List Nat → Bool) (text : String → String) : GenM Unit := do
  for l' in wrongNats l do
    addMutant rule what (fun _ => text (nums l')) (fun _ => ok l')

/-- The mutants of a rule in its witness, each word changed in turn. -/
def mutateWitness (rule : String) (w : List Nat) (labels : List String) (ok : List Nat → Bool)
    (text : String → String) : GenM Unit := do
  for ((x, what), q) in indexed (w.zip labels) do
    addMutant rule s!"{what}, changed" (fun _ => text (numbers (w.set q (x + 1)))) (fun _ => ok (w.set q (x + 1)))

/-- The rule for regions the instruction at a state is taken by, where
    the rules for words refuse it. -/
def ruleAt (μ : Nat) (c : Ctx) (s : CState) (w : List Nat) : Option String :=
  match cstep μ c s w, c.instr s.pc with
  | .fail, some (i, _) =>
    (match i, s.tags with
      | .lt, _ => some "an index tested against a length"
      | .and, _ => some "ctest: a test of an index and a choice's test, joined"
      | .shl, _ :: .len _ :: _ => some "size: 32 times a length"
      | .shl, _ :: tn :: _ =>
        if lenIs μ c tn (w.headD 0) then some "csize: 32 times a node an array was made as long as"
        else some "32 times an index"
      | .shl, _ => some "32 times an index"
      | .add, .size _ :: _ => some "the end of a region, where the next starts"
      | .add, _ :: .size _ :: _ => some "the end of a region, where the next starts"
      | .add, _ => some "the address of an entry"
      | .mul, .inside _ _ (some _) :: .entry _ _ :: _ => some "an address under a choice's test"
      | .mul, .entry _ _ :: .inside _ _ (some _) :: _ => some "an address under a choice's test"
      | .mul, .inside _ _ none :: .entry _ _ :: _ => some "an address under its index's test"
      | .mul, .entry _ _ :: .inside _ _ none :: _ => some "an address under its index's test"
      | .mul, .inside _ _ (some _) :: _ => some "a word to store under a choice's test"
      | .mul, _ :: .inside _ _ (some _) :: _ => some "a word to store under a choice's test"
      | .mul, _ => some "a word to store under its index's test"
      | .mload, _ => some "a read of an entry"
      | .mstore, .guarded _ _ _ (some _) :: _ => some "a store under a choice"
      | .mstore, _ => some "a store of an entry"
      | .keccak, _ => some "the hash of a region"
      | .cdcopy, _ => some "ccopy: a copy of the call's data over a region"
      | _, _ => none)
  | _, _ => none

/-- The rules for regions `n` steps take. -/
def rulesIn (μ : Nat) (c : Ctx) : Nat → CState → List Nat → List String
  | 0, _, _ => []
  | n + 1, s, w =>
    match astep μ c s w with
    | .next s' w' => (ruleAt μ c s w).toList ++ rulesIn μ c n s' w'
    | _ => (ruleAt μ c s w).toList

def addTook (rules : List String) : GenM Unit :=
  modify fun w => { w with took := (w.took ++ rules).eraseDups }

/-- The mutants of each copy of the call's data over a region that `n`
    steps make, at the state it is made in: the node, the offset, the
    length, the place or what the region holds said to be another. And
    of each size that is 32 times a node an array was made as long as:
    another array, another node, another shift. -/
def copyMutants (μ : Nat) (v : View) : Nat → CState → List Nat → GenM Unit
  | 0, _, _ => pure ()
  | n + 1, s, w =>
    match astep μ v.c s w with
    | .next s' w' => do
      match cstep μ v.c s w, v.c.instr s.pc, s.tags, w with
      | .fail, some (.cdcopy, len), td :: .lit o :: .lit bytes :: rest, r :: _ =>
        for delta in [1, 32] do
          let t := { s with tags := td :: .lit o :: .lit (bytes + delta) :: rest }
          addMutant "fixedCopy" s!"a literal copy too long by {delta} byte(s)"
            (fun _ => s!"(carr μ {v.name} .cdcopy {s.pc + len} {stateText t} [{r}]).isSome")
            (fun _ => (carr μ v.c .cdcopy (s.pc + len) t [r]).isSome)
      | .fail, some (.cdcopy, len), td :: .lit o :: .off x :: rest, r :: _ =>
        let next := s.pc + len
        let wrong (what : String) (t : CState) (u : List Nat) : GenM Unit :=
          addMutant "ccopy" what (fun _ => s!"(carr μ {v.name} .cdcopy {next} {stateText t} {nums u}).isSome")
            (fun _ => (carr μ v.c .cdcopy next t u).isSome)
        wrong "a copy said to be the node after the one it is" s [r + 1]
        wrong "a copy from an offset 32 past the one its node names" { s with tags := td :: .lit (o + 32) :: .off x :: rest } [r]
        wrong "a copy of 32 times another node's bytes" { s with tags := td :: .lit o :: .off (x + 1) :: rest } [r]
        wrong "a copy to an entry of the region, not its start" { s with tags := .entry 0 x :: .lit o :: .off x :: rest } [r]
        if let some j := baseOf s.mem td then
          if let some (lo, .arr a) := regionAt j s.mem 0 then
            wrong "a copy over a region written since its array was made"
              { s with mem := ⟨.region j lo, 0, .arr (a + 1), 0⟩ :: s.mem } [r]
      | .fail, some (.cdcopy, len), td :: .lit o :: .size a :: rest, r :: _ =>
        let next := s.pc + len
        let wrong (what : String) (t : CState) (u : List Nat) : GenM Unit :=
          addMutant "ccopy" what (fun _ => s!"(carr μ {v.name} .cdcopy {next} {stateText t} {nums u}).isSome")
            (fun _ => (carr μ v.c .cdcopy next t u).isSome)
        wrong "a copy of a size said to be the node after the one it is" s [r + 1]
        wrong "a copy of a size from an offset 32 past the one its node names"
          { s with tags := td :: .lit (o + 32) :: .size a :: rest } [r]
        let made (b : Nat) : Bool := match v.c.node b with
          | some (.anew _ _) => true
          | some (.aset _ _ _) => true
          | _ => false
        if let some b := (List.range v.nodes.length).find? fun b => made b && !sameLen v.c b a then
          wrong "a copy of the size of an array of another length" { s with tags := td :: .lit o :: .size b :: rest } [r]
      -- And of each size taken of a node an array was made as long as.
      | .fail, some (.shl, len), .lit 5 :: tn :: rest, a :: _ =>
        let isLen := match tn with
          | .len _ => true
          | _ => false
        if !isLen && lenIs μ v.c tn a then
          let next := s.pc + len
          let wrong (what : String) (t : CState) (u : List Nat) : GenM Unit :=
            addMutant "csize" what (fun _ => s!"(carr μ {v.name} .shl {next} {stateText t} {nums u}).isSome")
              (fun _ => (carr μ v.c .shl next t u).isSome)
          let made (b : Nat) : Bool := match v.c.node b with
            | some (.anew _ _) => true
            | some (.aset _ _ _) => true
            | some (.acopy _ _) => true
            | _ => false
          if let some b := (List.range v.nodes.length).find? fun b => made b && !lenIs μ v.c tn b then
            wrong "32 times a node said to be the size of an array made as long as another" s [b]
          match tn with
          | .is x =>
            wrong "32 times another node said to be an array's size" { s with tags := .lit 5 :: .is (x + 1) :: rest } [a]
          | _ => pure ()
          wrong "a shift by 4 said to be an array's size" { s with tags := .lit 4 :: tn :: rest } [a]
      | _, _, _, _ => pure ()
      copyMutants μ v n s' w'
    | _ => pure ()

/-- What a path knows: a node, how it came out, and the name it holds by. -/
abbrev Facts := List (Nat × Bool × String)

def Facts.pairs (fs : Facts) : List (Nat × Bool) := fs.map fun (x, b, _) => (x, b)

def Facts.text (fs : Facts) : String := list (fs.map fun (x, b, _) => s!"({x}, {boolText b})")

/-- The facts with the last test turned round, and with it what it told
    of the nodes under it (`learn`), for a mutant. -/
def turned (fs : Facts) : List (Nat × Bool) :=
  let told := (fs.reverse.takeWhile fun (_, _, proof) => proof.startsWith "(flip_known").length
  let kept := fs.length - told - 1
  (indexed fs).map fun ((x, b, _), q) => (x, if q < kept then b else !b)

def turnedText (fs : Facts) : String := list ((turned fs).map fun (x, b) => s!"({x}, {boolText b})")

def Facts.proof (fs : Facts) : String := fs.foldr (fun (_, _, n) acc => s!"(known_cons {n} {acc})") "known_nil"

def qT : String := "(back_reaches cd ctx.code (goal cd))"

/-- `n` steps of the checker given the pairs `F`. -/
def runF (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) : Nat → CState → List Nat → Except String (CState × List Nat)
  | 0, s, w => .ok (s, w)
  | n + 1, s, w =>
    match fstep μ c F s w with
    | .next s' w' => runF μ c F n s' w'
    | .done => .error (atSite s!"the code returns, {n + 1} steps before the end of a piece" (pc := s.pc))
    | .fail =>
      .error (refusedAt c s w)

/-- The rules for regions `n` steps take, given `F`. -/
def rulesInF (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) : Nat → CState → List Nat → List String
  | 0, _, _ => []
  | n + 1, s, w =>
    match fstep μ c F s w with
    | .next s' w' =>
      (match astep μ c s w, c.instr s.pc with
        | .fail, some (.mload, _) => ["fsegOk: a read of an entry with no test"]
        | .fail, some (.mstore, _) => ["fsegOk: a store of an entry with no test"]
        | _, _ => (ruleAt μ c s w).toList) ++ rulesInF μ c F n s' w'
    | _ => []

/-- The first list of `uses` that names a bound, emptied: for a mutant. -/
def noUses (uses : List (List (Nat × Nat))) : Option (List (List (Nat × Nat))) :=
  (uses.findIdx? (!·.isEmpty)).map fun q => uses.set q []

/-- The first bound said of another array or another node. -/
def wrongBound : List Bound → Option (List Bound)
  | .le l ⟨(.len a, k) :: ts, n⟩ :: rest => some (.le l ⟨(.len (a + 1), k) :: ts, n⟩ :: rest)
  | .le l ⟨(.node a, k) :: ts, n⟩ :: rest => some (.le l ⟨(.node (a + 1), k) :: ts, n⟩ :: rest)
  | _ => none

/-- The pairs the facts give of a view that are owed where the path is,
    each once, with what it is owed from. -/
def Job.givens (j : Job) (v : View) (facts : List (Nat × Bool)) : List ((Nat × Nat) × Cert) :=
  let mine := j.bnd.given.filterMap fun (u, x, a, c) => if u == v.id then some ((x, a), c) else none
  let owed := mine.filter fun (p, c) =>
    match c.over (v.nodes.length + 1) v.bounds 0 with
    | .ok (whys, uses) => withinOk v.c facts v.ctr v.bounds whys [p] uses
    | .error _ => false
  owed.foldl (fun acc pc => if acc.any (·.1 == pc.1) then acc else acc ++ [pc]) []

private def literalLength (μ : Nat) (c : Ctx) (k a : Nat) : Option Nat := do
  if lenIs μ c (.lit k) a then return a
  let some (.anew n _) := c.node a | none
  let some (.alen b) := c.node n | none
  guard (scaledAlias c a b && lenIs μ c (.lit k) b)
  return b

/-- Only the initial run of fixed allocations has known addresses.
    A heap also has headers, so its payloads retain ordinary addressing. -/
private def Job.fixedRegions (j : Job) : List (Nat × Nat × Nat) := Id.run do
  if j.heap then return []
  let mut base := j.lo
  let mut regions := #[]
  for node in j.k.nodes do
    let .anew n _ := node | continue
    let some (.num k) := nodeAt j.k.nodes n | break
    if k ≥ 2^32 then break
    regions := regions.push (base,n,k)
    base := base + 32*k
  return regions.toList

private def directEntry (j : Job) (c : Ctx) (x d pc : Nat) : Option (Nat × Nat) := do
  guard (j.lo ≤ d && (c.instr pc).any (fun (op,_) => op == .mload || op == .mstore))
  let some (.num i) := c.node x | none
  (indexed j.fixedRegions).findSome? fun ((base,_,k),r) =>
    if i < k && d == base + 32*i then some (r,base) else none

/-- Cut just after a literal index has been scaled. Its instruction
    consumed no witness, so the next word still names the index. -/
def offsetCut (j : Job) (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) (labels : List String) (total : Nat) :
    Nat → Nat → CState → List Nat → Option Nat
  | 0, _, _, _ => none
  | n+1, i, s, w =>
    if labels[total - w.length]? == some "the index a test of an index is of" &&
        (match w with
        | x :: a :: _ => (literalGuard μ c s x a).isSome
        | _ => false) then some i else
    if labels[total - w.length]? == some "the index an offset is 32 times" &&
        w.head?.any (fun x => (nextOff c x s).isSome) then some i else
    match fstep μ c F s w with
    | .next t u =>
      match c.instr s.pc, s.tags, w with
      | some (.push d, _), _, x :: _ =>
        let label := labels[total - w.length]?
        -- A region base can have the same literal value as the
        -- following byte size. Prefer the actual scaling operation.
        -- A literal consumed directly by MLOAD/MSTORE is a spill
        -- address, even if it equals the pending byte displacement.
        let spill (pc : Nat) := (c.instr pc).any (fun (op,_) => op == .mload || op == .mstore)
        let later := match c.instr t.pc with
          | some (.push k, m) => (k == d && !spill (t.pc+m)) || (d == 32*k && match c.instr (t.pc+m) with
              | some (.push 5, n) => (c.instr (t.pc+m+n)).any (·.1 == .shl)
              | _ => false)
          | _ => false
        -- A rematerialized zero offset is PUSH0 immediately before
        -- the ADD to a region base. Other zeroes can be scratch addresses.
        let zeroOff := label == some "the index an offset is 32 times" &&
          (c.instr t.pc).any (·.1 == .add) && s.tags.head?.any (fun b => (baseOf s.mem b).isSome)
        if label == some "the index an offset is 32 times" && (directEntry j c x d t.pc).isSome then some (i+1)
        else if !spill t.pc && !later && (d > 0 || zeroOff) && d % 32 == 0 &&
           ((label == some "the index an offset is 32 times" && isNum c x (d/32)) ||
            (label == some "the array a size in bytes is of" && (literalLength μ c (d/32) x).isSome)) then some (i+1)
        else offsetCut j μ c F labels total n (i+1) t u
      | some (.shl, _), .lit 5 :: .lit k :: _, x :: _ =>
        let label := labels[total - w.length]?
        if (label == some "the index an offset is 32 times" && isNum c x k) ||
            (label == some "the array a size in bytes is of" && lenIs μ c (.lit k) x) then some (i+1)
        else offsetCut j μ c F labels total n (i+1) t u
      | _, _, _ => offsetCut j μ c F labels total n (i+1) t u
    | _ => none

/-- At a read witness, recover the two immediates (base and scratch)
    from the instruction stream. The kernel rechecks the full program. -/
structure Site where
  t : Rom.Table
  xs : List Nat
  a : Nat
  r : Nat
  x : Nat
  d : Nat
  guarded : Bool
  finish : Nat

def site? (addr : Option Nat) (c : Ctx) (pc : Nat) (w : List Nat) : Option Site := do
  let r ← w.head?
  let .aget a x ← c.node r | none
  let .alit xs ← c.node a | none
  [false,true].findSome? fun guarded => do
    let q ← Rom.trace c (if guarded then Rom.guardCode xs.length else []) pc
    let (.push k,_) ← c.instr q | none
    let shift := if k ≤ 5 && (Rom.trace c [.push k,.shl] q).isSome then k else 0
    let p ← Rom.trace c (Rom.scale shift) q
    let (.push base, _) ← c.instr p | none
    let t : Rom.Table := ⟨base,shift,xs.length⟩
    let q ← Rom.trace c [.push base,.add,.push t.width,.swap 1] p
    let (.push d, _) ← c.instr q | none
    let finish ← Rom.trace c (Rom.program addr t d guarded) pc
    return ⟨t,xs,a,r,x,d,guarded,finish⟩

def isSlice : Node → Bool
  | .pre .. => true
  | .hashOf [.data ..] | .hashOf [.word _ 0 32,.data ..] => true
  | _ => false

def Job.hasSlices (j : Job) : Bool :=
  !j.remotes.isEmpty || j.k.nodes.any isSlice || j.k.bodies.any (fun b => b.nodes.any isSlice)

/-- Whether some call passes the scratch address, as the plan has it. -/
def Job.passesCursor (j : Job) : Bool :=
  (j.k.nodes :: j.k.bodies.map (·.nodes)).any fun nodes => nodes.any fun
    | .call f args aargs _ => j.fns.any fun fn =>
        fn.number == f && fn.hasCursor (args.length + 2 * aargs.length)
    | _ => false

def Job.hasCalls (j : Job) : Bool :=
  let call := fun n : Node => n matches .pre ..
  j.k.nodes.any call || j.k.bodies.any (fun b => b.nodes.any call)

structure CallSite where
  flag : Nat
  val : Nat
  addr : Nat
  data : Bool
  clear : Bool
  xs : List Nat
  finish : Nat
  memory : Bool
  wide : Option (Nat × PureCall.Outputs × Nat)

def preSite? (c : Ctx) (pc : Nat) (w : List Nat) : Option CallSite := do
  let flag::val::_ := w | none
  let .pre p true parts 0 ← c.node flag | none
  if let [part] := parts then
    let mut outs := []
    for r in w.tail.take 8 do
      let some (.pre q false ps (k+1)) := c.node r | break
      if p != q || parts != ps then break
      outs := outs ++ [(r,k)]
      for len in [32,64,128,256] do
        let ins := PureCall.wideProgram part p.addr len outs
        if let some stop := Rom.trace c ins pc then
          return ⟨flag,val,p.addr,false,false,[],stop,false,some (len,outs,ins.length)⟩
  if let [.arr _ _ _ 32] := parts then
    let stop ← Rom.trace c (PureCall.direct p.addr) pc
    return ⟨flag,val,p.addr,false,false,[],stop,true,none⟩
  let (data,xs) ← match parts with
    | [.data o n] => pure (true,[o,n])
    | ps => do
      let xs ← ps.mapM fun
        | .word x 0 32 => some x
        | _ => none
      pure (false,xs)
  for clear in [false,true] do
    if let some stop := Rom.trace c (PureCall.program p.addr data clear xs.length) pc then
      return ⟨flag,val,p.addr,data,clear,xs,stop,false,none⟩
  none

/-- Header and payload occupy separate regions. Count the live prefix at this PC. -/
def liveCursor (mem : List Seg) : Nat :=
  mem.foldl (fun n w => match w.place with
    | .region i _ => max n (i+1)
    | _ => n) 0

def callStep (j : Job) (v : View) (s : CState) (name h : String) (z : CallSite) :
    GenM (CState × String × String × String) := do
  let i ← fresh
  if let some (len,outs,_) := z.wide then
    let u := { s with pc := z.finish, tags := .is z.flag :: (outs.map (fun x => Tag.is x.1) ++ s.tags.drop (if v.c.node z.flag matches some (.pre _ _ [.bytePrefix ..] _) then 4 else 3)) }
    let nn ← addState u
    let count := liveCursor s.mem
    unless PureCall.wideOk j.μ v.c count j.lo z.flag z.addr len outs s u do
      throw (atSite s!"invalid wide precompile; state: {state s}" (pc := s.pc))
    let ps := list (outs.map fun (r,k) => s!"({r},{k})")
    addCheck s!"pre{i}" s!"PureCall.wideOk μ {v.name} {count} {j.lo} {z.flag} {z.addr} {len} {ps} {name} {nn}"
    return (u,nn,s!"h{i}",s!"PureCall.wide_to {v.ok} {qT} pre{i} {h} fun _ h{i} =>\n  ")
  let ts := s.tags.drop (if z.memory then 3 else 1 + z.xs.length)
  let u := { s with pc := z.finish, tags := .is z.flag :: .is z.val :: ts }
  let nn ← addState u
  let count := liveCursor s.mem
  if z.memory then
    unless PureCall.memOk v.c count j.lo z.flag z.val z.addr s u do
      throw (atSite s!"invalid memory precompile; state: {state s}" (pc := s.pc))
    addCheck s!"pre{i}" s!"PureCall.memOk {v.name} {count} {j.lo} {z.flag} {z.val} {z.addr} {name} {nn}"
    return (u,nn,s!"h{i}",s!"PureCall.mem_to {v.ok} {qT} pre{i} {h} fun _ h{i} =>\n  ")
  let claim (ctx post : String) :=
    s!"PureCall.ok μ {ctx} {count} {j.lo} {z.flag} {z.val} {z.addr} {z.data} {z.clear} {nums z.xs} {name} {post}"
  let test (c : Ctx) := PureCall.ok j.μ c count j.lo z.flag z.val z.addr z.data z.clear z.xs s
  unless test v.c u do throw (atSite s!"invalid precompile; state: {state s}" (pc := s.pc))
  addCheck s!"pre{i}" (claim v.name nn)
  -- Mutate the decoded instruction at the actual PC, preserving its width.
  let prep := PureCall.prepare z.data z.xs.length ++ PureCall.save z.clear
  let changes : List (String × Nat × Instr) :=
    [("callZero",2,.pop),("callOutLen",4,.push 31),("callOutOff",5,.dup 2),
     ("callInLen",7,.swap 1),("callInOff",9,.push 31),
     ("callAddr",11,.push (if z.addr == 2 then 5 else 2)),("callGas",13,.iszero),
     ("callMissing",14,.pop)] ++ (if z.clear then [("callClear",18,.push 0)] else [])
  for (rule,k,bad) in changes do
    let some pc := Rom.trace v.c (prep ++ (PureCall.finish z.addr).take k) s.pc | throw rule
    let some (_,d) := v.c.instr pc | throw rule
    let ctx := "({ " ++ s!"{v.name} with table := Gen.set 64 {v.name}.table {pc} ({instr bad}, {d})" ++ " })"
    addMutant rule s!"wrong instruction at {pc}" (fun _ => claim ctx nn)
      (fun _ => test { v.c with table := Gen.set 64 v.c.table pc (bad,d) } u)
  for (rule,tags) in [("callStatus", Tag.is z.val :: .is z.flag :: ts), ("callDrop", Tag.is z.val :: ts)] do
    let t := { u with tags }
    addMutant rule "wrong status projection" (fun _ => claim v.name (stateText t)) (fun _ => test v.c t)
  return (u,nn,s!"h{i}",s!"PureCall.call_to {v.ok} {qT} pre{i} {h} fun _ h{i} =>\n  ")

structure Window where
  r : Nat
  o : Nat
  n : Nat
  pref : Option Nat
  finish : Nat

def window? (c : Ctx) (pc : Nat) (w : List Nat) : Option Window := do
  let r ← w.head?
  match ← c.node r with
  | .hashOf [.data o n] => return ⟨r,o,n,none,← Rom.trace c Slice.bare pc⟩
  | .hashOf [.word p 0 32,.data o n] => return ⟨r,o,n,some p,← Rom.trace c Slice.tagged pc⟩
  | _ => none

/-- Supply the arithmetic proof separately so a length may use a
    comparison on the current path. -/
def fitsTerm (v : View) (facts : Facts) (n : Nat) : GenM String := do
  let ok := v.ok
  let dec := "(by decide +kernel)"
  for (x,nz,f) in facts do
    if nz then
      if let some (.op .lt [a,b]) := v.c.node x then
        if let some (.num k) := v.c.node b then
          if n == a && k+32 ≤ W then
            return s!"(Slice.checked (x := {x}) (m := {b}) (k := {k}) {ok} {dec} {dec} {dec} {f})"
  match v.c.node n with
  | some (.num k) => return s!"(Slice.literal (k := {k}) {ok} {dec} {dec})"
  | some (.op .and [a,b]) =>
    for m in [a,b] do
      if let some (.num k) := v.c.node m then
        if k + 32 < W then
          return s!"(Slice.masked (a := {a}) (b := {b}) (m := {m}) (k := {k}) {ok} {dec} {dec} {dec})"
  | some (.op .shr [a,b]) =>
    if let some (.num k) := v.c.node a then
      let proof := match v.c.node b with
        | some (.word o) => some s!"by rw [den_word _ _ _ _ _ (ctx_node {ok} (r := {b}) (nd := .word {o}) {dec})]; exact Call.word_lt .."
        | some .size => some s!"by rw [den_size _ _ _ _ _ (ctx_node {ok} (r := {b}) (nd := .size) {dec})]; exact Nat.mod_lt _ (by decide)"
        | _ => none
      if let some hb := proof then
        return s!"(Slice.shifted (a := {a}) (b := {b}) (k := {k}) {ok} {dec} {dec} {dec} ({hb}))"
  | _ => pure ()
  throw s!"no proof that length {n} leaves room for a word"

/-- A folded base plus capacity is also the next region's address.
    At a slice only the scratch slot needs the new view. -/
def capacityCursor (j : Job) (v : View) (before : CState) (nameB hB : String)
    (slot : Option Nat := none) : GenM (CState × String × String) := do
  let mut step := (before,nameB,hB)
  for (n,r) in indexed (v.nodes.filterMap fun | .anew n _ => some n | _ => none) do
    let (a,na,ha) := step
    let some (_, .arr arr) := regionAt r a.mem 0 | continue
    let tags := (indexed a.tags).map fun (t,q) =>
      if (slot.isNone || slot == some q) && t == .entry r n then .addr (r+1) else t
    let u := {a with tags}
    if a == u || !WordCopy.capacityOk j.μ v.c r n arr a u then continue
    let nu ← addState u
    let i ← fresh
    addCheck s!"cursor{i}" s!"WordCopy.capacityOk μ {v.name} {r} {n} {arr} {na} {nu}"
    step := (u,nu,s!"(WordCopy.capacity_ok {v.ok} cursor{i} (cap{r} cd) {ha})")
  pure step

def sliceStep (j : Job) (v : View) (facts : Facts) (s : CState) (name h : String) (z : Window) :
    GenM (CState × String × String × String) := do
  let i ← fresh
  let u := { s with pc := z.finish, tags := .is z.r :: s.tags.drop (if z.pref.isSome then 4 else 3) }
  let nn ← addState u
  let count := liveCursor s.mem
  let what := if z.pref.isSome then "tagged" else "bare"
  let claim (state : String) :=
    s!"Slice.{what}Ok μ {v.name} {count} {j.lo} {z.r} {z.o} {z.n} {(z.pref.map fun p => s!"{p} ").getD ""}{state} {nn}"
  let test (t : CState) := match z.pref with
    | none => Slice.bareOk j.μ v.c count j.lo z.r z.o z.n t u
    | some p => Slice.taggedOk j.μ v.c count j.lo z.r z.o z.n p t u
  unless test s do throw (atSite s!"invalid {what} slice; state: {state s}" (pc := s.pc))
  addCheck s!"slice{i}" (claim name)
  let wrong (rule desc : String) (t : CState) : GenM Unit :=
    addMutant rule desc (fun _ => claim (stateText t)) (fun _ => test t)
  let d := if z.pref.isSome then 1 else 0
  wrong "sliceOffset" "a different calldata offset" { s with tags := s.tags.set d (.is (z.o+1)) }
  wrong "sliceLength" "a different byte count" { s with tags := s.tags.set (d+2) (.is (z.n+1)) }
  wrong "sliceScratch" "scratch over word zero" { s with tags := s.tags.set (d+1) (.lit 0) }
  if count > 0 then
    wrong "sliceRegion" "scratch over a live region" { s with tags := s.tags.set (d+1) (.addr (count-1)) }
  if let some p := z.pref then
    wrong "slicePrefix" "a different prefix word" { s with tags := s.tags.set 0 (.is (p+1)) }
  let fit ← if z.pref.isSome then fitsTerm v facts z.n else pure ""
  return (u,nn,s!"h{i}",s!"Slice.{what}_to {v.ok} {qT} slice{i} {fit} {h} fun _ h{i} =>\n  ")

def pluginCut {α : Type} (detect : Ctx → Nat → List Nat → Option α) (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) :
    Nat → Nat → CState → List Nat → Option (Nat × α)
  | 0, _, _, _ => none
  | n+1, i, s, w =>
    match detect c s.pc w with
    | some z => some (i,z)
    | none =>
      match fstep μ c F s w with
      | .next t u => pluginCut detect μ c F n (i+1) t u
      | _ => none

/-- `pluginCut` for a rule that also reads the stack and the memory of the
    state it starts from. -/
def stateCut {α : Type} (detect : Ctx → CState → List Nat → Option α) (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) :
    Nat → Nat → CState → List Nat → Option (Nat × α)
  | 0, _, _, _ => none
  | n+1, i, s, w =>
    match detect c s w with
    | some z => some (i,z)
    | none =>
      match fstep μ c F s w with
      | .next t u => stateCut detect μ c F n (i+1) t u
      | _ => none

def View.hasTables (v : View) : Bool := v.nodes.any fun n => n matches .alit _

def copySite? (c : Ctx) (pc : Nat) (w : List Nat) : Option (Nat × Option Nat) := do
  let r ← w.head?
  let some (.aite ..) := c.node r | none
  if let some (.push entry,3) := c.instr (pc+3) then
    if WordCopy.sharedCopy c pc entry then return (r,some entry)
  guard (Snapshot.bulkCheck c pc)
  return (r,none)

private def View.layoutArg (v : View) (h : String) : String :=
  s!" (env := {v.env.term h})"

-- Infer the source environment from the evidence before checking the result.
-- Otherwise a target fenv (itself a withRegs) can force e := callEnv args.
private def transport (rule st proof : String) : String :=
  s!"(have moved := {rule} (WordCopy.layoutOf {st}) {proof}; moved)"

private def Facts.atState (fs : Facts) (h : String) : Facts :=
  fs.map fun (x,b,p) => (x,b,s!"(GenArr.moveChosen (WordCopy.layoutOf {h}) {p} rfl rfl)")

private def View.knownAt (v : View) (fs : Facts) (h : String) : String :=
  match v.env with
  | .scratch entry => ((fs.atState entry).atState h).proof
  | _ => fs.proof

private def View.atLayout (v : View) (h : String) : String × String :=
  let arg := v.layoutArg h
  let hb := match v.env with
    | .scratch _ => if v.frameBounds || v.ctr.isSome || !v.bounds.isEmpty then
        s!"(WordCopy.boundsAt{arg} {v.hb} rfl rfl)" else v.hb
    | _ => v.hb
  (arg, hb)

private def View.withinProof (v : View) (facts : Facts) (i : Nat) (h : String) : String :=
  let (layout,hb) := v.atLayout h
  s!"(within_sound{layout} {v.ok} given{i} {v.knownAt facts h} {v.ctrH} {hb})"

private theorem dropPrefix (xs ys : List Nat) : drop xs.length (xs ++ ys) = ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem skipBytes (a b code : Nat) :
    drop a (bytesOf (a+b) code) = bytesOf b code := by
  rw [bytesOf_split]
  have h := dropPrefix (bytesOf a (code >>> (8*b))) (bytesOf b code)
  rw [bytesOf_length] at h
  exact h

-- Read the packed numeral directly, without building the prefix of
-- the deployed byte list for each table. Preserve implicit zero padding.
def packed (code w n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if w ≤ n then
      ((code >>> (8*(n-w))) % 256^w == x) && packed code w (n-w) xs
    else Rom.entries w (bytesOf n code) (x :: xs)

private theorem packed_eq (c w : Nat) (xs : List Nat) (n : Nat) :
    packed c w n xs = Rom.entries w (bytesOf n c) xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [packed]
    split
    · rename_i h
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, ih, Rom.entries, skipBytes]
      let a := bytesOf w (c >>> (8*d))
      have e : a.length = w := bytesOf_length _ _
      have r := bytesAt_list (fun j => (bytesOf (w+d) c).getD j 0) a 0 (by
        intro i hi
        simp only [Nat.zero_add, bytesOf_split w d c]
        rw [getD_of_lt a hi, getD_of_lt _ (show i < (a ++ bytesOf d c).length by simp only [List.length_append]; omega)]
        exact List.getElem_append_left hi)
      have norm : a.map (· % 256) = a := by
        simpa only [List.map_id] using List.map_congr_left (l := a) (f := (· % 256)) (g := id)
          (fun _ hx => Nat.mod_eq_of_lt (bytesOf_lt _ _ _ hx))
      rw [e, norm] at r
      rw [r, beNat_bytesOf]
    · rfl

theorem imagePacked {c len : Nat} {t : Rom.Table} {xs : List Nat}
    (h : decide (t.shift ≤ 5 ∧ t.base + t.len * t.width < W ∧ t.len = xs.length ∧ t.base ≤ len) = true)
    (ok : packed c t.width (len-t.base) xs = true) :
    Rom.imageOk (bytesOf len c) t xs = true := by
  obtain ⟨hs,hb,hl,le⟩ := of_decide_eq_true h
  have e := skipBytes t.base (len-t.base) c
  rw [Nat.add_sub_of_le le] at e
  rw [Rom.imageOk, e, ← packed_eq, ok, decide_eq_true ⟨hs,hb,hl⟩]
  rfl

/-- One image per offset, one link per (view, node, offset), one small check per read. -/
def romStep (j : Job) (v : View) (facts : Facts) (s : CState) (name h : String) (z : Site) :
    GenM (CState × String × String × String) := do
  let (src,image) := match j.rom with
    | none => ("code", j.code)
    | some (_,bs) => ("romBytes", bs)
  let img := if j.rom.isSome then " romBytes" else ""
  let addr := j.rom.map Prod.fst
  let arg := (addr.map fun a => s!" (some {hex a})").getD ""
  let rule := if j.rom.isSome then "external_to" else "lookup_to"
  let pin := if j.rom.isSome then " (Pins.rom (chain := cd.chain))" else ""
  let b := z.t.base
  let a := z.a
  let tab := s!"table{b}"
  let link := s!"loaded{v.id}_{a}_{b}"
  unless (← get).images.contains b do
    unless Rom.imageOk image z.t z.xs do throw s!"bad packed table at {b}"
    modify fun w => { w with images := b :: w.images, defs := w.defs ++
      s!"noncomputable def {tab} : Rom.Table := ⟨{b}, {z.t.shift}, {z.t.len}⟩\n\nnoncomputable def entries{b} : List Nat := {list (z.xs.map hex)}\n\n" }
    if j.share && j.rom.isNone && image.length > 4096 && b ≤ image.length then
      modify fun w => { w with checks := w.checks ++
        s!"theorem image{b} : Rom.imageOk code {tab} entries{b} = true := by\n  rw [code]\n  exact GenArr.imagePacked (len := codeLen) (c := codeNat) (t := {tab}) (xs := entries{b}) (by decide +kernel) (by decide +kernel)\n\n" }
    else
      addCheck s!"image{b}" s!"Rom.imageOk {src} {tab} entries{b}"
    let byte := (image.getD b 0 + 1) % 256
    addMutant "imageOk" "a changed byte in packed code"
      (fun _ => s!"Rom.imageOk ({src}.set {b} {byte}) {tab} entries{b}")
      (fun _ => Rom.imageOk (image.set b byte) z.t z.xs)
    if b + z.t.len * z.t.width > image.length then
      addMutant "imageOk" "a nonzero byte in the omitted suffix"
        (fun _ => s!"Rom.imageOk ({src} ++ [1]) {tab} entries{b}")
        (fun _ => Rom.imageOk (image ++ [1]) z.t z.xs)
    addMutant "imageOk" "the wrong width"
      (fun _ => s!"Rom.imageOk {src} ⟨{b}, 6, {z.t.len}⟩ entries{b}")
      (fun _ => Rom.imageOk image { z.t with shift := 6 } z.xs)
  unless (← get).links.contains link do
    modify fun w => { w with links := link :: w.links, checks := w.checks ++
      s!"theorem {link} : Rom.Loaded {v.name} {a} {tab}{img} := Rom.loaded (c := {v.name}) image{b} (by decide +kernel)\n\n" }
  let i ← fresh
  let u : CState := ⟨z.finish,.is z.r :: s.tags.tail,Rom.lost z.d z.t.width :: s.mem⟩
  let nn ← addState u
  let F := if z.guarded then [] else [(z.x,a)]
  let mut hf := "within_nil"
  unless z.guarded do
    let some (_,cert) := (j.givens v facts.pairs).find? (·.1 == (z.x,a))
      | throw (atSite "no bound for the packed read" (pc := s.pc))
    let (whys,uses) ← lift (mergeCerts (v.nodes.length + 1) v.bounds [cert])
    let claim := fun ws => s!"withinOk {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText ws} {pairsText F} {usesList uses}"
    addCheck s!"given{i}" (claim whys)
    for (why,q) in indexed whys do
      let (rule,wrong) := match why with
        | .literal _ => ("literal", Why.literal v.nodes.length)
        | .mask x _ => ("mask", Why.mask x x)
        | _ => ("", why)
      unless rule.isEmpty do
        let bad := whys.set q wrong
        addMutant rule "a wrong premise for a packed read" (fun _ => claim bad)
          (fun _ => withinOk v.c facts.pairs v.ctr v.bounds bad F uses)
    hf := v.withinProof facts i h
  let claim := fun g d fs => s!"Rom.lookupOk μ {v.name} {tab} {a} {z.r} {z.x} {d} {boolText g} {pairsText fs} {name} {nn}{arg}"
  let ok := fun g d fs => Rom.lookupOk j.μ v.c z.t a z.r z.x d g fs s u addr
  unless ok z.guarded z.d F do throw (atSite "bad packed read" (pc := s.pc))
  addCheck s!"lookup{i}" (claim z.guarded z.d F)
  if let some p := addr then
    addMutant "external_to" "a different ROM address"
      (fun _ => s!"Rom.lookupOk μ {v.name} {tab} {a} {z.r} {z.x} {z.d} {boolText z.guarded} {pairsText F} {name} {nn} (some {hex (p+1)})")
      (fun _ => Rom.lookupOk j.μ v.c z.t a z.r z.x z.d z.guarded F s u (some (p+1)))
  addMutant (if z.guarded then "guarded" else "unchecked") "the opposite guard"
    (fun _ => claim (!z.guarded) z.d [(z.x,a)]) (fun _ => ok (!z.guarded) z.d [(z.x,a)])
  addMutant "lookupOk" "a different scratch address"
    (fun _ => claim z.guarded 0 F) (fun _ => ok z.guarded 0 F)
  addMutant "lookupOk" "scratch said to be unchanged"
    (fun _ => s!"Rom.lookupOk μ {v.name} {tab} {a} {z.r} {z.x} {z.d} {boolText z.guarded} {pairsText F} {name} {state { u with mem := s.mem }}{arg}")
    (fun _ => Rom.lookupOk j.μ v.c z.t a z.r z.x z.d z.guarded F s { u with mem := s.mem } addr)
  addMutant "lookupOk" "no proof of the index"
    (fun _ => claim false z.d []) (fun _ => ok false z.d [])
  return (u,nn,s!"h{i}",s!"Rom.{rule} {v.ok} {qT}{pin} {link} lookup{i} {hf} {h} fun _ h{i} =>\n  ")

def sharedGuard? (c : Ctx) (s t : CState) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let .inside x a none :: _ := s.tags | none
  let .is p :: _ := t.tags | none
  let .op .lt [_,n] ← c.node p | none
  s.mem.findSome? fun seg => do
    let .region r _ := seg.place | none
    guard (WordCopy.guardView c r x a n p s t)
    return (r,x,a,n,p)

def lengthView (j : Job) (v : View) (s t : CState) (name h : String) : GenM (String × String) := do
  if s == t then return (name,h)
  if let some (r,x,a,n,p) := sharedGuard? v.c s t then
    let i ← fresh
    let nn ← addState t
    let claim := fun z => s!"WordCopy.guardView {v.name} {r} {x} {a} {n} {z} {name} {nn}"
    addCheck s!"sharedGuard{i}" (claim p)
    addMutant "sharedGuard" "a different comparison" (fun _ => claim (p+1))
      (fun _ => WordCopy.guardView v.c r x a n (p+1) s t)
    return (nn,s!"(WordCopy.guardView_ok {v.ok} sharedGuard{i} {h})")
  if WordCopy.entryOk v.c s t then
    let i ← fresh
    let nn ← addState t
    addCheck s!"index{i}" s!"WordCopy.entryOk {v.name} {name} {nn}"
    mutate "entryOk" t (fun u => WordCopy.entryOk v.c s u) fun u =>
      s!"WordCopy.entryOk {v.name} {name} {u}"
    return (nn,s!"(WordCopy.entry_ok {v.ok} index{i} {h})")
  if !lengthViewOk j.μ v.c s t && WordCopy.allocationView v.c s t then
    let i ← fresh
    let nn ← addState t
    addCheck s!"allocView{i}" s!"WordCopy.allocationView {v.name} {name} {nn}"
    mutate "allocationView" t (fun u => WordCopy.allocationView v.c s u) fun u =>
      s!"WordCopy.allocationView {v.name} {name} {u}"
    return (nn,s!"(WordCopy.allocationView_ok {v.ok} allocView{i} {h})")
  unless lengthViewOk j.μ v.c s t do throw (atSite s!"unproved length; state: {list (s.tags.map tag)} to {list (t.tags.map tag)}" (pc := s.pc))
  let i ← fresh
  let nn ← addState t
  addCheck s!"lens{i}" s!"lengthViewOk μ {v.name} {name} {nn}"
  mutate "lengthViewOk" t (fun u => lengthViewOk j.μ v.c s u) fun u =>
    s!"lengthViewOk μ {v.name} {name} {u}"
  return (nn,s!"(lengthView_ok {v.ok} lens{i} {h})")

/-- Look for two observations of the same capacity around a nested loop. -/
def rebind? (v : View) (s : CState) (x y : Nat) : Option (Nat × CState × String × String) :=
  v.prior.findSome? fun (before,name,h) =>
    s.mem.findSome? fun seg => do
      let .region r _ := seg.place | none
      guard ((holdsLen v.c s.mem r y && holdsLen v.c before.mem r x) ||
             (holdsLen v.c s.mem r x && holdsLen v.c before.mem r y))
      return (r,before,name,h)

/-- Both array versions can have gone out of scope by the time a
    parked length is reloaded. Their capacity observations still hold
    in the same environment, even if the live contents have changed. -/
def history? (v : View) (x y : Nat) : Option (Nat × CState × String × String × CState × String × String) := do
  let (r,b,nb,hb) ← v.prior.findSome? fun (b,nb,hb) =>
    b.mem.findSome? fun seg => do
      let .region r _ := seg.place | none
      guard (holdsLen v.c b.mem r x)
      return (r,b,nb,hb)
  let (a,na,ha) ← v.prior.find? fun (a,_,_) => holdsLen v.c a.mem r y
  return (r,b,nb,hb,a,na,ha)

/-- A scalar can stand for several different lengths within the same
    fixed layout. Resolve this through the allocating frame's proofs. -/
def equalOwners? (v : View) (s : CState) (x y : Nat) :
    Option (Nat × Nat × GenM String) := do

  let owner := fun (a : CState) (ctx : Ctx) z => a.mem.findSome? fun seg => do
    let .region r _ := seg.place | none
    guard (holdsLen ctx a.mem r z)
    return r
  let r ← owner s v.c x
  let k ← owner s v.c y
  for (ctx,view,frames) in v.parents do
    for (old,nm,h) in frames do
      let some (_, .arr a) := regionAt r old.mem 0 | continue
      unless WordCopy.twinCaps ctx old r k a do continue
      return (r,k,do
        let i ← fresh
        let claim := fun slot => s!"WordCopy.twinCaps {view} {nm} {r} {slot} {a}"
        addCheck s!"twins{i}" (claim k)
        addMutant "twinCaps" "an unrelated historical region" (fun _ => claim (k+1))
          (fun _ => WordCopy.twinCaps ctx old r (k+1) a)
        return s!"(WordCopy.twinCaps_ok {view}_ok twins{i} {h})")
  let (c,lens,seen) ← v.allocation
  guard (r%2 == 1 && k%2 == 1)
  let witness := fun (j l : Nat) => do
    let n ← lens[j/2]?
    let .alen a ← c.node n | none
    let (t,nt,ht) ← seen.find? fun (t,_,_) => WordCopy.snapshotCap c t l n a
    return (do
      let i ← fresh
      let claim := fun b => s!"WordCopy.snapshotCap ctx {nt} {b} {n} {a}"
      addCheck s!"snapCap{i}" (claim l)
      addMutant "snapshotCap" "an unobserved payload length"
        (fun _ => claim (l+1)) (fun _ => WordCopy.snapshotCap c t (l+1) n a)
      return s!"(WordCopy.snapshotCap_ok (env := env cd) ctx_ok snapCap{i} (cap{j/2} cd) {ht})" : GenM String)
  if let some proof := witness r k then return (r,k,proof)
  if let some proof := witness k r then return (r,k,do return s!"(Eq.symm {← proof})")
  let n ← lens[r/2]?
  guard (lens[k/2]? == some n)
  return (r,k,pure s!"((cap{r/2} cd).trans (cap{k/2} cd).symm)")

def rebindLength (v : View) (s t : CState) (name h : String) (x y : Nat) :
    GenM (String × String) := do
  if let some (r,k,proof) := equalOwners? v s x y then
    unless WordCopy.equalCap v.c r k x y s t do throw "bad capacity transport"
    let i ← fresh
    let nn ← addState t
    let claim := fun l => s!"WordCopy.equalCap {v.name} {r} {l} {x} {y} {name} {nn}"
    addCheck s!"sameCap{i}" (claim k)
    addMutant "equalCap" "another array length in a turn"
      (fun _ => claim (k+1)) (fun _ => WordCopy.equalCap v.c r (k+1) x y s t)
    return (nn,s!"(WordCopy.equalCap_ok {v.ok} sameCap{i} (by have witness := {← proof}; exact witness) {h})")
  if (rebind? v s x y).isNone then
    let some (r,b,nb,hb,a,na,ha) := history? v x y | throw "no recorded capacity"
    unless WordCopy.historyOk v.c r x y b a s t do throw "invalid historical capacity"
    let i ← fresh
    let nn ← addState t
    let claim := fun k => s!"WordCopy.historyOk {v.name} {k} {x} {y} {nb} {na} {name} {nn}"
    addCheck s!"history{i}" (claim r)
    addMutant "lengthHistory" "another historical slot" (fun _ => claim (r+1))
      (fun _ => WordCopy.historyOk v.c (r+1) x y b a s t)
    return (nn,s!"(WordCopy.historyAcross_ok {v.ok} history{i} {hb} {ha} {h} rfl rfl rfl)")
  let some (r,before,nb,hb) := rebind? v s x y | throw s!"no common capacity for {x} and {y}"
  unless WordCopy.rebindOk v.c r x y before s t do throw "invalid length transport"
  let i ← fresh
  let nn ← addState t
  let claim := fun k => s!"WordCopy.rebindOk {v.name} {k} {x} {y} {nb} {name} {nn}"
  addCheck s!"length{i}" (claim r)
  addMutant "rebindRegion" "a length carried across another region"
    (fun _ => claim (r+1)) (fun _ => WordCopy.rebindOk v.c (r+1) x y before s t)
  return (nn,s!"(have prev{i} := {h}; WordCopy.historyAcross_ok {v.ok} length{i} {hb} prev{i} prev{i} rfl rfl rfl)")

/-- Give an operand its graph name before literal evaluation can lose
    the witness for an operation on two static lengths. -/
def lengthCut (v : View) (μ : Nat) (c : Ctx) (F : List (Nat × Nat)) :
    Nat → Nat → CState → List Nat → Option (Nat × CState)
  | 0, _, _, _ => none
  | n+1, i, s, w => do
    if let some (op,pc) := c.instr s.pc then
      if let (.iszero, .inside .. :: ts, w0 :: _) := (op,s.tags,w) then
        if let some (.op .iszero [p]) := c.node w0 then
          let t := {s with tags := .is p :: ts}
          if (sharedGuard? c s t).isSome then return (i,t)
      if let (.mul, .entry j x :: .inside y _ _ :: _) := (op,s.tags) then
        let t := {s with tags := s.tags.set 0 (.entry j y)}
        if x != y && WordCopy.entryOk c s t && (carr μ c op pc t w).isSome then return (i,t)
      if let (.mload, .entry j x :: ts, r :: _) := (op,s.tags,w) then
        if let some (.aget _ y) := c.node r then
          let t := {s with tags := .entry j y :: ts}
          if x != y && WordCopy.entryOk c s t && (farr μ c F op pc t w).isSome then return (i,t)
      if let (.lt, idx :: .len x :: ts, _ :: y :: _) := (op,s.tags,w) then
        if !lenIs μ c (.len x) y && ((rebind? v s x y).isSome || (equalOwners? v s x y).isSome) then
          let t := {s with tags := idx :: .len y :: ts}
          if (carr μ c op pc t w).isSome then return (i,t)
      if let (.gt, .len x :: idx :: ts, _ :: y :: _) := (op,s.tags,w) then
        if !lenIs μ c (.len x) y && ((rebind? v s x y).isSome || (equalOwners? v s x y).isSome) then
          let t := {s with tags := .len y :: idx :: ts}
          if (carr μ c op pc t w).isSome then return (i,t)
      if let (.mstore, .lit off :: .len a :: ts) := (op,s.tags) then
        if let some x := c.outs[off/32]? then
          if off % 32 == 0 && lengthSlot μ c (.is x) (.len a) then
            return (i,{ s with tags := .lit off :: .is x :: ts })
      if let (.shl, .lit 5 :: tag :: ts, a :: _) := (op,s.tags,w) then
        if let .len x := tag then
          if !sameLen c x a && ((rebind? v s x a).isSome || (history? v x a).isSome) then
            let t := {s with tags := s.tags.map fun tag => if tag == .len x then .len a else tag}
            if (carr μ c op pc t w).isSome then return (i,t)
        if let some (.anew x _) := c.node (aroot c (a+1) a) then
          if let (.len b, some (.alen y)) := (tag,c.node x) then
            if b != y && !lengthSlot μ c (.is x) tag && (rebind? v s b y).isSome &&
                (carr μ c op pc s w).isNone then
              return (i,{s with tags := .lit 5 :: .len y :: ts})
          if (carr μ c op pc s w).isNone && lengthSlot μ c (.is x) tag then
            return (i,{ s with tags := .lit 5 :: .is x :: ts })
      if let (.cdcopy, dst :: _ :: .size a :: _) := (op,s.tags) then
        if let some j := baseOf s.mem dst then
          if let some (_, .arr b) := regionAt j s.mem 0 then
            if !sameLen c a b && lengthSlot μ c (.size b) (.size a) then
              return (i,{ s with tags := s.tags.set 2 (.size b) })
      if op == .add then
        for q in [0,1] do
          let some (Tag.size a) := s.tags[q]? | continue
          let some j := baseOf s.mem (s.tags.getD (1-q) .any) | continue
          let some (_, .arr b) := regionAt j s.mem 0 | continue
          if !holdsLen c s.mem j a then
            if let some (.anew x _) := c.node (aroot c (a+1) a) then
              if lengthSlot μ c (.off x) (.size a) then
                return (i,{ s with tags := s.tags.set q (.off x) })
          if !sameLen c a b && lengthSlot μ c (.size b) (.size a) then
            return (i,{ s with tags := s.tags.set q (.size b) })
      if let some r := w.head? then
        if let some (.op o args) := c.node r then
          if op == instrOf o && (cword μ c op pc s w).isNone then
            for xs in (if o.comm then [args,swap2 args] else [args]) do
              let ts := (indexed xs).foldl (fun ts (x,q) =>
                if exactIs μ c (ts.getD q .any) x then ts else ts.set q (.is x)) s.tags
              let t := { s with tags := ts }
              if (cword μ c op pc t w).isSome then
                if lengthViewOk μ c s t || (v.body.isSome && WordCopy.allocationView c s t) then return (i,t)
                -- Commutative operations may consume two names for the
                -- same capacity. Commit to an ordering only if every
                -- operand can be transported in that ordering.
                let via : Option (List (Option (Nat × Tag))) := (indexed xs).mapM fun (x,q) => do
                  let a ← s.tags[q]?
                  if exactIs μ c a x || lengthSlot μ c (.is x) a then return none
                  let .len b := a | none
                  if let some (.alen y) := c.node x then
                    if (rebind? v s b y).isSome || (history? v b y).isSome || (equalOwners? v s b y).isSome then
                      return some (q,Tag.len y)
                  if v.body.isSome then
                    for (a,n) in heapAllocations v.nodes do
                      if n == x && a != b && WordCopy.allocationSlot c (.is x) (.len a) &&
                          ((rebind? v s b a).isSome || (history? v b a).isSome) then
                        return some (q,Tag.len a)
                  guard v.body.isNone
                  let lens := heapLengths v.nodes
                  let owns := fun (u : CState) => u.mem.any fun seg => match seg.place with
                    | .region r _ => r%2 == 1 && lens[r/2]? == some x && seg.tag == Tag.arr b
                    | _ => false
                  guard (owns s || (match c.node x with
                    | some (.alen _) => v.prior.any fun (u,_,_) => owns u
                    | _ => false))
                  return some (q,Tag.is x)
                if let some (q,a) := via.bind (·.findSome? id) then
                  return (i,{s with tags := s.tags.set q a})
    let .next t u := fstep μ c F s w | none
    lengthCut v μ c F n (i+1) t u

def payloadView (j : Job) (v : View) (s : CState) (name h : String)
    (targets : List (Nat × Tag)) : GenM (CState × String × String) := do
  let mut current := (s,name,h)
  let lens := heapLengths v.nodes
  for (q,f) in targets do
    if let .addr r := f then
      let (a,na,ha) := current
      let some (.entry i n) := a.tags[q]? | continue
      if !j.heap || v.body.isSome || i+1 != r then continue
      let some k := lens[i/2]? | continue
      if k == n then continue
      let some (.alen x) := v.c.node n | continue
      let some (.alen y) := v.c.node k | continue
      if (rebind? v a x y).isNone then continue
      let t := {a with tags := a.tags.set q (.entry i k)}
      let (nt,ht) ← rebindLength v a t na ha x y
      current := (t,nt,ht)
      continue
    let some y := (match f with
      | .len y => some y
      | .is x => match v.c.node x with
        | some (.alen y) => some y
        | _ => none
      | _ => none) | continue
    let (a,_,_) := current
    let some (.len x) := a.tags[q]? | continue
    if lenIs j.μ v.c (.len x) y then continue
    let indirect := match v.c.node (aroot v.c (y+1) y) with
      | some (.anew len _) => match v.c.node len with
        | some (.alen z) => [z]
        | _ => []
      | _ => []
    let via := if v.body.isNone then [] else lens.filterMap fun n => do
      let .alen z ← v.c.node n | none
      return z
    -- A snapshot may have passed through several inner loops. Follow
    -- only decreasing intermediate names and check each equality.
    for _ in [:via.length+1] do
      let (a,na,ha) := current
      let some (.len old) := a.tags[q]? | break
      if lenIs j.μ v.c (.len old) y then break
      let some next := (y :: indirect ++ via.filter (· < old)).find? (fun z =>
        old != z && ((rebind? v a old z).isSome || (history? v old z).isSome)) | break
      let t := {a with tags := a.tags.set q (.len next)}
      let (nt,ht) ← rebindLength v a t na ha old next
      current := (t,nt,ht)
      if next == y || indirect.contains next then break
  let (s,name,h) := current
  if !j.heap || v.body.isSome then return (s,name,h)
  -- Walk backwards through allocation sizes when a chain of snapshots
  -- has lost its original array names across loop exits.
  let mut copied := (s,name,h)
  for (q,f) in targets do
    let some y := (match f with
      | .len y => some y
      | .is n => match v.c.node n with
        | some (.alen y) => some y
        | _ => none
      | _ => none) | continue
    for _ in [:lens.length] do
      let (a,na,ha) := copied
      let some (.len x) := a.tags[q]? | break
      if lenIs j.μ v.c (.len x) y then break
      if (rebind? v a x y).isSome || (history? v x y).isSome then
        let t := {a with tags := a.tags.set q (.len y)}
        let (nt,ht) ← rebindLength v a t na ha x y
        copied := (t,nt,ht)
        break
      let owner := fun (a : CState) z => a.mem.findSome? fun w => do
        let .region r _ := w.place | none
        guard (holdsLen v.c a.mem r z)
        return r
      let some (src,ns,hs) := (copied :: v.prior).find? (fun (u,_,_) => (owner u x).isSome) | break
      let some r := owner src x | break
      let some n := lens[r/2]? | break
      let some (.alen b) := v.c.node n | break
      unless r%2 == 1 && b < x do break
      let some (before,nb,hb) := (copied :: v.prior).find? (fun (u,_,_) => (owner u b).isSome) | break
      let some k := owner before b | break
      let t := {a with tags := a.tags.set q (.len b)}
      unless WordCopy.copiedLenOk v.c r k n x b src before a t do break
      let nt ← addState t
      let i ← fresh
      let claim := fun z => s!"WordCopy.copiedLenOk {v.name} {r} {k} {n} {x} {z} {ns} {nb} {na} {nt}"
      addCheck s!"copied{i}" (claim b)
      addMutant "snapshotLength" "wrong source for snapshot length" (fun _ => claim (b+1))
        (fun _ => WordCopy.copiedLenOk v.c r k n x (b+1) src before a t)
      copied := (t,nt,s!"(WordCopy.copiedLen_ok {v.ok} copied{i} {hs} {hb} (cap{r/2} cd) {ha})")
  let (s,name,h) := copied
  let ts := targets.foldl (fun tags (q,f) =>
    if lengthSlot j.μ v.c f (tags.getD q .any) then tags.set q f else tags) s.tags
  let mut step ← if ts == s.tags then pure (s,name,h) else do
    let t := {s with tags := ts}
    let (nt,ht) ← lengthView j v s t name h
    pure (t,nt,ht)
  for (n,k) in indexed lens do
    let (a,na,ha) := step
    let r := 2*k+1
    let some (_, .arr arr) := regionAt r a.mem 0 | continue
    -- When the allocator took the length of an older array version,
    -- first recover that scalar node, then the current payload's length.
    let via := targets.foldl (fun tags (q,f) =>
      let old := tags.getD q .any
      if f == .len arr && old != f && !exactIs j.μ v.c old n && lengthSlot j.μ v.c (.is n) old
      then tags.set q (.is n) else tags) a.tags
    let (a,na,ha) ← if via == a.tags then pure (a,na,ha) else do
      let t := {a with tags := via}
      let (nt,ht) ← lengthView j v a t na ha
      pure (t,nt,ht)
    let ts := targets.foldl (fun tags (q,f) =>
      if WordCopy.capacitySlot j.μ v.c r n arr f (tags.getD q .any) then tags.set q f else tags) a.tags
    if ts == a.tags then continue
    let t := {a with tags := ts}
    unless WordCopy.capacityOk j.μ v.c r n arr a t do throw (atSite "invalid payload view" (pc := s.pc))
    let i ← fresh
    let nt ← addState t
    let claim := fun b => s!"WordCopy.capacityOk μ {v.name} {r} {n} {b} {na} {nt}"
    addCheck s!"payload{i}" (claim arr)
    addMutant "payloadOwner" "another owner for a live payload" (fun _ => claim (arr+1))
      (fun _ => WordCopy.capacityOk j.μ v.c r n (arr+1) a t)
    step := (t,nt,s!"(WordCopy.capacity_ok {v.ok} payload{i} (cap{k} cd) {ha})")
  return step

/-- Local arrays can share a size even after earlier results have been
    renamed by an intervening nested loop. Reserve each node at most
    once within this turn, including across those renamings. -/
def pendingAllocations (v : View) (s : CState) :=
  (heapAllocations v.nodes).filter fun (r,_) =>
    !(s.mem.any (·.tag == .arr r)) && !(v.prior.any fun (u,_,_) => u.mem.any (·.tag == .arr r))

-- After a frame returns a fresh region, the cursor counts both local
-- and returned allocations. The root capacity table only counts locals.
private def View.localHeap (v : View) : Bool :=
  v.body.isSome || (v.env matches .state _)

def heapOpening (j : Job) (v : View) (s : CState) (finish : Nat) (seed : Option Nat)
    (reserves : List (Nat × Nat × Nat)) : Except String (Nat × Nat × Nat × CState) := do
  let _ :: _ :: ts := WordCopy.args s.tags seed | throw "missing reserve operands"
  let cursor := liveCursor s.mem
  let anews := heapAllocations v.nodes
  -- A packed suffix can start at an odd region index. Only top-level
  -- reservations use the static table of header/payload pairs.
  -- Local reservations start after the caller's regions. Identify
  -- them by operand and owner rather than a global allocation number.
  -- Of several with one length it is the first, in the order of the source,
  -- that no other place of the code reserves: that one is of another arm, or
  -- a join before this place has dropped it.
  let elsewhere := fun (r : Nat) => reserves.any fun (u,a,pc) => u == v.id && a == r && pc != s.pc
  let some (r,x) := (if v.localHeap then (pendingAllocations v s).find? fun (r,x) =>
      !elsewhere r && exactIs j.μ v.c ((WordCopy.args s.tags seed).headD .any) x
    else anews[cursor/2]?) | throw (atSite s!"no allocation; state: operands {stateText {s with tags := s.tags.take 2}}" (pc := s.pc))
  let u : CState := ⟨finish,.addr (cursor+1) :: ts,⟨.region (cursor+1) j.lo,0,.arr r,0⟩ :: s.mem⟩
  unless (v.localHeap || cursor%2 == 0) && WordCopy.openOk j.μ v.c cursor j.lo r x s u seed do
    throw (atSite s!"cannot bind reserve to array {r}, cursor {cursor}; state: operands {stateText {s with mem := [], tags := s.tags.take 2}}" (pc := s.pc))
  return (r,x,cursor,u)

/-- Search for an inclusive bound and the proof that establishes it.
    Delay emitting declarations until the entire chain fits. -/
def derivedSize (env : String) (facts : Facts) (prior : List (CState × String × String)) (j : Job) (s : CState) (name h : String) (caps : List Nat) :
    Nat → Nat → Option (Nat × GenM String)
  | 0, _ => none
  | fuel+1, n => do
    let c := j.top.c
    for (t,nz,f) in facts do
      let some (.op .lt [x,y]) := c.node t | continue
      let (a,b) := if nz then (x,y) else (y,x)
      let some (.num k) := c.node b | continue
      if a == n && x < t && y < t then
        return (if nz then k-1 else k, do
          let i ← fresh
          addClaim s!"guard{i}" s!"nodeAt lowNodes {t} = some (.op .lt [{x},{y}])"
          addClaim s!"capLit{i}" s!"nodeAt lowNodes {b} = some (.num {k})"
          let lemma := if nz then "lt_cap" else "le_cap"
          return s!"({lemma} guard{i} (by decide) capLit{i} {f})")
    match c.node n with
    | some (.op .add [x,y]) =>
      guard (x < n && y < n)
      let (k,hx) ← derivedSize env facts prior j s name h caps fuel x
      let (d,hy) ← derivedSize env facts prior j s name h caps fuel y
      return (k+d, do
        let i ← fresh
        addClaim s!"sum{i}" s!"nodeAt lowNodes {n} = some (.op .add [{x},{y}])"
        return s!"(sumBound sum{i} (by decide) {← hx} {← hy})")
    | some (.op .sub [x,y]) =>
      guard (x < n && y < n)
      let (t,_,f) ← facts.find? fun (t,nz,_) => !nz && x < t && y < t && c.node t == some (.op .lt [x,y])
      let (k,hx) ← derivedSize env facts prior j s name h caps fuel x
      return (k, do
        let i ← fresh
        addClaim s!"sub{i}" s!"nodeAt lowNodes {n} = some (.op .sub [{x},{y}])"
        addClaim s!"underflow{i}" s!"nodeAt lowNodes {t} = some (.op .lt [{x},{y}])"
        return s!"(differenceBound sub{i} (by decide) underflow{i} (by decide) {f} {← hx})")
    | some (.op .div [x,y]) =>
      guard (x < n && y < n)
      let some (.num d) := c.node y | none
      let (k,hx) ← derivedSize env facts prior j s name h caps fuel x
      return (k/d, do
        let i ← fresh
        addClaim s!"quot{i}" s!"nodeAt lowNodes {n} = some (.op .div [{x},{y}])"
        addClaim s!"divisor{i}" s!"nodeAt lowNodes {y} = some (.num {d})"
        return s!"(quotientBound quot{i} (by decide) divisor{i} {← hx})")
    | some (.op .mod [x,y]) =>
      guard (x < n && y < n)
      let some (.num d) := c.node y | none
      return (d-1, do
        let i ← fresh
        addClaim s!"rem{i}" s!"nodeAt lowNodes {n} = some (.op .mod [{x},{y}])"
        addClaim s!"divisor{i}" s!"nodeAt lowNodes {y} = some (.num {d})"
        return s!"(remainderBound (μ := μ) (cd := cd) (L := sem cd) (env := {env}) rem{i} (by decide) divisor{i})")
    | some (.num k) =>
      guard (k < 2^32)
      return (k,pure s!"(by rw [den_num μ cd (sem cd) ({env}) lowNodes (r := {n}) (c := {k}) (by decide +kernel)]; decide : den μ cd (sem cd) ({env}) lowNodes {n} ≤ {k})")
    | some (.alen a) =>
      if j.heap && a < n then
        let lengths := heapLengths j.k.nodes
        for (st,sn,sh) in (s,name,h) :: prior do
          for word in st.mem do
            let .region r _ := word.place | continue
            unless holdsLen c st.mem r a do continue
            if lengths[r/2]? == some n then continue
            let tighter := do
              guard (r % 2 == 1)
              let p ← lengths[r/2]?
              guard (p < n)
              derivedSize env facts prior j s name h caps fuel p
            return ((tighter.map Prod.fst).getD (2^32-1), do
              let i ← fresh
              let claim := fun y => s!"(decide (ctx.node {n} = some (.alen {y}) ∧ {y} < {n}) && holdsLen ctx {sn}.mem {r} {y})"
              addCheck s!"trip{i}" (claim a)
              addMutant "tripLength" "an unrelated starting array" (fun _ => claim n) (fun _ =>
                decide (c.node n = some (.alen n) ∧ n < n) && holdsLen c st.mem r n)
              if let some (_,pr) := tighter then
                return s!"(capacityBound_ok ctx_ok trip{i} (cap{r/2} cd) {← pr} {sh})"
              return s!"(Nat.le_of_lt_succ (liveSize_ok ctx_ok trip{i} {sh}))")
      for (p,r) in indexed caps do
        let some (.num k) := c.node p | continue
        if regionSizeOk c s n a r p k then
          return (k,do
            let i ← fresh
            let claim := fun v => s!"regionSizeOk ctx {name} {n} {a} {r} {p} {v}"
            addCheck s!"live{i}" (claim k)
            addMutant "regionSizeOk" "a false capacity of a live region"
              (fun _ => claim (k+1)) (fun _ => regionSizeOk c s n a r p (k+1))
            return s!"(regionSize_ok ctx_ok live{i} (cap{r} cd) {h})")
        if lengthSlot j.μ c (.is n) (.lit k) then
          return (k,do
            let i ← fresh
            let claim := fun v => s!"lengthSlot μ ctx (.is {n}) (.lit {v})"
            addCheck s!"fixed{i}" (claim k)
            addMutant "lengthSlot" "a changed allocation length"
              (fun _ => claim (k+1)) (fun _ => lengthSlot j.μ c (.is n) (.lit (k+1)))
            return s!"(staticSize_ok (cd := cd) (L := sem cd) (env := {env}) ctx_ok fixed{i})")
      none
    | some (.op .and [x,y]) =>
      for a in [x,y] do
        let some (.num k) := c.node a | continue
        if k < 2^32 && maskedSizeOk c n x y k then
          return (k,do
            let i ← fresh
            let claim := fun z => s!"maskedSizeOk ctx {n} {x} {y} {z}"
            addCheck s!"maskSize{i}" (claim k)
            addMutant "maskedSizeOk" "a false bound on a masked array length"
              (fun _ => claim (k+1)) (fun _ => maskedSizeOk c n x y (k+1))
            return s!"(maskedSize_ok (μ := μ) (cd := cd) (L := sem cd) (env := {env}) ctx_ok maskSize{i})")
      none
    | some (.op .shl [y,x]) =>
      let some (.num d) := c.node y | none
      guard (shiftedOk c n x y d)
      let (k,proof) ← derivedSize env facts prior j s name h caps fuel x
      return (k*2^d,do
        let hp ← proof
        let i ← fresh
        let claim := fun v => s!"shiftedOk ctx {n} {x} {y} {v}"
        addCheck s!"shl{i}" (claim d)
        addMutant "shiftedOk" "another shift for the allocation"
          (fun _ => claim (d+1)) (fun _ => shiftedOk c n x y (d+1))
        return s!"(shifted_ok ctx_ok shl{i} {hp})")
    | some (.op .mul [x,y]) =>
      let some (.num d) := c.node y | none
      guard (scaledOk c n x y d)
      let (k,proof) ← derivedSize env facts prior j s name h caps fuel x
      return (k*d,do
        let hp ← proof
        let i ← fresh
        let claim := fun v => s!"scaledOk ctx {n} {x} {y} {v}"
        addCheck s!"scale{i}" (claim d)
        addMutant "scaledOk" "another scale for the allocation"
          (fun _ => claim (d+1)) (fun _ => scaledOk c n x y (d+1))
        return s!"(scaled_ok ctx_ok scale{i} {hp})")
    | some (.ite t z u) =>
      let some (.op .lt [x,y]) := c.node t | none
      guard (rangeSizeOk c n x y t z u)
      let (k,proof) ← derivedSize env facts prior j s name h caps fuel x
      return (k,do
        let hp ← proof
        let i ← fresh
        let claim := fun v => s!"rangeSizeOk ctx {n} {x} {y} {v} {z} {u}"
        addCheck s!"range{i}" (claim t)
        addMutant "rangeSizeOk" "a different test before subtraction"
          (fun _ => claim (t+1)) (fun _ => rangeSizeOk c n x y (t+1) z u)
        return s!"(rangeSize_ok ctx_ok range{i} {hp})")
    | some (.loop b count init ainit (.word q)) =>
      let B ← bodyAt j.k.bodies b
      let z ← init[q]?
      let o ← B.next[q]?
      let some (.ite t inc x) := nodeAt B.nodes o | none
      let some (.op .add [_,y]) := nodeAt B.nodes inc | none
      guard (countedSizeOk c n b count q z init ainit && tallyOk B q o t inc x y)
      let (k,proof) ← derivedSize env facts prior j s name h caps fuel count
      return (k,do
        let hp ← proof
        let i ← fresh
        let start := fun v => s!"countedSizeOk ctx {n} {b} {v} {q} {z} {nums init} {nums ainit}"
        let step := fun v => s!"tallyOk lowB{b} {q} {o} {t} {inc} {x} {v}"
        addCheck s!"count{i}" (start count)
        addCheck s!"tally{i}" (step y)
        addMutant "countedSizeOk" "an allocation justified by a different trip count"
          (fun _ => start (count+1)) (fun _ => countedSizeOk c n b (count+1) q z init ainit)
        addMutant "tallyOk" "an increment by the accumulator"
          (fun _ => step x) (fun _ => tallyOk B q o t inc x x)
        return s!"(countedSize_ok ctx_ok bodyAt{b} count{i} tally{i} {hp})")
    | _ => none

/-- Establish a small carried column when an allocation scales a nested tally.
    The initial bound and preservation checks are independent of the Rust plan. -/
def carriedColumn (j : Job) (v : View) (B : Body) (b : Nat) (as : List Nat) :
    Option (Nat × Nat) := do
  for n in heapLengths B.nodes do
    let some (.op .mul [_,l]) := v.c.node n | continue
    let some (.alen a) := v.c.node l | continue
    let some src := WordCopy.tallySource j.k.bodies b B.nodes v.c a | continue
    let some (.avar q) := v.c.node src | continue
    let some x := as[q]? | continue
    let some start := WordCopy.tallySource j.k.bodies j.k.bodies.length j.k.nodes j.top.c x | continue
    let some (.anew initial _) := j.top.c.node start | continue
    let some (.num k) := j.top.c.node initial | continue
    if WordCopy.startsSmall j.k.bodies j.k.nodes j.top.c as q k &&
        WordCopy.shrinks j.k.bodies b B v.c q then return (q,k)
  none

/-- Find the schedule of a loop reached from the caller. A body may
    occur at multiple call sites, so match the input columns as well. -/
private def movingOrder (j : Job) (body count width : Nat) : Plan → Option (List Nat)
  | .seg _ _ t | .call _ _ _ _ t | .require _ _ _ _ t => movingOrder j body count width t
  | .fork _ _ _ left right _ _ t _ =>
    movingOrder j body count width left <|> movingOrder j body count width right <|> movingOrder j body count width t
  | .ways _ _ _ _ _ t => movingOrder j body count width t
  | .turns b n w _ _ _ order _ t | .loop b n w _ _ _ order _ _ t =>
    if b == body && (j.node j.top n).toOption == some count && w == width then
      some (if order.isEmpty then w :: List.range w else order)
    else movingOrder j body count width t
  | _ => none

/-- Invariant shared by the two turn modules and the two exit modules.
    The checked entry supplies the frame address. Derive the logical
    conjunct from the same facts as the turn proof. The generated
    refresh lemma requires a new proof of that conjunct for the result
    of the turn. It never carries a physical region across compaction. -/
def movingInvariant (j : Job) (plan : Plan) (b : Nat) (head : CState) : Except String String := do
  let (v,B) ← j.inside b
  let width := B.next.length + 2*B.anext.length + 2
  let some (order,arrays) := j.k.nodes.findSome? (fun
      | .loop i count _ arrays _ => do
        guard (i == b)
        let order ← movingOrder j b count width plan
        guard (order.length == head.tags.length)
        return (order,arrays)
      | _ => none) | throw "missing moving-loop input schedule"
  let some q := order.findIdx? (· == width-1) <|> order.findIdx? (· == width-2)
    | throw "missing frame and cursor"
  let some (.addr slot) := head.tags[q]? | throw "missing region address"
  let bounded := j.bnd.inv.any (·.1 == b)
  let params := if bounded then " (ρ : Nat → Nat)" else ""
  let rho := if bounded then " ρ" else ""
  let envs := if bounded then "A E F" else "A F"
  let logical := if bounded then
      s!"BoundsHold μ cd (loopsBelow μ cd lowBodies {b}) (aenv E {B.next.length} σ r) lowBody{b} ρ inv{b}"
    else match carriedColumn j v B b arrays with
      | some (i,limit) => s!"WordCopy.sizeInv {i} {limit} σ"
      | none => "True"
  let keep := if bounded then "bs.relayout _" else "bs"
  return s!"noncomputable def invariant{b} (cd : Call){params} (A : Kernel.Env) (_ : Bool) (E : Kernel.Env) (r : Nat) (σ : St) :=
  WordCopy.Moving A E {slot} {j.lo} ({logical})

theorem refresh{b} (cd : Call){params} ({envs} : Kernel.Env) (r : Nat) (σ : St)
    (x : List Nat) (xs : List (List Nat)) (hf : Fit F {slot} {j.lo})
    (room : F.base {slot} + 32 < 2^64*{slot+1})
    (kept : F.kept = A.kept) (saved : F.saved = A.saved)
    (base : ∀ i, i ≤ {slot} → F.base i = A.base i) (cap : ∀ i, i < {slot} → F.cap i = A.cap i)
    (bs : {logical}) :
    invariant{b} cd{rho} A true (WordCopy.packedLayout F {j.lo} {slot} (x::xs)) r σ :=
  WordCopy.moving_pack x xs hf room kept saved base cap ({keep})

"

def heapSmall (j : Job) (v : View) (facts : Facts) (s : CState) (name h : String) (n : Nat) : GenM String := do
  if let some (.alen r) := v.c.node n then
    if let some (.aite _ a b) := v.c.node r then
      let owner := fun x => s.mem.findSome? fun seg => do
        let .region i _ := seg.place | none
        guard (holdsLen v.c s.mem i x)
        return i
      if let (some x,some y) := (owner a,owner b) then
        let i ← fresh
        addCheck s!"joinBound{i}" s!"ArrayJoin.bounded {v.name} {n} {r} {x} {y} {name}"
        return s!"(ArrayJoin.bounded_ok {v.ok} joinBound{i} {h})"
  if let some parent := v.body then
    if let some (q,k,prop) := v.carried then
      if let some (.op .mul [p,_]) := v.c.node n then
        if let some (.op .shl [e,_]) := v.c.node p then
          if let some (.ite _ x y) := v.c.node e then
            for z in [x,y] do
              let some (.num d) := v.c.node z | continue
              unless WordCopy.tableSmall j.k.bodies parent v.nodes v.c n q k d do continue
              let id ← fresh
              let claim := fun cap => s!"WordCopy.tableSmall lowBodies {parent} lowBody{parent} {v.name} {n} {q} {k} {cap}"
              addCheck s!"extentTable{id}" (claim d)
              addMutant "tableSmall" "wrong stride bound" (fun _ => claim (d+1))
                (fun _ => WordCopy.tableSmall j.k.bodies parent v.nodes v.c n q k (d+1))
              return s!"(WordCopy.tableSmall_ok {v.ok} extentTable{id} {prop})"
    if let some (.loop b count init ainit (.word q)) := v.c.node n then
      if let some B := bodyAt j.k.bodies b then
        let z := init.getD q 0
        let o := B.next.getD q 0
        if let (some (.ite t inc x),some (.alen a)) := (nodeAt B.nodes o,v.c.node count) then
          if let some (.op .add [_,y]) := nodeAt B.nodes inc then
            if b < parent && a < count && countedSizeOk v.c n b count q z init ainit && tallyOk B q o t inc x y then
              for (st,ns,hs) in (s,name,h) :: v.prior do
                for seg in st.mem do
                  let .region r _ := seg.place | continue
                  unless holdsLen v.c st.mem r a do continue
                  let i ← fresh
                  addCheck s!"live{i}" s!"(decide ({v.name}.node {count} = some (.alen {a}) ∧ {a} < {count}) && holdsLen {v.name} {ns}.mem {r} {a})"
                  let start := fun d => s!"countedSizeOk {v.name} {n} {b} {d} {q} {z} {nums init} {nums ainit}"
                  let step := fun d => s!"tallyOk lowB{b} {q} {o} {t} {inc} {x} {d}"
                  addCheck s!"count{i}" (start count)
                  addCheck s!"tally{i}" (step y)
                  addMutant "nestedCount" "different inner trip count" (fun _ => start (count+1))
                    (fun _ => countedSizeOk v.c n b (count+1) q z init ainit)
                  addMutant "nestedStep" "unbounded increment" (fun _ => step x)
                    (fun _ => tallyOk B q o t inc x x)
                  return s!"(WordCopy.tallyBelow (parent := {parent}) {v.ok} bodyAt{b} (by decide) count{i} tally{i} (liveSize_ok {v.ok} live{i} {hs}))"
  if let some (.ite t x y) := v.c.node n then
    for p in [x,y] do
      let some (.num k) := v.c.node p | continue
      unless WordCopy.cappedMin v.c n t x y k do continue
      let i ← fresh
      let claim := fun z => s!"WordCopy.cappedMin {v.name} {n} {t} {x} {y} {z}"
      addCheck s!"minSize{i}" (claim k)
      addMutant "minSize" "different literal bound" (fun _ => claim (k+1))
        (fun _ => WordCopy.cappedMin v.c n t x y (k+1))
      return s!"(WordCopy.cappedMin_ok {v.ok} minSize{i})"
  if let some (.op .shl [e,one]) := v.c.node n then
    if let some (.ite t x y) := v.c.node e then
      for p in [x,y] do
        let some (.num k) := v.c.node p | continue
        unless WordCopy.cappedPow v.c n e t x y one k do continue
        let i ← fresh
        let claim := fun z => s!"WordCopy.cappedPow {v.name} {n} {e} {t} {x} {y} {one} {z}"
        addCheck s!"capped{i}" (claim k)
        addMutant "cappedPow" "different exponent cap" (fun _ => claim 32)
          (fun _ => WordCopy.cappedPow v.c n e t x y one 32)
        return s!"(WordCopy.cappedPow_ok {v.ok} capped{i})"
  if let some (.alen a) := v.c.node n then
    for (st,ns,hs) in (s,name,h) :: v.prior do
      for w in st.mem do
        let .region r _ := w.place | continue
        unless a < n && holdsLen v.c st.mem r a do continue
        let i ← fresh
        addCheck s!"live{i}" s!"(decide ({v.name}.node {n} = some (.alen {a}) ∧ {a} < {n}) && holdsLen {v.name} {ns}.mem {r} {a})"
        return s!"(liveSize_ok {v.ok} live{i} {hs})"
  if let some (.num k) := v.c.node n then
    if k < 2^32 then
      let i ← fresh
      addCheck s!"smallLit{i}" s!"decide ({v.name}.node {n} = some (.num {k}) ∧ {k} < 2^32)"
      return s!"(WordCopy.literalSize_ok {v.ok} smallLit{i})"
  for (x,nz,f) in facts do
    if nz && WordCopy.extentPow v.c n x then
      let i ← fresh
      let claim := fun y => s!"WordCopy.extentPow {v.name} {n} {y}"
      addCheck s!"shiftBound{i}" (claim x)
      addMutant "shiftExponent" "a shift without its upper bound"
        (fun _ => claim n) (fun _ => WordCopy.extentPow v.c n n)
      return s!"(WordCopy.extentPow_ok {v.ok} shiftBound{i} {f})"
    if let some (.op .lt [a,b]) := v.c.node x then
      let (target,lit) := if nz then (a,b) else (b,a)
      if let some (.num k) := v.c.node lit then
        if n == target && (if nz then k ≤ 2^32 else k < 2^32) && a < x && b < x then
          let i ← fresh
          let nodes := v.body.elim "lowNodes" fun b => s!"lowBody{b}"
          addClaim s!"limit{i}" s!"nodeAt {nodes} {x} = some (.op .lt [{a}, {b}])"
          addClaim s!"bound{i}" s!"nodeAt {nodes} {lit} = some (.num {hex k})"
          let lemma := if nz then "lt_bound" else "le_bound"
          return s!"({lemma} limit{i} (by decide) bound{i} (by decide) {f})"
  if Simplify.fits v.c n 0 (2^32-1) then
    let i ← fresh
    addCheck s!"extent{i}" s!"Simplify.fits {v.name} {n} 0 (2^32-1)"
    addMutant "extentMask" "truncated heap size mask"
      (fun _ => s!"Simplify.fits {v.name} {n} 0 0") (fun _ => Simplify.fits v.c n 0 0)
    return s!"(WordCopy.fits32 {v.ok} extent{i})"
  if v.body.isNone then
    if let some (k,pr) := derivedSize (v.env.term h) facts v.prior j s name h [] (n+1) n then
      if k < 2^32 then return s!"(Nat.lt_of_le_of_lt {← pr} (by decide +kernel))"
  throw (trialError "GenArr" "heapSmall" s!"missing heap size proof with {v.prior.length} previous frames" n s.pc)

structure WindowSite where
  r : Nat
  a : Nat
  start : Nat
  count : Nat
  clamp : Bool
  finish : Nat

/-- Hashes of whole words from another entry than the first. -/
def View.hasWindows (v : View) : Bool := v.nodes.any fun
  | .hashOf [.arr _ start _ 32] => !(v.c.node start matches some (.num 0))
  | _ => false

def windowSite? (c : Ctx) (pc : Nat) (w : List Nat) : Option WindowSite := do
  let r :: _ := w | none
  let some (.hashOf [.arr a start count 32]) := c.node r | none
  if let some finish := Rom.trace c WindowHash.program pc then return ⟨r,a,start,count,true,finish⟩
  return ⟨r,a,start,count,false,← Rom.trace c WindowHash.direct pc⟩

/-- The hash of a window, clamped or shown to end inside its array. -/
def windowStep (j : Job) (v : View) (facts : Facts) (s : CState) (name h : String) (z : WindowSite) :
    GenM (CState × String × String × String) := do
  let below := if z.clamp then 1 else 0
  let some base := s.tags[below+1]? | throw "missing window operands"
  let some idx := baseOf s.mem base | throw "unknown window address"
  let some (lo,_) := regionAt idx s.mem 0 | throw "unknown window region"
  let t := { s with pc := z.finish, tags := .is z.r :: s.tags.drop (below+3) }
  let check := if z.clamp then WindowHash.check else WindowHash.directCheck
  let rule := if z.clamp then "check" else "directCheck"
  let test := fun start count idx => check j.μ v.c z.r z.a start count idx lo s t
  unless test z.start z.count idx do throw (atSite s!"invalid window hash; state: {state s}" (pc := s.pc))
  let i ← fresh
  let nn ← addState t
  let claim := fun start count idx =>
    s!"WindowHash.{rule} μ {v.name} {z.r} {z.a} {start} {count} {idx} {lo} {name} {nn}"
  addCheck s!"window{i}" (claim z.start z.count idx)
  addMutant "windowStart" "a window from another entry" (fun _ => claim (z.start+1) z.count idx)
    (fun _ => test (z.start+1) z.count idx)
  addMutant "windowCount" "a window of another length" (fun _ => claim z.start (z.count+1) idx)
    (fun _ => test z.start (z.count+1) idx)
  addMutant "windowBase" "a window of another buffer" (fun _ => claim z.start z.count (idx+1))
    (fun _ => test z.start z.count (idx+1))
  -- The operands of the code itself, from the top: the length where it is
  -- clamped, the start, the base and the count.
  let wrong := fun what why (tags : List Tag) => do
    let u := { s with tags }
    addMutant what why
      (fun _ => s!"WindowHash.{rule} μ {v.name} {z.r} {z.a} {z.start} {z.count} {idx} {lo} {stateText u} {nn}")
      (fun _ => check j.μ v.c z.r z.a z.start z.count idx lo u t)
  if let (some first, some last) := (s.tags[below]?, s.tags[below+2]?) then
    wrong "windowOrder" "a window whose start and count are exchanged" ((s.tags.set below last).set (below+2) first)
    if z.clamp then wrong "windowLength" "a window clamped to another word than the length" (s.tags.set 0 first)
  if z.clamp then
    return (t,nn,s!"h{i}",s!"WindowHash.run_to {v.ok} {qT} window{i} {h} fun _ h{i} =>\n  ")
  let key := (z.start,z.count,z.a)
  let (l,r) := WindowHash.inside z.start z.count z.a
  let shown := j.bnd.windows.findSome? fun (u,k,c) => do
    guard (u == v.id && k == key)
    let (whys,uses) ← (c.over (v.nodes.length + 1) v.bounds 0).toOption
    let use := uses.headD []
    guard (owesLe v.c facts.pairs v.ctr v.bounds whys use l r)
    return (whys,use)
  let some (whys,use) := shown | throw (atSite "no bound for the window hash of this node" (node := z.r) (pc := s.pc))
  let owed := fun use =>
    s!"owesLe {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} {usesText use} (WindowHash.inside {z.start} {z.count} {z.a}).1 (WindowHash.inside {z.start} {z.count} {z.a}).2"
  addCheck s!"inside{i}" (owed use)
  addMutant "windowInside" "a window with no bound on where it ends" (fun _ => owed [])
    (fun _ => owesLe v.c facts.pairs v.ctr v.bounds whys [] l r)
  let (layout,hb) := v.atLayout h
  let le := s!"(owesLe_sound{layout} {v.ok} inside{i} {v.knownAt facts h} {v.ctrH} {hb})"
  return (t,nn,s!"h{i}",s!"WindowHash.direct_to {v.ok} {qT} window{i} {le} {h} fun _ h{i} =>\n  ")

/-- `n` steps from a state, in pieces of at most 400: the state reached,
    its name, the term that it holds, the witness left, and the rules so
    far. -/
def walk (j : Job) (v : View) (facts : Facts) : Nat → Nat → List Nat → List String → CState → String → String → String →
    GenM (CState × String × String × List Nat × String)
  | 0, _, w, _, s, name, h, pre => pure (s, name, h, w, pre)
  | fuel + 1, n, w, l, s, name, h, pre =>
    if n = 0 then pure (s, name, h, w, pre)
    else do
      let forwarded := if l.contains "the forwarded read" then
        stateCut (fun c s ws => do
          guard (l[w.length - ws.length]? == some "the forwarded read")
          let some (.jumpdest,len) := c.instr s.pc | none
          let r :: _ := ws | none
          let some (.aget a x) := c.node r | none
          -- A guard may land here too, before the read that the step is for.
          guard (Simplify.forwardOk j.μ c r x a s ⟨s.pc+len,.is r :: s.tags.tail,s.mem⟩)
          return (r,a,x,len)) j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w
        else none
      if let some (0,r,a,x,len) := forwarded then
        let t : CState := ⟨s.pc+len,.is r :: s.tags.tail,s.mem⟩
        let some (_,cert) := (j.givens v facts.pairs).find? (·.1 == (x,a))
          | throw (atSite "missing bound for a forwarded read" (node := r) (pc := s.pc))
        let (whys,uses) ← lift (mergeCerts (v.nodes.length + 1) v.bounds [cert])
        let i ← fresh
        let nn ← addState t
        addCheck s!"given{i}" s!"withinOk {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} [({x},{a})] {usesList uses}"
        let claim := fun y => s!"Simplify.forwardOk μ {v.name} {r} {y} {a} {name} {nn}"
        addCheck s!"forward{i}" (claim x)
        addMutant "forwardOk" "a different index" (fun _ => claim (x+1))
          (fun _ => Simplify.forwardOk j.μ v.c r (x+1) a s t)
        let hf := v.withinProof facts i h
        return ← walk j v facts fuel (n-1) w.tail l.tail t nn s!"h{i}"
          (pre ++ s!"Simplify.forward_to {v.ok} {qT} forward{i} {hf} {h} fun _ h{i} =>\n  ")
      let joinSite := if j.heap && v.nodes.any (· matches .aite ..) then
        pluginCut (fun c pc ws => do
          let r :: _ := ws | none
          let some (.aite ..) := c.node r | none
          let _ ← Rom.trace c ArrayJoin.selectCode pc
          return (r,(Rom.trace c ArrayJoin.copyCode pc).isSome))
          j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,r,copy) := joinSite then
        let steps := if copy then 9 else 7
        if steps > n then throw "array selection crosses a plan boundary"
        let rule := if copy then ArrayJoin.copy else ArrayJoin.count
        let op := if copy then "copy" else "count"
        let some t := rule j.μ v.c r s | throw (atSite s!"invalid array {op}; state: {stateText s}" (node := r) (pc := s.pc))
        let i ← fresh
        let nn ← addState t
        let claim := fun x => s!"decide (ArrayJoin.{op} μ {v.name} {x} {name} = some {nn})"
        addCheck s!"join{i}" (claim r)
        addMutant s!"join{op}" "different array choice" (fun _ => claim (r+1))
          (fun _ => rule j.μ v.c (r+1) s == some t)
        return ← walk j v facts fuel (n-steps) w.tail l.tail t nn s!"h{i}"
          (pre ++ s!"ArrayJoin.{op}_to {v.ok} {qT} join{i} {h} fun _ h{i} =>\n  ")
      let prefixSite := if v.nodes.any (· matches .hashOf [.arr _ _ _ 32]) then
        pluginCut (fun c pc w => do
          let r :: _ := w | none
          let some (.hashOf [.arr a start count 32]) := c.node r | none
          return (r,a,start,count,← Rom.trace c PrefixHash.program pc))
          j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,r,a,start,count,finish) := prefixSite then
        let steps := PrefixHash.program.length
        if steps > n then throw "prefix hash crosses a plan boundary"
        let _ :: _ :: base :: ts := s.tags | throw "missing prefix operands"
        let some idx := baseOf s.mem base | throw "unknown prefix address"
        let some (lo,_) := regionAt idx s.mem 0 | throw "unknown prefix region"
        let t := { s with pc := finish, tags := .is r :: ts }
        let test := fun x y => PrefixHash.check j.μ v.c r a start x y lo s t
        unless test count idx do throw (atSite s!"invalid prefix hash; state: {state s}" (pc := s.pc))
        let i ← fresh
        let nn ← addState t
        let claim := fun x y => s!"PrefixHash.check μ {v.name} {r} {a} {start} {x} {y} {lo} {name} {nn}"
        addCheck s!"prefixHash{i}" (claim count idx)
        addMutant "prefixCount" "wrong prefix length" (fun _ => claim (count+1) idx)
          (fun _ => test (count+1) idx)
        addMutant "prefixBase" "wrong prefix buffer" (fun _ => claim count (idx+1))
          (fun _ => test count (idx+1))
        return ← walk j v facts fuel (n-steps) w.tail l.tail t nn s!"h{i}"
          (pre ++ s!"PrefixHash.run_to {v.ok} {qT} prefixHash{i} {h} fun _ h{i} =>\n  ")
      let windowSite := if v.hasWindows then
        pluginCut windowSite? j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,z) := windowSite then
        let steps := (if z.clamp then WindowHash.program else WindowHash.direct).length
        if steps > n then throw "window hash crosses a plan boundary"
        let (t,nn,hn,term) ← windowStep j v facts s name h z
        return ← walk j v facts fuel (n-steps) w.tail l.tail t nn hn (pre ++ term)
      -- A branchless choice has only one graph witness, for the final
      -- ADD. Keep its transient words local to the straight-line proof.
      let sel := if v.nodes.any (· matches .ite ..) then
        pluginCut (fun c pc w => do
          let some (.iszero,_) := c.instr pc | none
          let r :: _ := w | none
          let some (.ite ..) := c.node r | none
          return r) j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,r) := sel then
        let some (steps,t) := Select.run j.μ v.c s r | throw (trialError "GenArr" "Select.run" "unsupported selection for this node" r s.pc)
        if steps > n then throw (trialError "GenArr" "Select.run" "selection crosses a plan boundary" r s.pc)
        let i ← fresh
        let nn ← addState t
        let claim := fun x d => s!"decide (Select.run μ {v.name} {name} {x} = some ({d}, {nn}))"
        addCheck s!"select{i}" (claim r steps)
        addMutant "selection" "another choice node" (fun _ => claim (r+1) steps)
          (fun _ => Select.run j.μ v.c s (r+1) == some (steps,t))
        addMutant "selectionLength" "missing final sum" (fun _ => claim r (steps-1))
          (fun _ => Select.run j.μ v.c s r == some (steps-1,t))
        return ← walk j v facts fuel (n-steps) w.tail l.tail t nn s!"h{i}"
          (pre ++ s!"Select.run_to {v.ok} {qT} select{i} {h} fun _ h{i} =>\n  ")
      let opening := if j.heap then
        pluginCut (fun c pc _ => do
          if let some endPc := Rom.trace c WordCopy.reserveCode pc then return (endPc,none)
          let some (.push entry,3) := c.instr (pc+14) | none
          guard (WordCopy.fillCheck c pc entry (pc+21))
          return (pc+21,some entry)) j.μ v.c
          ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,finish,seed) := opening then
        let q := if seed.isSome then 1 else 0
        let steps := if seed.isSome then 15 else WordCopy.reserveCode.length
        if n < steps then throw "reserve spans two plan blocks"
        let i ← fresh
        let mut targets : List (Nat × Tag) := []
        if let some (Tag.entry r _) := s.tags[q+1]? then targets := [(q+1,Tag.addr (r+1))]
        let cnt := s.mem.foldl (fun a w => match w.place with
          | .region r _ => max a ((r+1)/2)
          | _ => a) 0
        let anews := heapLengths v.nodes
        if v.localHeap then
          let pending := (pendingAllocations v s).map Prod.snd
          if let some x := pending.find? (fun x => lengthSlot j.μ v.c (.is x) (s.tags.getD q .any)) then
            let t := {s with tags := s.tags.set q (.is x)}
            let (nt,ht) ← lengthView j v s t name h
            if s != t then
              return ← walk j v facts fuel n w l t nt ht pre
          if let some (.len old) := s.tags[q]? then
            for x in pending ++ anews do
              let some (.alen a) := v.c.node x | continue
              unless a < x && (pending.contains x || a < old) && a != old && ((rebind? v s old a).isSome || (history? v old a).isSome) do continue
              let t := {s with tags := s.tags.set q (.len a)}
              let (nt,ht) ← rebindLength v s t name h old a
              return ← walk j v facts fuel n w l t nt ht pre
        else if let some x := anews[cnt]? then targets := (q,Tag.is x) :: targets
        let (s,name,h) ← payloadView j v s name h targets
        let (r,x,cursor,t) ← lift (heapOpening j v s finish seed (← get).reserves)
        modify fun w => { w with reserves := (v.id,r,s.pc) :: w.reserves }
        let nn ← addState t
        let suffix := (seed.map fun e => s!" (some {e})").getD ""
        let claim := fun idx out => s!"WordCopy.openOk μ {v.name} {cursor} {j.lo} {r} {idx} {name} {out}{suffix}"
        addCheck s!"open{i}" (claim x nn)
        mutate "heapPayload" t (fun u => WordCopy.openOk j.μ v.c cursor j.lo r x s u seed)
          (fun u => claim x u)
        addMutant "heapLength" "another length for a reserved payload" (fun _ => claim (x+1) nn)
          (fun _ => WordCopy.openOk j.μ v.c cursor j.lo r (x+1) s t seed)
        if let some e := seed then
          addMutant "seedCopy" "wrong fill routine"
            (fun _ => s!"WordCopy.fillCheck {v.name} {s.pc} {e+1} {finish}")
            (fun _ => WordCopy.fillCheck v.c s.pc (e+1) finish)
          addMutant "seedValue" "unproved replication value"
            (fun _ => s!"WordCopy.openOk μ {v.name} {cursor} {j.lo} {r} {x} {stateText {s with tags := s.tags.set 0 .any}} {nn}{suffix}")
            (fun _ => WordCopy.openOk j.μ v.c cursor j.lo r x {s with tags := s.tags.set 0 .any} t seed)
        let small ← heapSmall j v facts s name h x
        let term ← if v.localHeap then do
          unless WordCopy.prefixOk cursor j.lo s do throw (atSite "dangling heap pointer" (pc := s.pc))
          let prefixClaim := fun d => s!"WordCopy.prefixOk {d} {j.lo} {name}"
          addCheck s!"prefix{i}" (prefixClaim cursor)
          addMutant "liveTail" "discard the preceding region"
            (fun _ => prefixClaim (cursor-1)) (fun _ => WordCopy.prefixOk (cursor-1) j.lo s)
          pure s!"WordCopy.open_local{v.layoutArg h} {v.ok} {qT} open{i} code_short (of_decide_eq_true rfl) rfl (fun _ => rfl) prefix{i} {small} {h} fun _ h{i} =>\n  "
        else pure s!"WordCopy.open_checked{v.layoutArg h} {v.ok} {qT} open{i} code_short (of_decide_eq_true rfl) rfl (fun _ => rfl) rfl (cap{cursor/2} cd) {small} {h} fun _ h{i} =>\n  "
        return ← walk j v facts fuel (n-steps) w l t nn s!"h{i}" (pre ++ term)
      let clone := if v.nodes.any (· matches .aite ..) then
        pluginCut copySite? j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,r,_) := clone then
        if let (.size x :: ts,some (.aite _ a _)) := (s.tags,v.c.node r) then
          if !sameLen v.c x a then
            let t := {s with tags := .size a :: ts}
            if lengthSlot j.μ v.c (.size a) (.size x) then
              let (nn,hn) ← lengthView j v s t name h
              return ← walk j v facts fuel n w l t nn hn pre
            if (rebind? v s x a).isSome then
              let (nn,hn) ← rebindLength v s t name h x a
              return ← walk j v facts fuel n w l t nn hn pre
            if let some (.anew len _) := v.c.node x then
              if let some (.alen b) := v.c.node len then
                if x != b && lengthSlot j.μ v.c (.size b) (.size x) && (rebind? v s b a).isSome then
                  let u := {s with tags := .size b :: ts}
                  let (nn,hn) ← lengthView j v s u name h
                  return ← walk j v facts fuel n w l u nn hn pre
      if let some (0,r,some entry) := clone then
        if n < 4 then throw (atSite "shared transfer straddles boundary" (pc := s.pc))
        let some t := WordCopy.linkedSnapshot entry v.c r s
          | throw (atSite s!"invalid shared snapshot; state: {stateText s}" (node := r) (pc := s.pc))
        let i ← fresh
        let nn ← addState t
        let claim := fun pc x => s!"decide (WordCopy.linkedSnapshot {pc} {v.name} {x} {name} = some {nn})"
        addCheck s!"copy{i}" (claim entry r)
        addMutant "transferEntry" "a jump into the routine's interior" (fun _ => claim (entry+1) r)
          (fun _ => WordCopy.linkedSnapshot (entry+1) v.c r s == some t)
        addMutant "transferArray" "another source graph node" (fun _ => claim entry (r+1))
          (fun _ => WordCopy.linkedSnapshot entry v.c (r+1) s == some t)
        return ← walk j v facts fuel (n-4) w.tail l.tail t nn s!"h{i}"
          (pre ++ s!"WordCopy.linkedSnapshot_to {v.ok} {qT} (of_decide_eq_true copy{i}) {h} fun _ h{i} =>\n  ")
      if let some (0,r,none) := clone then
        let some t := Snapshot.bulkRun v.c r s | throw (atSite s!"invalid snapshot; state: {stateText s}" (node := r) (pc := s.pc))
        if n < 3 then throw (atSite s!"snapshot needs 3 instructions, only {n} remain" (pc := s.pc))
        let i ← fresh
        let nn ← addState t
        let claim := fun x y z => s!"decide (Snapshot.bulkRun {v.name} {x} {y} = some {z})"
        addCheck s!"clone{i}" (claim r name nn)
        mutate "snapshotSource" s (fun u => Snapshot.bulkRun v.c r u == some t)
          (fun u => claim r u nn)
        mutate "snapshotResult" t (fun u => Snapshot.bulkRun v.c r s == some u)
          (fun u => claim r name u)
        addMutant "snapshotArray" "an unrelated array version" (fun _ => claim (r+1) name nn)
          (fun _ => Snapshot.bulkRun v.c (r+1) s == some t)
        let some (.aite p a _) := v.c.node r | throw "missing snapshot choice"
        let changed := { v.c with graph := Gen.set 64 v.c.graph p (.num 0) }
        let changedText := "({ " ++ s!"{v.name} with graph := Gen.set 64 {v.name}.graph {p} (.num 0)" ++ " })"
        addMutant "copyChoice" "a false condition selecting the blank destination"
          (fun _ => s!"(Snapshot.bulkRun {changedText} {r} {name}).isSome")
          (fun _ => (Snapshot.bulkRun changed r s).isSome)
        addMutant "copyRoot" "a different root hidden by a false choice"
          (fun _ => s!"sameLen {changedText} {r} {a}") (fun _ => sameLen changed r a)
        for (rule,off,bad) in ([("copyOrder",0,.swap 2), ("copyDestination",1,.dup 2),
            ("copyOpcode",2,.cdcopy)] : List (String × Nat × Instr)) do
          let pc := s.pc + off
          let some (_,d) := v.c.instr pc | throw rule
          let ctx := "({ " ++ s!"{v.name} with table := Gen.set 64 {v.name}.table {pc} ({instr bad}, {d})" ++ " })"
          addMutant rule s!"wrong instruction at {pc}" (fun _ => s!"Snapshot.bulkCheck {ctx} {s.pc}")
            (fun _ => Snapshot.bulkCheck { v.c with table := Gen.set 64 v.c.table pc (bad,d) } s.pc)
        let overlap := { s with tags := s.tags.set 2 (s.tags.getD 1 .any) }
        addMutant "copyOverlap" "the source region as its own destination"
          (fun _ => claim r (stateText overlap) nn)
          (fun _ => Snapshot.bulkRun v.c r overlap == some t)
        return ← walk j v facts fuel (n-3) w.tail l.tail t nn s!"h{i}"
          (pre ++ s!"Snapshot.bulk_to {v.ok} {qT} (of_decide_eq_true clone{i}) {h} fun _ h{i} =>\n  ")
      let call := if v.nodes.any (· matches .pre ..) then
        pluginCut preSite? j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,z) := call then
        let (u,nn,hn,term) ← callStep j v s name h z
        if let some (_,outs,steps) := z.wide then
          if steps > n then throw "a wide call straddles a plan boundary"
          let count := outs.length + 1
          return ← walk j v facts fuel (n - steps) (w.drop count) (l.drop count) u nn hn (pre ++ term)
        let steps := (if z.memory then PureCall.direct z.addr else PureCall.program z.addr z.data z.clear z.xs.length).length
        if steps > n then throw "a precompile straddles a plan boundary"
        return ← walk j v facts fuel (n - steps) (w.drop 2) (l.drop 2) u nn hn (pre ++ term)
      let win := if v.nodes.any isSlice then pluginCut window? j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,z) := win then
        let q := if z.pref.isSome then 2 else 1
        let (s,name,h) ← if !j.heap && v.body.isNone && (s.tags[q]? matches some (Tag.entry _ _))
          then capacityCursor j v s name h (some q)
          else pure (s,name,h)
        let (u,nn,hn,term) ← sliceStep j v facts s name h z
        let steps := if z.pref.isSome then Slice.tagged.length else Slice.bare.length
        if steps > n then throw "a calldata hash straddles a plan boundary"
        return ← walk j v facts fuel (n - steps) w.tail l.tail u nn hn (pre ++ term)
      let site := if v.hasTables then pluginCut (site? (j.rom.map Prod.fst)) j.μ v.c ((j.givens v facts.pairs).map (·.1)) (min n 400) 0 s w else none
      if let some (0,z) := site then
        let (u,nn,hn,term) ← romStep j v facts s name h z
        return ← walk j v facts fuel (n - (Rom.program (j.rom.map Prod.fst) z.t z.d z.guarded).length) w.tail l.tail u nn hn (pre ++ term)
      let limit := min ((site.map (·.1)).getD (min n 400)) ((win.map (·.1)).getD 400)
      let limit := min limit ((call.map (·.1)).getD limit)
      let limit := min limit ((clone.map (·.1)).getD limit)
      let limit := min limit ((joinSite.map (·.1)).getD limit)
      let limit := min limit ((prefixSite.map (·.1)).getD limit)
      let limit := min limit ((windowSite.map (·.1)).getD limit)
      let limit := min limit ((forwarded.map (·.1)).getD limit)
      let limit := min limit ((sel.map (·.1)).getD limit)
      let limit := min limit ((opening.map (·.1)).getD limit)
      let lens := if v.allocation.isSome || !v.prior.isEmpty || v.nodes.any (· matches .alen _ | .anew ..) then
        lengthCut v j.μ v.c ((j.givens v facts.pairs).map (·.1)) limit 0 s w else none
      if let some (0,t) := lens then
        let changed := (s.tags.zip t.tags).findSome? fun (p,q) => do
          let (.len x,.len y) := (p,q) | none
          guard (x != y && ((rebind? v s x y).isSome || (history? v x y).isSome || (equalOwners? v s x y).isSome))
          return (x,y)
        let (nn,hn) ← match changed with
          | some (x,y) => rebindLength v s t name h x y
          | none => do
            if !j.heap || (sharedGuard? v.c s t).isSome || lengthViewOk j.μ v.c s t || WordCopy.entryOk v.c s t || WordCopy.allocationView v.c s t then
              lengthView j v s t name h
            else
              let targets := (indexed t.tags).filterMap fun (a,q) =>
                if s.tags[q]? != some a then some (q,a) else none
              let (result,nn,hn) ← payloadView j v s name h targets
              unless result == t do throw (atSite "unproved capacity view" (pc := s.pc))
              pure (nn,hn)
        return ← walk j v facts fuel n w l t nn hn pre
      let limit := (lens.map (·.1)).getD limit
      let cut := if l.contains "the index a test of an index is of" || l.contains "the index an offset is 32 times" || l.contains "the array a size in bytes is of" then
        offsetCut j j.μ v.c ((j.givens v facts.pairs).map (·.1)) l w.length limit 0 s w else none
      if cut == some 0 then
        if l.head? == some "the index a test of an index is of" then
          let x :: a :: ws := w | throw "missing comparison witness"
          let some t := literalGuard j.μ v.c s x a | throw "invalid literal comparison"
          let i ← fresh
          let nn ← addState t
          let claim := fun r => s!"decide (literalGuard μ {v.name} {name} {x} {r} = some {nn})"
          addCheck s!"lt{i}" (claim a)
          addMutant "literalGuard" "a comparison against another region's length"
            (fun _ => claim (a+1)) (fun _ => literalGuard j.μ v.c s x (a+1) == some t)
          return ← walk j v facts fuel (n-1) ws (l.drop 2) t nn s!"h{i}"
            (pre ++ s!"literalGuard_to {v.ok} {qT} lt{i} {h} fun _ h{i} =>\n  ")
        let x :: ws := w | throw "missing stride witness"
        let some next := nextOff v.c x s | throw "invalid stride"
        let i ← fresh
        let nn ← addState next
        addCheck s!"stride{i}" s!"decide (nextOff {v.name} {x} {name} = some {nn})"
        addMutant "nextOff" "a byte stride for another index"
          (fun _ => s!"decide (nextOff {v.name} {x+1} {name} = some {nn})")
          (fun _ => decide (nextOff v.c (x+1) s = some next))
        return ← walk j v facts fuel (n-1) ws l.tail next nn s!"h{i}"
          (pre ++ s!"nextOff_to {v.ok} {qT} stride{i} {h} fun _ h{i} =>\n  ")
      let m := cut.getD limit
      -- A piece the rules before refuse is run given what the facts
      -- say is inside, and then given only what it needs of that.
      let (given, (s', w')) ← match run j.μ v.c m s w with
        | .ok r => pure (([] : List ((Nat × Nat) × Cert)), r)
        | .error why => do
          let cands := j.givens v facts.pairs
          if cands.isEmpty then throw (trialError "GenArr" "run" why w.head? s.pc)
          let r ← lift ((runF j.μ v.c (cands.map (·.1)) m s w).mapError
            (fun why => trialError "GenArr" "runF" why w.head? s.pc))
          let needed := cands.foldl (fun (F : List ((Nat × Nat) × Cert)) p =>
            let F' := F.filter (·.1 != p.1)
            match runF j.μ v.c (F'.map (·.1)) m s w with
            | .ok r' => if r'.1 == r.1 then F' else F
            | .error _ => F) cands
          pure (needed, r)
      let i ← fresh
      let name' ← addState s'
      let used := w.take (w.length - w'.length)
      let (sn,nn,hn,wn) ← match cut, w', s'.tags with
        | some _, x :: rest, .lit d :: ts => do
          -- A stride cut stops *before* ADD. The literal is still its
          -- displacement and the next segment consumes the witness.
          if l[w.length - w'.length]? == some "the index a test of an index is of" || (nextOff v.c x s').isSome then
            pure (s',name',s!"h{i}",w')
          else if l[w.length - w'.length]? == some "the array a size in bytes is of" then
            let some a := literalLength j.μ v.c (d/32) x | throw "invalid literal size"
            let lit := { s' with tags := .size a :: ts }
            let nn ← addState lit
            addCheck s!"size{i}" s!"literalSizeOk μ {v.name} {a} {name'} {nn}"
            addMutant "literalSizeOk" "a literal size for another array"
              (fun _ => s!"literalSizeOk μ {v.name} {a+1} {name'} {nn}")
              (fun _ => literalSizeOk j.μ v.c (a+1) s' lit)
            let next := { s' with tags := .size x :: ts }
            let (nameL,hL) ← lengthView j v lit next nn s!"(literalSize_ok {v.ok} size{i} h{i})"
            pure (next,nameL,hL,rest)
          else if let some (r,base) := directEntry j v.c x d s'.pc then
            let next := { s' with tags := .entry r x :: ts }
            let nn ← addState next
            let claim := fun b => s!"litEntryOk {v.name} {r} {b} {x} {name'} {nn}"
            addCheck s!"entry{i}" (claim base)
            addMutant "litEntryOk" "a different region base"
              (fun _ => claim (base+32)) (fun _ => litEntryOk v.c r (base+32) x s' next)
            pure (next,nn,s!"(litEntry_ok {v.ok} entry{i} h{i} (fixedBase{r} cd))",rest)
          else
            let next := { s' with tags := .off x :: ts }
            let nn ← addState next
            addCheck s!"offset{i}" s!"literalOffOk {v.name} {x} {name'} {nn}"
            addMutant "literalOffOk" "a literal offset for a different index"
              (fun _ => s!"literalOffOk {v.name} {x+1} {name'} {nn}")
              (fun _ => literalOffOk v.c (x+1) s' next)
            pure (next,nn,s!"(literalOff_ok {v.ok} offset{i} h{i})",rest)
        | _, _, _ => pure (s',name',s!"h{i}",w')
      if given.isEmpty then
        addTook (rulesIn j.μ v.c m s w)
        copyMutants j.μ v m s w
        addCheck s!"seg{i}" s!"asegOk μ {v.name} {m} {name} {name'} {← addWitness used}"
        -- A zeroing write is observable at the next turn even if this
        -- turn has no more loads. Try retaining its pre-store image.
        for (g,q) in indexed s'.mem do
          let .arr x := g.tag | continue
          let some (.aset a _ z) := v.c.node x | continue
          unless v.c.node z == some (.num 0) do continue
          let stale := { s' with mem := s'.mem.set q { g with tag := .arr a } }
          addMutant "clearStore" "a buffer before the clearing store"
            (fun _ => s!"asegOk μ {v.name} {m} {name} {stateText stale} {numbers used}")
            (fun _ => asegOk j.μ v.c m s stale used)
        mutateWitness "asegOk" used l (fun u => asegOk j.μ v.c m s s' u) fun u => s!"asegOk μ {v.name} {m} {name} {name'} {u}"
        mutate "asegOk" s' (fun t => asegOk j.μ v.c m s t used) fun t => s!"asegOk μ {v.name} {m} {name} {t} {numbers used}"
        walk j v facts fuel (n - m) wn (l.drop (w.length - wn.length)) sn nn hn (pre ++ s!"aseg_to {v.ok} {qT} seg{i} {h} fun _ h{i} =>\n  ")
      else
        let F := given.map (·.1)
        let (whys, uses) ← lift (mergeCerts (v.nodes.length + 1) v.bounds (given.map (·.2)))
        let K := facts.pairs
        unless withinOk v.c K v.ctr v.bounds whys F uses do
          throw (trialError "GenArr" "withinOk" s!"the accesses with no test of the piece are not owed together: {pairsText F}" none s.pc)
        addTook (rulesInF j.μ v.c F m s w)
        addCheck s!"seg{i}" s!"fsegOk μ {v.name} {pairsText F} {m} {name} {name'} {← addWitness used}"
        addCheck s!"given{i}"
          s!"withinOk {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} {pairsText F} {usesList uses}"
        mutateWitness "fsegOk" used l (fun u => fsegOk j.μ v.c F m s s' u) fun u =>
          s!"fsegOk μ {v.name} {pairsText F} {m} {name} {name'} {u}"
        mutate "fsegOk" s' (fun t => fsegOk j.μ v.c F m s t used) fun t =>
          s!"fsegOk μ {v.name} {pairsText F} {m} {name} {t} {numbers used}"
        addMutant "fsegOk" "an entry read or written with no test and nothing given of its index"
          (fun _ => s!"fsegOk μ {v.name} {pairsText (F.drop 1)} {m} {name} {name'} {numbers used}")
          (fun _ => fsegOk j.μ v.c (F.drop 1) m s s' used)
        let F' := match F with
          | (x, a) :: rest => (x + 1, a) :: rest
          | [] => []
        addMutant "fsegOk" "an entry read or written with no test, another index given as inside"
          (fun _ => s!"fsegOk μ {v.name} {pairsText F'} {m} {name} {name'} {numbers used}")
          (fun _ => fsegOk j.μ v.c F' m s s' used)
        let within (K : List (Nat × Bool)) (ctr : Option Nat) (whys : List Why) (F : List (Nat × Nat))
            (uses : List (List (Nat × Nat))) : String :=
          s!"withinOk {v.name} {list (K.map fun (x, b) => s!"({x}, {boolText b})")} {optText ctr} {v.bname} {whysText whys} {pairsText F} {usesList uses}"
        for (why, at_) in indexed whys do
          if let .strict i _ := why then
            let lost := whys.set at_ (.strict i [])
            addMutant "strict" "inequality from disequality without an ordering"
              (fun _ => within K v.ctr lost F uses) (fun _ => withinOk v.c K v.ctr v.bounds lost F uses)
        if let some u := noUses uses then
          addMutant "withinOk" "an index below a length, owed from nothing"
            (fun _ => within K v.ctr whys F u) (fun _ => withinOk v.c K v.ctr v.bounds whys F u)
        addMutant "withinOk" "an index below a length, a bound it is owed from left out"
          (fun _ => within K v.ctr whys.dropLast F uses) (fun _ => withinOk v.c K v.ctr v.bounds whys.dropLast F uses)
        addMutant "withinOk" "the index after one that is below a length"
          (fun _ => within K v.ctr whys F' uses) (fun _ => withinOk v.c K v.ctr v.bounds whys F' uses)
        addMutant "withinOk" "an index below a length by the turns left, outside a turn"
          (fun _ => within K none whys F uses) (fun _ => withinOk v.c K none v.bounds whys F uses)
        addMutant "withinOk" "an index below a length by a test the path did not pass"
          (fun _ => within [] v.ctr whys F uses) (fun _ => withinOk v.c [] v.ctr v.bounds whys F uses)
        walk j v facts fuel (n - m) wn (l.drop (w.length - wn.length)) sn nn hn
          (pre ++ s!"fseg_to {v.ok} {qT} seg{i} {v.withinProof facts i h} {h} fun _ h{i} =>\n  ")

def Job.walk (j : Job) (v : View) (facts : Facts) (n : Nat) (wit : List Nat) (s : CState) (name h : String) :
    GenM (CState × String × String × List Nat × String) := do
  GenArr.walk j v facts (2*n + 1) n (← lift (j.witness v wit)) (← lift (j.labels v wit)) s name h ""

/-- The mutants of a branch on a node. -/
def forkMutants (j : Job) (v : View) (atJ : CState) (nameJ : String) (cond : Nat) (sT sE : CState)
    (nameT nameE : String) : GenM Unit := do
  mutate "aforkValOk" sT (fun t => aforkValOk j.μ v.c 0 atJ cond t sE []) fun t =>
    s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {t} {nameE} []"
  addMutant "aforkValOk" "a branch said to be on another node"
    (fun _ => s!"aforkValOk μ {v.name} 0 {nameJ} {cond + 1} {nameT} {nameE} []")
    (fun _ => aforkValOk j.μ v.c 0 atJ (cond + 1) sT sE [])
  addMutant "aforkValOk" "the two sides of a branch exchanged"
    (fun _ => s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {nameE} {nameT} []")
    (fun _ => aforkValOk j.μ v.c 0 atJ cond sE sT [])

/-- Source order for both ordinary and shortened conditional jumps. -/
def branchProof (j : Job) (v : View) (atJ : CState) (nameJ : String) (cond i : Nat) :
    GenM (CState × CState × String × String × String) := do
  let full := cforkVal j.μ v.c cond atJ
  let some (sT,sE) := full <|> shortJump j.μ v.c cond atJ
    | throw (trialError "GenArr" "branchProof" s!"no branch on this node; state: {state atJ}" cond atJ.pc)
  let nameT ← addState sT
  let nameE ← addState sE
  if full.isSome then
    addCheck s!"fork{i}" s!"aforkValOk μ {v.name} 0 {nameJ} {cond} {nameT} {nameE} []"
    forkMutants j v atJ nameJ cond sT sE nameT nameE
    return (sT,sE,nameT,nameE,"aforkVal_to")
  let check (a b : String) := s!"decide (shortJump μ {v.name} {cond} {nameJ} = some ({a},{b}))"
  addCheck s!"fork{i}" (check nameT nameE)
  addMutant "shortJump" "the two sides of a shortened branch exchanged"
    (fun _ => check nameE nameT) (fun _ => decide (shortJump j.μ v.c cond atJ = some (sE,sT)))
  return (sT,sE,nameT,nameE,"shortJump_to")

/-- The regions a state remembers: each with where region 0 starts and
    what it holds. -/
def regions (mem : List Seg) : List (Nat × Nat × Tag) :=
  let js := mem.foldl (fun (acc : List Nat) w =>
    match w.place with
    | .region r _ => if acc.contains r then acc else acc ++ [r]
    | _ => acc) []
  js.filterMap fun r => (regionAt r mem 0).map fun (lo, t) => (r, lo, t)

/-- Memory in another view: each region, holding the array `arr` names
    for the one it held, or nothing that is said; the bytes below the
    regions, of which nothing is said; and word 0, the literal 0. -/
def viewMemAt (lo : Nat) (mem : List Seg) (arr : Nat → Nat → Option Nat) (frame : RegionFrame := .same) : List Seg :=
  (regions mem).map (fun (r, l, t) =>
    let held : Tag := match t with
      | .arr b => (match arr r b with
        | some a => .arr a
        | none => match frame with
          | .enter => .kept (2*b)
          | _ => .lit 0)
      | .kept i => match frame with
        | .same => .kept i
        | .enter => .kept (2*i+1)
        | .leave => if i % 2 = 0 then .arr (i/2) else .kept (i/2)
      | _ => .lit 0
    (⟨.region r l, 0, held, 0⟩ : Seg)) ++
  (if lo > 32 then [(⟨.gone 32, lo - 32, .lit 0, 0⟩ : Seg)] else []) ++
  [if lookupWord mem 0 == some (.lit 0) then Seg.word 0 (.lit 0) else ⟨.gone 0, 32, .lit 0, 0⟩] ++
  (if mem.contains Slice.reserve then [Slice.reserve] else [])

def viewMem (lo : Nat) (mem : List Seg) (arr : Nat → Option Nat) : List Seg :=
  viewMemAt lo mem fun _ => arr

/-- An invariant length can live in a spill slot across a chain of loops.
    Use the same evidence as for a stack operand, and check the entire
    new memory view before borrowing it in the next turn. -/
def parkedLengths (j : Job) (v : View) (init loans : List Nat) (s : CState) (name h : String) :
    GenM (CState × String × String) := do
  if !j.heap || v.prior.isEmpty then return (s,name,h)
  let mut step := (s,name,h)
  for seg in j.parked s.mem (fun _ a => some a) do
    let .lit off := seg.place | continue
    let .len x := seg.tag | continue
    if !j.inParkingWindow v.depth off then continue
    if loans.contains x || init.contains x then continue
    let choices := loans ++ init
    let (a,na,ha) := step
    let some y := choices.find? fun y => y != x && (rebind? v a x y).isSome | continue
    let parked := j.parked a.mem fun p t => some (if p == off && t == .len x then .len y else t)
    let t := { a with mem := j.poolWords a.mem ++ parked ++ viewMem j.lo a.mem some }
    let some (r,before,_,_) := rebind? v a x y | continue
    unless WordCopy.rebindOk v.c r x y before a t do continue
    let (nt,ht) ← rebindLength v a t na ha x y
    step := (t,nt,ht)
  return step

/-- Memory where a path of a turn ends, read as what the turn leaves: a
    region that holds an array the path's facts make the one the turn
    leaves of the component `head` holds there is said to hold that
    (`areadOk`). Nothing where no region is read anew. -/
def turnMem (j : Job) (c : Ctx) (anext : List Nat) (K : List (Nat × Bool)) (fuel : Nat)
    (head mem : List Seg) : Option (List Seg) :=
  let heads := regions head
  let want (r b : Nat) : Nat :=
    match heads.find? (·.1 == r) with
    | some (_, _, .arr a) =>
      (match c.node a with
        | some (.avar i) =>
          (match nth? anext i with
            | some o => if aunder c K fuel b == aunder c K fuel o then o else b
            | none => b)
        | _ => b)
    | _ => b
  let anew := (regions mem).any fun (r, _, t) =>
    match t with
    | .arr b => want r b != b
    | _ => false
  -- Rebinding a conditional store must retain the spill window and
  -- constant pool of the enclosing frame. areadOk rechecks every slot.
  let frame := j.poolWords mem ++ j.parked mem (fun _ t => some t)
  if anew then some (frame ++ viewMemAt j.lo mem fun r b => some (want r b)) else none

/-- A slot under a loop's or a function's own, at place `q`. -/
def underTag (q : Nat) : Tag → Tag
  | .lit c => .lit c
  | .word o => .word o
  | .addr r => .addr r
  | _ => .kept q

/-- The slot of a body's parameter `f`, counted as the optimizer does:
    the words, where each array starts, how long each is, then optional scratch. -/
def paramTag (B : Body) (words arrays : Nat) (mem : List Seg) (q f : Nat) (t : Tag) : Except String Tag :=
  if f == words + 2 * arrays || f == words + 2 * arrays + 1 then
    match t with
    | .addr _ | .lit _ => pure t
    | _ => throw s!"slot {q} is to hold the scratch address, and holds {tag t}"
  else if f < words then
    pure (match B.nodes.findIdx? (· == .wvar f) with
      | some i => .is i
      | none => .kept q)
  else if f < words + arrays then
    match baseOf mem t with
    | some r => pure (.addr r)
    | none => throw s!"slot {q} is to hold where an array starts, and holds {tag t}"
  else
    pure (match B.nodes.findIdx? (· == .avar (f - words - arrays)) with
      | some i => .len i
      | none => .kept q)

/-- A loop can forward an array while its length stays on the stack
    under an earlier name. Match each argument base to its live region.
    The return address precedes the words, bases, and length slots.
    payloadView proves each change before aenterOk checks the call. -/
def callLengths (μ : Nat) (c : Ctx) (s : CState) (calls : List (List Nat × List Nat)) :
    List (Nat × Nat) :=
  match calls.head? with
  | none => []
  | some (args,aargs) => (List.range aargs.length).filterMap fun i => do
    let base := 1 + args.length + i
    let r ← baseOf s.mem (← s.tags[base]?)
    let (_, .arr y) ← regionAt r s.mem 0 | none
    let q := base + aargs.length
    let .len x ← s.tags[q]? | none
    guard (!lenIs μ c (.len x) y && calls.any (fun site => site.2[i]? == some y))
    return (q,y)

/-- A loop inside a frame may forward an array without returning its
    length again. The stack still names the pre-loop array. Recover the
    result name while both capacity observations are in the callee view. -/
def resultLengths (v : View) (s : CState) (results : Nat) (outputs : List Nat) :
    List (Nat × Tag) :=
  (indexed (s.tags.take results)).filterMap fun (t,q) => do
    let .len x := t | none
    guard (!outputs.any (sameLen v.c x))
    let y ← outputs.find? fun y => (rebind? v s x y).isSome
    return (q, .len y)

/-- The array node of a body that starts as array node `b` around it. -/
def arrIn (B : Body) (ainit : List Nat) (b : Nat) : Option Nat :=
  (ainit.findIdx? (· == b)).bind fun i => B.nodes.findIdx? (· == .avar i)

/-- Where the pieces of a plan that end a turn, a function or a side of
    a branch go on: each from the facts, the state, its name and the term
    that it holds. -/
structure Ends where
  refuse : Option (String → GenM String) := none
  turn : Option Leaving := none
  back : Option (View → Facts → CState → String → String → GenM String) := none
  out : Option (View → Facts → CState → String → String → GenM String) := none
  ret : Option (View → Facts → CState → String → String → GenM String) := none
  join : Option (View → Facts → CState → String → String → GenM String) := none
  /-- In a turn: the next turn's bounds where the facts settle the side
      they are shown on, as the `have` that states them and its name. -/
  round : Option (View → Facts → GenM (Option (String × String))) := none

/-- Whether a node before `r` makes an array of array `t`: a store, a
    choice, or a loop or a call that takes it. -/
def laterOf (nodes : List Node) (t r : Nat) : Bool :=
  (indexed nodes).any fun (n, x) => t < x && x < r && (match n with
    | .aset a _ _ => a == t
    | .acopy a _ => a == t && (nodes.take r).any (fun n => match n with
      | .loop _ _ _ init _ => init.contains x
      | _ => false)
    | .aite _ a b => a == t || b == t
    | .loop _ _ _ ainit _ => ainit.contains t
    | .call _ _ aargs _ => aargs.contains t
    | _ => false)

/-- The regions that can be made new in a state, in order: region `r` is
    the `r`-th `anew` of the kernel, and its length is a literal below
    2^32 or a node the path knows to be below a literal that is at most
    2^32. One is made where the code has come to it: not while a region
    holds an array that the kernel still changes before that `anew`, or
    a loop on the way would leave nothing said of the new one. Returns
    the state, its name, the term that it holds, and the rules. -/
def news (j : Job) (v : View) (facts : Facts) (before : Option (CState × String × String)) : Nat → CState → String → String → String → GenM (CState × String × String × String)
  | 0, s, name, h, pre => pure (s, name, h, pre)
  | fuel + 1, s, name, h, pre => do
    let made := (regions s.mem).length
    let anews := (indexed j.k.nodes).filterMap fun
      | (.anew n _, r) => some (r, n)
      | _ => none
    let some (r, n) := (if j.heap then none else anews[made]?) | do
      if !(j.heap || j.hasSlices || j.passesCursor) || s.mem.contains Slice.reserve then return (s,name,h,pre)
      let u := { s with mem := s.mem ++ [Slice.reserve] }
      unless Slice.sealOk s u do throw "cannot reserve scratch in the current memory view"
      let nu ← addState u
      let i ← fresh
      addCheck s!"reserve{i}" s!"Slice.sealOk {name} {nu}"
      return (u,nu,s!"sealed{i}",pre ++ s!"have sealed{i} := Slice.seal_ok reserve{i} {h};\n  ")
    if !j.k.bodies.isEmpty && !(j.top.c.node n matches some (.alen _)) && !(j.k.nodes.take r).any (fun x => match x with
        | .aite p _ _ => isNum j.top.c p 1
        | _ => false) && (regions s.mem).any fun (_, _, t) => match t with
        | .arr t => laterOf j.k.nodes t r
        | _ => false then
      return (s, name, h, pre)
    let i ← fresh
    let bound : Option (GenM String) := match nodeAt j.k.nodes n with
      | some (.num c) =>
        if c < 2 ^ 32 then some do
          addClaim s!"new{i}n" s!"nodeAt lowNodes {n} = some (.num {hex c})"
          pure s!"(by rw [den_num μ cd (sem cd) ({v.env.term h}) lowNodes new{i}n]; decide)"
        else none
      | _ =>
        facts.findSome? fun (x, nz, fact) =>
          match nodeAt j.k.nodes x with
          | some (.op .lt [a, b]) =>
            let (n', c) := if nz then (a, b) else (b, a)
            (match nodeAt j.k.nodes c with
              | some (.num cap) =>
                if n' == n && (if nz then cap ≤ 2 ^ 32 else cap < 2 ^ 32) && n < x && c < x then some do
                  addClaim s!"new{i}x" s!"nodeAt lowNodes {x} = some (.op .lt [{a}, {b}])"
                  addClaim s!"new{i}c" s!"nodeAt lowNodes {c} = some (.num {hex cap})"
                  let lemma := if nz then "lt_bound" else "le_bound"
                  pure s!"({lemma} new{i}x (by decide) new{i}c (by decide) {fact})"
                else none
              | _ => none)
          | _ => none
    -- A live view of an array whose original capacity was checked.
    let liveBound (n : Nat) (i : String) (s : CState) (name h : String) : Option (GenM String) := do
      let some (.alen a) := j.top.c.node n | none
      guard (a < n)
      for ((_,p),k) in indexed (anews.take made) do
        unless holdsLen j.top.c s.mem k a do continue
        for (x,nz,fact) in facts do
          let some (.op .lt [p',y]) := j.top.c.node x | continue
          let some (.num limit) := j.top.c.node y | continue
          if nz && p == p' && limit ≤ 2^32 && p < x && y < x then
            return do
              addClaim s!"new{i}x" s!"nodeAt lowNodes {x} = some (.op .lt [{p}, {y}])"
              addClaim s!"new{i}c" s!"nodeAt lowNodes {y} = some (.num {hex limit})"
              let claim := fun z => s!"(decide (ctx.node {n} = some (.alen {z}) ∧ {z} < {n}) && holdsLen ctx {name}.mem {k} {z})"
              addCheck s!"inherit{i}" (claim a)
              addMutant "inheritedSize" "length inherited from a different array"
                (fun _ => claim n) (fun _ =>
                  decide (j.top.c.node n = some (.alen n) ∧ n < n) && holdsLen j.top.c s.mem k n)
              return s!"(inheritedSize_ok ctx_ok inherit{i} (cap{k} cd) (lt_bound new{i}x (by decide) new{i}c (by decide) {fact}) {h})"
        return do
            let claim := fun z => s!"(decide (ctx.node {n} = some (.alen {z}) ∧ {z} < {n}) && holdsLen ctx {name}.mem {k} {z})"
            addCheck s!"inherit{i}" (claim a)
            addMutant "inheritedSize" "length inherited from a different array"
              (fun _ => claim n) (fun _ => decide (j.top.c.node n = some (.alen n) ∧ n < n) && holdsLen j.top.c s.mem k n)
            return s!"(liveSize_ok ctx_ok inherit{i} {h})"
      none
    -- zipWith selects one of two live lengths. Both fit independently
    -- of which arm is taken, so no additional runtime guard is needed.
    let bound := bound.orElse fun _ => do
      if let some (.ite t x y) := j.top.c.node n then
        guard (t < n && x < n && y < n)
        -- A loop can rename a still live input. Its earlier state
        -- remains a valid witness for the original length expression.
        let size := fun a label => liveBound a label s name h <|> do
          let (old,oname,oh) ← before
          liveBound a label old oname oh
        let left ← size x s!"{i}l"
        let right ← size y s!"{i}r"
        return do
          addClaim s!"new{i}ite" s!"nodeAt lowNodes {n} = some (.ite {t} {x} {y})"
          return s!"(by rw [den_ite μ cd (sem cd) ({v.env.term h}) lowNodes new{i}ite (by decide) (by decide) (by decide)]; split; exact {← right}; exact {← left})"
      liveBound n (toString i) s name h
    let bound := bound.orElse fun _ => do
      let (atSize,sn,sh) ← match j.top.c.node n with
        | some (.loop ..) => if s.tags.contains (.is n) then before else none
        | _ => some (s,name,h)
      let (k,proof) ← derivedSize (v.env.term sh) facts [] j atSize sn sh (anews.take made |>.map Prod.snd) (n+1) n
      guard (k < 2^32)
      return do
        let hp ← proof
        return s!"(Nat.lt_of_le_of_lt {hp} (by decide +kernel))"
    let some bound := bound | return (s, name, h, pre)
    let hn ← bound
    let s' : CState := ⟨s.pc, s.tags, ⟨.region made j.lo, 0, .arr r, 0⟩ :: s.mem⟩
    unless newOk (j.top).c made j.lo r n s s' do
      throw (atSite s!"region {made} is not new; state: {state s}" (pc := s.pc))
    let name' ← addState s'
    addCheck s!"new{i}" s!"newOk ctx {made} {j.lo} {r} {n} {name} {name'}"
    mutate "newOk" s' (fun t => newOk (j.top).c made j.lo r n s t) fun t => s!"newOk ctx {made} {j.lo} {r} {n} {name} {t}"
    addMutant "newOk" "a region said to be as long as another node says"
      (fun _ => s!"newOk ctx {made} {j.lo} {r} {n + 1} {name} {name'}") (fun _ => newOk (j.top).c made j.lo r (n + 1) s s')
    addMutant "newOk" "a region said to be of another node"
      (fun _ => s!"newOk ctx {made} {j.lo} {r + 1} {n} {name} {name'}") (fun _ => newOk (j.top).c made j.lo (r + 1) n s s')
    news j v facts before fuel s' name' s!"n{i}"
      (pre ++ s!"have n{i} := new_ok{v.layoutArg h} ctx_ok new{i} rfl (fun _ => rfl) (cap{made} cd) {hn} {h};\n  ")

/-- A returned allocation changes the capacity map, but leaves the
    top-level registers unchanged. Relate both layouts to noEnv. -/
def atGoal (j : Job) (v : View) (term : String) : String :=
  match v.env with
  | .root => term
  | .state state | .scratch state =>
    s!"(by unfold goal; rw [outcomeOf_laid μ cd (sem cd) {j.lo} (caps cd), ← outcomeOf_laid μ cd (sem cd) {j.lo} ({v.env.term state}).cap]; exact {term})"

/-- The requirements passed, for the last piece. -/
def asked (j : Job) (v : View) (facts : Facts) : Except String String :=
  j.k.requires.foldrM (fun req rest =>
    match req with
    | .nonzero r _ _ =>
      match facts.find? fun (x, nz, _) => x == r && nz with
      | some (_, _, fact) => .ok s!"(Asked.cons {fact} {rest})"
      | none => .error (atSite "the code returns on a path that has not tested the requirement on this node" (node := r))
    | .ran r =>
      match v.ran.lookup r with
      | some proof => .ok s!"(Asked.ran {proof} {rest})"
      | none => .error (atSite "the code returns before this loop ran" (node := r))
    | .ranIf .. => .error "a conditional loop requirement") "Asked.nil"

/-- The requirement on node `cond` fails with `data`, those before it passed. -/
def refused (j : Job) (v : View) (facts : Facts) (cond : Nat) (data : List Nat) (fails : String)
    (loop := false) (operands : List Nat := []) : Except String String :=
  let rec go : List Req → Except String String
    | [] => .error (atSite "the kernel does not require this node" (node := cond))
    | .nonzero r d args :: rest =>
      if !loop && r == cond && d == data && args == operands then
        if args.isEmpty then .ok s!"(Refused.here {fails})" else .ok s!"(Refused.hereArgs {fails})"
      else
        -- Two guards can share a node but carry different errors. Pass
        -- the earlier occurrence only with evidence that it succeeded.
        match facts.find? fun (x, nz, _) => x == r && nz with
        | some (_, _, fact) => do return s!"(Refused.skip {fact} {← go rest})"
        | none =>
          if !loop && r == cond then .error (atSite "the requirement on this node reverts with other bytes than the code's" (node := cond))
          else .error (atSite "the requirement on this node is tested before one that the kernel asks first" (node := cond))
    | .ran r :: rest =>
      if loop && r == cond then .ok s!"(Refused.failed {fails})"
      else match v.ran.lookup r with
        | some proof => do return s!"(Refused.ran {proof} {← go rest})"
        | none => .error (atSite s!"this {if loop then "loop" else "node"} fails before a loop that the kernel requires first" (node := cond))
    | .ranIf .. :: _ => .error "a conditional loop requirement"
  go j.k.requires

/-- The facts of a path with a test that came out, and with what the test
    is the ISZERO of, the other way (`flip_known`): the optimizer's
    bounds name the node under it. -/
partial def learn (v : View) (facts : Facts) (x : Nat) (nz : Bool) (proof : String) : GenM Facts := do
  -- A repeated test can contradict an earlier branch on an unreachable path.
  -- Keep its latest proof last for turned, with no stale match for knownOf.
  let facts := facts.filter (fun (y, _, _) => y != x) ++ [(x, nz, proof)]
  match v.c.node x with
  | some (.op .iszero [m]) =>
    if flipOk v.c x m && !(facts.any fun (y, _, _) => y == m) then do
      let i ← fresh
      addCheck s!"flip{i}" s!"flipOk {v.name} {x} {m}"
      addMutant "flipOk" "a test said to be the ISZERO of another node"
        (fun _ => s!"flipOk {v.name} {x} {m + 1}") (fun _ => flipOk v.c x (m + 1))
      learn v facts m (!nz) s!"(flip_known {v.ok} flip{i} {proof} rfl)"
    else pure facts
  | _ => pure facts

theorem moveChosen {μ : Nat} {cd : Call} {L : Loops} {e : Env} {g : List Node}
    {r : Nat} {b : Bool} (layout : Env) (h : Chosen (den μ cd L e g r) b)
    (hw : layout.word = e.word) (ha : layout.arr = e.arr) :
    Chosen (den μ cd L layout g r) b := by
  have eq : withRegs layout e = layout := by simp only [withRegs, ← hw, ← ha]
  have p := WordCopy.chosenAt layout h
  rw [eq] at p
  exact p


/-- Transport the caller through each allocation in a callee. Keep the
    extension function so the callee state matches the same sequence of
    extensions on top of its own entry environment. -/
structure Growth {μ : Nat} {cd : Call} {L : Loops} {g : List Node} {s : CState}
    {m : Machine} {e : Env} (_ : AState μ cd L e g s m) (P : Env) (F : Env → Env) : Prop where
  state : AState μ cd L P g s m
  word : P.word = e.word
  arr : P.arr = e.arr
  frame : ∀ args stack, F (fenv e args stack) = fenv P args stack
  saved : P.saved = e.saved

theorem startGrowth {μ : Nat} {cd : Call} {L : Loops} {g : List Node} {s m} {e : Env}
    (h : AState μ cd L e g s m) : Growth h e id :=
  ⟨h,rfl,rfl,fun _ _ => rfl,rfl⟩

theorem grow {μ : Nat} {cd : Call} {L : Loops} {g : List Node} {s m} {e P : Env}
    {h : AState μ cd L e g s m} {F : Env → Env} {j lo size : Nat}
    (pre : WordCopy.prefixOk j lo s = true) (hg : Growth h P F)
    (base : P.base 0 = lo) (adj : ∀ i, P.base (i+1) = P.base i + 32 * P.cap i) :
    Growth h (WordCopy.extend P j lo size) (fun E => WordCopy.extend (F E) j lo size) := by
  refine ⟨WordCopy.extend_ok base adj pre hg.state,hg.word,hg.arr,?_,hg.saved⟩
  intro args stack
  rw [hg.frame]
  rfl


theorem backExtended {μ : Nat} [Modulus μ] {cd : Call} {bs : List Body} {L : Loops}
    {env P : Env} {g : List Node} {cg c : Ctx} (hg : CtxOk g cg) {B : Body}
    (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : let st : St := ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
      L.called f st = .done ⟨B.next.map (den μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes),
        B.anext.map (aden μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after (retained bs 12 f B.nodes []) = true)
    {h0 : AState μ cd L env g before m0} {F : Env → Env} (hgrow : Growth h0 P F)
    (hm : AState μ cd (loopsBelow μ cd bs f)
      (F (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
        (savedWords before m0, capture (aden μ cd L env g) env.saved))) B.nodes last m) :
    AState μ cd L P g after m := by
  have same : P = withRegs P env := by simp only [withRegs, ← hgrow.word, ← hgrow.arr]
  have d : den μ cd L P g = den μ cd L env g := by
    conv => lhs; rw [same]
    exact funext (den_regs μ cd L P env g)
  have a : aden μ cd L P g = aden μ cd L env g := by
    conv => lhs; rw [same]
    exact funext (aden_regs μ cd L P env g)
  refine abackBorrow_at_done (bs := bs) (B := B) hg hc ?_ h hgrow.state ?_
  · rw [d,a]; exact hL
  · rw [d,a,hgrow.saved,← hgrow.frame]; exact hm

/-- Failure, like success, depends only on the registers. -/
theorem failedAt {μ : Nat} {cd : Call} {L : Loops} {e : Env} {g : List Node}
    {r : Nat} {data : List Nat} (layout : Env) (h : Failed μ cd L e g r data) :
    Failed μ cd L (withRegs layout e) g r data := by
  unfold Failed eval
  rw [evalFrom_regs]
  exact h

/-- Process the source prefix in order, including every completed
    inner loop. A failure must be the next unchecked requirement. -/
def orderedTurn (v : View) (fs : Facts) (fuel : Nat) (qs : List Req)
    (failure : Option (List Nat ⊕ (Nat × String)) := none) : GenM String := do
  -- applied_asked and applied_refused describe the entry registers. The
  -- checks may have happened in several different scratch layouts.
  let entry := match v.env with | .scratch st => some st | _ => none
  let atEntry (rule h : String) := match entry with
    | none => h
    | some st => transport rule st h
  let fs := entry.map fs.atState |>.getD fs
  let layout := s!" (env := {v.env.entryTerm})"
  let mut before := []
  for q in qs do
    let pass := failure.isNone
    match q with
    | .ran r =>
      if let some (.inr (x,h)) := failure then
        if r == x then return before.foldl (fun a p => s!"({p} {a})") s!"(Refused.failed {atEntry "GenArr.failedAt" h})"
      let some hr := v.ran.lookup r | throw (atSite "missing earlier nested loop" (node := r))
      before := s!"{if pass then "Asked.ran" else "Refused.ran"} {atEntry "WordCopy.ranAt" hr}" :: before
    | .nonzero r d [] =>
      let n ← fresh
      let ok := knowsOk v.c fs.pairs fuel r true
      unless ok || (failure == some (.inl d) && knowsOk v.c fs.pairs fuel r false) do
        throw (atSite "missing ordered turn test" (node := r))
      addCheck s!"ordered{n}" s!"knowsOk {v.name} {fs.text} {fuel} {r} {boolText ok}"
      let h := s!"(knows_sound{layout} {v.ok} ordered{n} {fs.proof})"
      if !ok then return before.foldl (fun a p => s!"({p} {a})") s!"(Refused.here {h})"
      before := s!"{if pass then "Asked.cons" else "Refused.skip"} {h}" :: before
    | _ => throw (trialError "GenArr" "orderedTurn" "unsupported turn requirement" (expected := true))
  if failure.isSome then throw "failure after all turn requirements passed"
  return before.foldl (fun a p => s!"({p} {a})") "Asked.nil"

/-- Discard scratch from a loop turn or a function call. Check all
    surviving stack and memory tags against the caller's prefix. -/
private def retireSuffix (j : Job) (hd initial : CState) (name proof : String) :
    GenM (CState × String × String) := do
  let mut stateR := (initial,name,proof)
  if j.heap then
    for _ in [0:(liveCursor initial.mem - liveCursor hd.mem)/2] do
      let (s,nm,h) := stateR
      let base := liveCursor s.mem - 2
      let regs := (viewMem j.lo s.mem some).filter fun word =>
        match word.place with
        | .region r _ => r < base
        | _ => true
      let parked := j.parked s.mem fun off t => do
        guard (hd.mem.any (·.place == .lit off))
        return t
      let t := {s with mem := j.poolWords s.mem ++ parked ++ regs}
      unless WordCopy.retire base j.lo s t do
        throw (atSite s!"live pointer or missing reserve on return, cursor {base}" (pc := s.pc))
      let nt ← addState t
      let q ← fresh
      let claim := fun b => s!"WordCopy.retire {b} {j.lo} {nm} {nt}"
      addCheck s!"retire{q}" (claim base)
      addMutant "retire" "drop a live region" (fun _ => claim (base-1))
        (fun _ => WordCopy.retire (base-1) j.lo s t)
      stateR := (t,nt,s!"(WordCopy.retire_ok retire{q} {h} rfl (fun _ => rfl))")
  return stateR

/-- An arm that opened a region of its own holds the state of the join under a
    layout with that region. The join names it no more, so close it here: what
    follows counts the layouts to close by the regions that are left. -/
private def closeDropped (j : Job) (v : View) (arm joined : CState) (name h : String) : GenM String := do
  unless j.heap && v.localHeap do return h
  let mut proof := h
  for k in [0:(liveCursor arm.mem - liveCursor joined.mem)/2] do
    let base := liveCursor arm.mem - 2*(k+1)
    unless WordCopy.retire base j.lo joined joined do
      throw (trialError "GenArr" "retire" s!"a side of a branch leaves a pointer into its own region {base}" (segment := joined.pc) (expected := true))
    let q ← fresh
    addCheck s!"retire{q}" s!"WordCopy.retire {base} {j.lo} {name} {name}"
    proof := s!"WordCopy.retire_ok retire{q} ({proof}) rfl (fun _ => rfl)"
  return proof

/-- The proof that the code from state `s`, named `name` and holding by
    the term `h`, does what the kernel says, written a rule at a time. -/
partial def follow (j : Job) (v : View) (facts : Facts) (e : Ends) (plan : Plan) (s : CState) (name h : String) : GenM String :=
  located v.id s.pc <| match plan, s, name, h with
  | .seg steps wit rest, s, name, h => do
    let (s', name', h', _, pre) ← j.walk v facts steps wit s name h
    return pre ++ (← follow j v facts e rest s' name' h')
  | .loop b count size steps wit head order turn turnWit rest, s, name, h =>
    follow j v facts e (.turns b count size steps wit head order (.back turn turnWit) rest) s name h
  | .guard .., _, _, _ => throw "GUARD outside an array loop's head"
  | .direct .., _, _, _ => throw "direct turn outside a loop"
  | .leaves turn, s, name, h => follow j v facts e turn s name h
  | .back steps wit, s, name, h => do
    let some back := e.back | throw "BODY outside a turn of a loop"
    let (s', name', h', _, pre) ← j.walk v facts steps wit s name h
    return pre ++ (← back v facts s' name' h')
  | .out steps wit, s, name, h => do
    let some out := e.out | throw "OUT outside a turn of a loop"
    let (s', name', h', _, pre) ← j.walk v facts steps wit s name h
    return pre ++ (← out v facts s' name' h')
  | .ret steps wit, s, name, h => do
    let some ret := e.ret | throw "RET outside a function"
    -- The JUMP to the return address is a step like any other: the
    -- address is a literal.
    let (s', name', h', _, pre) ← j.walk v facts (steps + 1) wit s name h
    return pre ++ (← ret v facts s' name' h')
  | .join, s, name, h => do
    let some join := e.join | throw "the end of a side outside a branch"
    join v facts s name h
  | .last steps wit, s, name, h => do
    if v.body.isSome then throw "END inside a body"
    if j.mode.dynamic then
      let (st, finalName, proof, _, pre) ← j.walk v facts steps wit s name h
      unless j.mode.check j.μ v.c st do throw "invalid dynamic return descriptor or instructions"
      let i ← fresh
      addCheck s!"last{i}" s!"{j.mode.prefixName}check μ {v.name} {finalName}"
      return pre ++ atGoal j v s!"{j.mode.prefixName}last_asked {v.ok} last{i} ({proof}).1 {← lift (asked j v facts)}"
    let w ← lift (j.witness v wit)
    let labels ← lift (j.labels v wit)
    -- A final piece can itself contain reads needing bounds or literal offsets.
    let ahead := if steps ≤ 400 && alastOk j.μ v.c (steps + 1) s w then 0
      else if v.hasTables || v.nodes.any isSlice || v.nodes.any (· matches .alen _) ||
          labels.contains "the node a read of an entry is" || labels.contains "the index an offset is 32 times" || labels.contains "the array a size in bytes is of" then steps - 2
      else if v.hasWindows then steps - 2
      else if steps > 400 then steps - 200 else 0
    let (s', name', h', w', pre) ← walk j v facts (2*ahead + 1) ahead w labels s name h ""
    let left := steps - ahead
    let some n := [left, left + 1, left - 1].find? fun n => alastOk j.μ v.c n s' w'
      | throw (atSite (pc := s'.pc) s!"the checker does not reach the RETURN in {left} steps: {
          match run j.μ v.c (left + 1) s' w' with
          | .error why => why
          | .ok (t, _) => s!"it is at offset {t.pc}"}")
    let i ← fresh
    addCheck s!"last{i}" s!"alastOk μ {v.name} {n} {name'} {← addWitness w'}"
    addTook (rulesIn j.μ v.c n s' w')
    mutateWitness "alastOk" w' (labels.drop (w.length - w'.length)) (fun u => alastOk j.μ v.c n s' u) fun u =>
      s!"alastOk μ {v.name} {n} {name'} {u}"
    mutate "alastOk" s' (fun t => alastOk j.μ v.c n t w') fun t => s!"alastOk μ {v.name} {n} {t} {numbers w'}"
    addMutant "alastOk" "a RETURN said to be a step sooner"
      (fun _ => s!"alastOk μ {v.name} {n - 1} {name'} {numbers w'}") (fun _ => alastOk j.μ v.c (n - 1) s' w')
    return pre ++ atGoal j v s!"alast_asked{v.layoutArg h'} {v.ok} last{i} {h'} {← lift (asked j v facts)}"
  | .both .., _, _, _ => throw "BOTH needs the word checker"
  | .require condP steps wit revert rest, s, name, h => do
    let (atJ, nameJ, hJ, _, pre) ← j.walk v facts steps wit s name h
    let test ← lift (j.node v condP)
    let cond := if (cforkVal j.μ v.c test atJ <|> shortJump j.μ v.c test atJ).isSome then test else under v.c facts.pairs (v.nodes.length + 1) test
    let i ← fresh
    let (sT,sE,nameT,nameE,branch) ← branchProof j v atJ nameJ cond i
    let (atR, _) ← lift (run j.μ v.c revert sE [])
    let (data,operands) ← match crevert v.c atR with
      | some data => pure (data, [])
      | none => do
        let some (d,args) := (j.k.requires.findSome? fun
          | .nonzero _ d args => if crevertArgs j.μ v.c atR d args then some (d,args) else none
          | _ => none)
          | throw (atSite "no REVERT the checker can read" (pc := atR.pc))
        pure (d,args)
    let proof := if operands.isEmpty then "arevert_sound" else "arevertArgs_sound"
    if !operands.isEmpty then
      addCheck s!"revert{i}" s!"arevertArgsOk μ {v.name} {revert} {nameE} {bytes data} {numbers operands}"
      addMutant "arevertArgsOk" "a REVERT with a missing word"
        (fun _ => s!"arevertArgsOk μ {v.name} {revert} {nameE} {bytes data} {numbers operands.tail}")
        (fun _ => arevertArgsOk j.μ v.c revert sE data operands.tail)
    else
      addCheck s!"revert{i}" s!"arevertOk μ {v.name} {revert} {nameE} [] {bytes data}"
      let rule := if e.turn.isSome then "arevertOk in a turn" else "arevertOk"
      addMutant rule "a REVERT said to carry other bytes"
        (fun _ => s!"arevertOk μ {v.name} {revert} {nameE} [] {bytes (0 :: data)}")
        (fun _ => arevertOk j.μ v.c revert sE [] (0 :: data))
      addMutant rule "a REVERT on the path where its requirement holds"
        (fun _ => s!"arevertOk μ {v.name} {revert} {nameT} [] {bytes data}") (fun _ => arevertOk j.μ v.c revert sT [] data)
    let facts' ← learn v facts cond true s!"c{i}"
    -- A branch may test only the selected operand. Keep the fact about
    -- the original choice for the next requirement on this same side.
    let facts' ← if test != cond && knowsOk v.c facts'.pairs (v.nodes.length + 1) test true then do
        addCheck s!"selected{i}" s!"knowsOk {v.name} {facts'.text} {v.nodes.length + 1} {test} true"
        pure (facts' ++ [(test, true, s!"(knows_sound{v.layoutArg hJ} {v.ok} selected{i} {v.knownAt facts' hJ})")])
      else pure facts'
    if let some reject := e.refuse then
      let bad ← learn v facts cond false s!"f{i}"
      let some B := v.body.bind (bodyAt j.k.bodies) | throw "missing enclosing function"
      let refused ← orderedTurn v bad (v.nodes.length + 1) B.requires (some (.inl data))
      let fails ← reject refused
      let restTerm ← follow j v facts' e rest sT nameT s!"h{i}"
      return pre ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {restTerm})\n" ++
        s!"  (fun f{i} _ h{i} => revert_in ({fails}) (arevert_sound {v.ok} revert{i} h{i}))"
    if let some lv := e.turn then
      let bad ← learn v facts cond false s!"f{i}"
      let some B := v.body.bind (bodyAt j.k.bodies) | throw "missing enclosing body"
      let fails ← if let some qs := nestedReq B.requires then
          orderedTurn v bad lv.fuel qs (some (.inl data))
        else ({ lv with known := bad } : Leaving).failsAt v.c v.name s!"{i}" data
      -- The premise of aturn_fails is FailsAt. Flip the test that
      -- established the first failing requirement.
      for (x, _) in lv.reqs do
        if knowsOk v.c bad.pairs lv.fuel x false then
          addMutant "aturn_fails" "the first failure claimed on the passing path"
            (fun _ => s!"knowsOk {v.name} {facts'.text} {lv.fuel} {x} false")
            (fun _ => knowsOk v.c facts'.pairs lv.fuel x false)
          break
      let restTerm ← follow j v facts' e rest sT nameT s!"h{i}"
      return pre ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {restTerm})\n" ++
        s!"  (fun f{i} _ h{i} => revert_in (fail{lv.i} _ {fails}) (arevert_sound {v.ok} revert{i} h{i}))"
    -- A conditional check may test only the selected operand. Recover
    -- the actual source requirement including the surrounding tests.
    let bad ← learn v facts cond false s!"f{i}"
    -- A repeated requirement may already have a proof for the whole
    -- choice. Recompute it from the selected operand on the failing edge.
    let bad := if test == cond then bad else bad.filter fun (x, _, _) => x != test
    -- Earlier siblings with a literal passing arm need no bytecode test.
    -- Recover those requirements from the path before proving this failure.
    let priorFacts := facts
    let mut facts := facts
    for q in j.k.requires do
      let .nonzero x _ _ := q | continue
      if facts.any (fun (r,nz,_) => r == x && nz) then continue
      unless knowsOk v.c priorFacts.pairs (v.nodes.length+1) x true do break
      let d ← fresh
      addCheck s!"earlier{d}" s!"knowsOk {v.name} {priorFacts.text} {v.nodes.length+1} {x} true"
      facts := facts ++ [(x,true,s!"(knows_sound{v.layoutArg hJ} {v.ok} earlier{d} {v.knownAt priorFacts hJ})")]
    let mut rejection := refused j v facts cond data s!"f{i}" false operands
    if !rejection.isOk then
      for q in j.k.requires do
        let .nonzero x _ _ := q | continue
        let fuel := v.nodes.length + 1
        unless knowsOk v.c bad.pairs fuel x false do continue
        let chk := refused j v facts x data s!"(knows_sound{v.layoutArg hJ} {v.ok} denied{i} {v.knownAt bad hJ})" false operands
        if chk.isOk then
          rejection := chk
          addCheck s!"denied{i}" s!"knowsOk {v.name} {bad.text} {fuel} {x} false"
          addMutant "guarded failure" "failure on the passing path"
            (fun _ => s!"knowsOk {v.name} {facts'.text} {fuel} {x} false")
            (fun _ => knowsOk v.c facts'.pairs fuel x false)
          break
    let fails ← lift rejection
    let reject := atGoal j v s!"{refusalRule j.mode} {fails}"
    let (s', name', h', made) ← news j v facts' none 64 sT nameT s!"h{i}" ""
    let restTerm ← follow j v facts' e rest s' name' h'
    return pre ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {made}{restTerm})\n" ++
      s!"  (fun f{i} _ h{i} => revert_in ({reject}) ({proof} {v.ok} revert{i} h{i}))"
  | .fork condP steps wit other taken ites _ rest named, s, name, h => do
    for block in j.blocks do
      unless block.unit == v.id && block.condition == condP && block.before ≤ steps &&
          block.beforeWitnesses ≤ wit.length && s.pc ≤ block.input.pc &&
          block.input.pc ≤ s.pc + 33 * block.before do continue
      let (input,_,hi,left,pre) ← j.walk v facts block.before (wit.take block.beforeWitnesses) s name h
      unless input == block.input && left.isEmpty do continue
      let i ← fresh
      let no ← addState block.output
      let next ← follow j v facts e (← lift (block.resume rest)) block.output no s!"h{i}"
      return pre ++ s!"{block.lemmaName} cd _ _ _ {qT} _ {hi} fun _ h{i} =>\n  {next}"
    let (atJ, nameJ, hJ, _, pre) ← j.walk v facts steps wit s name h
    let cond ← lift (j.node v condP)
    -- A shortened ISZERO jump consumes the length itself. Recover the
    -- scalar node from its payload tag before applying shortJump.
    let (atJ,nameJ,hJ) ← match zeroOf v.c cond, atJ.tags[1]? with
      | some x, some (Tag.len a) => do
        if !lengthSlot j.μ v.c (.is x) (.len a) then pure (atJ,nameJ,hJ)
        else
          let t := {atJ with tags := atJ.tags.set 1 (.is x)}
          let (nt,ht) ← lengthView j v atJ t nameJ hJ
          pure (t,nt,ht)
      | _, _ => pure (atJ,nameJ,hJ)
    let i ← fresh
    let (sT,sE,nameT,nameE,branch) ← branchProof j v atJ nameJ cond i
    -- Each side to its end; the rest is written once and put after both.
    let mark (side : String) : View → Facts → CState → String → String → GenM String := fun vEnd fs s n h => do
      let known := " ".intercalate (fs.pairs.map fun (x, b) => s!"{x} {if b then 1 else 0}")
      modify fun w => { w with
        armRuns := (s!"{side}{i}", vEnd.ran) :: w.armRuns
        ends := w.ends ++ [(s!"{side}{i}\n{n}\n{h}\n{vEnd.knownAt fs h}\n{known}\n{vEnd.round.getD ""}", s)] }
      pure s!"@@{side}{i}@@"
    -- A side starts with what its test tells, and in a turn with the
    -- next turn's bounds where that settles the side they are shown on.
    let start (nz : Bool) : GenM (View × Facts × String) := do
      let fs ← learn v facts cond nz s!"c{i}"
      match e.round, v.round with
      | some round, none =>
        match ← round v fs with
        | some (text, name) => pure ({ v with round := some name }, fs, text)
        | none => pure (v, fs, "")
      | _, _ => pure (v, fs, "")
    let (vT, fT, preT) ← start true
    let (vE, fE, preE) ← start false
    let termT := preT ++ (← follow j vT fT { e with join := some (mark "T") } taken sT nameT s!"h{i}")
    let termE := preE ++ (← follow j vE fE { e with join := some (mark "E") } other sE nameE s!"h{i}")
    let ended (side : String) : GenM (CState × String × String × String × List (Nat × Bool) × String) := do
      let w ← get
      match w.ends.find? fun (key, _) => key.startsWith s!"{side}{i}\n" with
      | some (key, s) =>
        match key.splitOn "\n" with
        | [_, n, h, proof, known, round] =>
          pure (s, n, h, proof, (pairsOf (nats known)).map fun (x, b) => (x, b != 0), round)
        | _ => throw "a side of a branch ends twice"
      | none => throw "a side of a branch does not reach its JOIN"
    let (endT, nT, hT, pT, KT, rT) ← ended "T"
    let (endE, nE, hE, pE, KE, rE) ← ended "E"
    -- Past the sides the bounds are had where both ways have them.
    let v := if rT != "" && rT == rE then { v with round := some rT } else v
    -- A choice the optimizer made of a test taken a side at a time is no
    -- node of the kernel: the sides then meet as the kernel's own choice.
    let ites := ites.filterMap fun p => (j.node v p).toOption
    -- A branch on arrays of different static lengths can leave literal
    -- lengths. Recover each projected graph word before the ordinary join.
    let project := fun (a b : Tag) (left : Bool) => Id.run do
      if a == b then return a
      for o in ites do
        let some (.ite p x y) := v.c.node o | continue
        if p != cond then continue
        let (l,r) := if left then (x,y) else (y,x)
        if lengthSlot j.μ v.c (.is l) a && lengthSlot j.μ v.c (.is r) b then
          return .is l
      return a
    let t := { endT with tags := (endT.tags.zip endE.tags).map fun (a,b) => project a b true }
    let u := { endE with tags := (endE.tags.zip endT.tags).map fun (a,b) => project a b false }
    let (nT,hT) ← lengthView j v endT t nT hT
    let (nE,hE) ← lengthView j v endE u nE hE
    let (endT,endE) := (t,u)
    -- Sides that do not meet by their one test meet by what each way
    -- knows (`areadOk`): a choice on a node the tests settle, a region
    -- holding what a choice of arrays is there, and of the bytes below
    -- the regions nothing where the sides wrote differently.
    let fuel := v.nodes.length + 1
    -- A guarded requirement can be true for different reasons on the
    -- two paths. Name the two proofs alike for the shared continuation.
    let mut passed := facts
    let mut passT := ""
    let mut passE := ""
    -- Both paths must account for the same ordered requirements. A
    -- zero-count proof on one path can meet a completed turn on the other.
    let runs := (← get).armRuns
    let mut joinedRuns := v.ran
    for (x, ht) in (runs.lookup s!"T{i}").getD [] do
      if (v.ran.lookup x).isSome then continue
      let some he := (runs.lookup s!"E{i}").getD [] |>.lookup x | continue
      let n ← fresh
      passT := passT ++ s!"have ran{n} := {ht};\n  "
      passE := passE ++ s!"have ran{n} := {he};\n  "
      joinedRuns := (x, s!"ran{n}") :: joinedRuns
    let v := { v with ran := joinedRuns }
    for (x, _) in (e.turn.map (·.reqs)).getD (j.k.requires.filterMap fun q => match q with | .nonzero x d _ => some (x,d) | _ => none) do
      if !knowsOk v.c passed.pairs fuel x true && knowsOk v.c KT fuel x true && knowsOk v.c KE fuel x true then
        let n ← fresh
        let side (tag proof : String) (K : List (Nat × Bool)) : GenM String := do
          let tests := list (K.map fun (y, b) => s!"({y}, {boolText b})")
          addCheck s!"pass{tag}{n}" s!"knowsOk {v.name} {tests} {fuel} {x} true"
          return s!"have ok{n} := knows_sound{v.layoutArg hJ} {v.ok} pass{tag}{n} {proof};\n  "
        passT := passT ++ (← side "T" pT KT)
        passE := passE ++ (← side "E" pE KE)
        passed := passed ++ [(x, true, s!"ok{n}")]
    -- At a plain join the two sides owe the same continuation. Avoid
    -- duplicating it recursively. Side-local bounds and guarded proofs
    -- are still scoped inside the arms that supply them. Nor can they share
    -- it where each arm opened a region: a layout has the size as that arm has it.
    let shared (joined : CState) (state term : String) : String × String :=
      if j.share && passT.isEmpty && passE.isEmpty && rT.isEmpty && rE.isEmpty &&
          !(j.heap && v.localHeap && liveCursor joined.mem > liveCursor atJ.mem) &&
          e.join.isNone && term.utf8ByteSize > 4096 then
        (s!"sharedJoin {hJ} {qT} {state} (fun _ j{i} =>\n  {term}) fun resume{i} =>\n  ",
          s!"resume{i} _ j{i}")
      else ("", term)
    -- A physical pointer choice has no single address tag. Carry each
    -- arm through the common reserve and copy, then join on the fresh
    -- destination. Never turn an address into an unconstrained word.
    if j.heap && v.body.isNone && endT.tags.head? != endE.tags.head? then
      if let .turns b cnt sz steps (w₁ :: w₂ :: ws) hd ord tr next := rest then
        if let (.size r, .is y) := (← lift (j.wit v w₁), ← lift (j.wit v w₂)) then
          if r == y && (v.c.node r matches some (.aite ..)) then
            -- The scheduler can change the number of stack operations
            -- between a descriptor join and the bulk copy. Follow only
            -- decoded instruction boundaries inside this plan segment.
            let mut pc := endT.pc
            let mut count := 0
            for _ in [:steps] do
              if Snapshot.bulkCheck v.c pc then break
              let some (_,width) := v.c.instr pc | throw "missing copy setup"
              pc := pc + width
              count := count + 1
            unless count + 3 ≤ steps do throw "bulk copy crosses plan boundary"
            let setup := count
            let side (s : CState) (n h : String) (fs : Facts) (known : String) : GenM (CState × String × String) := do
              let some (Tag.len x) := s.tags[2]? | throw "missing materialization length"
              let (a,na,ha,_,preCopy) ← walk j v fs (2*setup+1) setup [x] ["size"] s n h ""
              let .size z :: src :: dst :: _ := a.tags | throw (atSite "bad materialization stack" (pc := a.pc))
              let some ri := baseOf a.mem src | throw "missing source region"
              let some rj := baseOf a.mem dst | throw "missing destination region"
              let some rk := a.mem.findSome? (fun seg => do
                let .region p _ := seg.place | none
                guard (holdsLen v.c a.mem p z)
                return p) | throw "missing size region"
              let lens := heapLengths v.nodes
              unless [ri,rj,rk].all (fun p => p%2 == 1 && lens[p/2]?.isSome && lens[p/2]? == lens[ri/2]?) do
                throw s!"different materialization capacities {ri} {rj} {rk}"
              let some t := WordCopy.materialize v.c fs.pairs r ri rj rk a
                | throw (atSite s!"invalid descriptor, regions {ri} {rj} {rk}" (pc := a.pc))
              let nt ← addState t
              let d ← fresh
              let claim := fun p => s!"decide (WordCopy.materialize {v.name} {fs.text} {r} {p} {rj} {rk} {na} = some {nt})"
              addCheck s!"descriptor{d}" (claim ri)
              addMutant "materialize" "copy from destination instead of chosen source" (fun _ => claim rj)
                (fun _ => WordCopy.materialize v.c fs.pairs r rj rj rk a == some t)
              let eqCap (p q : Nat) := s!"((cap{p/2} cd).trans (cap{q/2} cd).symm)"
              return (t,nt,preCopy ++ s!"WordCopy.materialize_to {v.ok} {qT} (of_decide_eq_true descriptor{d}) {known} {eqCap ri rj} {eqCap rk ri} {ha} fun _ j{i} =>\n  ")
            let (t,nt,pt) ← side endT nT hT fT fT.proof
            let (u,_,pu) ← side endE nE hE fE fE.proof
            unless t == u do throw "materialization branches retain different state"
            let some (Tag.len x) := endT.tags[2]? | throw "missing descriptor length"
            let bound := {t with tags := t.tags.map fun tag => match tag with
              | .size a => if a == x then .size r else tag
              | .len a => if a == x then .len r else tag
              | _ => tag}
            let (nb,hb) ← rebindLength v t bound nt s!"j{i}" x r
            let cont ← follow j v passed e (.turns b cnt sz (steps-setup-3) ws hd ord tr next) bound nb hb
            let (bind,cont) := shared t nt cont
            let termT := termT.replace s!"@@T{i}@@" (passT ++ pt ++ cont)
            let termE := termE.replace s!"@@E{i}@@" (passE ++ pu ++ cont)
            return pre ++ bind ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {termT})\n  (fun c{i} _ h{i} =>\n  {termE})"
    -- Distinct descriptor fields often have the same literal on both
    -- paths. Resolve their plan positions, then check both paths as usual.
    let nameSlots (tags : List Tag) := named.foldl (fun ts (p,k) =>
      match j.node v p with
      | .ok o => ts.set k (.is o)
      | .error _ => ts) tags
    let plain : CState := ⟨endT.pc, (endT.tags.zip endE.tags).map fun (a, b) =>
      if a == b then a
      else match ites.find? fun o => slotChoose j.μ v.c cond true (.is o) a && slotChoose j.μ v.c cond false (.is o) b with
        | some o => .is o
        | none => a, endT.mem⟩
    let plain := { plain with tags := nameSlots plain.tags }
    unless achooseOk j.μ v.c cond true endT plain && achooseOk j.μ v.c cond false endE plain do
      let choices := ites ++ (indexed v.nodes).filterMap fun
        | (.ite .., o) => some o
        | _ => none
      let tags := (endT.tags.zip endE.tags).map fun (a, b) =>
        if a == b then a
        else match choices.find? fun o => slotUnder j.μ v.c KT fuel (.is o) a && slotUnder j.μ v.c KE fuel (.is o) b with
          | some o => .is o
          | none => a
      let held (mem : List Seg) (r : Nat) : Option Nat := (regions mem).findSome? fun (r', _, t) =>
        match t with
        | .arr a => if r' == r then some a else none
        | _ => none
      let common := j.parked endT.mem fun off t =>
        if j.inParkingWindow v.depth off && lookupWord endE.mem off == some t then some t else none
      let mem := if endT.mem == endE.mem then endT.mem else common ++ j.poolWords endT.mem ++ viewMemAt j.lo endT.mem fun r a =>
        match held endE.mem r with
        | some b =>
          if a == b then some a
          else (indexed v.nodes).findSome? fun
            | (.aite .., o) =>
              if aunder v.c KT fuel o == aunder v.c KT fuel a && aunder v.c KE fuel o == aunder v.c KE fuel b then some o else none
            | _ => none
        | none => none
      -- A branch-local allocation has no descriptor on the other edge.
      -- Forget it only when both memory views still prove full coverage.
      let mem := mem.filter fun w => match w.place with
        | .region r _ => (regionAt r endE.mem 0).isSome
        | _ => true
      let joined : CState := ⟨endT.pc, nameSlots tags, mem⟩
      unless areadOk j.μ v.c KT fuel endT joined && areadOk j.μ v.c KE fuel endE joined do
        throw (trialError "GenArr" "areadOk" s!"the sides of the branch on this node do not meet; state: {state endT} and {state endE}, read as {state joined}" cond endT.pc)
      let nameJ' ← addState joined
      let text (K : List (Nat × Bool)) (n : String) (t : String) : String :=
        s!"areadOk μ {v.name} {list (K.map fun (x, b) => s!"({x}, {boolText b})")} {fuel} {n} {t}"
      addCheck s!"chT{i}" (text KT nT nameJ')
      addCheck s!"chE{i}" (text KE nE nameJ')
      mutate "areadOk" joined (fun t => areadOk j.μ v.c KT fuel endT t) fun t => text KT nT t
      addMutant "areadOk where sides meet" "a side of a branch met as what it is where its tests came out the other way"
        (fun _ => text KE nT nameJ') (fun _ => areadOk j.μ v.c KE fuel endT joined)
      addMutant "areadOk where sides meet" "a side of a branch met without how its tests came out"
        (fun _ => text [] nT nameJ') (fun _ => areadOk j.μ v.c [] fuel endT joined)
      let restTerm ← follow j v passed e rest joined nameJ' s!"j{i}"
      let (bind,restTerm) := shared joined nameJ' restTerm
      let after (arm : CState) (hEnd chk proof : String) : GenM String := do
        let read ← closeDropped j v arm joined nameJ' s!"aread_regions {v.ok} {chk}{i} {proof} {hEnd}"
        return s!"(have j{i} := {read};\n  {restTerm})"
      let termT := termT.replace s!"@@T{i}@@" (passT ++ (← after endT hT "chT" pT))
      let termE := termE.replace s!"@@E{i}@@" (passE ++ (← after endE hE "chE" pE))
      return pre ++ bind ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {termT})\n  (fun c{i} _ h{i} =>\n  {termE})"
    let joined := plain
    unless achooseOk j.μ v.c cond true endT joined && achooseOk j.μ v.c cond false endE joined do
      throw (trialError "GenArr" "achooseOk" s!"the sides of the branch on this node do not join; state: {state endT} and {state endE}" cond endT.pc)
    let nameJ' ← addState joined
    addCheck s!"chT{i}" s!"achooseOk μ {v.name} {cond} true {nT} {nameJ'}"
    addCheck s!"chE{i}" s!"achooseOk μ {v.name} {cond} false {nE} {nameJ'}"
    mutate "achooseOk" joined (fun t => achooseOk j.μ v.c cond true endT t) fun t =>
      s!"achooseOk μ {v.name} {cond} true {nT} {t}"
    addMutant "achooseOk" "a side joined as the other side of its test"
      (fun _ => s!"achooseOk μ {v.name} {cond} false {nT} {nameJ'}") (fun _ => achooseOk j.μ v.c cond false endT joined)
    let restTerm ← follow j v passed e rest joined nameJ' s!"j{i}"
    let (bind,restTerm) := shared joined nameJ' restTerm
    let after (arm : CState) (hEnd chk : String) : GenM String := do
      let read ← closeDropped j v arm joined nameJ' s!"achoose_to{v.layoutArg hEnd} {v.ok} c{i} {chk}{i} {hEnd}"
      return s!"(have j{i} := {read};\n  {restTerm})"
    let termT := termT.replace s!"@@T{i}@@" (passT ++ (← after endT hT "chT"))
    let termE := termE.replace s!"@@E{i}@@" (passE ++ (← after endE hE "chE"))
    return pre ++ bind ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {termT})\n  (fun c{i} _ h{i} =>\n  {termE})"
  | .leave condP steps wit taken out rest, s, name, h => do
    let (atJ, nameJ, hJ, _, pre) ← j.walk v facts steps wit s name h
    let cond0 ← lift (j.node v condP)
    let fuel := v.nodes.length + 1
    let cond := if (cforkVal j.μ v.c cond0 atJ <|> shortJump j.μ v.c cond0 atJ).isSome then cond0 else under v.c facts.pairs fuel cond0
    let i ← fresh
    let (sT,sE,nameT,nameE,branch) ← branchProof j v atJ nameJ cond i
    let fT ← learn v facts cond true s!"c{i}"
    let fE ← learn v facts cond false s!"c{i}"
    let termT ← follow j v fT e (if taken then out else rest) sT nameT s!"h{i}"
    let termE ← follow j v fE e (if taken then rest else out) sE nameE s!"h{i}"
    return pre ++ s!"{branch}{v.layoutArg hJ} {v.ok} {qT} fork{i} {hJ}\n  (fun c{i} _ h{i} =>\n  {termT})\n  (fun c{i} _ h{i} =>\n  {termE})"
  | .turns b countP size steps wit head order turn rest, s, name, h => do
    -- A region the loop may take is made new here, where it was not
    -- when its length was held below 2^32.
    if v.body.isNone then
      let (s', name', h', made) ← news j v facts none 64 s name h ""
      if made != "" then
        return made ++ (← follow j v facts e (.turns b countP size steps wit head order turn rest) s' name' h')
    let (arrive, nameA, hA, _, pre) ← j.walk v facts steps wit s name h
    let inputs := v.nodes.flatMap fun
      | .loop b' _ _ ainit _ => if b' == b then ainit else []
      | _ => []
    let needed := ((indexed j.k.nodes).filter fun (n,k) => (n matches .anew ..) && k ≤ inputs.foldl max 0).length
    let (arrive,nameA,hA,more) ← if v.body.isNone then news j v facts none (needed - (regions arrive.mem).length) arrive nameA hA "" else pure (arrive,nameA,hA,"")
    let pre := pre ++ more
    let count ← lift (j.node v countP)
    let i ← fresh
    let (inner, B) ← lift (j.inside b s!"t{i}")
    let invOf := (j.bnd.inv.find? (·.1 == b)).map (·.2)
    let words := B.next.length
    let arrays := B.anext.length
    let columns := words + 2 * arrays
    -- The cursor and frame floor are physical columns. Neither can
    -- stand in for a graph argument or the loop counter.
    let extra := if j.heap && size == columns + 2 then 2
                 else if size == columns + 1 then 1 else 0
    let fsize := columns + extra
    if size != fsize then throw (atSite s!"the plan's loop has a state of {size} words, the kernel's of {fsize}" (unit := some (b + 1)))
    let (guardTest, turn) ← match turn with
      | .guard p turn => do
        let lt ← lift (j.node inner p)
        let some (.op op [x, y]) := inner.c.node lt | throw (atSite "GUARD of the loop is not a comparison" (unit := some (b + 1)))
        unless invOf.isSome && order.eraseDups.length == order.length && order.all (· < fsize) && (op == .lt || op == .eq) do
          throw (atSite "invalid GUARD or state slots for the loop" (unit := some (b + 1)))
        pure (some (lt, x, y), turn)
      | _ => pure (none, turn)
    let go := guardTest.all fun (t, _, _) => inner.c.node t matches some (.op .lt _)
    let z ← match guardTest with
      | none => pure 0
      | some (t, _, _) => do
        if go then pure t else
          let some z := B.nodes.findIdx? (· == .op .iszero [t]) | throw "missing inverted equality guard"
          pure z
    let witH := guardTest.toList.flatMap fun (t, _, _) => if go then [t] else [t,z]
    let direct := turn matches .direct ..
    let skip := turn matches .direct _ none
    let order := if order.isEmpty && guardTest.isNone && !direct then fsize :: List.range fsize else order
    let cands := v.nodes.filterMap fun
      | .loop b' c' init ainit _ => if b' == b && (!direct || c' == count) then some (c', init, ainit) else none
      | _ => none
    -- After peeling an outer loop, several sites can share a body and
    -- count. Rebind lengths to the versions actually in memory first.
    let (live,other) := cands.partition fun (_,_,xs) =>
      xs.all fun a => arrive.mem.any (·.tag == .arr a)
    let cands := live ++ other
    let (arrive,nameA,hA) ← match cands.head? with
      | none => pure (arrive,nameA,hA)
      | some (cnt,init,ainit) =>
        payloadView j v arrive nameA hA ((indexed order).filterMap fun (f,q) => do
          if f == fsize then return (q,Tag.is cnt)
          if f < words then return (q,Tag.is (← init[f]?))
          if columns ≤ f && f < fsize then
            let .entry r _ ← arrive.tags[q]? | none
            return (q,Tag.addr (r+1))
          guard (words+arrays ≤ f && f < words+2*arrays)
          let a ← ainit[f-words-arrays]?
          return (q,Tag.len a))
    -- Before entering a moving loop the cursor may coincide with the
    -- empty last payload. Only transport the cursor column. The frame
    -- floor and the payload retain their original names.
    let adjustCursor : GenM (CState × String × String) := do
      if !j.heap || extra != 2 || v.body.isSome then pure (arrive,nameA,hA)
      else
        let some q := order.findIdx? (· == columns) | pure (arrive,nameA,hA)
        let some (.addr r) := arrive.tags[q]? | pure (arrive,nameA,hA)
        let some z := (heapLengths v.nodes)[r/2]? | pure (arrive,nameA,hA)
        unless r%2 == 1 && r+1 == liveCursor arrive.mem && isNum v.c z 0 do
          return (arrive,nameA,hA)
        let t := {arrive with tags := arrive.tags.set q (.addr (r+1))}
        let i ← fresh
        let nt ← addState t
        let check := fun x => s!"WordCopy.emptyCursor {x} {nameA} {nt}"
        addCheck s!"cursor{i}" (check r)
        addCheck s!"zeroSize{i}" s!"isNum {v.name} {z} 0"
        addMutant "emptyCursor" "advance a different pointer" (fun _ => check (r+1))
          (fun _ => WordCopy.emptyCursor (r+1) arrive t)
        return (t,nt,s!"(WordCopy.emptyCursor_ok cursor{i} ((cap{r/2} cd).trans (isNum_sound {v.ok} zeroSize{i})) rfl {hA})")
    let (arrive,nameA,hA) ← adjustCursor
    -- A loop-invariant word may be the length of an older version
    -- parked in memory. Rebind that observation before entering.
    let loans := (indexed (cands.head?.map (·.2.1) |>.getD [])).filterMap fun (p,k) => do
      guard (!order.contains k)
      let .alen a ← v.c.node p | none
      return a
    let lengths := (indexed (cands.head?.map (·.2.2) |>.getD [])).filterMap fun (a,k) => do
      guard (!order.contains (words+arrays+k))
      let .anew n _ ← v.c.node (aroot v.c (a+1) a) | none
      let .alen x ← v.c.node n | none
      return x
    let loans := loans ++ lengths
    let initialArrays := cands.head?.map (·.2.2) |>.getD []
    let (arrive,nameA,hA) ← parkedLengths j v initialArrays loans arrive nameA hA
    -- A parked length can belong to both a temporary copy and a
    -- returning column. Give it the surviving name before entry.
    -- Otherwise the exit view drops the word with the dead copy.
    let surviving := (indexed initialArrays).filterMap fun (a,k) => do
      guard (v.nodes.any fun node => match node with
        | .loop b' _ _ args (.arr slot) => b' == b && args == initialArrays && slot == k
        | _ => false)
      return a
    let (arrive,nameA,hA) ← if j.heap && v.body.isSome && surviving.length < initialArrays.length then
        parkedLengths j v surviving loans arrive nameA hA
      else pure (arrive,nameA,hA)
    let headOf (init ainit : List Nat) : Except String CState := do
      let top ← (indexed order).mapM fun (f, q) =>
        if f == fsize then pure (Tag.exact words)
        else paramTag B words arrays arrive.mem q f (arrive.tags.getD q .any)
      let under := (indexed (arrive.tags.drop order.length)).map fun (t, q) => underTag (q + order.length) t
      -- Recover only actual literal words. aentryOk and astepOk check
      -- the same memory assertion at entry and on every back edge.
      let kept := j.seeds.filterMap fun (body, off) =>
        if b != body || off < 32 || off + 32 > j.lo then none else
          match lookupWord arrive.mem off with
          | some (.lit x) => some (Seg.word off (.lit x))
          | _ => none
      -- Transient spill slots can overlap the conservative parking
      -- window. Avoid borrowing a word that the turn overwrites.
      -- This only prunes candidates. astepOk checks every retained slot.
      let writes := Id.run do
        let mut slots := []
        if guardTest.isSome then return slots
        let .at branch := arun j.μ inner.c head { arrive with tags := top ++ under } [] | return slots
        let some (body,_) := cfork inner.c words branch | return slots
        for pos in [body.pc:arrive.pc] do
          let some (.push off,len) := inner.c.instr pos | continue
          if inner.c.instr (pos+len) == some (.mstore,1) then slots := off :: slots
        return slots
      -- Keep a passive parameter's caller tag when no array projection
      -- exists at the exit. Reads from other arrays (including ROM) do
      -- not need this length, and an inner length would lose its name.
      let parked := j.parked arrive.mem fun off a => do
        guard (!writes.contains off)
        let loan := (indexed B.next).findSome? fun (i,k) => do
          if order.contains k || B.nodes[i]? != some (.wvar k) then none
          else if aslotEntry j.μ v.c inner.c init ainit words none (.is i) a then some (Tag.is i)
          else none
        let loan := loan.orElse fun _ => do
          guard (j.inParkingWindow v.depth off)
          if let .addr _ := a then return a
          if a == .lit j.lo then return a
          (indexed ainit).findSome? fun (_,k) => do
            let i ← B.nodes.findIdx? (· == .avar k)
            guard (usesArray B.nodes i || v.nodes.any (· == .loop b count init ainit (.arr k)))
            guard ((lenTurn inner.c B.anext i i || !order.contains (words+arrays+k)) && aslotEntry j.μ v.c inner.c init ainit words none (.len i) a)
            return Tag.len i
        if loan.isSome then loan
        else if j.inParkingWindow v.depth off && bnd a < W then
          some (.kept (arrive.tags.length + off))
        else none
      pure ⟨arrive.pc, top ++ under, j.poolWords arrive.mem ++ kept ++ parked ++ viewMemAt j.lo arrive.mem (fun _ => arrIn B ainit) .enter⟩
    -- CSE can use an allocation's literal count for its length. Check
    -- every candidate against the actual entry, including its counter.
    let some (count, init, ainit, hd, entry) := cands.findSome? fun (cn, init, ainit) =>
        match headOf init ainit with
        | .ok hd =>
          let tags := (indexed order).foldl (fun ts (f,q) =>
            let t := ts.getD q .any
            let x := if f == fsize then some cn else if f < words then init[f]? else none
            match x with
            | some x => if !exactIs j.μ v.c t x && lengthSlot j.μ v.c (.is x) t then ts.set q (.is x) else ts
            | none =>
              if f < words + arrays then ts else
              match ainit[f - words - arrays]? with
              | some a => if !lenIs j.μ v.c t a then
                  match v.c.node (aroot v.c (a+1) a) with
                  | some (.anew n _) => if lengthSlot j.μ v.c (.is n) t then ts.set q (.is n) else ts
                  | _ => ts
                else ts
              | _ => ts) arrive.tags
          let t := { arrive with tags }
          if aentryOk j.μ v.c inner.c init ainit words cn t hd then some (cn,init,ainit,hd,t) else none
        | .error _ => none
      | throw (atSite (unit := some (b + 1)) (pc := arrive.pc) s!"no loop of the kernel with its count starts as the state it is at; state: {
          state arrive}, read as {match cands.head? with
            | some (_, init, ainit) => (match headOf init ainit with
              | .ok hd => state hd
              | .error why => why)
            | none => "(there is no such node)"}")
    let (nameA,hA) ← lengthView j v arrive entry nameA hA
    let arrive := entry
    let nameH ← addState hd
    addCheck s!"entry{i}" s!"aentryOk μ {v.name} {inner.name} {nums init} {nums ainit} {words} {count} {nameA} {nameH}"
    mutate "aentryOk" hd (fun t => aentryOk j.μ v.c inner.c init ainit words count arrive t) fun t =>
      s!"aentryOk μ {v.name} {inner.name} {nums init} {nums ainit} {words} {count} {nameA} {t}"
    mutateNats "aentryOk" "a loop said to start from another word" init
      (fun l => aentryOk j.μ v.c inner.c l ainit words count arrive hd) fun l =>
      s!"aentryOk μ {v.name} {inner.name} {l} {nums ainit} {words} {count} {nameA} {nameH}"
    mutateNats "aentryOk" "a loop said to take another array" ainit
      (fun l => aentryOk j.μ v.c inner.c init l words count arrive hd) fun l =>
      s!"aentryOk μ {v.name} {inner.name} {nums init} {l} {words} {count} {nameA} {nameH}"
    addMutant "aentryOk" "a loop said to count another node"
      (fun _ => s!"aentryOk μ {v.name} {inner.name} {nums init} {nums ainit} {words} {count + 1} {nameA} {nameH}")
      (fun _ => aentryOk j.μ v.c inner.c init ainit words (count + 1) arrive hd)
    -- The bounds the body starts with, owed where the loop is entered.
    let key := s!"{v.id} {b} {keyNums init} {keyNums ainit}"
    let bnds : Option (List Bound × List Qty) ← match invOf with
      | none => pure none
      | some inv => do
        let some (_, ghosts, cert) := j.bnd.entry.find? (·.1 == key)
          | throw (atSite s!"the facts do not say what the bounds of the loop are owed from where it is entered: {key}" (unit := some (b + 1)))
        let (whys, uses) ← lift (cert.over (v.nodes.length + 1) v.bounds 0)
        let K := facts.pairs
        unless entryOwes v.c K v.ctr v.bounds whys inner.c init ainit words (some count) ghosts inv uses do
          throw (atSite s!"the bounds of the loop are not owed where it is entered: {key}" (unit := some (b + 1)))
        unless ((← get).defs.splitOn s!"noncomputable abbrev inv{b} :").length > 1 do
          modify fun w => { w with defs := w.defs ++ s!"noncomputable abbrev inv{b} : List Bound := {boundsText inv}\n\n" }
        let text (K : String) (init : List Nat) (ghosts : List Qty) (uses : List (List (Nat × Nat))) : String :=
          s!"entryOwes {v.name} {K} {optText v.ctr} {v.bname} {whysText whys} {inner.name} {nums init} {nums ainit} {words} (some {count}) {qtysText ghosts} inv{b} {usesList uses}"
        addCheck s!"entryB{i}" (text facts.text init ghosts uses)
        if let some u := noUses uses then
          addMutant "entryOwes" "a bound a body starts with, owed from nothing"
            (fun _ => text facts.text init ghosts u)
            (fun _ => entryOwes v.c K v.ctr v.bounds whys inner.c init ainit words (some count) ghosts inv u)
        mutateNats "entryOwes" "the bounds of a loop said to start from another word" init
          (fun l => entryOwes v.c K v.ctr v.bounds whys inner.c l ainit words (some count) ghosts inv uses) fun l =>
          s!"entryOwes {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} {inner.name} {l} {nums ainit} {words} (some {count}) {qtysText ghosts} inv{b} {usesList uses}"
        addMutant "entryOwes" "a bound a body starts with by a test the path did not pass"
          (fun _ => text "[]" init ghosts uses)
          (fun _ => entryOwes v.c [] v.ctr v.bounds whys inner.c init ainit words (some count) ghosts inv uses)
        addMutant "entryOwes" "a length fixed around a body said to be none"
          (fun _ => text facts.text init [] uses)
          (fun _ => entryOwes v.c K v.ctr v.bounds whys inner.c init ainit words (some count) [] inv uses)
        pure (some (inv, ghosts))
    if let some (lt, x, y) := guardTest then
      let some (_, _, cert) := j.bnd.zero.find? fun (b', lt', _) => b == b' && lt == lt'
        | throw (atSite s!"no BZ for GUARD {lt} of the loop" (unit := some (b + 1)))
      let (whys, [u]) ← lift (cert.over (v.nodes.length + 1) v.bounds 0)
        | throw (atSite "expected one BZ inequality in the loop" (unit := some (b + 1)))
      let check (n : Nat) := gapEntry v.c facts.pairs v.ctr v.bounds whys inner.c init ainit words n x y u
      let text (n : Nat) :=
        s!"gapEntry {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} {inner.name} {nums init} {nums ainit} {words} {n} {x} {y} {usesText u}"
      unless check count do throw (atSite "the first gap of the loop is not bounded by its count" (unit := some (b + 1)))
      addCheck s!"bz{i}" (text count)
      addMutant "BZ" "the first gap bounded by another count"
        (fun _ => text (count + 1)) (fun _ => check (count + 1))
      let checkGuard := headGuardOk inner.c (invOf.getD []) lt x y z go witH
      unless checkGuard do throw (atSite "invalid head guard for the loop" (unit := some (b + 1)))
      let test (inv : String) (a d : Nat) :=
        s!"headGuardOk {inner.name} {inv} {lt} {a} {d} {z} {boolText go} {nums witH}"
      addCheck s!"guard{i}" (test s!"inv{b}" x y)
      addMutant "GUARD" "the comparison with its arguments exchanged"
        (fun _ => test s!"inv{b}" y x) (fun _ => headGuardOk inner.c (invOf.getD []) lt y x z go witH)
      unless go do
        addMutant "noOvershoot" "an equality exit without its upper bound"
          (fun _ => test "[]" x y) (fun _ => headGuardOk inner.c [] lt x y z go witH)
    let allocation := if j.heap && v.body.isNone then
        some (v.c,heapLengths v.nodes, (arrive,nameA,hA) :: v.prior)
      else v.allocation
    let parents := if j.heap && v.body.isSome then
        (v.c,v.name,(arrive,nameA,hA) :: v.prior) :: v.parents
      else v.parents
    let inner := {inner with allocation, parents, depth := if B.nodes.length > 150 && B.nodes.any (· matches .loop ..) then v.depth+1 else v.depth}
    let innerT : View := match bnds with
      | some (inv, _) =>
        { inner with bounds := inv, bname := s!"inv{b}", hb := s!"i{i}", ctr := some words,
                     ctrH := if j.heap then
                       s!"(aenv_turns ({inner.env.entryTerm}) {words} σ{i} r{i})"
                     else s!"(aenv_turns _ _ σ{i} r{i})" }
      | none => inner
    let carried := if j.heap && v.body.isNone && guardTest.isNone then carriedColumn j inner B b ainit else none
    let (ruleA,extraArg,startArg,innerT) ← match carried with
      | none => pure ("aloop_leaves","","",innerT)
      | some (q,k) => do
        let start := fun cap => s!"WordCopy.startsSmall lowBodies lowNodes ctx {nums ainit} {q} {cap}"
        let keep := fun idx => s!"WordCopy.shrinks lowBodies {b} lowB{b} {inner.name} {idx}"
        addCheck s!"initialSize{i}" (start k)
        addCheck s!"nonincrease{i}" (keep q)
        addMutant "startsSmall" "different initial size" (fun _ => start (k+1))
          (fun _ => WordCopy.startsSmall j.k.bodies j.k.nodes v.c ainit q (k+1))
        addMutant "shrinks" "missing array column" (fun _ => keep ainit.length)
          (fun _ => WordCopy.shrinks j.k.bodies b B inner.c ainit.length)
        pure ("aloop_preserving",
          s!"(WordCopy.sizeInv {q} {k}) (WordCopy.shrinks_ok {inner.ok} nonincrease{i}) ",
          s!" (WordCopy.startsSmall_ok (μ := μ) (cd := cd) ctx_ok initialSize{i} ({v.env.term hA}) _)",
          {innerT with carried := some (q,k,s!"small{i}")})
    let extraHyp := if carried.isSome then s!"small{i} " else ""
    -- What a turn keeps of them, on the way it goes on or the way it stops.
    let settled (fs : Facts) : Option (Nat × Bool) → Bool
      | none => true
      | some (t, s) => signOf inner.c fs.pairs (B.nodes.length + 1) t == some s
    let roundBy (vB : View) (fs : Facts) (way : String) (cert : Cert) (n : Nat) (bySide := false) : GenM String := do
      let some (inv, _) := bnds | pure ""
      let (whys, uses) ← lift (cert.over (B.nodes.length + 1) vB.bounds 0)
      let K := fs.pairs
      unless roundOwes inner.c K B.next B.anext words vB.bounds whys inv uses do
        throw (atSite s!"a turn of the loop does not keep its bounds where it {way}s" (unit := some (b + 1)))
      let text (K : String) (next : String) (uses : List (List (Nat × Nat))) (why := whys) : String :=
        s!"roundOwes {inner.name} {K} {next} {nums B.anext} {words} {vB.bname} {whysText why} inv{b} {usesList uses}"
      addCheck s!"round{n}" (text fs.text (nums B.next) uses)
      if let some u := noUses uses then
        addMutant "roundOwes" "a bound said kept by a turn, owed from nothing"
          (fun _ => text fs.text (nums B.next) u)
          (fun _ => roundOwes inner.c K B.next B.anext words vB.bounds whys inv u)
      if bySide then
        addMutant "roundOwes by side" "a side's bounds without the tests that settle it"
          (fun _ => text "[]" (nums B.next) uses)
          (fun _ => roundOwes inner.c [] B.next B.anext words vB.bounds whys inv uses)
        for (w, ix) in indexed whys do
          if let .addDown x _ := w then
            let wrong := whys.set ix (.addDown x [])
            addMutant "addDown" "a sum without the proof that it fits a word"
              (fun _ => text fs.text (nums B.next) uses wrong)
              (fun _ => roundOwes inner.c K B.next B.anext words vB.bounds wrong inv uses)
      addMutant "roundOwes" "a bound kept by a turn on the path its tests came out the other way"
        (fun _ => text (turnedText fs) (nums B.next) uses)
        (fun _ => roundOwes inner.c (turned fs) B.next B.anext words vB.bounds whys inv uses)
      mutateNats "roundOwes" "a bound kept by a turn said to leave another word" B.next
        (fun l => roundOwes inner.c K l B.anext words vB.bounds whys inv uses) fun l => text fs.text l uses
      mutateNats "roundOwes" "a bound kept by a turn said to leave another array" B.anext
        (fun l => roundOwes inner.c K B.next l words vB.bounds whys inv uses) fun l =>
        s!"roundOwes {inner.name} {fs.text} {nums B.next} {l} {words} {vB.bname} {whysText whys} inv{b} {usesList uses}"
      -- A side can be settled after a scratch allocation. The invariant
      -- and progress proofs refer to the layout at the start of the turn.
      let known := match vB.env with
        | .scratch entry => (fs.atState entry).proof
        | _ => fs.proof
      let term := s!" (round_sound {inner.ok} round{n} {known} {vB.hb})"
      let (some (_, x, y), true) := (guardTest, way == "go") | return term
      let some (_, side, bp) := j.bnd.progress.find? fun (b', side, _) => b' == b && settled fs side
        | throw (atSite "missing progress bound for the loop" (unit := some (b + 1)))
      let (pw, [u]) ← lift (bp.over (B.nodes.length + 1) vB.bounds 0)
        | throw (atSite "expected one BP inequality in the loop" (unit := some (b + 1)))
      let check (next : List Nat) (u : List (Nat × Nat)) := gapStep inner.c K next B.anext words vB.bounds pw x y u
      let text (next : List Nat) (u : List (Nat × Nat)) :=
        s!"gapStep {inner.name} {fs.text} {nums next} {nums B.anext} {words} {vB.bname} {whysText pw} {x} {y} {usesText u}"
      unless check B.next u do throw (atSite "a turn of the loop does not reduce the gap" (unit := some (b + 1)))
      addCheck s!"bp{n}" (text B.next u)
      addMutant "BP" "progress with no supporting bounds" (fun _ => text B.next []) (fun _ => check B.next [])
      let stalled := [x, y].foldl (fun next v => match inner.c.node v with
        | some (.wvar j) => next.set j v
        | _ => next) B.next
      let which := match side with
        | some (_, nz) => if nz then " on the nonzero side" else " on the zero side"
        | none => ""
      addMutant "BP" ("an unchanged gap" ++ which) (fun _ => text stalled u) (fun _ => check stalled u)
      pure s!" (And.intro{term} (gapStep_sound (B := lowB{b}) (r := r{i}) (σ := σ{i}) {inner.ok} bp{n} {known} {vB.hb} gap{i}))"
    let roundOf (vB : View) (fs : Facts) (way : String) (n : Nat) : GenM String := do
      if bnds.isNone then return ""
      if let (some name, true) := (vB.round, way == "go") then return s!" {name}"
      let some (_, _, _, cert) := j.bnd.round.find? fun (b', w, side, _) => b' == b && w == way && settled fs side
        | throw (atSite s!"the facts do not say what a turn of the loop keeps its bounds by where it {way}s" (unit := some (b + 1)))
      roundBy vB fs way cert n
    -- Bounds shown a side of a test at a time are had from where the
    -- path settles the side: the sides may meet before the turn ends,
    -- and what the next turn starts with does not depend on the way.
    let sideRound : View → Facts → GenM (Option (String × String)) := fun vB fs => do
      if bnds.isNone then return none
      match j.bnd.round.find? fun (b', w, side, _) => b' == b && w == "go" && side.isSome && settled fs side with
      | none => pure none
      | some (_, _, _, cert) => do
        let n ← fresh
        -- Stated with its body and its turn, which nothing here gives.
        let term := (← roundBy vB fs "go" cert n true).replace "(round_sound "
          s!"(round_sound (B := lowB{b}) (r := r{i}) (σ := σ{i}) "
        pure (some (s!"have rd{i} :={term};\n  ", s!"rd{i}"))

    let (atJ, _) ← lift (run j.μ inner.c head hd witH)
    let some (taken, exit) := (if direct then some (hd,hd) else match guardTest with
      | some _ => cforkVal j.μ inner.c z atJ <|> xorJump j.μ inner.c z atJ
      | none => cfork inner.c words atJ)
      | throw (atSite s!"no loop head branch; state: {state atJ}" (pc := atJ.pc))
    let nameT ← addState taken
    let nameX ← addState exit
    let xorHead := (xorJump j.μ inner.c z atJ).isSome
    if direct then
      let fuel := v.nodes.length + 1
      unless knowsOk v.c facts.pairs fuel count (!skip) do
        throw (atSite "the branch does not settle the count of the loop" (unit := some (b + 1)))
      addCheck s!"side{i}" s!"knowsOk {v.name} {facts.text} {fuel} {count} {boolText (!skip)}"
      unless skip do
        unless isBit v.c count do throw (atSite "the count is not Boolean" (node := count))
        addCheck s!"bit{i}" s!"isBit {v.name} {count}"
    else if guardTest.isSome then
      let check := if xorHead then "headForkOk" else "aforkValOk"
      addCheck s!"fork{i}" s!"{check} μ {inner.name} {head} {nameH} {z} {nameT} {nameX} {nums witH}"
      addMutant "GUARD" "the head branching on another node"
        (fun _ => s!"{check} μ {inner.name} {head} {nameH} {z + 1} {nameT} {nameX} {nums witH}")
        (fun _ => headForkOk j.μ inner.c head hd (z + 1) taken exit witH)
    else
      addCheck s!"fork{i}" s!"aforkOk μ {inner.name} {head} {nameH} {words} {nameT} {nameX} []"
      mutate "aforkOk" exit (fun t => aforkOk j.μ inner.c head hd words taken t []) fun t =>
        s!"aforkOk μ {inner.name} {head} {nameH} {words} {nameT} {t} []"
      addMutant "aforkOk" "the two sides of a loop's head exchanged"
        (fun _ => s!"aforkOk μ {inner.name} {head} {nameH} {words} {nameX} {nameT} []")
        (fun _ => aforkOk j.μ inner.c head hd words exit taken [])
    let fuel := B.nodes.length + 1
    let stopText := match B.stop with
      | some st => s!"(some {st})"
      | none => "none"
    let nested := nestedReq B.requires
    let reqs := downReqs B.requires
    let lv : Leaving := ⟨i, B.next, words, reqs, B.stop, hd, exit, nameX, fuel, []⟩
    let held (view : View) (fs : Facts) (n : Nat) : GenM String := do
      if let some qs := nested then return ← orderedTurn view fs fuel qs
      ({ lv with known := fs } : Leaving).held inner.c inner.name s!"{n}"
    let turnLengths (view : View) (target s : CState) (name h : String) : GenM (CState × String × String) := do
      -- An inner loop may have returned a fresh graph name for the
      -- same region. Re-establish its length on both back and exit edges.
      let mut stateR := (s,name,h)
      for (tag,q) in indexed target.tags do
        let .len a := tag | continue
        let (s,nm,h) := stateR
        let some (.len x) := s.tags[q]? | continue
        if lenTurn inner.c B.anext a x then continue
        let some (.avar k) := inner.c.node a | continue
        let some y := B.anext[k]? | continue
        if (rebind? view s x y).isNone then continue
        let t := { s with tags := s.tags.set q (.len y) }
        let (nt,ht) ← rebindLength view s t nm h x y
        stateR := (t,nt,ht)
      return stateR
    let back : View → Facts → CState → String → String → GenM String := fun vB fs sB nameB hB => do
      let n ← fresh
      -- No back edge. Check the requested result columns at the actual
      -- end of the body and keep the caller's saved prefix beneath them.
      let (hd,nameH) ← match turn with
        | .direct outputs _ => do
          let top ← outputs.mapM fun k => do
            let some x := B.nodes.findIdx? (· == .wvar k) | throw (atSite s!"missing word column {k} in the loop" (unit := some (b + 1)))
            pure (Tag.is x)
          let dest := { hd with pc := sB.pc, tags := top ++ hd.tags.drop order.length }
          modify fun w => { w with ends := (s!"once{i}",dest) :: w.ends }
          pure (dest, ← addState dest)
        | _ => pure (hd,nameH)
      -- The end of the turn read as what the body's `next` names, on the
      -- path that came here.
      let tags := (indexed sB.tags).map fun (t, q) =>
        match hd.tags.getD q .any with
        | .is vj =>
          (match inner.c.node vj with
            | some (.wvar w) =>
              (match nth? B.next w with
                | some o => if t != .is o && slotUnder j.μ inner.c fs.pairs fuel (.is o) t then .is o else t
                | none => t)
            | _ => t)
        | _ => t
      let memR := turnMem j inner.c B.anext fs.pairs fuel hd.mem sB.mem
      let sR : CState := { sB with tags := tags, mem := memR.getD sB.mem }
      let (nameR, hR) ← if sR == sB then pure (nameB, hB) else if memR.isSome then do
        let nameR ← addState sR
        unless areadOk j.μ inner.c fs.pairs fuel sB sR do
          throw (atSite s!"the end of a turn of the loop is not read as what the turn leaves; state: {state sB} as {state sR}" (unit := some (b + 1)))
        addCheck s!"read{n}" s!"areadOk μ {inner.name} {fs.text} {fuel} {nameB} {nameR}"
        if fs.isEmpty then
          mutate "areadOk" sR (fun u => areadOk j.μ inner.c fs.pairs fuel sB u)
            (fun u => s!"areadOk μ {inner.name} {fs.text} {fuel} {nameB} {u}")
        addMutant "areadOk" "a region at the end of a turn read as what the turn leaves without how the test came out"
          (fun _ => s!"areadOk μ {inner.name} [] {fuel} {nameB} {nameR}") (fun _ => areadOk j.μ inner.c [] fuel sB sR)
        pure (nameR, s!"(aread_regions{vB.layoutArg hB} {inner.ok} read{n} {vB.knownAt fs hB} {hB})")
      else do
        let nameR ← addState sR
        addCheck s!"read{n}" s!"readOk μ {inner.name} {fs.text} {fuel} {nameB} {nameR}"
        addMutant "readOk" "the end of a turn read as what the turn leaves without how the test came out"
          (fun _ => s!"readOk μ {inner.name} [] {fuel} {nameB} {nameR}") (fun _ => readOk j.μ inner.c [] fuel sB sR)
        pure (nameR, s!"(aread_under{vB.layoutArg hB} {inner.ok} read{n} {vB.knownAt fs hB} {hB})")
      let view := { vB with prior := (sB,nameB,hB) :: vB.prior }
      let stateR ← turnLengths view hd sR nameR hR
      -- A guard can return a fresh array's length as a word. CSE can
      -- leave the allocation count here, just as at loop entry.
      let (sR,nameR,hR) := stateR
      let tags := (indexed sR.tags).map fun (t,q) => Id.run do
        let some (.is x) := hd.tags[q]? | return t
        let some (.wvar w) := inner.c.node x | return t
        let some o := B.next[w]? | return t
        return if lengthSlot j.μ inner.c (.is o) t then .is o else t
      let t := {sR with tags}
      let (nt,ht) ← lengthView j view sR t nameR hR
      let (sR,nameR,hR) ← retireSuffix j hd t nt ht
      unless astepOk j.μ inner.c B.next B.anext words hd sR do
        throw (atSite s!"a turn of the loop does not end as its head one turn later; state: {state sR} against {state hd}" (unit := some (b + 1)))
      addCheck s!"step{i}" s!"astepOk μ {inner.name} {nums B.next} {nums B.anext} {words} {nameH} {nameR}"
      mutate "astepOk" sR (fun t => astepOk j.μ inner.c B.next B.anext words hd t) fun t =>
        s!"astepOk μ {inner.name} {nums B.next} {nums B.anext} {words} {nameH} {t}"
      mutateNats "astepOk" "a turn said to leave another word" B.next
        (fun l => astepOk j.μ inner.c l B.anext words hd sR) fun l =>
        s!"astepOk μ {inner.name} {l} {nums B.anext} {words} {nameH} {nameR}"
      mutateNats "astepOk" "a turn said to leave another array" B.anext
        (fun l => astepOk j.μ inner.c B.next l words hd sR) fun l =>
        s!"astepOk μ {inner.name} {nums B.next} {l} {words} {nameH} {nameR}"
      let goes ← match B.stop with
        | none => pure "rfl"
        | some st => do
          unless signOf inner.c fs.pairs fuel st == some false do
            throw (atSite "a turn of the loop comes back on a path that does not know its stop to be zero" (unit := some (b + 1)) (node := st))
          addClaim s!"goes{n}" s!"signOf {inner.name} {fs.text} {fuel} {st} = some false"
          addMutant "signOf" "a turn that comes back on the path where it stops"
            (fun _ => s!"(signOf {inner.name} {turnedText fs} {fuel} {st} == some false)")
            (fun _ => signOf inner.c (turned fs) fuel st == some false)
          pure s!"(signOf_sound {inner.ok} {fs.proof} {fuel} {st} goes{n})"
      let bound ← if direct && bnds.isNone then pure " bounds_nil" else roundOf vB fs "go" n
      pure s!"go{i} _ {← held vB fs n} {goes} {hR}{bound}"
    let out : View → Facts → CState → String → String → GenM String := fun vL fs sL nameL hL => do
      let n ← fresh
      -- A region the way out left as it was, read as what the turn
      -- leaves of it on this path.
      let view := { vL with prior := (sL,nameL,hL) :: vL.prior }
      let (sL, nameL, hL) ← match turnMem j inner.c B.anext fs.pairs fuel exit.mem sL.mem with
        | none => pure (sL, nameL, hL)
        | some mem => do
          let sR : CState := { sL with mem := mem }
          let nameR ← addState sR
          unless areadOk j.μ inner.c fs.pairs fuel sL sR do
            throw (atSite s!"a way out of a turn of the loop is not read as what the turn leaves; state: {state sL} as {state sR}" (unit := some (b + 1)))
          addCheck s!"lread{n}" s!"areadOk μ {inner.name} {fs.text} {fuel} {nameL} {nameR}"
          addMutant "areadOk" "a region on a way out read as what the turn leaves without how the test came out"
            (fun _ => s!"areadOk μ {inner.name} [] {fuel} {nameL} {nameR}") (fun _ => areadOk j.μ inner.c [] fuel sL sR)
          pure (sR, nameR, s!"(aread_regions{vL.layoutArg hL} {inner.ok} lread{n} {vL.knownAt fs hL} {hL})")
      let (sL, nameL, hL) ← turnLengths view exit sL nameL hL
      unless aleaveOk j.μ inner.c B.next B.anext words B.stop fs.pairs fuel exit sL do
        throw (atSite s!"a way out of a turn of the loop does not reach the loop's exit as the turn leaves it; state: {state sL} against {state exit}" (unit := some (b + 1)))
      addCheck s!"leave{n}"
        s!"aleaveOk μ {inner.name} {nums B.next} {nums B.anext} {words} {stopText} {fs.text} {fuel} {nameX} {nameL}"
      mutate "aleaveOk" exit (fun t => aleaveOk j.μ inner.c B.next B.anext words B.stop fs.pairs fuel t sL) fun t =>
        s!"aleaveOk μ {inner.name} {nums B.next} {nums B.anext} {words} {stopText} {fs.text} {fuel} {t} {nameL}"
      addMutant "aleaveOk" "a way out of a turn on the path where the turn goes on"
        (fun _ => s!"aleaveOk μ {inner.name} {nums B.next} {nums B.anext} {words} {stopText} {turnedText fs} {fuel} {nameX} {nameL}")
        (fun _ => aleaveOk j.μ inner.c B.next B.anext words B.stop (turned fs) fuel exit sL)
      mutateNats "aleaveOk" "a way out said to leave another word" B.next
        (fun l => aleaveOk j.μ inner.c l B.anext words B.stop fs.pairs fuel exit sL) fun l =>
        s!"aleaveOk μ {inner.name} {l} {nums B.anext} {words} {stopText} {fs.text} {fuel} {nameX} {nameL}"
      pure s!"(have l{n} := aleave_transfer (B := lowB{b}) (r := r{i}) (σ := σ{i}) {inner.ok} leave{n} {fs.proof} {hL};\n  stop{i} _ {← held vL fs n} l{n}.1 l{n}.2{← roundOf vL fs "stop" n})"
    let first ← match guardTest with
      | none => pure ""
      | some (lt, _, _) => do
        let fs : Facts := [(lt, !go, s!"g{i}")]
        let check (w a : List Nat) := firstExitOk inner.c lt fuel w a B.stop (!go)
        let text (w a : String) := s!"firstExitOk {inner.name} {lt} {fuel} {w} {a} {stopText} {boolText (!go)}"
        unless check B.next B.anext do throw (atSite "the loop does not stop with its inputs on the first exit" (unit := some (b + 1)))
        addCheck s!"first{i}" (text (nums B.next) (nums B.anext))
        mutateNats "firstExitOk" "a word changed on the first exit" B.next (fun w => check w B.anext)
          (fun w => text w (nums B.anext))
        mutateNats "firstExitOk" "an array changed on the first exit" B.anext (check B.next)
          (fun a => text (nums B.next) a)
        for (x, _) in reqs do
          addMutant "firstHeld" "a requirement said to hold on the other side of the guard"
            (fun _ => s!"knowsOk {inner.name} [({lt}, {boolText go})] {fuel} {x} true")
            (fun _ => knowsOk inner.c [(lt, go)] fuel x true)
        pure s!"  first{i} (fun r{i} σ{i} g{i} => {← held inner fs i})\n"
    let start := guardTest.toList.map fun (lt, _, _) => (lt, go, s!"g{i}")
    let body := match turn with | .direct _ (some p) => p | _ => turn
    let turnTerm ← if skip then pure "" else
      follow j innerT start { turn := some lv, back := some back, out := some out, round := some sideRound } body taken nameT s!"t{i}"
    let (exit, nameX) ← if direct && !skip then do
        let some dest := (← get).ends.lookup s!"once{i}" | throw "missing direct turn result"
        pure (dest, ← addState dest)
      else pure (exit,nameX)
    let turnTerm := if j.share && (j.satellite || !j.remotes.isEmpty) then s!"tarn_turn% ({turnTerm})"
                    else j.stepProof turnTerm
    -- After the loop: what its state ended as is the kernel's `loop`
    -- nodes, and what lay under it is as it was.
    let outNode (o : Out) : Option Nat := v.nodes.findIdx? (· == .loop b count init ainit o)
    let afterTags := exit.tags.map fun
      | .kept q => arrive.tags.getD q .any
      | .lit c => .lit c
      | .word o => .word o
      | .addr r => .addr r
      | .is vj =>
        (match inner.c.node vj with
          | some (.wvar w) => (match outNode (.word w) with
            | some o => .is o
            | none => .any)
          | _ => .any)
      | .len y =>
        (match inner.c.node y with
          | some (.avar a) => (match outNode (.arr a) with
            | some x => .len x
            | none => .any)
          | _ => .any)
      | _ => .any
    let parked := j.parked exit.mem fun off t => match t with
      | .lit n => if n == j.lo then some t else none
      | .kept i => if i == arrive.tags.length + off then lookupWord arrive.mem off else none
      | .addr _ => some t
      | .len i => do
        let some (.avar k) := inner.c.node i | none
        (outNode (.arr k)).map Tag.len
      | .is x => do
        let some (.wvar k) := inner.c.node x | none
        if order.contains k then none else
          if B.next[k]? == some x then init[k]?.map Tag.is else (outNode (.word k)).map Tag.is
      | _ => none
    let roots := borrowRoots j.k.bodies b B
    let borrowed := ainit.any fun a => (regions exit.mem).any fun
      | (_,_,.arr x) => fixedArray inner.c ainit roots a x && !(ainit.idxOf a |> fun n => (outNode (.arr n)).isSome)
      | _ => false
    let plain := parked.isEmpty && !borrowed
    let extra := if borrowed then s!" (borrowRoots lowBodies {b} lowB{b})" else ""
    let after : CState := ⟨exit.pc, afterTags, j.poolWords exit.mem ++ parked ++ viewMemAt j.lo exit.mem (fun _ x =>
      match inner.c.node x with
      | some (.avar a) => outNode (.arr a) <|> (if borrowed then ainit.find? (fun y => fixedArray inner.c ainit roots y x) else none)
      | _ => none) .leave⟩
    let exits := fun ws as_ =>
      if plain then aexitOk v.c inner.c b count ws as_ words
      else fun s t u => aexitParkOk v.c inner.c b count ws as_ B.next s t u (if borrowed then roots else [])
    let exitRule := (if plain then "aexitOk" else "aexitParkOk") ++ s!" {v.name} {inner.name} {b} {count}"
    let exitArgs := if plain then toString words else s!"lowB{b}.next"
    let exitLemma := if plain then "aexit_at" else if borrowed then s!"aexitBorrow_at (bs := lowBodies) (B := lowB{b})" else s!"aexitPark_at (B := lowB{b})"
    let exitDone := if plain then "" else s!" d{i}"
    unless exits init ainit arrive exit after do
      throw (atSite s!"the loop does not leave the state read as the kernel's nodes; state: {state exit} as {state after}" (unit := some (b + 1)))
    let nameF ← addState after
    addCheck s!"exit{i}"
      s!"{exitRule} {nums init} {nums ainit} {exitArgs} {nameA} {nameX} {nameF}{extra}"
    mutate "aexitOk" after (fun t => exits init ainit arrive exit t) fun t =>
      s!"{exitRule} {nums init} {nums ainit} {exitArgs} {nameA} {nameX} {t}{extra}"
    mutateNats "aexitOk" "a loop left as one that took another array" ainit
      (fun l => exits init l arrive exit after) fun l =>
      s!"{exitRule} {nums init} {l} {exitArgs} {nameA} {nameX} {nameF}{extra}"
    mutateNats "aexitOk" "a loop left as one that started from another word" init
      (fun l => exits l ainit arrive exit after) fun l =>
      s!"{exitRule} {l} {nums ainit} {exitArgs} {nameA} {nameX} {nameF}{extra}"
    let turned := match v.body with
      | none => s!"(turnedOf_at μ cd bodyAt{b} _ _)"
      | some n => s!"(turnedBelow_at μ cd bodyAt{b} {n} (of_decide_eq_true rfl) _ _)"
    -- Loop entry sees the current scratch layout. The surrounding bounds
    -- stay in the original layout, which is restored at the return edge.
    let (layout,hb) := v.atLayout hA
    -- What is known after the loop: its bounds, read where it ends.
    let (v', exitT) ← match bnds with
      | none => pure (v, "")
      | some (inv, ghosts) => do
        let some (_, outs, vias, cert) := j.bnd.out.find? (·.1 == key)
          | throw (atSite s!"the facts do not say what is known after the loop: {key}" (unit := some (b + 1)))
        unless exitOwes v.c inner.c b count init ainit words ghosts inv cert.whys outs vias cert.uses do
          throw (atSite s!"what is said after the loop is not owed where it ends: {key}" (unit := some (b + 1)))
        let text (ghosts : List Qty) (outs : List Bound) (uses : List (List (Nat × Nat))) : String :=
          s!"exitOwes {v.name} {inner.name} {b} {count} {nums init} {nums ainit} {words} {qtysText ghosts} inv{b} {whysText cert.whys} {boundsText outs} {boundsText vias} {usesList uses}"
        addCheck s!"exitB{i}" (text ghosts outs cert.uses)
        if let some u := noUses cert.uses then
          addMutant "exitOwes" "a bound said after a loop, owed from nothing where the loop ends"
            (fun _ => text ghosts outs u)
            (fun _ => exitOwes v.c inner.c b count init ainit words ghosts inv cert.whys outs vias u)
        if let some o := wrongBound outs then
          addMutant "exitOwes" "a bound of a loop's end said after it of another array or node"
            (fun _ => text ghosts o cert.uses)
            (fun _ => exitOwes v.c inner.c b count init ainit words ghosts inv cert.whys o vias cert.uses)
        addMutant "exitOwes" "a bound said after a loop of a length that was not fixed around it"
          (fun _ => text [] outs cert.uses)
          (fun _ => exitOwes v.c inner.c b count init ainit words [] inv cert.whys outs vias cert.uses)
        if outs.isEmpty then pure (v, "")
        else do
          modify fun w => { w with defs := w.defs ++ s!"noncomputable abbrev bnd{i} : List Bound := {v.bname} ++ {boundsText outs}\n\n" }
          let proof := s!"(exit_bounds{layout} {v.ok} {inner.ok} ({turned}.trans d{i}) exitB{i} xI{i})"
          let proof := if v.env matches .scratch _ then s!"(WordCopy.boundsAt {proof} rfl rfl)" else proof
          pure ({ v with bounds := v.bounds ++ outs, bname := s!"bnd{i}", hb := s!"b{i}" },
            s!"have b{i} := bounds_append {v.hb} {proof};\n  ")
    let (v', X, failName, onFail) ← if B.requires.isEmpty then pure (v', "fun _ => True", "_", "fun _ _ => trivial")
      else do
        let parent ← match v.body with
          | none => pure j.k.requires
          | some p => do
            let some outer := bodyAt j.k.bodies p | throw (atSite "no enclosing body" (unit := some (p + 1)))
            pure outer.requires
        let some x := parent.findSome? (fun
          | .ran x => if let some (.loop b' c' ws as_ _) := v.c.node x then
              if b == b' && count == c' && init == ws && ainit == as_ then some x else none
            else none
          | _ => none) | throw (atSite "no requirement for the loop" (unit := some (b + 1)))
        let some node := v.c.node x | throw "missing loop node"
        addClaim s!"asked{i}" s!"{v.name}.node {x} = some ({anode node})"
        let ran := s!"(aran_done{v.layoutArg hA} {v.ok} asked{i} ({turned}.trans d{i}))"
        let failed := s!"(afailed_with{v.layoutArg hA} {v.ok} asked{i} ({turned}.trans f{i}))"
        let propagate ← if skip then pure "" else match e.turn, e.refuse with
          | _, some reject => do
            reject (← orderedTurn v facts (v.nodes.length + 1) parent (some (.inr (x,failed))))
          | none, none => do
            let proof ← lift (refused j v facts x [] failed true)
            pure (atGoal j v s!"{refusalRule j.mode} {proof}")
          | some outer, none => do
            let h ← orderedTurn v facts outer.fuel parent (some (.inr (x,failed)))
            pure s!"fail{outer.i} _ {h}"
        pure ({ v' with ran := (x, ran) :: v'.ran }, "fun data => goal cd = .reverts data", s!"fail{i}",
          s!"fun _ f{i} => {propagate}")
    let (after',nf,hf,made) ← if v.body.isNone && j.k.nodes.any (fun
        | .anew n _ => (after.tags.contains (.is n) && (v.c.node n matches some (.loop ..))) ||
            (v.c.node n matches some (.alen _) | some (.ite ..))
        | _ => false) then
        news j v facts (some (arrive,nameA,hA)) 64 after nameF s!"a{i}" ""
      else pure (after,nameF,s!"a{i}","")
    -- When simplification established the same result on both sides,
    -- read the returned region as that choice before its next use.
    let alt := { after' with mem := after'.mem.map fun seg =>
      match seg.place, seg.tag with
      | .region .., .arr a =>
        match v.nodes.findIdx? (fun n => match n with
          | .aite _ x y => x == a && y == a
          | _ => false) with
        | some r => {seg with tag := .arr r}
        | none => seg
      | _, _ => seg }
    let (after', nf, hf) ← if alt != after' && areadOk j.μ v.c [] 1 after' alt then do
        let na ← addState alt
        addCheck s!"alias{i}" s!"areadOk μ {v.name} [] 1 {nf} {na}"
        mutate "areadOk" alt (fun t => areadOk j.μ v.c [] 1 after' t) fun t =>
          s!"areadOk μ {v.name} [] 1 {nf} {t}"
        pure (alt, na, s!"(aread_regions {v.ok} alias{i} known_nil {hf})")
      else pure (after', nf, hf)
    let v' := {v' with prior := (arrive,nameA,hA) :: v'.prior}
    let restTerm := made ++ (← follow j v' facts e rest after' nf hf)
    -- The body is elaborated before aentry_transfer supplies E. Fix the
    -- enclosing frame now so a direct access can reduce (aenv E ..).base.
    let frame := if j.heap then s!" (E := WordCopy.entryLayout {hA})"
      else if turnTerm.contains "litEntry_ok" then s!" (E := entryFrame {hA})" else ""
    if direct then
      let args := s!"{frame} (Lb := loopsBelow μ cd lowBodies {b}) (B := lowB{b})"
      let bounds := if bnds.isNone then "(bounds_nil (ρ := fun _ => 0))" else
        s!"(entry_bounds{layout} {v.ok} {inner.ok} entryB{i} {v.knownAt facts hA} {v.ctrH} {hb} _)"
      let entry := s!"(aentry_transfer{layout} {v.ok} {inner.ok} entry{i} {hA}) {bounds}"
      let side := s!"(knows_sound{v.layoutArg hA} {v.ok} side{i} {v.knownAt facts hA})"
      let resume := s!"(fun _ _ _ d{i} x{i} xI{i} =>\n  have a{i} := {j.stepProof s!"{exitLemma} {v.ok} {inner.ok} ({turned}.trans d{i}){exitDone} exit{i} {hA} x{i}"};\n  {exitT}{restTerm})"
      if skip then return pre ++ s!"skippedTurn{args} {qT} {entry} {side}\n  {resume}"
      return pre ++ s!"singleTurn{args} (X := {X}) {inner.ok} {qT} (reqs := {requirements reqs}) rfl rfl\n" ++
        s!"  (fun r{i} σ{i} _ t{i} i{i} go{i} {failName} =>\n  {turnTerm})\n" ++
        s!"  step{i} {entry} (booleanCount_one {v.ok} bit{i} {side})\n  {resume}\n  ({onFail})"
    if bnds.isNone then
      return pre ++
        s!"{ruleA}{frame} (Lb := loopsBelow μ cd lowBodies {b}) (B := lowB{b}) (X := {X}) {inner.ok} {qT}\n" ++
        s!"  (reqs := {requirements reqs}) rfl rfl fork{i}\n  {extraArg}(fun r{i} σ{i} _ {extraHyp}t{i} go{i} stop{i} {failName} =>\n  {turnTerm})\n" ++
        s!"  step{i} _ _ _ (aentry_transfer{layout} {v.ok} {inner.ok} entry{i} {hA}){startArg}\n  (fun _ _ _ d{i} x{i} =>\n" ++
        s!"  have a{i} := {j.stepProof s!"{exitLemma} {v.ok} {inner.ok} ({turned}.trans d{i}){exitDone} exit{i} {hA} x{i}"};\n  {restTerm})\n" ++
        s!"  ({onFail})"
    let (rule, guardProof, args, bz) := match guardTest with
      | none => (if carried.isSome then "floop_preserving" else "floop_leaves", "", "", "")
      | some _ => (if xorHead then "floop_stop_test" else "floop_stop_head", s!"guard{i} ", s!"g{i} gap{i} ",
          s!"  (gapEntry_sound{layout} {v.ok} {inner.ok} bz{i} {v.knownAt facts hA} {v.ctrH} {hb} _)\n  (by simp only [List.length_map]; exact ⟨rfl, rfl⟩)\n")
    return pre ++
      s!"{rule}{frame} (Lb := loopsBelow μ cd lowBodies {b}) (B := lowB{b}) (X := {X}) {inner.ok} {qT}\n" ++
      s!"  (reqs := {requirements reqs}) rfl rfl {guardProof}fork{i}\n{first}  {extraArg}(fun r{i} σ{i} _ {extraHyp}{args}t{i} i{i} go{i} stop{i} {failName} =>\n  {turnTerm})\n" ++
      s!"  step{i} _ _ _ (aentry_transfer{layout} {v.ok} {inner.ok} entry{i} {hA}){startArg}\n" ++
      s!"  (entry_bounds{layout} {v.ok} {inner.ok} entryB{i} {v.knownAt facts hA} {v.ctrH} {hb} _)\n{bz}  (fun _ _ _ d{i} x{i} xI{i} =>\n" ++
      s!"  have a{i} := {j.stepProof s!"{exitLemma} {v.ok} {inner.ok} ({turned}.trans d{i}){exitDone} exit{i} {hA} x{i}"};\n  {exitT}{restTerm})\n" ++
      s!"  ({onFail})"
  | .call f steps wit lands rest, s, name, h => do
    if v.body.isNone then
      let (s', name', h', made) ← news j v facts none 64 s name h ""
      if made != "" then return made ++ (← follow j v facts e (.call f steps wit lands rest) s' name' h')
    -- The JUMP to the function is a step like any other.
    let (before, nameB, hB, _, pre) ← j.walk v facts (steps + 1) wit s name h
    let v := if v.body.isNone && v.localHeap && liveCursor s.mem < liveCursor before.mem then
        { v with env := .state hB }
      else v
    let some fn := j.fns.find? (·.number == f) | throw (atSite "the plan does not have the function" (unit := some (f + 1)))
    if before.pc != fn.entry then throw (atSite "the call of the function is not at its entry" (unit := some (f + 1)) (pc := before.pc))
    -- A folded base + size can arrive as an entry at index capacity.
    -- Recover the region boundary before borrowing the caller's view.
    let (before,nameB,hB) ← if j.remotes.isEmpty || v.body.isSome then pure (before,nameB,hB) else do
      let targets := (indexed before.tags).filterMap fun
        | (.entry r _,q) => some (q,Tag.addr (r+1))
        | _ => none
      if j.heap then payloadView j v before nameB hB targets else do
        capacityCursor j v before nameB hB
    let i ← fresh
    let (inner, B) ← lift (j.inside f s!"e{i}")
    let invOf := (j.bnd.inv.find? (·.1 == f)).map (·.2)
    let cands := (v.nodes.filterMap fun
      | .call f' args aargs _ => if f' == f then some (args, aargs) else none
      | _ => none).eraseDups
    let targets := callLengths j.μ v.c before cands
    let (before,nameB,hB) ← if targets.isEmpty then pure (before,nameB,hB)
      else payloadView j v before nameB hB (targets.map fun (q,y) => (q,Tag.len y))
    let firstOf (args aargs : List Nat) : Except String CState := do
      let wn := args.length
      let an := aargs.length
      if fn.args != wn + 2 * an && !fn.hasCursor (wn + 2 * an) then throw s!"it takes {fn.args} words in the plan"
      let params ← (indexed ((before.tags.drop 1).take fn.args)).mapM fun (t, q) =>
        paramTag B wn an before.mem (q + 1) q t
      let under := (indexed (before.tags.drop (fn.args + 1))).map fun (t, q) => underTag (q + fn.args + 1) t
      -- Both static and dynamic layouts can reserve a constant pool.
      -- The callee gets no permission to read a caller's hidden array.
      -- A satellite with no local allocations can still have calls
      -- across spills. Reborrow parked scalars at their entry offsets.
      let frame := j.poolWords before.mem ++
        j.parked before.mem (fun off t =>
            if bnd t < W then some (.kept (before.tags.length + off)) else none)
      pure ⟨before.pc, before.tags.take 1 ++ params ++ under,
        frame ++ viewMemAt j.lo before.mem (fun _ => arrIn B aargs) .enter⟩
    let some (args, aargs, first) := cands.findSome? fun (args, aargs) =>
        match firstOf args aargs with
        | .ok first => if aenterOk j.μ v.c inner.c args aargs before first then some (args, aargs, first) else none
        | .error _ => none
      | throw (atSite (unit := some (f + 1)) (pc := before.pc) s!"no call of the function in the kernel takes the state; state: {state before}, read as {
          match cands.head? with
          | some (args, aargs) => (match firstOf args aargs with
            | .ok first => state first
            | .error why => why)
          | none => "(there is no such node)"}")
    let nameF ← addState first
    addCheck s!"enter{i}" s!"aenterOk μ {v.name} {inner.name} {nums args} {nums aargs} {nameB} {nameF}"
    mutate "aenterOk" first (fun t => aenterOk j.μ v.c inner.c args aargs before t) fun t =>
      s!"aenterOk μ {v.name} {inner.name} {nums args} {nums aargs} {nameB} {t}"
    mutateNats "aenterOk" "a function said to be given another word" args
      (fun l => aenterOk j.μ v.c inner.c l aargs before first) fun l =>
      s!"aenterOk μ {v.name} {inner.name} {l} {nums aargs} {nameB} {nameF}"
    mutateNats "aenterOk" "a function said to be given another array" aargs
      (fun l => aenterOk j.μ v.c inner.c args l before first) fun l =>
      s!"aenterOk μ {v.name} {inner.name} {nums args} {l} {nameB} {nameF}"
    if fn.hasCursor (args.length + 2 * aargs.length) then
      if let some (.lit x) := first.tags[fn.args]? then
        let t := { first with tags := first.tags.set fn.args (.lit (x + 32)) }
        addMutant "cursorPassed" "a scratch address a word further on" (fun _ =>
          s!"aenterOk μ {v.name} {inner.name} {nums args} {nums aargs} {nameB} {stateText t}")
          (fun _ => aenterOk j.μ v.c inner.c args aargs before t)
    -- The bounds the function starts with, owed where it is called.
    let key := s!"{v.id} {f} {keyNums args} {keyNums aargs}"
    let bnds : Option (List Bound × List Qty) ← match invOf with
      | none => pure none
      | some inv => do
        let some (_, ghosts, cert) := j.bnd.entry.find? (·.1 == key)
          | throw (atSite s!"the facts do not say what the bounds of the function are owed from where it is called: {key}" (unit := some (f + 1)))
        let (whys, uses) ← lift (cert.over (v.nodes.length + 1) v.bounds 0)
        let K := facts.pairs
        unless entryOwes v.c K v.ctr v.bounds whys inner.c args aargs args.length none ghosts inv uses do
          throw (atSite s!"the bounds of the function are not owed where it is called: {key}" (unit := some (f + 1)))
        unless ((← get).defs.splitOn s!"noncomputable abbrev inv{f} :").length > 1 do
          modify fun w => { w with defs := w.defs ++ s!"noncomputable abbrev inv{f} : List Bound := {boundsText inv}\n\n" }
        let size := args.length
        let text (given : String) (ghosts : List Qty) (uses : List (List (Nat × Nat))) : String :=
          s!"entryOwes {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} {inner.name} {given} {nums aargs} {size} none {qtysText ghosts} inv{f} {usesList uses}"
        addCheck s!"enterB{i}" (text (nums args) ghosts uses)
        if let some u := noUses uses then
          addMutant "entryOwes" "a bound a function starts with, owed from nothing"
            (fun _ => text (nums args) ghosts u)
            (fun _ => entryOwes v.c K v.ctr v.bounds whys inner.c args aargs args.length none ghosts inv u)
        mutateNats "entryOwes" "the bounds of a function said to be given another word" args
          (fun l => entryOwes v.c K v.ctr v.bounds whys inner.c l aargs l.length none ghosts inv uses) fun l =>
          s!"entryOwes {v.name} {facts.text} {optText v.ctr} {v.bname} {whysText whys} {inner.name} {l} {nums aargs} {args.length} none {qtysText ghosts} inv{f} {usesList uses}"
        pure (some (inv, ghosts))
    let innerF : View := match bnds with
      | some (inv, _) => { inner with bounds := inv, bname := s!"inv{f}", hb := s!"eI{i}", frameBounds := true }
      | none => inner
    let (layout,hb) := v.atLayout hB
    let enterT := if bnds.isSome then
        s!"have eI{i} := {j.stepProof s!"enter_bounds_at{layout} {v.ok} {inner.ok} enterB{i} {v.knownAt facts hB} {v.ctrH} {hb} e{i}"};\n  "
      else ""
    let outNode (o : Out) : Option Nat := v.nodes.findIdx? (· == .call f args aargs o)
    let applied := match v.body with
      | none => s!"acalledOf_at μ cd bodyAt{f} _"
      | some n => s!"acalledBelow_at μ cd bodyAt{f} {n} (of_decide_eq_true rfl) _"
    let parent := ((v.body.bind (bodyAt j.k.bodies)).map (·.requires)).getD j.k.requires
    let witness ← if B.requires.isEmpty then pure none else do
      let some x := parent.findSome? (fun
        | .ran x => if let some (.call f' ws as_ _) := v.c.node x then
            if f == f' && args == ws && aargs == as_ then some x else none
          else none
        | _ => none) | throw (atSite "missing requirement for the call" (unit := some (f + 1)))
      let some node := v.c.node x | throw "missing call node"
      addClaim s!"asked{i}" s!"{v.name}.node {x} = some ({anode node})"
      pure (some x)
    let reject (hf : String) : GenM String := do
      let some x := witness | throw "unexpected failure in a total function"
      let failed := s!"(acall_failed{v.layoutArg hB} {v.ok} asked{i} (({applied}).trans (applied_refused (B := lowB{f}) e{i} {hf})))"
      let h ← orderedTurn v facts (v.nodes.length + 1) parent (some (.inr (x,failed)))
      if let some outer := e.refuse then return ← outer h
      if let some outer := e.turn then return s!"fail{outer.i} _ {h}"
      return atGoal j v s!"{refusalRule j.mode} {h}"
    let ret : View → Facts → CState → String → String → GenM String := fun vR fs sL nameL hL => do
      -- A heap function returning a new array also returns its advanced
      -- cursor. Only a frame without that extra result releases scratch.
      let (sL,nameL,hL) ← if fn.results == B.next.length + 2 * B.anext.length then
        retireSuffix j first sL nameL hL
      else pure (sL,nameL,hL)
      let outputs := (indexed B.anext).filterMap fun (o,a) =>
        if (outNode (.arr a)).isSome then some o else none
      let targets := resultLengths vR sL fn.results outputs
      let (sL,nameL,hL) ← if targets.isEmpty then pure (sL,nameL,hL)
        else payloadView j vR sL nameL hL targets
      -- A fully unrolled producer may return a literal length. Give
      -- it its region interpretation before losing the callee's graph.
      let mut tags := sL.tags
      for (o,a) in indexed B.anext do
        let q := B.next.length + 2*a + 1
        let some (.lit k) := tags[q]? | continue
        if (outNode (.arr a)).isSome && lenIs j.μ inner.c (.lit k) o then
          tags := tags.set q (.len o)
      let left := {sL with tags}
      let (nameL,hL) ← lengthView j vR sL left nameL hL
      let sL := left
      -- A literal can itself be a result (e.g. the presence flag of
      -- some). Restore the projection at its own index before falling
      -- back to the tag for an unchanged caller slot.
      let afterTags := (indexed sL.tags).map fun (t,q) => Id.run do
        if let some node := B.next[q]? then
          if exactIs j.μ inner.c t node then
            if let some x := outNode (.word q) then return .is x
        return match t with
          | .kept q => before.tags.getD q .any
          | .lit c => .lit c
          | .word o => .word o
          | .addr r => .addr r
          | .len y =>
            (match (indexed B.anext).findSome? fun (o, a) => if sameLen inner.c o y then outNode (.arr a) else none with
              | some x => .len x
              | none => .any)
          | t =>
            (match (indexed B.next).findSome? fun (o, w) => if exactIs j.μ inner.c t o then outNode (.word w) else none with
              | some o => .is o
              | none => .any)
      let frame := j.poolWords sL.mem ++
        j.parked sL.mem (fun off t =>
            if t == .kept (before.tags.length + off) then lookupWord before.mem off else none)
      let root := retained j.k.bodies 12 f B.nodes []
      let extra := s!" (retained lowBodies 12 {f} lowB{f}.nodes [])"
      let after : CState := ⟨sL.pc, afterTags, frame ++ viewMemAt j.lo sL.mem (fun _ x =>
        ((B.anext.findIdx? (· == x)).bind fun a => outNode (.arr a)) <|>
          aargs.find? (arrEntry inner.c aargs (root x))) .leave⟩
      unless abackOk j.μ v.c inner.c f args aargs B.next B.anext before sL after root do
        throw (atSite s!"the function does not return the state read as the kernel's nodes; state: {state sL} as {state after}" (unit := some (f + 1)))
      let nameR ← addState after
      addCheck s!"back{i}"
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {nums B.next} {nums B.anext} {nameB} {nameL} {nameR}{extra}"
      mutate "abackOk" after (fun t => abackOk j.μ v.c inner.c f args aargs B.next B.anext before sL t root) fun t =>
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {nums B.next} {nums B.anext} {nameB} {nameL} {t}{extra}"
      mutateNats "abackOk" "a function said to return another word" B.next
        (fun l => abackOk j.μ v.c inner.c f args aargs l B.anext before sL after root) fun l =>
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {l} {nums B.anext} {nameB} {nameL} {nameR}{extra}"
      mutateNats "abackOk" "a function said to return another array" B.anext
        (fun l => abackOk j.μ v.c inner.c f args aargs B.next l before sL after root) fun l =>
        s!"abackOk μ {v.name} {inner.name} {f} {nums args} {nums aargs} {nums B.next} {l} {nameB} {nameL} {nameR}{extra}"
      let success ← orderedTurn vR fs (vR.nodes.length + 1) B.requires
      let called := s!"(({applied}).trans (applied_asked (B := lowB{f}) e{i} {success}))"
      let v := match witness with
        | none => v
        | some x => { v with ran := (x, s!"(acall_done{v.layoutArg hB} {v.ok} asked{i} {called})") :: v.ran }
      -- What is known after the call: what the function's end owes.
      let (v', backT) ← match bnds with
        | none => pure (v, "")
        | some (_, ghosts) => do
          let some (_, outs, vias, cert) := j.bnd.out.find? (·.1 == key)
            | throw (atSite s!"the facts do not say what is known after the call of the function: {key}" (unit := some (f + 1)))
          let (whys, uses) ← lift (cert.over (B.nodes.length + 1) vR.bounds 0)
          let K := fs.pairs
          unless backOwes v.c inner.c K f args aargs B.next B.anext ghosts vR.bounds whys outs vias uses do
            throw (atSite s!"what is said after the call of the function is not owed where it returns: {key}" (unit := some (f + 1)))
          let text (next : String) (ghosts : List Qty) (outs : List Bound) (uses : List (List (Nat × Nat))) : String :=
            s!"backOwes {v.name} {inner.name} {fs.text} {f} {nums args} {nums aargs} {next} {nums B.anext} {qtysText ghosts} {vR.bname} {whysText whys} {boundsText outs} {boundsText vias} {usesList uses}"
          addCheck s!"backB{i}" (text (nums B.next) ghosts outs uses)
          if let some u := noUses uses then
            addMutant "backOwes" "a bound said after a call, owed from nothing where the function returns"
              (fun _ => text (nums B.next) ghosts outs u)
              (fun _ => backOwes v.c inner.c K f args aargs B.next B.anext ghosts vR.bounds whys outs vias u)
          if let some o := wrongBound outs then
            addMutant "backOwes" "a bound of a function's end said after the call of another array or node"
              (fun _ => text (nums B.next) ghosts o uses)
              (fun _ => backOwes v.c inner.c K f args aargs B.next B.anext ghosts vR.bounds whys o vias uses)
          mutateNats "backOwes" "a bound after a call of a function said to return another word" B.next
            (fun l => backOwes v.c inner.c K f args aargs l B.anext ghosts vR.bounds whys outs vias uses) fun l =>
            text l ghosts outs uses
          addMutant "backOwes" "a bound said after a call of a length that was not fixed around it"
            (fun _ => text (nums B.next) [] outs uses)
            (fun _ => backOwes v.c inner.c K f args aargs B.next B.anext [] vR.bounds whys outs vias uses)
          if outs.isEmpty then pure (v, "")
          else do
            modify fun w => { w with defs := w.defs ++ s!"noncomputable abbrev bnd{i} : List Bound := {v.bname} ++ {boundsText outs}\n\n" }
            let proof := s!"(back_bounds_done{layout} (B := lowB{f}) {v.ok} {inner.ok} {called} backB{i} {vR.knownAt fs s!"e{i}"} {vR.hb})"
            let proof := if v.env matches .scratch _ then s!"(WordCopy.boundsAt {proof} rfl rfl)" else proof
            pure ({ v with bounds := v.bounds ++ outs, bname := s!"bnd{i}", hb := s!"b{i}" },
              s!"have b{i} := bounds_append {v.hb} {proof};\n  ")
      -- A function can return the advanced cursor even for scratch buffers.
      -- Check each extension against the suspended caller, in allocation order.
      let cursor := liveCursor before.mem
      let limit := liveCursor sL.mem
      let grew := j.heap && cursor < limit
      let (rule,caller,sizes) ← if grew then do
        let mut sizes := v.sizes
        unless (limit - cursor) % 2 == 0 do throw (atSite "partial heap allocation" (pc := before.pc))
        let mut lifted := s!"(GenArr.startGrowth {hB})"
        for d in [cursor:limit:2] do
          unless WordCopy.prefixOk d j.lo before do
            throw (atSite "live pointer beyond the caller's heap" (pc := before.pc))
          let claim := fun k => s!"WordCopy.prefixOk {k} {j.lo} {nameB}"
          addCheck s!"callPrefix{i}_{d}" (claim d)
          addMutant "callPrefix" "drop a caller region" (fun _ => claim (d-1))
            (fun _ => WordCopy.prefixOk (d-1) j.lo before)
          let origin := (vR.sizes.lookup d).getD hL
          sizes := (d,origin) :: sizes
          let size := s!"(WordCopy.layoutOf {origin}).cap {d+1}"
          lifted := s!"(GenArr.grow (size := {size}) callPrefix{i}_{d} {lifted} rfl (fun _ => rfl))"
        pure ("GenArr.backExtended", lifted, sizes)
      else pure ("abackBorrow_at_done",hB,v.sizes)
      -- Subsequent calls consume bounds in the caller's new layout.
      let v' := if grew && v.body.isNone && !v'.bounds.isEmpty then
          { v' with hb := s!"(WordCopy.boundsAt (env := WordCopy.layoutOf a{i}) {v'.hb} rfl rfl)" }
        else v'
      -- Transport earlier tests as well as bounds. Later guards and
      -- returns can depend on facts from both sides of the call.
      let facts := if grew && v.body.isNone then facts.atState s!"a{i}" else facts
      let v' := if grew then
          { v' with
            sizes, env := if v.body.isSome then v.env else .state s!"a{i}"
            ran := if v.body.isSome then v'.ran else v'.ran.map fun (x,h) => (x,transport "WordCopy.ranAt" s!"a{i}" h) }
        else v'
      let restTerm ← follow j v' facts e rest after nameR s!"a{i}"
      pure s!"have a{i} := {j.stepProof s!"{rule} (bs := lowBodies) (B := lowB{f}) {v.ok} {inner.ok} {called} back{i} {caller} {hL}"};\n  {backT}{restTerm}"
    let fnTerm ← match j.remotes.find? (·.number == f) with
      | none => follow j innerF [] { ret := some ret, refuse := some reject } fn.plan first nameF s!"e{i}"
      | some link => do
        -- Header slots may be absent from the view. Scratch starts after
        -- the last live region, even when the indices have gaps.
        let .lit r :: tail := first.tags | throw "satellite needs a literal return PC"
        if let [y] := B.anext then
          let .addr k :: .len x :: cursor :: under := tail | throw "bad array input"
          unless args.isEmpty && aargs.length == 1 do throw "expected one array"
          unless Dense.transformLen j.k.bodies f B.nodes inner.c y x do
            throw (atSite "the remote function does not preserve the input length" (unit := some (f + 1)))
          let last : CState := ⟨r,.addr k :: .len y :: under,⟨.region k j.lo,0,.arr y,0⟩::first.mem⟩
          let nameL ← addState last
          let ns := s!"ArtifactSat{link.satellite}"
          let next ← ret innerF [] last nameL s!"remote{i}"
          pure <| s!"Dense.stubArray (bs := lowBodies) (f := {f}) (addr := {link.addr}) (code := {ns}.code) " ++
            s!"{Gen.stubPCs link.pc} (t := {link.pc+12}) (e := {first.pc}) (r := {r}) (lo := {j.lo}) (region := {liveCursor first.mem}) " ++
            s!"(done := {first.pc+24}) (i := {k}) (a := {x}) (y := {y}) " ++
            s!"(rest := {list (under.map tag)}) (cursor := {tag cursor}) (view := {nameF}.mem) {inner.ok} {qT}\n  " ++
            s!"(fun _ => Dense.certified {ns}.nonempty (by decide +kernel) (by decide +kernel)) (Pins.pin{link.satellite} (chain := cd.chain)) " ++
            s!"(by decide +kernel) (by decide +kernel) {link.route}" ++
            String.join (List.replicate 13 " (by decide +kernel)") ++ s!" e{i} fun _ remote{i} =>\n  {next}"
        else
          let ts := tail.take args.length
          let cursor :: under := tail.drop args.length | throw "missing satellite scratch"
          unless aargs.isEmpty && B.anext.isEmpty && fn.args == args.length+1 do
            throw (trialError "GenArr" "satellite" "unsupported satellite argument shape" (expected := true))
          let last : CState := ⟨r,B.next.map Tag.is ++ under,first.mem⟩
          let nameL ← addState last
          let ns := s!"ArtifactSat{link.satellite}"
          let endPc := link.pc + 10 + 8 * B.next.length
          let next ← ret innerF [] last nameL s!"remote{i}"
          let some (.push width,_) := inner.c.instr (link.pc-27) | throw "missing satellite input length"
          let w := width / 32 - fn.args
          pure <| s!"Dense.stubArr (args := GenArr.frameArgs e{i}) (w := {w}) (bs := lowBodies) (f := {f}) (next := lowB{f}.next) (addr := {link.addr}) (code := {ns}.code) " ++
            s!"{Gen.stubPCs link.pc} (t := {endPc}) (e := {first.pc}) (r := {r}) (lo := {j.lo}) (region := {liveCursor first.mem}) " ++
            s!"(ts := {list (ts.map tag)}) (rest := {nameF}.tags.drop {args.length+2}) (cursor := {tag cursor}) (view := {nameF}.mem) {inner.ok} {qT}\n  " ++
            s!"(Dense.certified {ns}.nonempty (by decide +kernel) (by decide +kernel)) (Pins.pin{link.satellite} (chain := cd.chain)) " ++
            s!"(by rw [List.length_map]; decide +kernel) (by decide +kernel) {link.route}" ++
            String.join ((List.range 11).map fun n =>
              if [0,2,3].contains n then " (by rw [List.length_map]; decide +kernel)" else " (by decide +kernel)") ++ s!" e{i} fun _ remote{i} =>\n  {next}"
    return pre ++
      s!"have e{i} := {j.stepProof s!"aenter_transfer{layout} (Lb := loopsBelow μ cd lowBodies {f}) {v.ok} {inner.ok} enter{i} {hB}"};\n  {enterT}{fnTerm}"
  | .ways .., _, _, _ => throw "a jump by a table in a kernel that keeps arrays"
  | .into, _, _, _ | .block _, _, _, _ => throw "INTO or BLOCK outside two tests that lead to one block"

/-! ### The file -/

/-- The definitions of the check: the bytes, the kernel's nodes and
    bodies written out, the tries and the contexts. -/
def defs (j : Job) (codeHex : String) (splitProof direct : Bool := false) : Except String String := do
  let k := j.k
  let codeText := String.ofList (codeHex.toList.filter Char.isAlphanum)
  let mut out := s!"/-- Bytecode length in bytes. -/\nnoncomputable def codeLen : Nat := {j.code.length}\n\n" ++
    s!"/-- The bytecode as one big-endian number. -/\nnoncomputable def codeNat : Nat :=\n  0x{codeText}\n\n" ++
    "/-- The deployed bytes. Irreducible so that only the kernel ever expands them. -/\n" ++
    "@[irreducible] noncomputable def code : List Nat := bytesOf codeLen codeNat\n\n" ++
    "/-! The kernel's nodes and bodies, written out: the checks run against these. -/\n\n"
  out := out ++ s!"noncomputable def lowNodes : List Node := {nodesText k.nodes}\n\n"
  for (B, b) in indexed k.bodies do
    let stop := match B.stop with
      | some st => s!"(some {st})"
      | none => "none"
    out := out ++ s!"noncomputable def lowBody{b} : List Node := {nodesText B.nodes}\n\n" ++
      s!"noncomputable def lowB{b} : Body := ⟨lowBody{b}, {nums B.next}, {nums B.anext}, {asksText B.requires}, {stop}⟩\n\n"
  out := out ++ s!"noncomputable def lowBodies : List Body := {list ((List.range k.bodies.length).map fun b => s!"lowB{b}")}\n\n"
  out := out ++ trieDef true s!"graphT" "Node" anode (ofList k.nodes)
  for (B, b) in indexed k.bodies do
    out := out ++ trieDef true s!"bodyT{b}" "Node" anode (ofList B.nodes)
  out := out ++ trieDef true s!"tableT" "(Instr × Nat)" (fun (i, len) => s!"{instr i}, {len}") j.table ++
    s!"abbrev ctx : Ctx := ⟨graphT, {k.nodes.length}, tableT, {j.stop}, code, {nums k.outs}⟩\n\n"
  for (B, b) in indexed k.bodies do
    out := out ++ s!"abbrev inside{b} : Ctx := ⟨bodyT{b}, {B.nodes.length}, ctx.table, ctx.stop, ctx.code, []⟩\n\n"
  out := out ++ "theorem graph_ok : graphOk lowNodes ctx.graph ctx.nodes = true := by decide +kernel\n\n" ++
    tableProof j.code j.stop "tableT" "tableOk ctx.table ctx.stop ctx.code 0 0" ++
    "theorem code_ok : ctx.code = code := rfl\n\n" ++
    "theorem ctx_ok : CtxOk lowNodes ctx := ⟨graph_ok, table_ok⟩\n\n"
  for (_, b) in indexed k.bodies do
    out := out ++ s!"theorem inside{b}_ok : CtxOk lowBody{b} inside{b} := ⟨by decide +kernel, table_ok⟩\n\n" ++
      s!"theorem bodyAt{b} : bodyAt lowBodies {b} = some lowB{b} := rfl\n\n"
  let lens := if j.heap then heapLengths k.nodes else (k.nodes.filterMap fun
    | .anew n _ => some n
    | _ => none)
  out := out ++ "/-- What the bodies compute. -/\nabbrev sem (cd : Call) : Loops := loopsOf μ cd lowBodies\n\n"
  if j.heap then
    out := out ++ s!"noncomputable def lengths : List Nat := {nums lens}\n\n" ++
      "noncomputable def caps (cd : Call) (r : Nat) := if r % 2 = 0 then 1 else nth (lengths.map (den μ cd (sem cd) noEnv lowNodes)) (r / 2)\n\n" ++
      s!"abbrev env (cd : Call) : Env := laid {j.lo} (caps cd)\n\n" ++
      "theorem code_short : ctx.code.length < W := by\n  change code.length < W\n  rw [code, bytesOf_length]\n  decide +kernel\n\n" ++
      "theorem payloadCap (cd : Call) (i n : Nat) (h : nth? lengths i = some n) :\n" ++
      "    nth (lengths.map (den μ cd (sem cd) noEnv lowNodes)) i = den μ cd (sem cd) (env cd) lowNodes n :=\n" ++
      "  (nth_map (den μ cd (sem cd) noEnv lowNodes) lengths i n h).trans\n" ++
      s!"    (den_laid μ cd (sem cd) {j.lo} (caps cd) lowNodes n).symm\n\n"
    -- Resolve the physical slot before comparing denotations. Reducing
    -- the graph during unification can dwarf the whole loop proof.
    out := out ++ "theorem heapLookup (cd : Call) (i : Nat) :\n" ++
      "    (env cd).cap (2*i+1) = nth (lengths.map (den μ cd (sem cd) noEnv lowNodes)) i := by\n" ++
      "  change (if (2*i+1)%2 = 0 then 1 else nth _ ((2*i+1)/2)) = _\n" ++
      "  rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]\n\n"
    for (n, r) in indexed lens do
      let proof := s!"payloadCap cd {r} {n} rfl"
      let rhs := s!"(heapLookup cd {r}).trans ({proof})"
      out := out ++ s!"theorem cap{r} (cd : Call) : (env cd).cap {2*r+1} = den μ cd (sem cd) (env cd) lowNodes {n} := {rhs}\n\n"
  else if splitProof && !lens.isEmpty then
    -- Project the node ID before referring to its denotation. Comparing
    -- two capacities by reduction can otherwise evaluate the entire graph.
    out := out ++ s!"noncomputable def lengths : List Nat := {nums lens}\n\n" ++
      "noncomputable def caps (cd : Call) (r : Nat) := nth (lengths.map (den μ cd (sem cd) noEnv lowNodes)) r\n\n" ++
      s!"abbrev env (cd : Call) : Env := laid {j.lo} (caps cd)\n\n" ++
      "theorem cap_at (cd : Call) (i n : Nat) (h : nth? lengths i = some n) :\n" ++
      "    (env cd).cap i = den μ cd (sem cd) (env cd) lowNodes n :=\n" ++
      "  (nth_map (den μ cd (sem cd) noEnv lowNodes) lengths i n h).trans\n" ++
      s!"    (den_laid μ cd (sem cd) {j.lo} (caps cd) lowNodes n).symm\n\n"
    for (n, r) in indexed lens do
      out := out ++ s!"theorem cap{r} (cd : Call) : (env cd).cap {r} = den μ cd (sem cd) (env cd) lowNodes {n} := cap_at cd {r} {n} rfl\n\n"
  else
    -- Each length is a definition of its own that nothing unfolds, so that
    -- the elaborator never evaluates a node to tell which region is which.
    for (n, r) in indexed lens do
      out := out ++ s!"@[irreducible] noncomputable def capOf{r} (cd : Call) : Nat := den μ cd (sem cd) noEnv lowNodes {n}\n\n"
    out := out ++
      "/-- How many words each region is: what its array is made with. -/\n" ++
      s!"noncomputable def caps ({if lens.isEmpty then "_cd" else "cd"} : Call) : Nat → Nat := fun r =>\n  nth {list ((indexed lens).map fun (_, r) => s!"capOf{r} cd")} r\n\n" ++
      s!"/-- The regions, one after another from offset {j.lo} on. -/\n" ++
      s!"abbrev env (cd : Call) : Env := laid {j.lo} (caps cd)\n\n"
    for (n, r) in indexed lens do
      out := out ++ s!"theorem cap{r} (cd : Call) : (env cd).cap {r} = den μ cd (sem cd) (env cd) lowNodes {n} := by\n" ++
        s!"  rw [den_laid]\n  show capOf{r} cd = _\n  unfold capOf{r}\n  rfl\n\n"
  let fixed := if direct then j.fixedRegions else []
  for ((base,_,_),r) in indexed fixed do
    out := out ++ s!"theorem fixedBase{r} (cd : Call) : (env cd).base {r} = {base} := "
    match r with
    | 0 => out := out ++ "rfl\n\n"
    | p+1 =>
      let some (_,n,k) := fixed[p]? | throw "missing previous region"
      out := out ++ s!"by\n  change (env cd).base {p} + 32 * (env cd).cap {p} = _\n" ++
        s!"  rw [fixedBase{p}, cap{p}, den_num μ cd (sem cd) (env cd) lowNodes (r := {n}) (c := {k}) (by decide +kernel)]\n\n"
  out := out ++ s!"/-- What the kernel asks. -/\nnoncomputable abbrev reqs : List Req := {asksText k.requires}\n\n" ++
    "/-- What the kernel does, with its regions laid. -/\n" ++
    "abbrev goal (cd : Call) : Outcome := " ++
    returnGoal j.mode "(outcomeOf μ cd (sem cd) (env cd) lowNodes ctx.outs reqs)" ++ "\n\n"
  return out

/-- The copy's Q line lists only nonzero tests. Insert each loop
    requirement at its source position using the proposed map. The upper
    check verifies the loop, its arguments and the order of all tests. -/
def withRuns (M : Trie Nat) : List Req → List Req → Except String (List Req)
  | [], [] => pure []
  | .ran r :: rs, ws => do
    let some w := M.get r | throw (atSite "no copy of a required loop" (node := r))
    return .ran w :: (← withRuns M rs ws)
  | .nonzero .. :: rs, w :: ws => do return w :: (← withRuns M rs ws)
  | _, _ => throw "the requirements of the source and copy do not match"

def jobOf (src : Kernel.Compiled) (codeHex factsText planText lowText : String) : Except String (Job × Plan) := do
  let k ← parseLow src.modulus lowText
  let maps := parseMaps factsText
  let some (_, m) := maps.find? (·.1 == 0) | throw "no map of the kernel"
  let k := { k with requires := ← withRuns (mapTrie m) src.requires k.requires }
  let code := fromHex codeHex
  let (table, stop) := tableOf code
  let (lo, lines) ← match planText.splitOn "\n" with
    | l :: rest =>
      if l.startsWith "REGIONS" then pure ((nats l).getD 0 32, rest)
      else throw "the plan of a kernel that keeps arrays starts with REGIONS"
    | [] => throw "an empty plan"
  let seeds := lines.filterMap fun l =>
    match words l with
    | ["SEED", b, off] => do return (← b.toNat?, ← off.toNat?)
    | _ => none
  let mut pool := []
  let mut cursor := 0
  for _ in [:stop] do
    let some (.push _, bytes) := table.get cursor | break
    if bytes ≤ 12 then break
    let some (.push off, width) := table.get (cursor+bytes) | break
    if table.get (cursor+bytes+width) != some (.mstore,1) || off < 32 || off+32 > lo then break
    pool := off :: pool
    cursor := cursor+bytes+width+1
  let (plan, after) ← parsePlan k.modulus (lines.filter fun l => !l.startsWith "SEED ")
  -- A linked transfer is a distinct routine with no source-level FN.
  -- Check the decoded call sites against the linker manifest before
  -- parsing ordinary functions. This is structural validation only.
  let fns ← match after.filter (·.startsWith "TRANSFER ") with
    | [] => parseFns k.modulus after
    | [line] => do
      let [entry, count] := nats line | throw "malformed TRANSFER"
      let c : Ctx := ⟨.nil,0,table,stop,code,[]⟩
      let mut sites := 0
      for pc in [:stop] do
        if c.instr pc == some (.push (pc+7),3) && WordCopy.sharedCopy c pc entry then
          sites := sites + 1
      unless sites != 0 && sites == count do throw s!"TRANSFER at {entry}: expected {count} sites, found {sites}"
      parseFns k.modulus (after.filter fun l => !l.startsWith "TRANSFER ")
    | _ => throw "duplicate TRANSFER"
  let loops (ns : List Node) : Nat := (ns.filter fun | .loop _ _ _ _ (.arr _) => true | _ => false).length
  let fuel := (k.nodes :: k.bodies.map (·.nodes)).foldl (fun m ns => max m (loops ns)) 0 + 1
  let inside (B : Body) : Ctx := ⟨ofList B.nodes, B.nodes.length, table, stop, code, []⟩
  let kept := k.bodies.foldl (fun (K : List (List Nat)) B =>
    K ++ [if !B.requires.isEmpty then [] else (List.range B.anext.length).filter fun a => keepOkA ⟨K, [], 0⟩ (inside B) fuel B.anext [a]]) []
  -- A body that copies does from an offset that is a number of its own.
  let copies := (indexed k.bodies).filterMap fun (B, b) =>
    (B.nodes.findSome? fun
      | .num o => if copyBodyOk (inside B) B o then some o else none
      | _ => none).map fun o => (b, o)
  let keeps : Keeps := ⟨kept, copies, k.bodies.length⟩
  -- Only retain spill candidates with a literal reload somewhere in
  -- the code. Packed hash inputs also occupy literal memory offsets.
  let reloads := ((List.range stop).filterMap fun pc => do
    let some (.push off,n) := table.get pc | none
    guard (off ≥ 32 && off + 32 ≤ lo && off % 32 == 0 && table.get (pc+n) == some (.mload,1))
    return off).eraseDups
  return (⟨k.modulus, k, src, maps, keeps, fuel, code, table, stop, parseWits factsText, fns, lo,
    ← parseBounds factsText, seeds, pool,
    (List.range stop).any fun pc => match table.get pc with
      | some (.dup 1,1) => (Rom.trace ⟨.nil,0,table,stop,code,[]⟩ WordCopy.reserveCode pc).isSome
      | some (.dup 3,1) => (Rom.trace ⟨.nil,0,table,stop,code,[]⟩ WordCopy.seedCode pc).isSome
      | _ => false, [], false, false, [], none, reloads, returnMode planText⟩, plan)

/-- The start: word 0 of memory is 0, and the regions whose lengths are
    literals are new. -/
def start (j : Job) : GenM (CState × String × String × String) := do
  let s1 : CState := ⟨0, [], [Seg.word 0 (.lit 0)]⟩
  let name1 ← addState s1
  addCheck "zero" s!"zeroOk s {name1}"
  addMutant "zeroOk" "word 0 of memory said to hold another word"
    (fun _ => "zeroOk s (⟨0, [], [Seg.word 0 (.lit 1)]⟩ : CState)")
    (fun _ => zeroOk ⟨0, [], []⟩ ⟨0, [], [Seg.word 0 (.lit 1)]⟩)
  news j j.top [] none 64 s1 name1 "h0" ""

/-! ### The upper check

The copy computes the kernel (`RefineArr.lean`): each unit's nodes in
pieces of 400, what each body leaves, the arrays each keeps, then the
outputs and what is asked. -/

/-- A unit of the kernel beside the same unit of the copy. -/
structure Side where
  tag : String
  src : Ctx
  low : Ctx
  map : Trie Nat
  nodes : List Node
  srcName : String
  lowName : String
  mapName : String
  body : Option Nat

def Job.mapOf (j : Job) (u : Nat) : Except String (Trie Nat) :=
  match j.maps.find? (·.1 == u) with
  | some (_, m) => .ok (mapTrie m)
  | none => .error (atSite "the facts do not say where the nodes are in the copy" (unit := u))

/-- The kernel, then each body. -/
def Job.sides (j : Job) : Except String (List Side) := do
  unless j.src.bodies.length == j.k.bodies.length do
    throw s!"the copy has {j.k.bodies.length} bodies, the kernel {j.src.bodies.length}"
  let top : Side := ⟨"K", ⟨ofList j.src.nodes, j.src.nodes.length, j.table, j.stop, j.code, j.src.outs⟩, j.top.c,
    ← j.mapOf 0, j.src.nodes, "src", "ctx", "mapT", none⟩
  let rest ← (indexed j.src.bodies).mapM fun (B, b) => do
    let (v, _) ← j.inside b
    pure (⟨s!"B{b}", ⟨ofList B.nodes, B.nodes.length, j.table, j.stop, j.code, []⟩, v.c, ← j.mapOf (b + 1), B.nodes,
      s!"src{b}", s!"inside{b}", s!"mapT{b}", some b⟩ : Side)
  return top :: rest

def mapText (m : Trie Nat) : String := s!"(({trie toString m}) : Trie Nat)"

def pairText (p : Nat × Nat) : String := s!"({p.1}, {p.2})"

def keepsText (K : Keeps) : String :=
  s!"(⟨{list (K.kept.map nums)}, {list (K.copies.map pairText)}, {K.level}⟩ : Keeps)"

/-- The certificate of the loops as a unit is checked against it: a body
    against the bodies before it. -/
def Side.keeps (sd : Side) (K : Keeps) : Keeps :=
  match sd.body with
  | some b => K.upTo b
  | none => K

def Side.keepsName (sd : Side) : String :=
  match sd.body with
  | some b => s!"(keeps.upTo {b})"
  | none => "keeps"

def stopText : Option Nat → String
  | some st => s!"(some {st})"
  | none => "none"

/-- The kernel's nodes and bodies written out, the tries, the maps and
    the arrays each body keeps. -/
def upperDefs (j : Job) : Except String String := do
  let k := j.src
  let mut out := "/-! The kernel's nodes and bodies, written out, and where each node is in\n" ++
    "the copy the checks above ran against. -/\n\n" ++
    s!"noncomputable def srcNodes : List Node := {nodesText k.nodes}\n\n"
  for (B, b) in indexed k.bodies do
    out := out ++ s!"noncomputable def srcBody{b} : List Node := {nodesText B.nodes}\n\n" ++
      s!"noncomputable def srcB{b} : Body := ⟨srcBody{b}, {nums B.next}, {nums B.anext}, {asksText B.requires}, {stopText B.stop}⟩\n\n"
  out := out ++ s!"noncomputable def srcBodies : List Body := {list ((List.range k.bodies.length).map fun b => s!"srcB{b}")}\n\n"
  out := out ++ trieDef true s!"srcT" "Node" anode (ofList k.nodes)
  for (B, b) in indexed k.bodies do
    out := out ++ trieDef true s!"srcT{b}" "Node" anode (ofList B.nodes)
  out := out ++ s!"abbrev src : Ctx := ⟨srcT, {k.nodes.length}, ctx.table, ctx.stop, ctx.code, {nums k.outs}⟩\n\n"
  for (B, b) in indexed k.bodies do
    out := out ++ s!"abbrev src{b} : Ctx := ⟨srcT{b}, {B.nodes.length}, ctx.table, ctx.stop, ctx.code, []⟩\n\n"
  out := out ++ "theorem src_ok : CtxOk srcNodes src := ⟨by decide +kernel, table_ok⟩\n\n"
  for (_, b) in indexed k.bodies do
    out := out ++ s!"theorem src{b}_ok : CtxOk srcBody{b} src{b} := ⟨by decide +kernel, table_ok⟩\n\n" ++
      s!"theorem srcAt{b} : bodyAt srcBodies {b} = some srcB{b} := rfl\n\n"
  out := out ++ s!"/-- What the kernel asks. -/\nnoncomputable abbrev srcReqs : List Req := {asksText k.requires}\n\n"
  out := out ++ trieDef true s!"mapT" "Nat" toString (← j.mapOf 0)
  for (_, b) in indexed k.bodies do
    out := out ++ trieDef true s!"mapT{b}" "Nat" toString (← j.mapOf (b + 1))
  out := out ++ "/-- The arrays every turn of each body leaves as they were, and the bodies\n" ++
    "    that copy the call's data, each with the offset it copies from. -/\n" ++
    s!"noncomputable def keeps : Keeps := ⟨{list (j.keeps.kept.map nums)}, {list (j.keeps.copies.map pairText)}, {j.keeps.level}⟩\n\n"
  return out

/-- Only projections that are unchanged on success, with a matching
    requirement already passed. The kernel checks every root used. -/
def Job.afterRuns (j : Job) (K : Keeps) (ir : List Node) (qs : List Req) : Keeps :=
  (indexed ir).foldl (fun R (nd,x) =>
    match nd with
    | .loop b _ _ _ (.arr p) =>
      if !keepsAt R b p && retained j.k.bodies K.level K.level ir qs x != x then
        { R with kept := R.kept.set b (p :: keptOf R b) }
      else R
    | _ => R) K

def Job.staged (j : Job) (top : Side) : Bool :=
  !nodesOkA j.keeps top.src top.low top.map j.fuel 0 j.src.nodes.length

/-- Check the inputs to each possible failure before admitting its
    successful projections. No later alias can justify an earlier test. -/
def stages (j : Job) (top : Side) : Except String String := do
  let mut out := ""
  let mut steps := "  have pass0 : askedAt μ cd (sem cd) noEnv lowNodes [] = askedAt μ cd (sem cd) noEnv srcNodes [] := Eq.refl none\n"
  let mut lo := 0
  let mut i := 0
  for hi in (indexed j.src.requires).filterMap (fun (q,x) => if q matches .ran _ then some (x+1) else none) ++
      [j.src.requires.length] do
    let ws := j.k.requires.take lo
    let R := j.afterRuns j.keeps j.k.nodes ws
    let rs := (j.src.requires.take hi).drop lo
    let us := (j.k.requires.take hi).drop lo
    let last := hi == j.src.requires.length && !(rs.getLast? matches some (.ran _))
    let n := if last then j.src.nodes.length else rs.foldl (fun a q => match q with
      | .ran x => max a (x+1)
      | .nonzero x _ args => args.foldl (fun m i => max m (i+1)) (max a (x+1))
      | _ => a) 0
    unless rootsOk j.k.bodies j.k.nodes top.low j.keeps R j.fuel ws do
      throw (atSite s!"cannot validate successful projections after requirement {lo}" (unit := some 0))
    unless nodesOkA R top.src top.low top.map j.fuel 0 n && reqsRanOkA R top.src top.low top.map j.fuel n rs us do
      throw s!"upper check failed on requirements {lo} to {hi} with {n} nodes, {keepsText R}"
    out := out ++ s!"noncomputable def passed{i} : Keeps := {keepsText R}\n\n" ++
      s!"theorem roots{i} : rootsOk lowBodies lowNodes ctx keeps passed{i} {j.fuel} {asksText ws} = true := by decide +kernel\n\n" ++
      s!"theorem nodes{i} : nodesOkA passed{i} src ctx mapT {j.fuel} 0 {n} = true := by decide +kernel\n\n" ++
      s!"theorem asks{i} : reqsRanOkA passed{i} src ctx mapT {j.fuel} {n} {asksText rs} {asksText us} = true := by decide +kernel\n\n"
    steps := steps ++ s!"  have pass{i+1} := prefix_agree src_ok ctx_ok pass{i} (roots_ok (μ := μ) (bs := lowBodies) (K := keeps) ctx_ok (loops_same cd).2 roots{i}) (covA_of nodes{i}) asks{i}\n"
    if last then
      steps := steps ++ s!"  exact outputs_agree src_ok ctx_ok pass{i+1} (fun h => roots_ok (μ := μ) (bs := lowBodies) (K := keeps) ctx_ok (loops_same cd).2 roots{i} (askedAt_prefix (qs := {asksText ws}) (rs := {asksText us}) h)) (covA_of nodes{i}) outs_up\n\n"
    i := i+1
    lo := hi
  return out ++ "theorem staged (cd : Call) : outcomeOf μ cd (sem cd) noEnv lowNodes ctx.outs reqs = outcomeOf μ cd (sem cd) noEnv srcNodes src.outs srcReqs := by\n" ++ steps

/-- A store into a successful projection can follow a failing nested
    loop. Check each test using only previously successful projections. -/
def afterEntry (j : Job) (sd : Side) : Option String := do
  let b ← sd.body
  let B ← bodyAt j.src.bodies b
  let C ← bodyAt j.k.bodies b
  let K := sd.keeps j.keeps
  let R := j.afterRuns K C.nodes C.requires
  let n := sd.nodes.length
  guard (B.next.length == C.next.length && B.requires.length == C.requires.length)
  guard (rootsOk j.k.bodies C.nodes sd.low K R j.fuel C.requires)
  guard (nodesOkA R sd.src sd.low sd.map j.fuel 0 n && endsOkA R sd.low sd.map j.fuel n { B with requires := [] } { C with requires := [] } sd.src R)
  guard (keepOkA K sd.low j.fuel C.anext (keptOf j.keeps b) && copyOkB j.keeps sd.low b C)
  let both := s!"src{b} inside{b} mapT{b} {j.fuel}"
  guard (C.requires.isEmpty || (keptOf j.keeps b).isEmpty)
  let mut out := ""
  let mut steps := s!"  have pass0 : askedAt μ cd (loopsBelow μ cd lowBodies {b}) e lowBody{b} [] = askedAt μ cd (loopsBelow μ cd lowBodies {b}) e srcBody{b} [] := Eq.refl none\n"
  let mut lo := 0
  let mut i := 0
  for hi in (indexed B.requires).filterMap (fun (q,x) => if q matches .ran _ then some (x+1) else none) ++ [B.requires.length] do
    if hi == lo then continue
    let ws := C.requires.take lo
    let A := j.afterRuns K C.nodes ws
    let rs := (B.requires.take hi).drop lo
    let us := (C.requires.take hi).drop lo
    let cut := rs.foldl (fun a q => match q with
      | .ran x => max a (x+1)
      | .nonzero x _ args => args.foldl (fun m i => max m (i+1)) (max a (x+1))
      | _ => a) 0
    guard (rootsOk j.k.bodies C.nodes sd.low K A j.fuel ws &&
      nodesOkA A sd.src sd.low sd.map j.fuel 0 cut && reqsRanOkA A sd.src sd.low sd.map j.fuel cut rs us)
    let key := s!"B{b}_{i}"
    out := out ++ s!"noncomputable def prior{key} : Keeps := {keepsText A}\n\n" ++
      s!"theorem root{key} : rootsOk lowBodies lowBody{b} inside{b} {sd.keepsName} prior{key} {j.fuel} {asksText ws} = true := by decide +kernel\n\n" ++
      s!"theorem pre{key} : nodesOkA prior{key} {both} 0 {cut} = true := by decide +kernel\n\n" ++
      s!"theorem ask{key} : reqsRanOkA prior{key} {both} {cut} {asksText rs} {asksText us} = true := by decide +kernel\n\n"
    steps := steps ++ s!"  have pass{i+1} := prefix_agree src{b}_ok inside{b}_ok pass{i} (roots_ok (μ := μ) (bs := lowBodies) (K := keeps.upTo {b}) inside{b}_ok hk root{key}) (covA_of pre{key}) ask{key}\n"
    lo := hi
    i := i+1
  return out ++ s!"theorem passes{b} (cd : Call) (hk : LoopsKeep cd (keeps.upTo {b}) (loopsBelow μ cd lowBodies {b})) (e : Env) :\n" ++
    s!"    askedAt μ cd (loopsBelow μ cd lowBodies {b}) e lowBody{b} lowB{b}.requires = askedAt μ cd (loopsBelow μ cd lowBodies {b}) e srcBody{b} srcB{b}.requires := by\n" ++
    steps ++ s!"  exact pass{i}\n\n" ++
    s!"noncomputable def after{b} : Keeps := {keepsText R}\n\n" ++
    s!"theorem postRoot{b} : rootsOk lowBodies lowBody{b} inside{b} {sd.keepsName} after{b} {j.fuel} lowB{b}.requires = true := by decide +kernel\n\n" ++
    s!"theorem afterRun{b} : nodesOkA after{b} {both} 0 {n} = true := by decide +kernel\n\n" ++
    s!"theorem upEnds{b} : endsOkA after{b} inside{b} mapT{b} {j.fuel} {n} \{ srcB{b} with requires := [] } \{ lowB{b} with requires := [] } src{b} after{b} = true := by decide +kernel\n\n" ++
    s!"theorem upKeep{b} : keepOkA {sd.keepsName} inside{b} {j.fuel} lowB{b}.anext (keptOf keeps {b}) = true := by decide +kernel\n\n" ++
    s!"theorem upCopy{b} : copyOkB keeps inside{b} {b} lowB{b} = true := by decide +kernel\n\n" ++
    s!"theorem upEntry{b} (cd : Call) : EntryA μ cd keeps srcBodies lowBodies {b} :=\n" ++
    s!"  EntryA.after srcAt{b} bodyAt{b} src{b}_ok inside{b}_ok rfl rfl (passes{b} cd) postRoot{b} (covA_of afterRun{b}) upEnds{b} rfl rfl upKeep{b} upCopy{b}\n\n"

/-- The checks of the copy against the kernel, and what follows of them:
    the two have the same loops. -/
def upper (j : Job) (sides : List Side) : Except String String := do
  let mut out := "/-! The upper check: the copy computes the kernel. -/\n\n"
  let mut stagedBodies : List Nat := []
  for sd in sides do
    let n := sd.nodes.length
    if sd.body.isNone && j.staged sd then continue
    let at_ := s!"{sd.keepsName} {sd.srcName} {sd.lowName} {sd.mapName} {j.fuel}"
    if let some s := (List.range n).find? fun s => !nodeOkA (sd.keeps j.keeps) sd.src sd.low sd.map j.fuel s then
      if let some b := sd.body then
        if let some text := afterEntry j sd then
          out := out ++ text
          stagedBodies := b :: stagedBodies
          continue
      let said : String := match sd.map.get s with
        | some w => s!"node {w} of the copy, {(sd.low.node w).map anode}"
        | none => "nothing"
      throw (atSite s!"the upper check refuses {(sd.nodes[s]?).map anode}, said to be {said}"
        (unit := some (sd.body.elim 0 (· + 1))) (node := sd.map.get s))
    let pieces := (List.range ((n + 399) / 400)).map fun i => (400 * i, min 400 (n - 400 * i))
    for ((lo, m), i) in indexed pieces do
      out := out ++ s!"theorem up{sd.tag}_{i} : nodesOkA {at_} {lo} {m} = true := by decide +kernel\n\n"
    let chain := match indexed pieces with
      | [] => "fun s _ h => absurd h (Nat.not_lt_zero s)"
      | _ :: rest =>
        rest.foldl (fun (acc : String) (piece : (Nat × Nat) × Nat) => s!"({acc}).append (covA_of up{sd.tag}_{piece.2})")
          s!"covA_of up{sd.tag}_0"
    out := out ++ s!"theorem cov{sd.tag} : CovA {at_} 0 {n} :=\n  {chain}\n\n"
  for (sd, B, B') in (sides.drop 1).zip (j.src.bodies.zip j.k.bodies) do
    let some b := sd.body | throw "a body without its number"
    if stagedBodies.contains b then continue
    let n := sd.nodes.length
    let K := sd.keeps j.keeps
    let extra := !endsOkA K sd.low sd.map j.fuel n B B' sd.src
    let R := if extra then j.afterRuns K B'.nodes B'.requires else K
    unless endsOkA K sd.low sd.map j.fuel n B B' sd.src R do
      throw (atSite s!"the upper check refuses what the loop of the copy leaves: {nums B'.next}, arrays {nums B'.anext}" (unit := some (b + 1)))
    unless keepOkA (sd.keeps j.keeps) sd.low j.fuel B'.anext (keptOf j.keeps b) do
      throw (atSite s!"the loop of the copy does not leave the arrays {nums (keptOf j.keeps b)} as they were" (unit := some (b + 1)))
    unless copyOkB j.keeps sd.low b B' do
      throw (atSite "the loop of the copy does not copy the call's data as the certificate says" (unit := some (b + 1)))
    let source := if extra then s!" {sd.srcName} {keepsText R}" else if plainAsks B.requires then "" else s!" {sd.srcName}"
    let ready := if extra then s!" (fun _ hL hk _ hf => by subst hL; exact roots_ok (μ := μ) (bs := lowBodies) (K := keeps.upTo {b}) inside{b}_ok hk rootsB{b} hf)" else ""
    if extra then
      unless rootsOk j.k.bodies B'.nodes sd.low K R j.fuel B'.requires do throw (atSite "unproved output aliases of the loop" (unit := some (b + 1)))
      out := out ++ s!"theorem rootsB{b} : rootsOk lowBodies lowBody{b} inside{b} {sd.keepsName} {keepsText R} {j.fuel} lowB{b}.requires = true := by decide +kernel\n\n"
    out := out ++
      s!"theorem upEnds{b} : endsOkA {sd.keepsName} {sd.lowName} {sd.mapName} {j.fuel} {n} srcB{b} lowB{b}{source} = true := by decide +kernel\n\n" ++
      s!"theorem upKeep{b} : keepOkA {sd.keepsName} {sd.lowName} {j.fuel} lowB{b}.anext (keptOf keeps {b}) = true := by decide +kernel\n\n" ++
      s!"theorem upCopy{b} : copyOkB keeps {sd.lowName} {b} lowB{b} = true := by decide +kernel\n\n" ++
      s!"theorem upEntry{b} (cd : Call) : EntryA μ cd keeps srcBodies lowBodies {b} :=\n" ++
      s!"  EntryA.of{if extra then "Roots" else ""} srcAt{b} bodyAt{b} {sd.srcName}_ok {sd.lowName}_ok rfl rfl cov{sd.tag} upEnds{b} upKeep{b} upCopy{b}{ready}\n\n"
  let count := j.k.bodies.length
  let entries := (List.range count).foldl (fun acc b => s!"({acc}).succ (upEntry{b} cd)")
    "EntriesA.zero μ cd keeps srcBodies lowBodies"
  out := out ++ s!"theorem entries (cd : Call) : EntriesA μ cd keeps srcBodies lowBodies {count} :=\n  {entries}\n\n" ++
    "/-- The copy's bodies compute what the kernel's do. -/\n" ++
    "theorem loops_same (cd : Call) :\n" ++
    "    loopsOf μ cd lowBodies = loopsOf μ cd srcBodies ∧ LoopsKeep cd keeps (loopsOf μ cd lowBodies) :=\n" ++
    "  loopsOf_same (K := keeps) rfl (entries cd)\n\n"
  let n := j.src.nodes.length
  let some top := sides.head? | throw "no unit"
  unless wordsOkA top.map n j.src.outs j.k.outs do
    throw s!"the upper check refuses the copy's outputs: {nums j.k.outs} for the kernel's {nums j.src.outs}"
  if j.staged top then
    return out ++ s!"theorem outs_up : wordsOkA mapT {n} src.outs ctx.outs = true := by decide +kernel\n\n" ++ (← stages j top)
  let plain := plainAsks j.src.requires
  let check := if plain then "reqsOkA mapT" else s!"reqsRanOkA keeps src ctx mapT {j.fuel}"
  let ok := if plain then reqsOkA top.map n else reqsRanOkA j.keeps top.src top.low top.map j.fuel n
  unless ok j.src.requires j.k.requires do
    throw "the upper check refuses what the copy asks"
  out := out ++ s!"theorem outs_up : wordsOkA mapT {n} src.outs ctx.outs = true := by decide +kernel\n\n" ++
    s!"theorem reqs_up : {check} {n} srcReqs reqs = true := by decide +kernel\n\n"
  return out

/-- The mutants of the upper check: a map, the arrays kept, an output,
    what is asked or what a body leaves with one thing wrong. -/
def upperMutants (j : Job) (sides : List Side) : GenM Unit := do
  -- A shared byte stride cannot license a test against an unrelated
  -- allocation. Try exchanging each member of a genuine equal-size pair.
  let allocs := (indexed j.k.nodes).filterMap fun
    | (.anew .., a) => some a
    | _ => none
  for a in allocs do
    for b in allocs do
      if a < b && commonSize j.top.c a b then
        for x in [a,b] do
          if let some y := allocs.find? fun y => !sameLen j.top.c x y then
            addMutant "commonSize" s!"a different length substituted for region node {x}"
              (fun _ => s!"sameLen ctx {x} {y}") (fun _ => sameLen j.top.c x y)
  let F := j.fuel
  for sd in sides do
    let K := sd.keeps j.keeps
    let (ir, qs, label) := match sd.body with
      | none => (j.k.nodes, j.k.requires, "lowNodes")
      | some b => match bodyAt j.k.bodies b with
        | some body => (body.nodes, body.requires, s!"lowBody{b}")
        | none => ([], [], "")
    if qs.any (· matches .ran _) then
      let R := j.afterRuns K ir qs
      if rootsOk j.k.bodies ir sd.low K R F qs then
        addMutant "rootsOk" "an unchanged projection used before the nested call succeeds"
          (fun _ => s!"rootsOk lowBodies {label} {sd.lowName} {sd.keepsName} {keepsText R} {F} []")
          (fun _ => rootsOk j.k.bodies ir sd.low K R F [])
    let none_ : Keeps := sd.keeps ⟨j.keeps.kept.map fun _ => [], j.keeps.copies, j.keeps.level⟩
    let nodeText (_ : String) (m : Trie Nat) (s : Nat) : String :=
      s!"nodeOkA {sd.keepsName} {sd.srcName} {sd.lowName} {mapText m} {F} {s}"
    let ok (m : Trie Nat) (s : Nat) : Bool := nodeOkA (sd.keeps j.keeps) sd.src sd.low m F s
    let other (w : Nat) : Option Nat := (List.range sd.nodes.length).findSome? fun t =>
      (sd.map.get t).bind fun w' => if w' == w then none else some w'
    for (n, s) in indexed sd.nodes do
      let some w := sd.map.get s | continue
      let wrong (x : Nat) (to : Nat) : Trie Nat := set 64 sd.map x to
      if sentOk (sd.keeps j.keeps) sd.low sd.map F n w then
        addMutant "sentOk" "a node of the kernel said to be the copy's next node"
          (fun _ => nodeText "keeps" (wrong s (w + 1)) s) (fun _ => ok (wrong s (w + 1)) s)
        if let some w' := other w then
          addMutant "sentOk" "two nodes of the kernel that differ said to be one node of the copy"
            (fun _ => nodeText "keeps" (wrong s w') s) (fun _ => ok (wrong s w') s)
        addMutant "rootOf" "a loop that leaves an array as it was said to leave none so"
          (fun _ => s!"nodeOkA {keepsText none_} {sd.srcName} {sd.lowName} {sd.mapName} {F} {s}")
          (fun _ => nodeOkA none_ sd.src sd.low sd.map F s)
      else if mergeOk (sd.keeps j.keeps) sd.src sd.low sd.map F s n w then
        if let .aite c x y := n then
          if let some c' := sd.map.get c then
            addMutant "mergeOk" "the test of a choice over a choice said to be another node"
              (fun _ => nodeText "keeps" (wrong c (c' + 1)) s) (fun _ => ok (wrong c (c' + 1)) s)
          if let some (.aite c2 x2 y2) := sd.src.node y then
            if let some x' := sd.map.get x2 then
              addMutant "mergeOk" "the array the choice inside ends in said to be the one it stores to"
                (fun _ => nodeText "keeps" (wrong y2 x') s) (fun _ => ok (wrong y2 x') s)
            if let some c2' := sd.map.get c2 then
              addMutant "mergeOk" "the test of the choice inside said to be another node"
                (fun _ => nodeText "keeps" (wrong c2 (c2' + 1)) s) (fun _ => ok (wrong c2 (c2' + 1)) s)
          let _ := x
      else if swapOk (sd.keeps j.keeps) sd.low sd.map F n w then
        if let .aite c x y := n then
          if let some c' := sd.map.get c then
            addMutant "swapOk" "the test of a choice with its sides exchanged said to be another node"
              (fun _ => nodeText "keeps" (wrong c (c' + 1)) s) (fun _ => ok (wrong c (c' + 1)) s)
          if let some x' := sd.map.get x then
            addMutant "swapOk" "the array a choice stores to where its test is zero said to be the one it leaves"
              (fun _ => nodeText "keeps" (wrong y x') s) (fun _ => ok (wrong y x') s)
      else if copyOk (sd.keeps j.keeps) sd.low sd.map n w then
        if let .loop b cnt _ [a] _ := n then
          if let some a' := sd.map.get a then
            addMutant "copyOk" "the array a loop that copies starts from said to be another node"
              (fun _ => nodeText "keeps" (wrong a (a' + 1)) s) (fun _ => ok (wrong a (a' + 1)) s)
          if let some cnt' := sd.map.get cnt then
            addMutant "copyOk" "the count of a loop that copies said to be another node"
              (fun _ => nodeText "keeps" (wrong cnt (cnt' + 1)) s) (fun _ => ok (wrong cnt (cnt' + 1)) s)
          let with_ (what : String) (K : Keeps) : GenM Unit :=
            addMutant "copyOk" what
              (fun _ => s!"nodeOkA {keepsText K} {sd.srcName} {sd.lowName} {sd.mapName} {F} {s}")
              (fun _ => nodeOkA K sd.src sd.low sd.map F s)
          let K := sd.keeps j.keeps
          with_ "a loop said to copy from an offset 32 past the one the copy's node names"
            ⟨K.kept, K.copies.map fun (b', o) => if b' == b then (b', o + 32) else (b', o), K.level⟩
          with_ "a loop said to copy by a body that no check of it comes before" ⟨K.kept, K.copies, b⟩
          with_ "a loop said to copy by a body the certificate does not say copies"
            ⟨K.kept, K.copies.filter (·.1 != b), K.level⟩
  for (sd, B, B') in (sides.drop 1).zip (j.src.bodies.zip j.k.bodies) do
    let some b := sd.body | continue
    let n := sd.nodes.length
    for a in List.range B'.anext.length do
      unless (keptOf j.keeps b).contains a do
        let K : Keeps := ⟨j.keeps.kept.set b (a :: keptOf j.keeps b), j.keeps.copies, b⟩
        addMutant "keepOkA" "a body said to leave as it was an array a turn of it writes"
          (fun _ => s!"keepOkA {keepsText K} {sd.lowName} {F} lowB{b}.anext (keptOf {keepsText K} {b})")
          (fun _ => keepOkA K sd.low F B'.anext (keptOf K b))
    let said (what : String) (o : Nat) : GenM Unit :=
      let K : Keeps := ⟨j.keeps.kept, [(b, o)], j.keeps.level⟩
      addMutant "copyOkB" what (fun _ => s!"copyOkB {keepsText K} {sd.lowName} {b} lowB{b}")
        (fun _ => copyOkB K sd.low b B')
    match copyOf j.keeps.copies b with
    | some o => said "a body that copies said to copy from an offset 32 past the one it reads at" (o + 32)
    | none => said "a body that does not copy the call's data said to" 68
    if (nestedReq B'.requires).isSome && B'.requires.length > 1 then
      for (q,i) in indexed B'.requires do
        unless q matches .ran _ do continue
        let altered := B'.requires.eraseIdx i
        for (what, asks) in [("removed", altered), ("moved across another check", altered.insertIdx (if i == 0 then 1 else i-1) q)] do
          addMutant "nestedOrder" s!"a nested failure {what}"
            (fun _ => s!"endsOkA {sd.keepsName} {sd.lowName} {sd.mapName} {F} {n} srcB{b} ⟨lowBody{b}, {nums B'.next}, {nums B'.anext}, {asksText asks}, {stopText B'.stop}⟩ {sd.srcName}")
            (fun _ => endsOkA (sd.keeps j.keeps) sd.low sd.map F n B { B' with requires := asks } sd.src)
    if let [.ran _] := B'.requires then
      for asks in [[], [Req.ran 0]] do
        addMutant "nested" (if asks.isEmpty then "inner failure ignored" else "failure attributed to another node")
          (fun _ => s!"endsOkA {sd.keepsName} {sd.lowName} {sd.mapName} {F} {n} srcB{b} ⟨lowBody{b}, {nums B'.next}, {nums B'.anext}, {asksText asks}, {stopText B'.stop}⟩ {sd.srcName}")
          (fun _ => endsOkA (sd.keeps j.keeps) sd.low sd.map F n B { B' with requires := asks } sd.src)
    if let .nonzero x d [] :: rest := B'.requires then
      let asks := Req.nonzero x (0 :: d) [] :: rest
      addMutant "endsOkA" "a turn asked to fail with other bytes"
        (fun _ => s!"endsOkA {sd.keepsName} {sd.lowName} {sd.mapName} {F} {n} srcB{b} ⟨lowBody{b}, {nums B'.next}, {nums B'.anext}, {asksText asks}, {stopText B'.stop}⟩ {sd.srcName}")
        (fun _ => endsOkA (sd.keeps j.keeps) sd.low sd.map F n B { B' with requires := asks } sd.src)
    let left (what : String) (next anext : List Nat) (stop : Option Nat) : GenM Unit :=
      addMutant "endsOkA" what
        (fun _ => s!"endsOkA {sd.keepsName} {sd.lowName} {sd.mapName} {F} {n} srcB{b} ⟨lowBody{b}, {nums next}, {nums anext}, {asksText B'.requires}, {stopText stop}⟩ {sd.srcName}")
        (fun _ => endsOkA (sd.keeps j.keeps) sd.low sd.map F n B ⟨B'.nodes, next, anext, B'.requires, stop⟩ sd.src)
    for next in wrongNats B'.next do
      left "a word a turn leaves said to be another node" next B'.anext B'.stop
    for anext in wrongNats B'.anext do
      left "an array a turn leaves said to be another node" B'.next anext B'.stop
    if let some st := B'.stop then
      left "the node that stops a loop said to be another" B'.next B'.anext (some (st + 1))
  let n := j.src.nodes.length
  let some top := sides.head? | return
  for outs in wrongNats j.k.outs do
    addMutant "wordsOkA" "an output said to be another node of the copy"
      (fun _ => s!"wordsOkA mapT {n} src.outs {nums outs}") (fun _ => wordsOkA top.map n j.src.outs outs)
  let wrong (what : String) (asks : List Req) : GenM Unit :=
    if plainAsks j.src.requires then
      addMutant "reqsOkA" what
        (fun _ => s!"reqsOkA mapT {n} srcReqs {asksText asks}") (fun _ => reqsOkA top.map n j.src.requires asks)
    else
      addMutant "reqsRanOkA" what
        (fun _ => s!"reqsRanOkA keeps src ctx mapT {F} {n} srcReqs {asksText asks}")
        (fun _ => reqsRanOkA j.keeps top.src top.low top.map F n j.src.requires asks)
  for (q, i) in indexed j.k.requires do
    match q with
    | .nonzero r d args =>
      wrong "what is asked said to be asked of another node" (j.k.requires.set i (.nonzero (r + 1) d args))
    | .ran _ =>
      wrong "a required loop left out" (j.k.requires.eraseIdx i)
      wrong "a requirement moved off its loop" (j.k.requires.set i (.ran 0))
    | .ranIf .. => pure ()

-- Each hole is a continuation. Infer its proposition in the local
-- context, close over just the live hypotheses and their dependencies,
-- and make it an explicit premise of a kernel-checked theorem. The next
-- module can then prove the premise without elaborating this prefix.
open Lean Elab Meta Term in
elab "tarn_chunk " id:ident live:str " : " ty:term " := " body:term : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    withEnableInfoTree false do
      let goal ← elabType ty
      let target ← if goal.isConst then pure (← getConstInfo goal.constName!).value!.consumeMData else pure goal
      let proof ← forallTelescope target fun xs t => do
        let pr ← elabTermEnsuringType body t
        synthesizeSyntheticMVarsNoPostponing
        mkLambdaFVars xs (← instantiateMVars pr)
      let keep := Std.HashSet.ofList (live.getString.splitOn " ")
      let mut params := #[]
      for hole in ← getMVarsNoDelayed proof do
        let (dom, vars) ← hole.withContext do
          let mut needed := collectFVars {} (← instantiateMVars (← hole.getType))
          let mut vars := #[]
          for d in (← getLCtx).decls.toArray.reverse do
            let some d := d | continue
            if needed.fvarSet.contains d.fvarId || d.binderInfo.isInstImplicit ||
                keep.contains d.userName.toString then
              needed := collectFVars needed (← instantiateMVars d.type)
              vars := vars.push d.toExpr
          vars := vars.reverse
          let dom ← mkForallFVars vars (← hole.getType)
          pure (← instantiateMVars dom, vars)
        let name := ns ++ (← hole.getDecl).userName
        addDecl (.defnDecl {name, levelParams := [], type := mkSort .zero, value := dom, hints := .regular 1, safety := .safe})
        let p := mkFVar (← mkFreshFVarId)
        hole.assign (mkAppN p vars)
        params := params.push (p, name)
      let mut value ← instantiateMVars proof
      let mut type ← instantiateMVars goal
      for (p, n) in (params.qsort fun a b => a.2.toString < b.2.toString).reverse do
        let dom := Lean.mkConst n
        value := mkLambda `next .default dom (value.abstract #[p])
        type := mkForall `next .default dom type
      addDecl (.thmDecl {name := ns ++ id.getId, levelParams := [], type, value})

-- Work backwards over the generated term. A line following a lambda
-- arrow or a local proof extends to the enclosing right parenthesis.
-- Save the suffix at each nesting depth, including its open subgoals.
private structure Fragment where
  text : String := ""
  children : List Nat := []
  deriving Inhabited

private def localsIn (s : String) : Std.HashSet String :=
  .ofList ((s.splitToList fun c => !c.isAlphanum && c != '_' && c != 'σ').filter
    fun x => x.front.isAlpha || x.startsWith "σ")

def chunkProof (stem goal term : String) (budget := 8192) : String × String := Id.run do
  let bytes := term.toUTF8
  let mut stack : List Fragment := []
  let mut frag : Fragment := {}
  let mut pieces : Array Fragment := #[]
  let mut endPos := bytes.size
  for offset in [:bytes.size] do
    let i := bytes.size - offset - 1
    let c := bytes[i]!
    if c == 41 then
      stack := { frag with text := String.Pos.Raw.extract term ⟨i⟩ ⟨endPos⟩ ++ frag.text } :: stack
      frag := {}
      endPos := i
    else if c == 40 then
      let rest := stack.head!
      stack := stack.tail!
      frag := ⟨String.Pos.Raw.extract term ⟨i⟩ ⟨endPos⟩ ++ frag.text ++ rest.text, frag.children ++ rest.children⟩
      endPos := i
    else if c == 10 && i > 1 && (bytes[i-1]! == 59 || (bytes[i-1]! == 62 && bytes[i-2]! == 61)) &&
        endPos + frag.text.utf8ByteSize > i + budget then
      let body := String.Pos.Raw.extract term ⟨i+1⟩ ⟨endPos⟩ ++ frag.text
      pieces := pieces.push {frag with text := body}
      frag := ⟨s!"  ?{stem}Goal{pieces.size}",[pieces.size]⟩
      endPos := i+1
  pieces := pieces.push {frag with text := String.Pos.Raw.extract term ⟨0⟩ ⟨endPos⟩ ++ frag.text}
  let mut uses : Array (Std.HashSet String) := #[]
  let mut calls : Array String := #[]
  for (p,i) in pieces.zipIdx do
    let mut names := localsIn p.text
    let mut call := s!"{stem}Chunk{i+1}"
    for child in p.children.mergeSort (fun a b => toString a ≤ toString b) do
      names := names.union uses[child-1]!
      call := call ++ s!" ({calls[child-1]!})"
    uses := uses.push names
    calls := calls.push call
  let mut out := ""
  let mut earlier := localsIn goal
  for (p,i) in pieces.zipIdx.reverse do
    let ty := if i+1 == pieces.size then goal else s!"{stem}Goal{i+1}"
    earlier := earlier.union (localsIn p.text)
    let live := p.children.foldl (fun s k => s.union (earlier.inter uses[k-1]!)) ({} : Std.HashSet String)
    out := out ++ s!"tarn_chunk {stem}Chunk{i+1} \"{String.intercalate " " live.toList.mergeSort}\" : {ty} :=\n  {p.text}\n\n"
  return (out,calls.back!)

/-- A tiny unrolled loop has no control left. The kernel reduces the
    original loop on its literal count, for an arbitrary call. -/
def arrayRewrite (k : Kernel.Compiled) (term text : String) : Except String (Option Rewritten) := do
  if !text.startsWith "UNROLL\n" then return ← readRewrite k term parseArrNode anode text
  let flat ← parseLow k.modulus (String.intercalate "\n" ((text.splitOn "\n").drop 1))
  unless flat.bodies.isEmpty && flat.requires.isEmpty do throw "expected a straight unrolling"
  let defs := "set_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n\n" ++
    s!"noncomputable def intermediate : Tarn.Kernel.Compiled :=\n  ⟨{list (flat.nodes.map anode)}, {nums flat.outs}, [], [], {k.modulus}⟩\n\n" ++
    s!"kernel_rfl flatOutcome : ∀ cd : Call, intermediate.outcome cd = {term}.outcome cd\n\n"
  return some ⟨flat, defs, ""⟩

/-- Emit either the complete bytecode theorem or the independent
    graph refinement. The latter checks the full ordered failure
    semantics without asserting anything about execution of the code. -/
private def structuredOf (k : Kernel.Compiled) (t : Target) (codeHex factsText planText lowText : String)
    (witness : String := "") (splitProof : Bool := false) (graphOnly : Bool := false)
    (blocks : List ForkBlock := []) (remotes : List Remote := []) (pins : String := "")
    (rom : Option (Nat × List Nat) := none) : Except String String := do
  let rw? ← arrayRewrite k t.kernel witness
  let original := t.kernel
  let k := (rw?.map (·.kernel)).getD k
  let t := if rw?.isSome then { t with kernel := "intermediate", imports := t.imports ++ ["Tarn.Proof.Rewrite"] ++ (if witness.startsWith "UNROLL\n" || witness.startsWith "EDIT " then ["Tarn.Surface.Read"] else []) } else t
  let (j, plan) ← jobOf k codeHex factsText planText lowText
  let j := { j with blocks, share := splitProof, remotes, rom }
  let t := if j.mode.dynamic then { t with imports := "Tarn.Surface.DynamicReturn" :: t.imports } else t
  let sides ← j.sides
  let job : GenM String := do
    if graphOnly then return ""
    let (s, name, h, made) ← start j
    return made ++ (← follow j j.top [] {} plan s name h)
  let (term, written) ← job.run {}
  let term := if j.share then
      (term.replace "(by decide +kernel)" "(tarn_step% (by decide +kernel))").replace
        "(by rw [List.length_map]; decide +kernel)" "(tarn_step% (by rw [List.length_map]; decide +kernel))"
    else term
  let term := term.replace "tarn_turn% " "tarn_step% "
  let proofImports := if term.contains "Simplify.forward_to" || term.contains "tarn_step%" || term.contains "sharedJoin " then ["Tarn.Proof.StepProof"] else []
  let proofImports := if term.contains "GenArr.failedAt" || term.contains "GenArr.backExtended" || term.contains "GenArr.moveChosen" then "Tarn.Gen.GenArr" :: proofImports else proofImports
  let mut out := header t (["Tarn.Proof.ArrLoop", "Tarn.Proof.RefineArr"] ++ proofImports ++ (if written.checks.contains "ArrayJoin." then ["Tarn.Surface.ArrayJoin"] else []) ++ (if written.checks.contains "WordCopy.startsSmall" then ["Tarn.Proof.Carried"] else []) ++ (if written.checks.contains "PrefixHash.check" then ["Tarn.Proof.PrefixHash"] else []) ++ (if written.checks.contains "WindowHash." then ["Tarn.Proof.WindowHash"] else []) ++ (if written.checks.contains "Select.run" then ["Tarn.Proof.Select"] else []) ++ (if j.heap || term.contains "WordCopy.layoutOf " || !remotes.isEmpty || written.checks.contains "WordCopy.entryOk" then ["Tarn.Proof.HeapRegion"] else []) ++ (if written.checks.contains "Snapshot.bulkRun" then ["Tarn.Proof.Snapshot"] else []) ++ (if j.hasCalls then ["Tarn.Proof.WideProof"] else if j.hasSlices || j.passesCursor then ["Tarn.Proof.Slice"] else if written.images.isEmpty then [] else ["Tarn.Proof.Rom"])) ++ (rw?.map (·.defs)).getD "" ++ modulusDefs j.μ t.kernel ++ (← defs j codeHex splitProof (term.contains "litEntry_ok"))
  out := out ++ pins
  if let some (addr,bs) := rom then
    unless remotes.isEmpty && !written.images.isEmpty do throw "expected a standalone external table lookup"
    out := out ++ s!"noncomputable def romBytes : List Nat := bytesOf {bs.length} 0x{toHex bs}\n\n" ++
      s!"class Pins (chain : Chain) : Prop where\n  rom : chain.codeAt ({hex addr} % 2^160) = romBytes\n\n"
  let bind := if remotes.isEmpty && rom.isNone then "" else " [Pins cd.chain]"
  unless graphOnly do
    out := out ++ "noncomputable def s : CState := ⟨0, [], []⟩\n\n" ++ written.defs ++ written.checks
    if term.contains "entryFrame " then
      out := out ++ "abbrev entryFrame {cd : Call} {L : Loops} {e : Env} {g : List Node} {a : CState} {m : Machine}\n" ++
        "    (_ : AState μ cd L e g a m) : Env :=\n" ++
        "  { e with kept := savedWords a m, saved := capture (aden μ cd L e g) e.saved }\n\n"
    let start := "have h0 := zero_ok zero (astart_ok μ cd (sem cd) (env cd) lowNodes)"
    let target := "Reaches cd ctx.code ⟨0, [], fun _ => 0⟩ (goal cd)"
    let (parts,proof) := if splitProof && term.utf8ByteSize > 32768 then
        chunkProof "step" s!"∀ (cd : Call){bind}, {target}" s!"{start};\n  {term}"
      else ("", "")
    out := out ++ parts ++ "/-- The code does what the kernel says, its regions laid. -/\n"
    out := out ++ s!"theorem run (cd : Call){bind} : Runs cd ctx.code (goal cd) := by\n"
    out := out ++ s!"  show {target}\n"
    if parts.isEmpty then
      out := out ++ s!"  {start}\n  exact (\n  {term})\n\n"
    else
      out := out ++ s!"  exact {proof} cd\n\n"
  out := out ++ (← upperDefs j) ++ (← upper j sides)
  out := out ++ "/-! The nodes the upper check ran against are the kernel's. -/\n\n"
  out := out ++ s!"theorem nodes_same : {t.kernel}.nodes = srcNodes := by decide +kernel\n\n"
  -- For large literal lists, kernel conversion avoids constructing
  -- a DecidableEq tree for every field of every source node.
  out := out ++ if splitProof && k.bodies.length ≥ 64 then
      s!"kernel_rfl bodies_same : {t.kernel}.bodies = srcBodies\n\n"
    else s!"theorem bodies_same : {t.kernel}.bodies = srcBodies := by decide +kernel\n\n"
  out := out ++ s!"theorem outs_same : {t.kernel}.outs = src.outs := by decide +kernel\n\n"
  out := out ++ s!"theorem reqs_same : {t.kernel}.requires = srcReqs := by decide +kernel\n\n"
  if graphOnly then
    out := out ++ s!"theorem refinement (cd : Call) :\n    outcomeOf μ cd (sem cd) noEnv lowNodes ctx.outs reqs = {original}.outcome cd := by\n"
  else
    out := out ++ "/-- On every call the code does what the kernel says: it reverts where a\n"
    out := out ++ "    requirement fails, and returns the outputs where none does. -/\n"
    out := out ++ s!"theorem runs (cd : Call){bind} :\n"
    let finalGoal := returnGoal j.mode s!"(Tarn.Kernel.Compiled.outcome {original} cd)"
    out := out ++ s!"    Runs cd code {finalGoal} := by\n"
  if witness.startsWith "UNROLL\n" then out := out ++ "  rw [← flatOutcome cd]\n"
  else if rw?.isSome then out := out ++ "  rw [← (rewritten cd).1]\n"
  out := out ++ "  unfold Tarn.Kernel.Compiled.outcome\n"
  out := out ++ "  rw [modulus_ok, nodes_same, bodies_same, outs_same, reqs_same]\n"
  unless graphOnly do
    out := out ++ "  have h := run cd\n"
    out := out ++ (if j.mode.dynamic then "  unfold goal at h\n  rw [show outcomeOf μ cd (sem cd) (env cd) lowNodes ctx.outs reqs = " else "  rw [show goal cd = ") ++
      "outcomeOf μ cd (sem cd) noEnv lowNodes ctx.outs reqs from\n"
    out := out ++ s!"    outcomeOf_laid μ cd (sem cd) {j.lo} (caps cd) lowNodes ctx.outs reqs] at h\n"
  let finish := if graphOnly then "" else "  exact h\n"
  if sides.head?.any j.staged then
    return out ++ s!"  rw [← (loops_same cd).1, ← staged cd]\n{finish}\nend\n\nend {t.namespace_}\n"
  let refineRule := if plainAsks k.requires then "arr_refine" else "arr_refine_ran"
  out := out ++ s!"  have e := {refineRule} (μ := μ) (cd := cd) (L := sem cd) (env := noEnv) src_ok ctx_ok (loops_same cd).2\n"
  out := out ++ (if plainAsks k.requires then "    covK outs_up srcReqs reqs reqs_up\n" else "    covK outs_up reqs_up\n")
  out := out ++ "  rw [← (loops_same cd).1, ← e]\n"
  out := out ++ finish ++ "\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

/-- The first hash of entries that are not whole words. The optimizer lays
    one out (`PackLow`), but a proof of it needs a block written by hand:
    without one it is the likely cause of a refusal, which is told too. -/
private def narrowHash (k : Kernel.Compiled) : Option Nat :=
  (k.nodes :: k.bodies.map (·.nodes)).flatten.findSome? fun
    | .hashOf [.arr _ _ _ w] => if w == 32 then none else some w
    | _ => none

@[inherit_doc structuredOf]
def structured (k : Kernel.Compiled) (t : Target) (codeHex factsText planText lowText : String)
    (witness : String := "") (splitProof : Bool := false) (graphOnly : Bool := false)
    (blocks : List ForkBlock := []) (remotes : List Remote := []) (pins : String := "")
    (rom : Option (Nat × List Nat) := none) : Except String String :=
  let narrow := if blocks.isEmpty then narrowHash k else none
  match structuredOf k t codeHex factsText planText lowText witness splitProof graphOnly blocks remotes pins rom, narrow with
  | .error why, some w => .error (trialError "GenArr" "WindowHash" (s!"no rule proves the hash of array entries of {w} bytes each. " ++
      "Hash whole words (a width of 32), from any entry on, or pack the entries into words first. " ++
      s!"Refused with: {(trialField why "detail").getD why}") (expected := trialField why "kind" == some "expected"))
  | out, _ => out

/-- The tamper file of a kernel that keeps arrays: every mutant kept as
    the plan was followed, each stated refused. `rules` are those a
    mutant must have been kept of. -/
def tamper (k : Kernel.Compiled) (t : Target) (artifact : String) (codeHex factsText planText lowText : String)
    (rules : List String) (witness : String := "") (blocks : List ForkBlock := [])
    (rom : Option (Nat × List Nat) := none) : Except String String := do
  let rw? ← arrayRewrite k t.kernel witness
  let k := (rw?.map (·.kernel)).getD k
  let (j, plan) ← jobOf k codeHex factsText planText lowText
  let j := { j with blocks, rom }
  let sides ← j.sides
  let job : GenM String := do
    let (s, name, h, made) ← start j
    let term ← follow j j.top [] {} plan s name h
    upperMutants j sides
    return made ++ term
  let (_, written) ← job.run {}
  for rule in rules do
    unless written.mutants.any (·.1.startsWith s!"{rule}: ") || written.took.any (·.startsWith rule) do
      throw s!"`{rule}`: the code takes no such rule, or no mutant of it is refused for this kernel"
  let mut out := header t (["Tarn.Proof.ArrLoop", "Tarn.Proof.RefineArr", artifact] ++ (if rw?.isSome || j.hasCalls then ["Tarn.Gen.Gen"] else [])) ++ s!"open {artifact}\n\n" ++
    "/-! The rules for regions the code's instructions take:\n" ++
    "".intercalate (written.took.map (s!"- {·}\n")) ++ "-/\n\n"
  out := out ++ (rw?.map (·.mutants)).getD ""
  for (key, claim) in written.mutants do
    out := out ++ s!"/-! Refused: {key}. -/\n\nexample : {claim} = false := by\n  decide +kernel\n\n"
  return out ++ s!"end\n\nend {t.namespace_}\n"

def writeChanged (path : System.FilePath) (text : String) : IO Unit := do
  if ← path.pathExists then
    if (← IO.FS.readFile path) == text then return
  IO.FS.writeFile path text

-- Only whole top-level commands emitted by the generators are movable.
-- Closed decisions need the definitions, never a previous decision.
private def classifyDecl (decl : String) : Nat :=
  let cmd := if decl.startsWith "/--" then (decl.splitOn "-/\n").getLast?.getD decl else decl
  if cmd.startsWith "noncomputable def " || cmd.startsWith "private noncomputable def " ||
      cmd.startsWith "@[irreducible] noncomputable def " ||
      cmd.startsWith "abbrev " || cmd.startsWith "noncomputable abbrev " || cmd.startsWith "instance " || cmd.startsWith "class Pins " then 0
  else if cmd.startsWith "kernel_rfl " || cmd.startsWith "theorem " && (cmd.endsWith ":= by decide +kernel" ||
      cmd.endsWith ":= by\n  decide +kernel") then 1
  else 2

/-- Keep data in large parts. Send independent decisions to siblings with the
    same imports, then join them before checking the dependent continuations. -/
def writeModules (ns text : String) (limit : Nat) (prior : String := "") : IO Unit := do
  let marker := "noncomputable section\n\n"
  let [intro, body] := text.splitOn marker | throw (IO.userError "unexpected generated header")
  let options := "set_option Elab.async false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n\n" ++
    "attribute [local irreducible] Tarn.Kernel.evalFrom Tarn.Kernel.eval Tarn.Kernel.den Tarn.Kernel.aden\n\n"
  -- A tiny bundle member would spend more time importing than checking.
  let compact := text.utf8ByteSize < limit && !body.contains "pieceOk " && !body.contains "tarn_chunk "
  let mut groups : Array (Array String) := #[#[], #[], #[]]
  for decl in body.splitOn "\n\n" do
    groups := groups.modify (if compact then 2 else classifyDecl decl) (·.push decl)
  -- Project source enters through the named kernel. Keep the literal
  -- data and closed decisions independent of unrelated source edits.
  let project := ["Export", "Planned", "Refined"].find? fun m =>
    ns == "Artifact" && intro.contains s!"import {m}\n"
  let intro := match project with
    | some m => intro.replace s!"import {m}\n" "import Tarn.Surface.PreludeSpans\nimport Tarn.Surface.Export\n"
    | none => intro
  let mut modules : Array String := #[]
  let mut imports := []
  for stage in [:3] do
    let budget := if stage == 0 then 86016 else limit
    let mut shards := #[]
    let mut current := ""
    let mut pieces := 0
    for decl in groups[stage]! do
      if !current.isEmpty && (current.utf8ByteSize + decl.utf8ByteSize > budget || pieces ≥ 5) &&
          (stage != 2 || decl.startsWith "tarn_chunk " || decl.startsWith "theorem " || decl.startsWith "/--") then
        shards := shards.push current
        current := ""
        pieces := 0
      -- Table reductions and open conversion proofs can be far more
      -- expensive than their printed size suggests.
      if decl.startsWith "tarn_chunk " then pieces := pieces + 2
      if decl.startsWith "kernel_rfl bodies_same " then pieces := pieces + 5
      if decl.startsWith "theorem table" && decl.contains "pieceOk" then pieces := pieces + 3
      if decl.startsWith "kernel_rfl " then pieces := pieces + 3
      if decl.startsWith "theorem asks" && decl.contains "reqsRanOkA passed" then pieces := pieces + 2
      if (decl.startsWith "theorem " || decl.startsWith "/--" && decl.contains "\ntheorem ") && decl.utf8ByteSize > 65536 then
        let chunks := min 8 ((decl.utf8ByteSize + 65535) / 65536)
        current := current ++ s!"set_option maxHeartbeats {4000000 * chunks} in\n"
      current := current ++ decl ++ "\n\n"
    unless current.isEmpty do shards := shards.push current
    let mut leaves := []
    for i in [:shards.size] do
      let chunk := shards[i]!
      let last := stage == 2 && i+1 == shards.size
      let name := if last then ns else s!"{ns}Part{modules.size}"
      let start := if imports.isEmpty then intro ++ marker else header ⟨"",imports,ns⟩ []
      let extra := if chunk.contains "tarn_chunk " || chunk.contains "GenArr.imagePacked" then "import Tarn.Gen.GenArr\n"
        else if chunk.contains "kernel_rfl bodies_same " then "import Tarn.Surface.Read\n" else ""
      let extra := match project with
        | some m => if stage == 2 || chunk.contains ".kernel" then extra ++ s!"import {m}\n" else extra
        | none => extra
      let trailer := if last then "" else s!"end\nend {ns}\n"
      writeChanged (name ++ ".lean") (extra ++ start ++ options ++ chunk ++ trailer)
      modules := modules.push name
      if stage == 1 then leaves := name :: leaves else imports := [name]
    unless leaves.isEmpty do imports := leaves.reverse
  writeChanged (ns ++ ".modules") (prior ++ String.join (modules.toList.map (· ++ "\n")))
  for item in ← (System.FilePath.mk ".").readDir do
    let file := item.fileName
    let stem := ns ++ "Part"
    if file.startsWith stem && file.endsWith ".lean" then
      if let some i := ((file.drop stem.length).dropEnd 5).toString.toNat? then
        if i+1 ≥ modules.size then IO.FS.removeFile item.path

/-- Produce the instruction-level certificates for a relocating layout.
    The consuming proof still has to discharge sizes, direction, the
    stack convention and logical binding at each site. Scan only decoded
    instructions so a matching sequence in a PUSH is never a site. -/
def relocationBlocks (ns codeHex : String) : Except String String := do
  let bs := fromHex codeHex
  let (t, stop) := tableOf bs
  let c : Ctx := ⟨.nil,0,t,stop,bs,[]⟩
  let text := String.ofList (codeHex.toList.filter Char.isAlphanum)
  let mut out := "import Tarn.Proof.Reserve\nimport Tarn.Gen.Gen\n\nopen Tarn Tarn.Kernel Tarn.Kernel.WordCopy\n" ++
    s!"namespace {ns}\nset_option maxRecDepth 8192\n\ndef code := bytesOf {bs.length} 0x{text}\n" ++
    "abbrev ctx : Ctx := ⟨.nil,0,(Gen.tableOf code).1," ++ toString stop ++ ",code,[]⟩\n" ++
    "theorem checked : CtxOk [] ctx := ⟨by decide +kernel, by decide +kernel⟩\n"
  let mut found := false
  for pc in [:stop] do
    if c.instr pc == some (.push (pc+7), 3) then
      if let some (.push entry, 3) := c.instr (pc+3) then
        if WordCopy.sharedCopy c pc entry then
          found := true
          out := out ++ s!"theorem callAt{pc} : sharedCopy ctx {pc} {entry} = true := by decide +kernel\n"
    if c.instr pc == some (.dup 1, 1) then
      if let some endPc := Rom.trace c WordCopy.reserveCode pc then
        out := out ++ s!"theorem reserveAt{pc} : Rom.trace ctx reserveCode {pc} = some {endPc} := by decide +kernel\n"
    if Snapshot.bulkCheck c pc then
      found := true
      out := out ++ s!"theorem transferAt{pc} : Snapshot.bulkCheck ctx {pc} = true := by decide +kernel\n"
  unless found do throw "no transfer in this layout"
  return out ++ s!"\nend {ns}\n"

/-- Expose a total one-buffer transition as a pure function. Each local
    uses the denotation equation at its actual graph index. Preserve
    sharing with lets so the printed term stays linear in graph size. -/
def bufferStep (B : Body) (modulus : String) : Option String := do
  let [w] := B.next | none
  let [a] := B.anext | none
  guard (B.requires.isEmpty && B.stop.isNone && B.nodes.length ≤ 64)
  guard (nodeAt B.nodes w == some (.wvar 0) && a < B.nodes.length)
  let mut used := [a]
  for (node,i) in (indexed B.nodes).reverse do
    unless used.contains i do continue
    let deps := match node with
      | .op _ xs => xs
      | .anew x y | .aget x y => [x,y]
      | .aset x y z => [x,y,z]
      | .alen x => [x]
      | _ => []
    used := deps ++ used
  let mut defs := ""
  let mut eqs := []
  for (node,i) in indexed B.nodes do
    unless used.contains i || i == w do continue
    let args := s!" {modulus} cd noLoops e body.nodes (r := {i})"
    let (val,lemma) ← match node with
      | .wvar j => do
        guard (j ≤ 1)
        pure (if j == 0 then "n" else "r",s!"Kernel.den_wvar{args} (j := {j}) rfl")
      | .avar 0 => pure ("a",s!"aden_avar{args} (j := 0) rfl")
      | .num c => pure (toString c,s!"Kernel.den_num{args} (c := {c}) rfl")
      | .op o xs => do
        guard (xs.all (· < i))
        let below := xs.foldr (fun _ h => "⟨by decide," ++ h ++ "⟩") "trivial"
        pure (s!"Op{op o}.eval {list (xs.map fun j => s!"v{j}")}",
          s!"Kernel.den_op{args} (o := {op o}) (args := {nums xs}) rfl {below}")
      | .anew n v => do
        guard (n < i && v < i)
        pure (s!"List.replicate v{n} v{v}",s!"aden_anew{args} (n := {n}) (v := {v}) rfl (by decide) (by decide)")
      | .aset p j v => do
        guard (p < i && j < i && v < i)
        pure (s!"Kernel.setAt v{p} v{j} v{v}",s!"aden_aset{args} (a := {p}) (i := {j}) (v := {v}) rfl (by decide) (by decide) (by decide)")
      | .aget p j => do
        guard (p < i && j < i)
        pure (s!"nth v{p} v{j}",s!"den_aget{args} (a := {p}) (i := {j}) rfl (by decide) (by decide)")
      | .alen p => do
        guard (p < i)
        pure (s!"v{p}.length % W",s!"den_alen{args} (a := {p}) rfl (by decide)")
      | _ => none
    if used.contains i then defs := defs ++ s!"  let v{i} := {val}\n"
    eqs := lemma :: eqs
  let shape := s!"⟨g,[{w}],[{a}],[],none⟩"
  let val := "⟨[nth σ.words 0],[row (nth σ.words 0) r (anth σ.arrs 0)]⟩"
  return s!"
@[irreducible] def row (n r : Nat) (a : List Nat) : List Nat :=
{defs}  v{a}

theorem turnAny (cd : Call) (r : Nat) (σ : St) :
    Kernel.turn {modulus} cd noLoops body r σ = .go {val} := by
  have step (g : List Kernel.Node) :
      Kernel.turn {modulus} cd noLoops {shape} r σ =
        let e := Kernel.loopEnv 1 σ r
        Kernel.Step.go ⟨[Kernel.den {modulus} cd noLoops e g {w}],[aden {modulus} cd noLoops e g {a}]⟩ := rfl
  rw [show body = ⟨body.nodes,[{w}],[{a}],[],none⟩ from rfl,step]
  generalize he : Kernel.loopEnv 1 σ r = e
  simp only [{String.intercalate ",\n    " eqs},
    List.map, show e 0 = nth σ.words 0 by rw [← he]; rfl, show e 1 = r by rw [← he]; rfl,
    show e.arr 0 = anth σ.arrs 0 by rw [← he]; rfl, row]

theorem nextAny (cd : Call) (r : Nat) (σ : St) :
    aturn {modulus} cd noLoops body 1 r σ = {val} := by
  have eq (g : List Kernel.Node) :
      Kernel.turn {modulus} cd noLoops {shape} r σ =
      Kernel.Step.go (aturn {modulus} cd noLoops {shape} 1 r σ) := rfl
  have step := turnAny cd r σ
  rw [show body = ⟨body.nodes,[{w}],[{a}],[],none⟩ from rfl,eq] at step
  exact Kernel.Step.go.inj step
"

/-- Derive the recurring head for a counted loop entered with empty
    payloads. Descriptors are interleaved in physical order, but the
    plan numbers all pointers before all lengths. The initial headers
    remain below the frame. This does not assert the first handoff. -/
def relocationFrame (k : Kernel.Compiled) (kernel ns codeHex plan : String) : Except String String := do
  let header :: lines := plan.splitOn "\n" | throw "missing region floor"
  let ["REGIONS",lo] := words header | throw "missing region floor"
  let some lo := lo.toNat? | throw "bad region floor"
  let (p,_) ← parsePlan k.modulus lines
  let (b,size,steps,order) ← match p with
    | .loop b _ size _ _ steps order .. | .turns b _ size _ _ steps order .. =>
      pure (b,size,steps,order)
    | _ => throw "expected a leading counted loop"
  let some B := bodyAt k.bodies b | throw "unknown loop body"
  let w := B.next.length
  let a := B.anext.length
  unless size == w+2*a+2 && a > 0 do throw "expected two heap columns"
  let some (cnt,init,arrays) := (k.nodes.findSome? fun
      | .loop i n xs ys _ => if i == b then some (n,xs,ys) else none
      | _ => none) | throw "no source loop"
  unless arrays.length == a && init.length == w do throw "source arity mismatch"
  for r in arrays do
    let some (.anew n _) := nodeAt k.nodes r | throw "expected fresh inputs"
    unless nodeAt k.nodes n == some (.num 0) do throw "nonempty input"
  let ids ← (List.range a).mapM fun i => do
    let some r := B.nodes.findIdx? (· == .avar i) | throw "missing array column"
    pure r
  let floor := lo + a*32
  let bytes := fromHex codeHex
  let (table,stop) := tableOf bytes
  let c : Ctx := ⟨ofList B.nodes,B.nodes.length,table,stop,bytes,[]⟩
  let some pc := ((List.range stop).findSome? fun i => do
    let (.push p,n) ← c.instr i | none
    guard (c.instr (i+n) == some (.jump,1) && c.dest p)
    return p)
    | throw "missing jump to loop head"
  let order := if order.isEmpty then size :: List.range size else order
  let base := (List.range w).map Tag.exact ++ [Tag.addr (2*a),.lit floor,.lit 0]
  let physical := WordCopy.fields (.exact w :: base) 0 ids
  let perm := order.map fun i =>
    if i == size then 2*a
    else if i < w then 2*a+i+1
    else if i < w+a then 2*(i-w)
    else if i < w+2*a then 2*(i-w-a)+1
    else i+1
  let tags := perm.map (physical.getD · .any)
  let hd : CState := ⟨pc,tags,Seg.word 0 (.lit 0) :: WordCopy.segments floor 0 ids⟩
  let .at s := arun k.modulus c steps hd [] | throw "invalid header"
  let some (turn,exit) := cfork c w s | throw "missing counter fork"
  let slots := tags.map fun t => if t == .exact w then "t" else tag t
  let modulus := if k.modulus == P then "Tarn.P" else toString k.modulus
  let mut out := (← relocationBlocks ns codeHex).replace "import Tarn.Proof.Reserve" "import Tarn.Proof.Columns\nimport Tarn.Proof.Reserve"
  out := out.replace s!"end {ns}\n" ""
  out := out ++ s!"def body : Tarn.Kernel.Body := ⟨{nodesText B.nodes},{nums B.next},{nums B.anext},{asksText B.requires},{stopText B.stop}⟩\n" ++
    s!"def top : List Tarn.Kernel.Node := {nodesText k.nodes}\n" ++
    s!"theorem graph : {kernel}.nodes = top := by decide +kernel\n" ++
    s!"theorem bs : {kernel}.bodies = [body] := by decide +kernel\n" ++
    "def bodyCtx : Ctx := {ctx with graph := Gen.ofList body.nodes, nodes := " ++ toString B.nodes.length ++ "}\n" ++
    "theorem bodyOk : CtxOk body.nodes bodyCtx := ⟨by decide +kernel,checked.table⟩\n" ++
    s!"def view (pc : Nat) (t : Tag) : CState := ⟨pc,{list slots},Seg.word 0 (.lit 0) :: segments {floor} 0 {nums ids}⟩\n" ++
    s!"def headView := view {pc} (.exact {w})\ndef turnView := view {turn.pc} (.pos {w})\ndef exitView := view {exit.pc} (.lit 0)\n" ++
    s!"theorem fork : aforkOk {modulus} bodyCtx {steps} headView {w} turnView exitView [] = true := by decide +kernel\n" ++
    s!"def physical := CState.mk {pc} (fields {list ((Tag.exact w :: base).map tag)} 0 {nums ids}) (segments {floor} 0 {nums ids})\n" ++
    s!"theorem schedule : columnsOk {floor} {nums perm} [{size+1}] [(0,.lit 0)] physical headView = true := by decide +kernel\n" ++
    s!"theorem binding : bindArrays bodyCtx body.anext {nums ids} {nums B.anext} = true := by decide +kernel\n"
  -- A count kept as a scalar gives the head two useful bounds, the
  -- remaining count below the initial count and the initial count
  -- below its mask. Each returned column needs its own preservation
  -- proof. These are obligations, not facts about arbitrary arrays.
  let some slot := init.findIdx? (· == cnt) | throw "no carried trip count"
  let some (.op .and [x,y]) := nodeAt k.nodes cnt | throw "trip count has no mask"
  let some limit := ([x,y].findSome? fun i => do
    let .num n ← nodeAt k.nodes i | none
    guard (n < 2^32)
    return n) | throw "no small mask"
  let some n := B.nodes.findIdx? (· == .wvar slot) | throw "missing count input"
  let some r := B.nodes.findIdx? (· == .wvar w) | throw "missing counter"
  let lhs := s!"nth σ.words {slot}"
  let mut clauses := [s!"r ≤ {lhs}", s!"{lhs} ≤ {limit}"]
  let mut inv := [s!".le (.one (.node {r})) (.one (.node {n}))",
    s!".le (.one (.node {n})) (.one (.lit {limit}))"]
  let mut args := ["x","y"]
  let mut proof := s!"  have x : Kernel.den {modulus} cd noLoops e body.nodes {r} = r := Kernel.den_wvar _ _ _ _ _ (j := {w}) rfl\n" ++
    s!"  have y : Kernel.den {modulus} cd noLoops e body.nodes {n} = {lhs} := Kernel.den_wvar _ _ _ _ _ (j := {slot}) rfl\n"
  for (id,i) in indexed ids do
    clauses := clauses ++ [s!"(anth σ.arrs {i}).length ≤ {limit}"]
    inv := inv ++ [s!".le (.one (.len {id})) (.one (.lit {limit}))"]
    args := args ++ [s!"a{i}"]
    proof := proof ++ s!"  have a{i} : aden {modulus} cd noLoops e body.nodes {id} = anth σ.arrs {i} := aden_avar _ _ _ _ _ (j := {i}) rfl\n"
  let inputs := list ((List.range a).map fun i => s!"anth σ.arrs {i}")
  out := out ++ s!"def layoutFor (σ : St) (_ : Nat) := laid {floor} (nth (caps {inputs}))\n" ++
    s!"def inv : List Bound := {list inv}\n" ++
    s!"def valid (cd : Call) (E : Kernel.Env) (r : Nat) (σ : St) := BoundsHold {modulus} cd noLoops (aenv E {w} σ r) body.nodes (fun _ => 0) inv\n" ++
    s!"theorem valid_iff (cd : Call) (E : Kernel.Env) (r : Nat) (σ : St) :\n    valid cd E r σ ↔ {String.intercalate " ∧ " clauses} := by\n" ++
    s!"  let e := aenv E {w} σ r\n" ++ proof ++
    s!"  change BoundsHold {modulus} cd noLoops e body.nodes (fun _ => 0) inv ↔ _\n" ++
    s!"  simp [BoundsHold, inv, Bound.Holds, Side.one, Side.val, sumVal, Qty.val, {String.intercalate ", " args}]\n"
  unless k.bodies.length == 1 && b == 0 && B.requires.isEmpty && B.stop.isNone do
    throw "the counted frame requires one total body"
  let tailTags := list ((Tag.exact w :: base).map tag)
  out := out ++ s!"
set_option linter.defProp false in
def reopen (cd : Call) (r : Nat) (σ next : St) (ps stack vs : List Nat) (m u : Memory) :=
  placed_head (μ := {modulus}) (cd := cd) (L := noLoops) (B := body)
    (pc := {pc}) (n := {w}) (r := r) (σ := σ) (next := next)
    (ps := ps) (m := m) (u := u) (tags := {tailTags}) (stack := stack) (vs := vs)
    (lo := {floor}) (ids := {nums ids}) bodyOk binding (by decide) (by decide) (by decide) schedule

set_option linter.defProp false in
def iterate [Modulus {modulus}] (cd : Call) (out : Outcome)
    (step : ∀ i σ m,
      let next := aturn {modulus} cd noLoops body {w} (i+1) σ
      AState {modulus} cd noLoops (aenv (layoutFor σ (i+1)) {w} σ (i+1)) body.nodes turnView m →
      valid cd (layoutFor σ (i+1)) (i+1) σ →
      (∀ u, AState {modulus} cd noLoops (aenv (layoutFor next i) {w} next i) body.nodes headView u →
        valid cd (layoutFor σ (i+1)) i next → Reaches cd code u out) → Reaches cd code m out) :=
  floop_layout (μ := {modulus}) (Lb := noLoops) (X := fun _ => False)
    (B := body) (reqs := []) (size := {w}) (ρ := fun _ => 0) (inv := inv)
    bodyOk (back_reaches cd code out) layoutFor rfl rfl fork
    (fun i σ m ht bounds go _ _ => step i σ m ht bounds (fun u => go u Held.nil rfl))
"
  -- Specialize the common one-buffer frame to its actual permutation.
  -- Input and output lengths may differ, and the transfer may be empty.
  if w == 1 && a == 1 && order.length == 6 && order.eraseDups.length == 6 &&
      order.all (· ≤ size) then
    if let some step := bufferStep B modulus then out := out ++ step
    let values := ["p","l","r","n","p+32*l",toString floor]
    let vs := perm.map (values.getD · "0")
    let arrayId := ids.headD 0
    let viewValues := [toString (floor+32),"l","k","nth σ.words 0",s!"{floor+32}+32*l",toString floor]
    let stackValues := perm.map (viewValues.getD · "0")
    let stackVars := perm.map (["a","b","k'","n","c","d"].getD · "_")
    let hyps := perm.zip ["h1","h2","h3","h4","h5","h6"]
    let known := hyps.filterMap fun (col,h) => if col == 2 then none else some h
    let rewrites := hyps.map fun (col,h) =>
      if col == 2 then "ht _ " ++ h else if col == 5 then h else h ++ ".1"
    out := out ++ s!"
def headState (m : Memory) (n r p l : Nat) : Machine :=
  ⟨{pc},{list vs},m⟩
def Clean (m : Memory) := ∀ k, 2*W ≤ k → m k = 0
def Ready (cd : Call) (n r : Nat) (a : List Nat) (m : Memory) :=
  AState {modulus} cd noLoops (aenv (layoutFor ⟨[n],[a]⟩ r) 1 ⟨[n],[a]⟩ r)
    body.nodes headView (headState m n r {floor+32} a.length)

theorem hand (cd : Call) (n r : Nat) (a : List Nat) (h : Nat) (b : List Nat) (l : Nat)
    (step : aturn {modulus} cd noLoops body 1 (r+1) ⟨[n],[a]⟩ = ⟨[n],[b]⟩) (len : b.length = l)
    (le : r ≤ n) (small : n ≤ {limit}) (short : l ≤ {limit})
    (low : {floor} ≤ h) (room : h + 32*(l+1) < W)
    (m t : Memory) (tail : Clean m) (move : Transfer 0 m t h {floor} l)
    (zero : loadWord t 0 = 0) (data : readWords m h (l+1) = l::b) :
    Ready cd n r b t := by
  have big : 2^64 < W := by decide
  refine reopen cd r ⟨[n],[a]⟩ ⟨[n],[b]⟩ [h] [r,n,{floor+32}+32*b.length,{floor},0]
    (headState t n r {floor+32} b.length).stack m t step tail ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by rw [len]; exact data,trivial⟩
  · refine .slide ?_ (.cons (by rw [len]; exact move) (.nil _ _))
    simp only [downward,width,Bool.and_true,decide_eq_true_eq,len]
    exact ⟨low,room⟩
  · change ∀ v ∈ [b], v.length < 2^32
    simp only [List.mem_singleton]; rintro _ rfl; omega
  · exact ⟨⟨rfl,by omega⟩,⟨rfl,by omega⟩,⟨rfl,by omega⟩,rfl,rfl,trivial⟩
  · simp [headState,selects,all2,descriptors,nth?]
  · simp [selects,all2,descriptors,nth?,zero]

theorem resume (cd : Call) (out : Outcome) (E : Kernel.Env) (x i : Nat) (a : List Nat)
    (hi : i ≤ x) (hn : x ≤ {limit}) (short : a.length ≤ {limit}) (next : St)
    (eq : next = ⟨[x],[a]⟩) (t : Memory) (h : Ready cd x i a t)
    (go : ∀ u, AState {modulus} cd noLoops (aenv (layoutFor next i) 1 next i) body.nodes headView u →
      valid cd E i next → Reaches cd code u out) :
    Reaches cd code (headState t x i {floor+32} a.length) out := by
  subst next
  exact go _ h ((valid_iff cd _ _ _).mpr ⟨hi,hn,short⟩)

theorem readView (cd : Call) (σ : St) (r k pc : Nat) (m : Machine) (t : Tag)
    (ht : ∀ v, TagOk {modulus} cd noLoops (aenv (layoutFor σ r) 1 σ r) body.nodes t v → v = k)
    (short : (anth σ.arrs 0).length ≤ {limit})
    (hm : AState {modulus} cd noLoops (aenv (layoutFor σ r) 1 σ r) body.nodes (view pc t) m) :
    let l := (anth σ.arrs 0).length
    m = ⟨pc,{list stackValues},m.mem⟩ ∧
    readWords m.mem {floor+32} l = anth σ.arrs 0 ∧ loadWord m.mem 0 = 0 ∧ Clean m.mem := by
  intro l
  let E := aenv (layoutFor σ r) 1 σ r
  have val : aden {modulus} cd noLoops E body.nodes {arrayId} = anth σ.arrs 0 := aden_avar _ _ _ _ _ (j := 0) rfl
  have base : E.base 1 = {floor+32} := rfl
  have cap : E.cap 1 = l := rfl
  have last : E.base 2 = {floor+32}+32*l := rfl
  have first : E 0 = nth σ.words 0 := rfl
  obtain ⟨⟨p,hs,hw⟩,hr⟩ := hm
  have words := hr.holds 1 {floor} (.arr {arrayId}) rfl {arrayId} rfl
  have hz := mem_lookup (μ := {modulus}) _ _ 0 (.lit 0) hw rfl
  refine ⟨?_,?_,hz,?_⟩
  · rcases m with ⟨p',st,u⟩
    change Rel (TagOk {modulus} cd noLoops E body.nodes) {list slots} st at hs
    rcases st with _|⟨{String.intercalate ",_|⟨" stackVars},_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp only [Rel,and_false] at hs
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := hs
    simp only [TagOk,first,base,val,last] at {String.intercalate " " known}
    change p' = pc at p
    rw [p,{String.intercalate ", " rewrites}]
  · apply readWords_eq
    change ∀ i, i < l → loadWord m.mem ({floor+32}+32*i) = nth (anth σ.arrs 0) i
    have h := words.2
    change ∀ i, i < l → loadWord m.mem ({floor+32}+32*i) = nth (aden {modulus} cd noLoops E body.nodes {arrayId}) i at h
    rw [val] at h
    exact h
  · refine hr.fresh (2*W) ?_
    intro w h k cov
    have big : 2^64 < W := by decide
    simp only [view,segments,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · change 0 ≤ k ∧ k < 0+32 at cov; omega
    · change k < 32 ∨ {floor+32} ≤ k ∧ k < {floor+32} + 32*(anth σ.arrs 0).length at cov; omega
    · exact cov.2
"
    if (bufferStep B modulus).isSome then
      -- The turn implementation only owes a single execution and a
      -- length bound for its result. It need not know the loop invariant.
      let atPC := fun (p : Nat) (k n l : String) =>
        let vals := [toString (floor+32),l,k,n,s!"{floor+32}+32*{l}",toString floor]
        s!"⟨{p},{list (perm.map (vals.getD · "0"))},m⟩"
      let take := atPC turn.pc "(i+1)" "x" "b.length"
      let leave := atPC exit.pc "0" "x" "b.length"
      out := out ++ s!"
def rows (f : Nat → List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, a => a
  | r+1, a => rows f r (f (r+1) a)

theorem meaning (cd : Call) (n r : Nat) (a : List Nat) :
    Kernel.turns {modulus} cd noLoops body r ⟨[n],[a]⟩ = .done ⟨[n],[rows (row n) r a]⟩ := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    have h : Kernel.turn {modulus} cd noLoops body (r+1) ⟨[n],[a]⟩ =
      .go ⟨[n],[row n (r+1) a]⟩ := turnAny cd _ _
    rw [Kernel.turns,h,rows]
    exact ih _

theorem runBuffer [Modulus {modulus}] (cd : Call) (n r : Nat) (a : List Nat) (m : Memory)
    (small : n ≤ {limit}) (le : r ≤ n) (short : a.length ≤ {limit}) (ready : Ready cd n r a m)
    (answer : List Nat → Outcome)
    (advance : ∀ (m : Memory) (x i : Nat) (b : List Nat) (out : Outcome),
      readWords m {floor+32} b.length = b → b.length ≤ {limit} → loadWord m 0 = 0 →
      i+1 ≤ x → x ≤ {limit} → Clean m →
      (let y := row x (i+1) b
       ∀ t, Ready cd x i y t → y.length ≤ {limit} →
         Reaches cd code (headState t x i {floor+32} y.length) out) →
      Reaches cd code {take} out)
    (finish : ∀ (m : Memory) (x : Nat) (b : List Nat),
      readWords m {floor+32} b.length = b → b.length ≤ {limit} →
      Reaches cd code {leave} (answer b)) :
    Reaches cd code (headState m n r {floor+32} a.length) (answer (rows (row n) r a)) := by
  let out := answer (rows (row n) r a)
  have eq := meaning cd n r a
  refine iterate cd out ?_ r ⟨[n],[a]⟩ _ ready
    ((valid_iff cd _ _ _).mpr ⟨le,small,short⟩) ?_ (by intro d h; rw [eq] at h; cases h)
  · intro i σ u next ht bounds go
    obtain ⟨hi,hn,ha⟩ := (valid_iff cd _ _ _).mp bounds
    obtain ⟨e,read,zero,clean⟩ := readView cd σ (i+1) (i+1) {turn.pc} u (.pos 1) (fun _ h => h.1) ha ht
    rw [e]
    let x := nth σ.words 0
    let b := anth σ.arrs 0
    refine advance u.mem x i b out read ha zero hi hn clean ?_
    intro y t h bound
    exact resume cd out (layoutFor σ (i+1)) x i y (Nat.le_of_succ_le hi) hn bound next (nextAny cd _ _) t h go
  · intro σ j u done' hx hi
    rw [eq] at done'
    cases Ended.done.inj done'
    have ha := ((valid_iff cd _ _ _).mp hi).2.2
    obtain ⟨e,read,_,_⟩ := readView cd _ j 0 {exit.pc} u (.lit 0) (fun _ h => h) ha hx
    rw [e]
    exact finish u.mem n _ read ha
"
  return out ++ s!"\nend {ns}\n"

/-- Specialize a countdown buffer to its decoded instruction spans.
    A failed shape match falls back to structured checking. For a
    matching shape, every segment still needs a kernel equality on
    arbitrary inputs, including all memory not owned by the frame. -/
def countdown (k : Kernel.Compiled) (kernel ns codeHex plan : String) : Option String := do
  let h :: lines := plan.splitOn "\n" | none
  let ["REGIONS",lo] := words h | none
  let low ← lo.toNat?
  let floor := low+32
  let (p,_) ← (parsePlan k.modulus lines).toOption
  let .loop 0 _ 5 introSteps _ steps order _ _ (.last ..) := p | none
  guard (order == [5,0,1,2,3,4] || order.isEmpty)
  let [B] := k.bodies | none
  guard (k.requires.isEmpty && (bufferStep B "μ").isSome)
  let [a] := B.anext | none
  let .aset fresh idx value ← nodeAt B.nodes a | none
  let .anew len seed ← nodeAt B.nodes fresh | none
  let .op .sub [n,d] ← nodeAt B.nodes len | none
  let .op .sub [n',r] ← nodeAt B.nodes d | none
  guard (n == n' && nodeAt B.nodes n == some (.wvar 0) && nodeAt B.nodes r == some (.wvar 1))
  let .op op [prev,lit] ← nodeAt B.nodes value | none
  let .num delta ← nodeAt B.nodes lit | none
  let .aget old i ← nodeAt B.nodes prev | none
  guard (nodeAt B.nodes old == some (.avar 0) && [idx,seed,i].all (fun j => nodeAt B.nodes j == some (.num 0)))
  let (sym,oper,comm) ← match op with
    | .add => some ("+","add","Nat.add_comm")
    | .mul => some ("*","mul","Nat.mul_comm")
    | _ => none
  let [size,hash] := k.outs | none
  let .alen loop ← nodeAt k.nodes size | none
  let .hashOf [.arr target z l 32] ← nodeAt k.nodes hash | none
  guard (target == loop && nodeAt k.nodes z == some (.num 0) && nodeAt k.nodes l == some (.alen loop))
  let .loop 0 cnt [input] [_] (.arr 0) ← nodeAt k.nodes loop | none
  guard (input == cnt)
  let .op .and [word,mask] ← nodeAt k.nodes cnt | none
  let .word offset ← nodeAt k.nodes word | none
  let .num limit ← nodeAt k.nodes mask | none
  guard (limit < 2^32)
  let bs := fromHex codeHex
  let (table,stop) := tableOf bs
  let c : Ctx := ⟨.nil,0,table,stop,bs,[]⟩
  let pcs := (List.range stop).filter fun pc => (c.instr pc).isSome
  let head ← pcs.findSome? fun pc => do
    let (.push dest,len) ← c.instr pc | none
    guard (c.instr (pc+len) == some (.jump,1))
    return dest
  let (turn,exit) ← pcs.findSome? fun pc => do
    guard (pc ≥ head)
    let (.push dest,len) ← c.instr pc | none
    guard (c.instr (pc+len) == some (.jumpi,1))
    return (dest,pc+len+1)
  let (alloc,write) ← pcs.findSome? fun pc => do
    guard (pc ≥ turn)
    let endPc ← Rom.trace c WordCopy.reserveCode pc
    return (pc,endPc)
  let copy ← pcs.find? fun pc => pc ≥ write && Snapshot.bulkCheck c pc
  let spill ← pcs.findSome? fun pc => do
    guard (write ≤ pc && pc < copy)
    let (.push off,len) ← c.instr pc | none
    guard (c.instr (pc+len) == some (.mstore,1))
    return off
  let count := fun a b => (pcs.filter fun pc => a ≤ pc && pc < b).length
  let ret := stop-1
  let modulus := if k.modulus == P then "Tarn.P" else toString k.modulus
  return s!"
open Tarn.Kernel.WordCopy.Buffer
namespace {ns}
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
local instance : Modulus {modulus} := ⟨by decide, by decide⟩
def count (cd : Call) := Nat.land (cd {offset}) {limit}
def sched : Buffer.Schedule := ⟨{head},{turn},{exit},{alloc},{write},{copy},{ret},
  {count write copy},{count (copy+3) head},{count exit ret},{floor},{spill},{limit}⟩
def update (x : Nat) := ({delta}{sym}x)%W
theorem traceOk : Buffer.Trace ctx sched update := by
  refine ⟨checked, by decide +kernel, by decide +kernel, reserveAt{alloc}, transferAt{copy},
    ?_,?_,?_,?_,?_,?_,?_,?_,fun _ => Nat.mod_lt _ (by decide)⟩ <;> intros <;> rfl

kernel_rfl source' : ∀ (cd : Call) (L : Kernel.Loops), Kernel.outcomeOf {modulus} cd L Kernel.noEnv top {nums k.outs} [] =
  answer cd (Kernel.anth (L.turned 0 (count cd) ⟨[count cd],[[]]⟩).arrs 0)
kernel_rfl start : ∀ (cd : Call), Buffer.walk code cd {introSteps} ⟨0,[],fun _ => 0⟩ =
    some ⟨{head},[Nat.land {limit} (cd {offset}),Nat.land {limit} (cd {offset}),{floor},0,{floor},{floor}],reserve code (fun _ => 0) {low} 0⟩
kernel_rfl firstRow : ∀ (cd : Call) (m : Memory) (r n p l e : Nat),
    Buffer.walk code cd {steps+1} ⟨{head},[r+1,n,p,l,e,{floor}],m⟩ =
    some ⟨{turn},[r+1,n,p,l,e,{floor}],m⟩
kernel_rfl noRows : ∀ (cd : Call) (m : Memory),
    Buffer.walk code cd {steps+1} (headState m 0 0 {floor} 0) = some ⟨{exit},[0,0,{floor},0,{floor},{floor}],m⟩

theorem spec (cd : Call) : {kernel}.outcome cd = answer cd (rows (row (count cd)) (count cd) []) := by
  unfold Kernel.Compiled.outcome
  rw [graph,bs,show {kernel}.outs = {nums k.outs} by decide +kernel,
    show {kernel}.requires = [] by decide +kernel,
    show {kernel}.modulus = {modulus} by decide +kernel,source']
  let n := count cd
  have h : (Kernel.loopsOf {modulus} cd [body]).turned 0 n ⟨[n],[[]]⟩ = .done ⟨[n],[rows (row n) n []]⟩ :=
    meaning cd n n []
  rw [h]
  rfl

theorem nextRow (n r : Nat) (a : List Nat) (le : r+1 ≤ n) (small : n ≤ {limit}) :
    row n (r+1) a = update (nth a 0)::List.replicate r 0 := by
  have s : Op.sub.eval [n,Op.sub.eval [n,r+1]] = r+1 := Buffer.restore n (r+1) le (by omega)
  unfold row
  dsimp only
  rw [s,List.replicate_succ,Kernel.setAt]
  rw [show Op.{oper}.eval [nth a 0,{delta}] = (nth a 0{sym}{delta})%W from rfl,{comm} (nth a 0)]
  rfl

theorem advance (cd : Call) (m : Memory) (n r p l : Nat) (a : List Nat)
    (hr : readWords m p l = a) (hl : l ≤ {limit}) (hp : {floor} ≤ p) (hp' : p ≤ {floor+32})
    (hz : loadWord m 0 = 0) (le : r+1 ≤ n) (small : n ≤ {limit})
    (tail : Clean m) (out : Outcome)
    (cont : ∀ u : Memory, Ready cd n r (row n (r+1) a) u →
      Reaches cd code (headState u n r {floor+32} (r+1)) out) :
    Reaches cd code ⟨{turn},[r+1,n,p,l,p+32*l,{floor}],m⟩ out := by
  refine Buffer.stepRow traceOk cd m n r p l a hr hl hp hp' hz le small tail out ?_
  intro h dst u low room clean move zero data
  have eq := nextRow n r a le small
  refine cont u (hand cd n r a h (row n (r+1) a) (r+1) (nextAny cd _ ⟨[n],[a]⟩) (by rw [eq]; simp)
    (Nat.le_of_succ_le le) small (Nat.le_trans le small) low room dst u clean move zero ?_)
  rw [eq]
  exact data

theorem runLoop (cd : Call) (n r : Nat) (a : List Nat) (m : Memory)
    (small : n ≤ {limit}) (le : r ≤ n) (short : a.length ≤ {limit}) (ready : Ready cd n r a m) :
    Reaches cd code (headState m n r {floor+32} a.length) (answer cd (rows (row n) r a)) := by
  refine runBuffer cd n r a m small le short ready (answer cd) ?_ ?_
  · intro u x i b out read ha zero hi hn clean k
    refine advance cd u x i {floor+32} b.length b read ha (by decide) (by decide) zero hi hn clean out ?_
    intro t h
    have len : (row x (i+1) b).length = i+1 := by rw [nextRow x i b hi hn]; simp
    have next := k t h (by rw [len]; omega)
    rw [len] at next
    exact next
  · intro u x b read ha
    exact Buffer.finish traceOk cd u x {floor+32} _ b read rfl ha

theorem startLoop (cd : Call) (r : Nat) (a : List Nat) (m : Memory)
    (small : r+1 ≤ {limit}) (len : a.length = r+1) (h : Ready cd (r+1) r a m) :
    Reaches cd code (headState m (r+1) r {floor+32} (r+1)) (answer cd (rows (row (r+1)) r a)) := by
  have next := runLoop cd (r+1) r a m small (by omega) (by rw [len]; exact small) h
  rw [len] at next
  exact next

theorem enter (cd : Call) (n : Nat) (small : n ≤ {limit}) (m : Memory)
    (zero : loadWord m 0 = 0) (tail : Clean m) :
    Reaches cd code (headState m n n {floor} 0) (answer cd (rows (row n) n [])) := by
  cases n with
  | zero => exact Buffer.back {steps+1} _ (noRows cd m) (Buffer.finish traceOk cd m 0 {floor} 0 [] rfl rfl (by decide))
  | succ r =>
    rw [rows]
    refine Buffer.back {steps+1} _ (firstRow cd m r (r+1) {floor} 0 {floor}) (advance cd m (r+1) r {floor} 0 [] rfl (by decide)
      (by decide) (by decide) zero (Nat.le_refl _) small tail _ ?_)
    intro u h
    have len : (row (r+1) (r+1) []).length = r+1 := by rw [nextRow _ _ _ (Nat.le_refl _) small]; simp
    exact startLoop cd r _ u small len h

theorem runs (cd : Call) : Runs cd code ({kernel}.outcome cd) := by
  rw [spec]
  have init := start cd
  rw [show Nat.land {limit} (cd {offset}) = count cd from Nat.and_comm _ _] at init
  refine Buffer.back {introSteps} _ init (enter cd (count cd) Nat.and_le_right _ ?_ ?_)
  · apply loadWord_zero
    intro i hi
    exact reserveOutside _ _ _ _ _ (.inl (by omega))
  · intro k hk
    have big : 2^64 < W := by decide
    exact reserveOutside _ _ _ _ _ (.inr (by omega))

#print axioms runs
end {ns}
"

def bufferFiles (k : Kernel.Compiled) (kernel ns layout : String) (imports : List String)
    (hex plan : String) : Option (String × String) := do
  guard (k.bodies.length == 1)
  let text ← countdown k kernel ns hex plan
  let frame ← (relocationFrame k kernel ns hex plan).toOption
  let banner := "-- Generated by Tarn.GenArr. Regenerate both modules together.\n"
  return (banner ++ String.join (imports.map fun i => s!"import {i}\n") ++ frame,
    banner ++ s!"import {layout}\nimport Tarn.Proof.Buffer\nopen Tarn Tarn.Kernel Tarn.Kernel.WordCopy\n" ++ text)

/-- Separately checked continuation modules for a moving loop. The
    turn modules expose the checked heads. The joins import the emitted
    invariant module and supply `lead` and `resumeAll` in the target
    namespace. The graph proof supplies `source`. None of the supplied
    modules can choose the bytes or the kernel in the final statement. -/
structure MovingModules where
  /-- Lean function with a checked plain_kernel outcome equation. -/
  source : String
  table : String
  graph : String
  turns : List String
  heads : List (Nat × CState)
  joins : List String

def movingModules (src : Kernel.Compiled) (t : Target) (split : MovingModules)
    (hex facts plan low witness : String) : Except String (String × String) := do
  let rw? ← arrayRewrite src t.kernel witness
  let k := (rw?.map (·.kernel)).getD src
  let (j,p) ← jobOf k hex facts plan low
  unless j.heap && !split.heads.isEmpty do throw "missing moving-loop head"
  let ns := t.namespace_
  let scope := s!"open {split.graph}\nset_option maxRecDepth 65536\nset_option maxHeartbeats 4000000\n"
  let finish := s!"end\nend {ns}\n"
  let mut frames := header t (split.turns ++ ["Tarn.Proof.Columns", "Tarn.Proof.Carried"]) ++ scope
  for (b,head) in split.heads do
    frames := frames ++ (← movingInvariant j p b head)
  let codeText := toHex j.code
  let out := header t (split.joins ++ [ns ++ "Invariant"]) ++ scope ++
    s!"def runtime := bytesOf {j.code.length} 0x{codeText}\n\n" ++
    s!"theorem verified (cd : Call) : Runs cd runtime (Outcome.of ({split.source} cd)) := by
  have bytes : runtime = ctx.code := by
    change runtime = {split.table}.code
    unfold runtime {split.table}.code {split.table}.codeNat
    rfl
  rw [bytes, ← {split.graph}.source cd, ← outcomeOf_laid μ cd (sem cd) {j.lo} (caps cd)]
  exact lead cd (resumeAll cd)

theorem runs (cd : Call) : Runs cd runtime ({t.kernel}.outcome cd) := by
  rw [{split.source}.outcome cd]
  exact verified cd
#print axioms verified
#print axioms runs
"
  return (frames ++ finish, out ++ finish)

/-- From a file that names the kernel, `lake env lean --run <file>` and
    `structured <namespace> <code.hex> <code.facts> <code.plan> <code.low>
    <out.lean>`, or `tamper <namespace> <artifact module> <code.hex>
    <code.facts> <code.plan> <code.low> <out.lean> [<rule> ...]`. -/
def main (k : Kernel.Compiled) (kernel : String) (imports : List String) (args : List String)
    (blocks : List ForkBlock := []) (moving : Option MovingModules := none)
    (rom : Option (Nat × List Nat) := none) : IO UInt32 := do
  if let .error why := modulusOk k.modulus kernel then
    IO.eprintln (trialError "GenArr" "main" why)
    return 1
  let finish (outFile : String) (result : Except String String) : IO UInt32 :=
    match result with
    | .ok text => do
      IO.FS.writeFile outFile text
      return 0
    | .error why => do
      IO.eprintln (trialError "GenArr" "main" why)
      return 1
  match args with
  | ["edge", ns, hexFile, start, stop, depth, outFile] => do
    let some p := start.toNat? | IO.eprintln "expected start PC"; return 1
    let some q := stop.toNat? | IO.eprintln "expected end PC"; return 1
    let some n := depth.toNat? | IO.eprintln "expected stack depth"; return 1
    finish outFile (edgeProof ns (← IO.FS.readFile hexFile) p q n)
  | ["buffer", ns, layout, hexFile, planFile, frameFile, outFile] => do
    let some (frame,text) := bufferFiles k kernel ns layout imports (← IO.FS.readFile hexFile) (← IO.FS.readFile planFile)
      | IO.eprintln (trialError "GenArr" "buffer" "unsupported countdown buffer" (expected := true)); return 1
    IO.FS.writeFile frameFile frame
    IO.FS.writeFile outFile text
    return 0
  | ["frame", ns, hexFile, planFile, outFile] => do
    let result := relocationFrame k kernel ns (← IO.FS.readFile hexFile) (← IO.FS.readFile planFile)
    finish outFile (result.map fun text => String.join (imports.map fun i => s!"import {i}\n") ++ text)
  | ["relocation", ns, hexFile, outFile] =>
    finish outFile (relocationBlocks ns (← IO.FS.readFile hexFile))
  | ["structured", namespace_, hexFile, factsFile, planFile, lowFile, outFile] =>
    finish outFile (structured k ⟨kernel, imports, namespace_⟩ (← IO.FS.readFile hexFile) (← IO.FS.readFile factsFile)
      (← IO.FS.readFile planFile) (← IO.FS.readFile lowFile) (← rewriteFile hexFile) false false blocks (rom := rom))
  | [mode, ns, hexFile, factsFile, planFile, lowFile, size] => do
    unless mode == "modules" || mode == "refinement" do
      IO.eprintln "expected modules or refinement"
      return 1
    let some limit := size.toNat? | IO.eprintln "expected a module size in bytes"; return 1
    unless !ns.isEmpty && ns.toList.all Char.isAlphanum && limit > 0 do
      IO.eprintln "expected a single module name and a positive size"
      return 1
    let hex ← IO.FS.readFile hexFile
    let plan ← IO.FS.readFile planFile
    if mode == "modules" && rom.isNone then
      if let some split := moving then
        let result := movingModules k ⟨kernel,imports,ns⟩ split hex (← IO.FS.readFile factsFile)
          plan (← IO.FS.readFile lowFile) (← rewriteFile hexFile)
        match result with
        | .error why => IO.eprintln (trialError "GenArr" "main" why); return 1
        | .ok (frames,proof) =>
          let frame := ns ++ "Invariant"
          IO.FS.writeFile (frame ++ ".lean") frames
          IO.FS.writeFile (ns ++ ".lean") proof
          let names := [frame] ++ split.joins ++ [ns]
          IO.FS.writeFile (ns ++ ".modules") (String.join (names.map (· ++ "\n")))
          return 0
      let layout := ns ++ "Layout"
      if let some (frame,text) := bufferFiles k kernel ns layout imports hex plan then
        writeChanged (layout ++ ".lean") frame
        writeChanged (ns ++ ".lean") text
        writeChanged (ns ++ ".modules") s!"{layout}\n{ns}\n"
        return 0
    match structured k ⟨kernel, imports, ns⟩ hex (← IO.FS.readFile factsFile)
        plan (← IO.FS.readFile lowFile) (← rewriteFile hexFile) true (mode == "refinement") blocks (rom := rom) with
    | .ok text => writeModules ns text limit; return 0
    | .error why => IO.eprintln (trialError "GenArr" "main" why); return 1
  | "tamper" :: namespace_ :: module :: hexFile :: factsFile :: planFile :: lowFile :: outFile :: rules =>
    finish outFile (tamper k ⟨kernel, imports, namespace_⟩ module (← IO.FS.readFile hexFile) (← IO.FS.readFile factsFile)
      (← IO.FS.readFile planFile) (← IO.FS.readFile lowFile) rules (← rewriteFile hexFile) blocks rom)
  | _ =>
    IO.eprintln "usage: buffer <namespace> <layout module> <hex> <plan> <layout.lean> <out.lean> | refinement <namespace> <hex> <facts> <plan> <low> <size> | edge <table module> <code.hex> <start> <stop> <depth> <out.lean> | frame <namespace> <code.hex> <plan> <out.lean> | relocation <namespace> <code.hex> <out.lean> | modules <name> <code.hex> <code.facts> <code.plan> <code.low> <bytes> | structured <namespace> <code.hex> <code.facts> <code.plan> <code.low> <out.lean> | tamper <namespace> <artifact module> <code.hex> <code.facts> <code.plan> <code.low> <out.lean> [<rule> ...]"
    return 1

end Tarn.Kernel.GenArr
