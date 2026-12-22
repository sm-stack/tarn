/- Untrusted certificate discovery. Only the resulting graph and proposed
   span lengths and IDs cross into the kernel. -/
import Tarn.Tx.Flow
import Tarn.Gen.Gen

namespace Tarn.Tx.DAG
open Kernel

private def parse (src : Nodes) (ir : String) : Except String Nodes := do
  let mut ids := src.filterMap fun | .wvar j => some j | _ => none
  let mut low := #[]
  for line in ir.splitOn "\n" do
    match Gen.words line with
    | [] | "O" :: _ | ["DYNAMIC_RETURN"] => continue
    | "effect" :: _ =>
      low := low.push (Kernel.Node.wvar (ids.headD (src.length + low.size)))
      ids := ids.drop 1
    | _ =>
      let some n := Gen.parseNode line | throw s!"invalid ordered IR {line}"
      low := low.push n
  return low.toList

-- Read the same rewrite and fact files as the stock proof generator.
-- An effect's incoming edges belong to Flow, so the upper graph sees
-- a parameter at its original source ID and no arithmetic premises.
def propose (src : Nodes) (graph ir factsText : String) : Except String Witness := do
  let (rewrite,midText) ← match graph.splitOn "\n" with
    | line::lines => match Gen.words line with
      | "MAP" :: "0" :: ns => do
        let some ids := ns.mapM String.toNat? | throw "invalid rewrite map"
        pure (ids.take src.length, String.intercalate "\n" lines)
      | _ => pure (List.range src.length,graph)
    | _ => throw "empty graph"
  let mid ← parse src midText
  let mut low := (← parse src ir).toArray
  let mut entries : Array Kernel.Entry := #[]
  for row in (← Gen.parseFacts factsText).entries do
    match row with
    | .node f =>
      if let some (.wvar _) := low[f.w]? then
        let .is r := f.tag | throw "missing effect ID"
        let some (.wvar j) := mid[r]? | throw s!"effect does not match node {r}"
        low := low.set! f.w (.wvar j)
        entries := entries.push (Kernel.Entry.node {f with pre := []})
      else entries := entries.push row
    | _ => entries := entries.push row
  let mut ids := #[]
  let mut links := #[]
  let c := bare mid
  for r in rewrite do
    let found : Option (Nat × Nat) := (List.range entries.size).findSome? fun (k : Nat) =>
      match (entries[k]? : Option Kernel.Entry) with
      | some (Kernel.Entry.node f) => if exactIs P c f.tag r then some (k,f.w) else none
      | _ => none
    if let some (k,id) := found then
      ids := ids.push id
      links := links.push k
    else
      -- Constants removed by simplification can still have a source ID.
      let some (.num n) := mid[r]? | throw s!"missing word fact for node {r}"
      ids := ids.push low.size
      links := links.push entries.size
      entries := entries.push (.node ⟨low.size,.lit n,[]⟩)
      low := low.push (.num n)
  let facts ← Gen.fillSums P c (bare low.toList) entries.toList
  let w := Witness.mk low.toList ids.toList mid rewrite facts links.toList
  unless upper src w do throw "invalid Tx rewrite or lowering facts"
  return w

-- Try a witness only on an operation that consumes one. crun independently
-- replays the entire span with the resulting list.
private def span (w : Witness) (code : List Nat) (start : CState) (endPc : Option Nat) (focus : Option Nat := none) :
    Except String (Span × CState) := do
  let bs := drop start.pc code
  let len := min (width bs.length bs) (endPc.getD code.length - start.pc)
  let c := context w.graph bs len
  -- Repeated calldata checks and mapping accesses can have identical
  -- operands. Try the nodes nearest this source boundary first.
  let all := List.range w.low.length
  let order := match focus with
    | none => all
    | some i => (all.take (i+1)).reverse ++ all.drop (i+1)
  let mut s := {start with pc := 0}
  let mut ids := #[]
  let mut count := 0
  for _ in [:len] do
    if s.pc == len then break
    if endPc.isNone && (drop s.pc bs).take 2 == [0x5f,0x51] then break
    let guessed := order.findSome? fun j =>
      match cstep P c s [j] with
      | .next t [] => some (j,t)
      | _ => none
    if let some (j,t) := guessed then
      ids := ids.push j
      s := t
    else
      let .next t _ := cstep P c s [] | throw s!"no witness at PC {start.pc+s.pc}, {Gen.state s}, focus {focus}"
      s := t
    count := count+1
  let b := Span.mk count ids.toList
  let some t := advance w.graph code start b | throw s!"span replay failed at PC {start.pc}"
  return (b,t)

structure Discovery where
  spans : Spans := []
  joins : Joins := []
  exit : Option CState := none
  methods : List CState := []

private def focusId : Flow → Option Nat
  | .require i .. | .choose i .. | .read _ i _ | .arg _ i _ => some i
  | .write _ x y _ => some (max x y)
  | .log xs .. => xs.head?
  | _ => none

def discover (a : Entry) (w : Witness) (code : List Nat) (image : Nat) :
    Flow → CState → Option Nat → Except String Discovery
  | p,s,goal => do
    let (b,t) ← match p with
      | .method .. => pure (⟨0,[]⟩,s)
      | _ => span w code s (if p matches .pass then goal else none) ((focusId p).map w.atN)
    let rest ← match p with
      | .method p => do
        let inner ← discover a w code image p s goal
        return {inner with methods := s :: inner.methods}
      | .require i data p => do
        let some (u,v) := fork a.nodes w code t i | throw s!"guard {i} at PC {t.pc}, {Gen.state t}"
        let (f,r) ← span w code v none
        unless reverts w code r data do throw s!"revert payload at PC {r.pc}"
        let next ← discover a w code image p u goal
        pure {next with spans := (v.pc,f)::next.spans}
      | .revert data => do
        unless reverts w code t data do throw s!"revert at PC {t.pc}"
        pure {}
      | .choose i y n => do
        let some (u,v) := fork a.nodes w code t i | throw s!"condition {i} at PC {t.pc}, {Gen.state t}"
        let yes ← discover a w code image y u goal
        let no ← discover a w code image n v goal
        pure {spans := yes.spans ++ no.spans, joins := yes.joins ++ no.joins,
              methods := yes.methods ++ no.methods}
      | .read q j p => do
        let some u := load a.nodes w code t q j | throw s!"read {repr q} at PC {t.pc}"
        discover a w code image p u goal
      | .write temp x y p => do
        let some u := store a.nodes w code t temp x y | throw s!"write at PC {t.pc}"
        discover a w code image p u goal
      | .log d ts p => do
        let some u := record a.nodes w code t d ts | throw s!"log at PC {t.pc}"
        discover a w code image p u goal
      | .branch i y n p => do
        let some (u,v) := fork a.nodes w code t i | throw s!"fork at PC {t.pc}"
        let left ← discover a w code image n v none
        let some j := left.exit | throw "missing join"
        let right ← discover a w code image y u (some j.pc)
        let tail ← discover a w code image p j goal
        pure {tail with spans := left.spans ++ right.spans ++ tail.spans,
                        joins := (t.pc,j)::(left.joins ++ right.joins ++ tail.joins)}
      | .pass => do
        if goal == some t.pc || goal == some 0 then pure {exit := some (cut t.pc t.tags)}
        else
          let .lit d :: ts := t.tags | throw s!"jump at PC {t.pc}"
          pure {exit := some (cut d ts)}
      | .buffer dyn xs => do
        unless counted a.nodes w code t dyn xs do throw s!"buffer at PC {t.pc}"
        pure {}
      | .arg i j p => do
        let some u := arg w code t image i j | throw s!"argument {i} at PC {t.pc}, {Gen.state t}"
        discover a w code image p u goal
      | .deploy xs => do
        unless installs a.nodes w code t image xs do throw s!"deploy at PC {t.pc}, {Gen.state t}"
        pure {}
      | .finish xs => do
        if finish a.nodes w code t xs then pure {}
        else
          let some j := jump t | throw s!"return at PC {t.pc}, {Gen.state t}"
          unless pass code t j do throw s!"return jump at PC {t.pc}"
          let (f,r) ← span w code j none
          unless finish a.nodes w code r xs do throw s!"joined return at PC {r.pc}"
          pure {spans := [(j.pc,f)]}
    return {rest with spans := (s.pc,b)::rest.spans}

def render (name : String) (code : List Nat) (hex : String) (w : Witness)
    (d : Discovery) (back := 0) (image := 0) : String :=
  let joins := Gen.list (d.joins.map fun (pc,j) => s!"({pc},cut {j.pc} {Gen.list (j.tags.map Gen.tag)})")
  let spans := Gen.list (d.spans.map fun (pc,b) => s!"({pc},⟨{b.steps},{b.witness}⟩)")
  let runtime := if hex.isEmpty then "" else s!"@[irreducible] def code : List Nat := Tarn.bytesOf {code.length} 0x{hex}\n"
  s!"namespace {name}\n{runtime}def states : List Tarn.Kernel.CState := {Gen.list (d.methods.map Gen.state)}\n" ++
    s!"def witness : Witness := ⟨{Gen.list (w.low.map Gen.node)},{w.ids},\n  {Gen.list (w.mid.map Gen.node)},{w.rewrite},\n  {Gen.list (w.facts.map Gen.entry)},{w.links}⟩\n" ++
    s!"def back : Nat := {back}\ndef cuts : Layout := layout {spans} {joins}{if image == 0 then "" else s!" {image}"}\nend {name}\n"

-- Generate only data. Statements imports the compiler's actual runtime
-- independently and certifies every arm against that same constant.
def emitEntry (graphName file : String) (a : Entry) (image := 0) (ns := "Verified") : IO Unit := do
  let path := "../out/" ++ file
  let rew := path ++ ".rewrite"
  let graph ← IO.FS.readFile (if ← System.FilePath.pathExists rew then rew else "../out/" ++ graphName ++ ".graph")
  let ir ← IO.FS.readFile (path ++ ".ir")
  let facts ← IO.FS.readFile (path ++ ".facts")
  let code := Gen.fromHex (← IO.FS.readFile (path ++ ".hex")).trimAscii.toString
  let w ← IO.ofExcept (propose a.nodes graph ir facts)
  let d ← IO.ofExcept (discover a w code image a.body (cut 0 []) none)
  unless upper a.nodes w && check a.nodes w (layout d.spans d.joins image) code a.body (cut 0 []) none do throw (IO.userError s!"invalid certificate for {file}")
  let runtime := (← IO.FS.readFile (path ++ ".lean")).replace "Verified" ns
  IO.FS.writeFile (path ++ ".lean") (runtime ++ "open Tarn.Tx.DAG\n" ++ render ns code "" w d (image := image))

end Tarn.Tx.DAG
