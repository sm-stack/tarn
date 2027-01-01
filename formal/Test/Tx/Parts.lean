/- Where a check in parts goes on from, in codes written by hand: the places
   that `walked`, `forked`, `meets` and `turns` take, and others that they
   refuse. Those in an open region are in tests/lists/Parts.lean.
   Artifacts in parts are those of the larger projects, tests/pool among them. -/
import Tarn.Tx.Generate
import Tarn.Tx.Following
import Tarn.Tx.Parts
import Tarn.Tx.Reader
import Tarn.Tx.Segments

namespace Test.Tx.Parts
open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

namespace Equations

private theorem batch : flatChecks [decide (3 < 4), true, Nat.beq 8 8] = true := by decide +kernel
example : decide (3 < 4) = true := flatHead batch
example : Nat.beq 8 8 = true := flatHead (flatTail (flatTail batch))
example : flatChecks [true, false, true] = false := by decide +kernel

open Lean

-- The projections must expose the exact types of the original declarations,
-- including the binder of a universally quantified equation.
kernel_rfl single0 : 2 + 2 = (4 : Nat)
kernel_rfl single1 : ∀ n : Nat, n + 0 = n
kernel_rfl single2 : ([1, 2] : List Nat).length = 2
kernel_rfl single3 : (none : Option Nat).isSome = false

kernel_all together : [part0 : 2 + 2 = (4 : Nat), part1 : ∀ n : Nat, n + 0 = n,
  part2 : ([1, 2] : List Nat).length = 2, part3 : (none : Option Nat).isSome = false]
kernel_part part0 : together 0
kernel_part part1 : together 1
kernel_part part2 : together 2
kernel_part part3 : together 3

run_cmd do
  let ns ← getCurrNamespace
  for i in [:4] do
    let one ← getConstInfo (ns ++ .mkSimple s!"single{i}")
    let member ← getConstInfo (ns ++ .mkSimple s!"part{i}")
    unless one.type == member.type do throwError "changed type of {member.name}"

/-- error: kernel rejected equation Test.Tx.Parts.Equations.bad -/
#guard_msgs in
kernel_all rejected : [good : 1 = (1 : Nat), bad : 1 + 2 = (4 : Nat), last : 3 = (3 : Nat)]

run_cmd do
  let ns ← getCurrNamespace
  for id in [`rejected, `good, `bad, `last] do
    if (← getEnv).contains (ns ++ id) then throwError "unexpected declaration {id}"

end Equations

namespace Literals

-- PUSH0 NOT can name node 1, but this write needs the literal at node 2.
-- The same instruction sequence must also serve a named source operation.
private def literalStore (value : Nat) : Bool :=
  let g : Nodes := [.num 0, .op .not [0], .num (2^256-1)]
  let w := Returning.arrayWords g
  let code := [0x5f,0x19,0x5f,0x52]
  match placeAt w code (layout []) none "store" (· == 3)
      (pokeAt g w code 0 0 value 0) (cut 0 []) with
  | .ok (_, t) => t.pc == 4
  | .error _ => false

#guard literalStore 2
#guard literalStore 1
#guard !literalStore 0

-- One cell at 64, index 0, length 1, end 96. Change just the end node.
private def source : Nodes := [.num 64, .num 0, .num 1, .num 96]
private def table (last : Nat) : Graph :=
  ⟨.node (some (.num 64))
    (.node (some (.num 0)) (.node (some (.num last)) .nil .nil) .nil)
    (.node (some (.num 1)) .nil .nil), 4⟩
private def up : Stand := {most := 128}
private def stage : Stage := ⟨[], {top := 3}, 128, cut 0 []⟩
private def put : Grow := .poke 0 1 2 0 0 (.done 0)

kernel_all accepted : [rightIndex : index source = (table 96).nodes,
  rightGuard : put.cellGuardIn (table 96).bare source 64 up stage = true]
kernel_part rightIndex : accepted 0
kernel_part rightGuard : accepted 1

private def words : Witness := ⟨[],[],[],[],[],[]⟩
private theorem checked : Indexed source words (table 96) words.graph (index words.ids) := by
  have v : (table 96).Valid source := rfl
  exact ⟨bare_of_index v rightIndex, Graph.size_of_valid v, rfl, rfl⟩

example : put.cellGuard source 64 up stage = true := Indexed.guard checked rightGuard

/-- error: kernel rejected equation Test.Tx.Parts.Literals.badIndex -/
#guard_msgs in
kernel_all changedNode : [badIndex : index source = (table 97).nodes,
  sameGuard : put.cellGuardIn (table 96).bare source 64 up stage = true]

/-- error: kernel rejected equation Test.Tx.Parts.Literals.badGuard -/
#guard_msgs in
kernel_all wrongTable : [sameIndex : index source = (table 96).nodes,
  badGuard : put.cellGuardIn (table 97).bare source 64 up stage = true]

-- The first stride hands off exactly the state consumed by the suffix.
private def clearTwice : Grow := .clear 0 (.clear 0 (.done 0))
private def cleared : Stage := {stage with stop := {top := 0}}

kernel_rfl firstStride : clearTwice.strides source words (layout []) [] 64 nowhere up none true stage = some cleared
kernel_rfl suffixWalk : (clearTwice.onto true).walks source words (layout []) [] 64 nowhere up none [true] cleared = some cleared

example : clearTwice.walks source words (layout []) [] 64 nowhere up none [true,true] stage = some cleared :=
  Grow.walks_cons firstStride suffixWalk

/-- error: kernel rejected equation Test.Tx.Parts.Literals.wrongStage -/
#guard_msgs in
kernel_all wrongCut : [wrongStage :
  clearTwice.strides source words (layout []) [] 64 nowhere up none true stage = some stage]

-- The two declarations of a wide walk consume the same indexed state.
private noncomputable def cached :=
  Replay.cached source words (layout []) [] (table 96).bare 4 words.graph (index words.ids) (suffixAt [])

kernel_rfl firstIn : cached.step 64 nowhere up none true clearTwice stage = some cleared
kernel_rfl restIn : cached.walk 64 nowhere up none [true] (clearTwice.onto true) cleared = some cleared

theorem restored : clearTwice.walks source words (layout []) [] 64 nowhere up none [true,true] stage = some cleared :=
  Grow.walks_cons (Indexed.strides (finish := fun _ => nowhere) checked rfl firstIn)
    (Indexed.walks (finish := fun _ => nowhere) checked rfl restIn)

-- The recursive check must reach the continuation with the second stop.
private def endAt (n : Nat) (_ : List Nat) (s : Stop) (_ : Nat) (_ : CState) := s.top == n
kernel_rfl reached : cached.whole 64 (endAt 0) up none clearTwice stage = true
kernel_rfl refused : cached.whole 64 (endAt 3) up none clearTwice stage = false
example : grows source words (layout []) [] 64 (endAt 0) up none clearTwice stage = true :=
  Indexed.whole (finish := fun _ => endAt 0) checked rfl reached

/-- info: 'Test.Tx.Parts.Literals.restored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms restored

-- A back edge must land on the exact loop head, on a JUMPDEST.
private def turn : Turn := ⟨stage.stop,128,cut 0 [],stage.stop,cut 0 [],false⟩
private def back : Grow := .next [] []
private def edge := cut 1 [.lit 0]
private def jump := [0x5b,0x56]
kernel_rfl backIn : Grow.endsAtIn source words (table 96).bare 4 words.graph (index words.ids)
  (suffixAt jump) jump (some turn) back stage edge = true
example : Grow.endsAt source words jump (some turn) back stage edge = true :=
  Indexed.endsAt checked rfl backIn
kernel_rfl notDest : Grow.endsAtIn source words (table 96).bare 4 words.graph (index words.ids)
  (suffixAt jump) [0,0x56] (some turn) back stage edge = false

-- The last of two writes to a span wins. The other two tries and
-- the image and data limits are covered by the same equation.
private def cuts : Layout :=
  ⟨.node (some ⟨3,[1]⟩) .nil .nil, .node (some (cut 1 [])) .nil .nil,
    12, .node (some 2) .nil .nil, some 7⟩
kernel_rfl cutsEq : layout [(0,⟨0,[]⟩),(0,⟨3,[1]⟩)] [(0,cut 1 [])] 12 [(0,2)] (some 7) = cuts
kernel_rfl found : cuts.spans.get 0 = some ⟨3,[1]⟩

/-- error: kernel rejected equation Test.Tx.Parts.Literals.badSite -/
#guard_msgs in
kernel_all wrongSite : [badSite : layout [(0,⟨3,[1]⟩)] [(0,cut 1 [])] 12 [(0,1)] (some 7) = cuts]

-- A PUSH2 at byte 255 needs two bytes of the next page.
private def tailBytes := [0x12,0x34]
private def image := List.replicate 255 0 ++ [0x61] ++ tailBytes
private def pages := index [image,tailBytes]
kernel_rfl pageCheck : index (pageTails 2 image) = pages
theorem readEq : pageAt image 2 pages = suffixAt image := pageAt_eq pageCheck

kernel_rfl push : opcodeIn (pageAt image 2 pages) 255 = some (.push 0x1234,258)
kernel_rfl boundary : pageAt image 2 pages 256 = tailBytes
kernel_rfl last : pageAt image 2 pages 257 = [0x34]
kernel_rfl past : pageAt image 2 pages 258 = []
kernel_rfl fallback : pageAt image 1 (index [image]) 256 = tailBytes

/-- error: kernel rejected equation Test.Tx.Parts.Literals.badPage -/
#guard_msgs in
kernel_all wrongPage : [badPage : index (pageTails 2 image) = index [image,[0x12,0x35]]]

/-! ### Saved native paths -/

-- Exercise the variable-width fields and the two different kinds of turns.
private def richPlan : List (Option Found) :=
  let s := {edge with
    tags := [.lit (2^256-1),.way 1 [2,3],.guarded 4 5 6 (some 7),.masked 8 9 none 10],
    mem := [⟨.past 11 12 13,14,.val 15 16,17⟩]}
  let x := {stage with fs := [1,2], stop := ⟨3,some 4,.turns 5 6⟩, s}
  let b : DAG.Span := ⟨7,[3,2]⟩
  let cs := [(edge,[1,2]),(s,[])]
  let f := Fill.turn s edge s stage x (up.above 7 8 9) turn
    (.fork x stage (.via [s] edge) (.cell s x .whole)) (.nest x stage up (.ending b cs s) .whole)
  let a : Spot := ([1],s)
  let rest := Part.meet a a a (.fork a a .whole .whole) (.long false b cs edge a .whole) (.walk [true,false] a .whole)
  [none,some ⟨1,9,.opens x f (some (a,.turn a a s .whole rest))⟩]

#guard (PathPlan.decode (PathPlan.encode richPlan)).any fun ps => PathPlan.encode ps.toList == PathPlan.encode richPlan
#guard (PathPlan.decode (PathPlan.encode richPlan ++ " 0")).isNone
#guard (PathPlan.decode "1 1 1 2 7").isNone

end Literals

namespace Saved

-- Clearing the buffer twice leaves both the PC and the stack unchanged.
def dispatch.read : DAG.Entry :=
  ⟨[.num 0], .built 0 0 (.clear 0 (.clear 0 (.done 0))) {} .ret .pass⟩
def dispatch := dispatch.read.run
theorem dispatch.stdCore : dispatch = dispatch.read.run := rfl
def code := [0x5f,0x5f,0xf3]
def states : List CState := []
def cuts := layout [(0,⟨2,[]⟩)]

-- Install a literal beside the witness and run the real saved-path
-- consumer. Either two single strides or one two-stride walk is valid.
open Lean Elab Command in
private def consume (split : Bool) (via last : Nat) : CommandElabM Unit := do
  let stage (pc : Nat) : Stage := ⟨[],{top := 0},1,cut pc []⟩
  let rest : Fill := if split then .walk [true] (stage 0) (stage 0) .whole else .whole
  let dirs := if split then [true] else [true,true]
  let path := Part.opens (stage 0) (.walk dirs (stage via) (stage last) rest) none
  let text := PathPlan.encode [some ⟨4,16,path⟩]
  let w := mkIdent `words
  elabCommand (← `(def $w := Returning.arrayWords dispatch.read.nodes))
  elabCommand (← `(def $(mkIdent `flatPaths1) : String := $(quote text)))
  elabCommand (← `(set_option tarn.parts 1 in
    tx_segments dispatch code $w cuts states))

namespace Good
run_cmd consume true 0 0
/-- info: 'Test.Tx.Parts.Saved.Good.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bytecode
end Good

namespace BadFirst
/-- error: inconsistent saved single-stride stages -/
#guard_msgs in
run_cmd consume true 1 0
end BadFirst

namespace BadLast
/-- error: inconsistent saved single-stride stages -/
#guard_msgs in
run_cmd consume true 0 1
end BadLast

namespace Longer
run_cmd consume false 0 0
/-- info: 'Test.Tx.Parts.Saved.Longer.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bytecode
end Longer

-- Agreement alone is insufficient. The endpoint must match execution.
namespace BadBoth
/-- (kernel) declaration type mismatch -/
#guard_msgs (substring := true) in
run_cmd consume true 1 1
end BadBoth

-- This graph is narrow, so the first PC used to be skipped here too.
namespace BadMid
/-- (kernel) declaration type mismatch -/
#guard_msgs (substring := true) in
run_cmd consume false 1 0
end BadMid

namespace BadEnd
/-- (kernel) declaration type mismatch -/
#guard_msgs (substring := true) in
run_cmd consume false 0 1
end BadEnd

end Saved

private def nodes : Nodes := [.word 0,.num 5,.num 7,.wvar 3]
private def node (i : Nat) (tag : Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨nodes,List.range 4,nodes,List.range 4,[node 0 (.word 0),node 1 (.lit 5),node 2 (.lit 7),node 3 (.is 3)],List.range 4⟩

/-- The spans and joins of a flow. The checker takes them. -/
private def cuts (p : Flow) (code : List Nat) : Layout :=
  match discover ⟨nodes,p⟩ witness code (layout []) none p (cut 0 []) none with
  | .ok d => layout d.spans d.joins
  | .error _ => layout []

private def start : CState := cut 0 []
private def test (yes : Nat) := [0x5f,0x35,0x60,yes,0x57]
private def finish := [0x5f,0x52,0x60,0x20,0x5f,0xf3]

/-- Another place: a byte on, with one word more, or with a node taken for
    an address. -/
private def others (x : Spot) : List Spot :=
  [(x.1,{x.2 with pc := x.2.pc+1}),(x.1,{x.2 with tags := .lit 0 :: x.2.tags}),(1::x.1,x.2)]

/-! ### Two ways -/

/-- `if x then 5 else 7`, returned by each way for itself. -/
private def two : Flow := .choose 0 (.finish [1]) (.finish [2])
private def twoCode (no : Nat) := test 13 ++ [0x60,no] ++ finish ++ [0x5b,0x60,5] ++ finish
private def ways (code : List Nat) : Option (Spot × Spot) :=
  (((cuts two (twoCode 7)).next witness code start).bind (fork nodes witness code · 0)).map fun (u,v) => (([],u),([],v))
private def takes (code : List Nat) (x y : Spot) : Bool := forked nodes witness (cuts two (twoCode 7)) code two [] start x y

#guard checkFrom none nodes witness (cuts two (twoCode 7)) (twoCode 7) two [] start none
#guard (ways (twoCode 7)).any fun (x,y) => takes (twoCode 7) x y
#guard (ways (twoCode 7)).any fun (x,y) => !takes (twoCode 7) y x && (others x).all (!takes (twoCode 7) · y) &&
  (others y).all (!takes (twoCode 7) x ·)
-- The jump goes elsewhere.
#guard (ways (twoCode 7)).any fun (x,y) => !takes ((twoCode 7).set 3 14) x y
-- A flow with one way has no fork.
#guard (ways (twoCode 7)).any fun (x,y) => !forked nodes witness (cuts two (twoCode 7)) (twoCode 7) (.finish [1]) [] start x y

/-- One way is gone along, and the other is checked beside it. -/
private def along (code : List Nat) (x : Spot) : Bool := walked none nodes witness (cuts two (twoCode 7)) code none none [true] two [] start x

#guard (ways (twoCode 7)).any fun (x,_) => along (twoCode 7) x && (others x).all (!along (twoCode 7) ·)
#guard (ways (twoCode 7)).any fun (x,y) => !along (twoCode 7) y && !along (twoCode 8) x
-- There is no step after the last one.
#guard (ways (twoCode 7)).any fun (x,_) => !walked none nodes witness (cuts two (twoCode 7)) (twoCode 7) none none [true,true] two [] start x

/-! ### Two ways that meet -/

private def met (rest : Flow) : Flow := .branch 0 (.alias 1 3 .pass) (.alias 2 3 .pass) rest
private def metCode := test 10 ++ [0x60,7,0x60,14,0x56] ++ [0x5b,0x60,5,0x5b] ++ [0x5b] ++ finish
private def metCuts : Layout := cuts (met (.finish [3])) metCode
private def places : Option (Spot × Spot × Spot) := do
  let t ← metCuts.next witness metCode start
  let (u,v) ← fork nodes witness metCode t 0
  return (([],u),([],v),([],← metCuts.joins.get t.pc))
private def meet (p : Flow) (x y z : Spot) : Bool := meets nodes witness metCuts metCode p [] start x y z

#guard checkFrom none nodes witness metCuts metCode (met (.finish [3])) [] start none
#guard places.any fun (x,y,z) => meet (met (.finish [3])) x y z
#guard places.any fun (x,y,z) => !meet (met (.finish [3])) y x z && (others x).all (!meet (met (.finish [3])) · y z) &&
  (others y).all (!meet (met (.finish [3])) x · z) && (others z).all (!meet (met (.finish [3])) x y ·)
-- What a call in an arm answers is not known where the arms meet.
private def asks (rest : Flow) : Flow := .branch 0 (.ask (.static 1 2) (.words []) 3 .pass) .pass rest
#guard places.any fun (x,y,z) => meet (asks (.finish [1])) x y z && !meet (asks (.relay true)) x y z

/-! ### A turn of a loop

`for i in [0:n]` logs `x`, and `x` is returned. With `quits` a turn may leave,
and then word 7 says so. -/

private def turning : Nodes := [.num 0,.num 1,.word 0,.word 32,.wvar 4,.op .lt [4,2],.op .add [4,1],.wvar 7]
private def turnWitness : Witness := ⟨turning,List.range 8,turning,List.range 8,
  [node 0 (.lit 0),node 1 (.lit 1),node 2 (.word 0),node 3 (.word 32)] ++ (List.range 4).map fun i => node (i+4) (.is (i+4)),List.range 8⟩
private def head (quits : Bool) : Head := ⟨4,0,5,6,2,cond quits [7] [],cond quits [0] [],quits⟩
private def turnCode : List Nat := [0x60,0x20,0x35,0x5f,0x52,0x5f,0x35,0x5f] ++ [0x5b,0x81,0x81,0x10,0x60,19,0x57] ++ [0x60,0x20,0x5f,0xf3] ++
  [0x5b,0x60,0x20,0x5f,0xa0,0x60,0x01,0x01,0x60,8,0x56]
private def loop (rest : Flow := .finish [3]) : Flow := .loop (head false) (.log [3] [] (.next [] [])) rest
private def turnCuts : Layout := cuts' (loop (.finish [3]))
where cuts' (p : Flow) := match discover ⟨turning,p⟩ turnWitness turnCode (layout []) none p (cut 0 []) none with
  | .ok d => layout d.spans d.joins
  | .error _ => layout []
/-- The start of a turn, what follows the loop, and the end of a turn. -/
private def turn : Option (Spot × Spot × CState) := do
  let t ← turnCuts.next turnWitness turnCode start
  let j ← turnCuts.join t
  let (a,b) ← (turnCuts.next turnWitness turnCode j).bind (fork turning turnWitness turnCode · 5)
  return (([],a),([],b),turned turnWitness (head false) j)
private def takesTurn (p : Flow) (x y : Spot) (back : CState) : Bool := turns turning turnWitness turnCuts turnCode p [] start x y back

#guard checkFrom none turning turnWitness turnCuts turnCode (loop) [] start none
#guard turn.any fun (x,y,z) => takesTurn (loop) x y z
#guard turn.any fun (x,y,z) => !takesTurn (loop) y x z && (others x).all (!takesTurn (loop) · y z) && (others y).all (!takesTurn (loop) x · z)
-- A turn ends with the next index at the head, and not with the same one.
#guard turn.any fun (x,y,z) => (others ([],z)).take 2 |>.all fun u => !takesTurn (loop) x y u.2
#guard turn.any fun (x,y,_) => ((turnCuts.next turnWitness turnCode start).bind turnCuts.join).any fun j => !takesTurn (loop) x y j
-- What a call in a turn answers is not known after it, and only a loop has turns.
#guard turn.any fun (x,y,z) => !takesTurn (.loop (head false) (.ask (.static 1 2) (.words []) 3 (.next [] [])) (.relay true)) x y z &&
  !takesTurn (.finish [3]) x y z
-- Only a turn that can leave goes on to what follows the loop.
#guard ((loop).leaves start).isNone && (Flow.loop (head true) .pass .pass).leaves start == some (7,start)

/-! ### A trie in parts -/

private def trie : Graph := ⟨index nodes,4⟩
example : trie.Valid nodes := graph_of (lists_next 2 rfl (by decide +kernel) rfl (lists_last (by decide +kernel)))
#guard !(index [Node.word 0,.num 5,.num 7,.num 3]).holds ((nodes.drop 2).take 2) 2

/-- `n` nodes that differ. -/
private def many (n : Nat) : Nodes := (List.range n).map fun i => if i % 3 == 0 then .const i else .add (i-1) (i/2)

open Lean Elab Command in
/-- `Read.addValid` for `many n`, and a graph that has `edit` of them. -/
private def looksUp (name : Name) (n : Nat) (edit : Nodes → Nodes := id) (size := n) : CommandElabM Unit := liftTermElabM do
  let name := `Parts ++ name
  let literal (part : Name) (type value : Expr) :=
    addDecl (.defnDecl {name := name ++ part, levelParams := [], type, value, hints := .regular 0, safety := .safe})
  literal `nodes (toTypeExpr (List Tarn.Kernel.Node)) (toExpr (α := List Tarn.Kernel.Node) (many n))
  literal `graph (mkConst ``Graph) (mkApp2 (mkConst ``Graph.mk) (toExpr (index (edit (many n)))) (mkRawNatLit size))
  Tarn.Read.addValid (name ++ `valid) (mkConst (name ++ `nodes)) (mkConst (name ++ `graph)) n

-- Three parts, the last with two nodes, and two that are full.
run_cmd looksUp `three 2050
run_cmd looksUp `two 2048

example : Parts.three.graph.Valid Parts.three.nodes := Parts.three.valid
/-- info: 'Parts.three.valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parts.three.valid

-- A node that is another one in the first, a middle and the last part, one that
-- is missing at the end, and a size that is not the list's. Each is refused in the
-- part that has it.
/-- Parts.first.graph.nodes.holds (List.take 1024 Parts.first.nodes) 0 = true -/
#guard_msgs (substring := true, whitespace := lax) in run_cmd looksUp `first 2050 (·.set 5 (.const 7))
/-- Parts.middle.graph.nodes.holds (List.take 1024 Parts.middle.valid0.rest) 1024 = true -/
#guard_msgs (substring := true, whitespace := lax) in run_cmd looksUp `middle 2050 (·.set 1024 (.const 7))
/-- Parts.last.graph.nodes.holds Parts.last.valid1.rest 2048 && (Nat.add 2048 Parts.last.valid1.rest.length).beq 2050) -/
#guard_msgs (substring := true, whitespace := lax) in run_cmd looksUp `last 2050 (·.set 2049 (.const 7))
/-- Parts.short.graph.nodes.holds Parts.short.valid1.rest 2048 && (Nat.add 2048 Parts.short.valid1.rest.length).beq 2050) -/
#guard_msgs (substring := true, whitespace := lax) in run_cmd looksUp `short 2050 (·.take 2049)
/-- Parts.size.graph.nodes.holds Parts.size.valid1.rest 2048 && (Nat.add 2048 Parts.size.valid1.rest.length).beq 2051) -/
#guard_msgs (substring := true, whitespace := lax) in run_cmd looksUp `size 2050 (size := 2051)
/-- Parts.less.graph.nodes.holds Parts.less.valid1.rest 2048 && (Nat.add 2048 Parts.less.valid1.rest.length).beq 2000) -/
#guard_msgs (substring := true, whitespace := lax) in run_cmd looksUp `less 2050 (size := 2000)

run_cmd
  for name in [`first,`middle,`last,`short,`size,`less] do
    if (← Lean.getEnv).contains (`Parts ++ name ++ `valid) then throwError "{name} is refused"

/-! A part has fewer steps where each has many nodes. The first is Base64 of
    Solady, four methods with a loop each that were one part of 25 steps. -/

#guard stepsWithin 80 25 2377 == 10
#guard stepsWithin 80 400 5000 == 80
#guard stepsWithin 3 400 5000 == 3
#guard stepsWithin 80 1 5000 == 1

/-! ### An entry in stretches -/

/-- `2^(n+1)-1` words that differ, and lowering adds one. -/
private def tree (i : Nat) : Nat → Tarn.E
  | 0 => .num (2^200+i)
  | n+1 => .op2 .add (tree (2*i) n) (tree (2*i+1) n)
def Long.ap : Arms := .leaf (.ret [.w (tree 1 11)])
def Short.ap : Arms := .leaf (.ret [.w (tree 1 9)])
/-- `ap` as `Read.addRead` has to define it. -/
private def lowered (ap : Arms) : Option DAG.Entry := (lowerMany ap).toOption.map (·.1)

-- 4,096 nodes and 1,024, in the room that the reader gives itself.
open Lean Elab Command in
run_cmd
  for name in [``Long.ap,``Short.ap] do
    let name := name.getPrefix
    discard <| Tarn.Read.withRoom <| liftTermElabM <| Tarn.Read.addRead (name ++ `read) (name ++ `ap)

#guard Long.read.nodes.length == 4096 && some Long.read.nodes == (lowered Long.ap).map (·.nodes)
#guard Short.read.nodes.length == 1024 && some Short.read.nodes == (lowered Short.ap).map (·.nodes)
-- Each stretch has 1,024 nodes and then all that follow.
#guard Long.read.nodes0 == Long.read.nodes && Long.read.nodes3 == Long.read.nodes.drop 3072
run_cmd
  for name in [`Long.read.nodes4,`Short.read.nodes0] do
    if (← Lean.getEnv).contains (`Test.Tx.Parts ++ name) then throwError "{name} is not needed"

end Test.Tx.Parts

namespace Test.Tx.Parts.FollowCut
open Tarn.Tx.DAG Lean

-- Force a cut between two log steps. The kernel checks the saved Seen
-- literal both at its declaration and when checking the next step.
run_cmd do
  let a : Entry := ⟨[.num 0, .word 0, .wvar 2, .wvar 3, .wvar 4], .log [1] [] (.log [1] [] (.finish [1]))⟩
  let r ← IO.ofExcept (Tidying.find a)
  let m := r.tidy.paired a r.entry
  Sharing.literal `original (mkConst ``Entry) (toExpr a)
  Sharing.literal `result (mkConst ``Entry) (toExpr r.entry)
  Sharing.literal `tidy (mkConst ``Tidy) (toExpr r.tidy)
  Sharing.literal `both (mkConst ``Match) (toExpr m)
  discard <| followed (mkIdent `both) (mkIdent `tidy) (mkIdent `original) (mkIdent `result)
    m r.tidy a r.entry 1

example : (tidyAt0 : Seen).walked = 0 := rfl
end Test.Tx.Parts.FollowCut
