/- What the generator makes of a loop's head state while it does not know which
   slot has which word. The namings that it can reach are compared with a list
   of all of them. That each is then checked is in the projects with a loop:
   tests/slots has twelve words that all start as zero. -/
import Tarn.Tx.Generate

namespace Test.Tx.Heads
open Tarn Tarn.Tx.DAG Tarn.Kernel

/-- Slots from the top down with the words that each can be. Slot `i` can also
    be what it holds, `.lit i`, where `stays` has it. -/
private def start (s : List (List Nat)) (stays : List Nat) : Heads :=
  {names := (s.flatten.eraseDups).map .is
   slots := s.zipIdx.map fun (can,i) => can.map .is ++ if stays.contains i then [.lit i] else []}

/-- Every naming that is left, where each step picks for the first open slot. -/
private def reached : Nat → Heads → List (List Tag)
  | 0,_ => []
  | fuel+1,h => match h.open? with
    | none => [h.tags 0]
    | some k => (h.pick k).flatMap (reached fuel)

/-- One choice for each slot, where no word is taken twice. -/
private def every (h : Heads) : List (List Tag) :=
  let all := h.slots.foldr (fun can rest => can.flatMap fun t => rest.map (t::·)) [[]]
  all.filter fun tags =>
    let own := tags.filter h.names.contains
    own.eraseDups.length == own.length

/-- The search leaves out no naming and makes none twice. -/
private def whole (s : List (List Nat)) (stays : List Nat) : Bool :=
  let h := start s stays
  (h.settle.map (reached (s.length+1))).getD [] == every h

#guard whole [] [] && whole [[]] [0] && whole [[0]] [] && whole [[0]] [0]
#guard whole [[0],[0,1],[1]] [0,1,2]
-- Two words that start alike, and copies of them that stay.
#guard whole [[0,1],[],[0,1],[2],[0,1]] [0,1,2,3,4]
#guard whole [[0,1,2],[3],[0,1,2],[3,4],[0,1,2],[4]] [1,3,5]
-- Fewer words than slots, where none stays, have no naming.
#guard whole [[0,1],[0,1],[0,1]] [] && (every (start [[0,1],[0,1],[0,1]] [])).isEmpty

-- One name that is known settles the others, as far as it goes.
#guard ((start [[0],[0,1],[0,1,2]] []).settle.map (·.tags 0)) == some [.is 0,.is 1,.is 2]
#guard ((start [[0],[0]] []).settle.map (·.tags 0)) == none

/-! ### The end of a turn

Slots 0 and 1 are open, with the tags `.word open0` and `.word (open0+1)`. Word 0 comes
round as node 7 and word 1 as node 8. -/

private def open0 := 2^256
private def fits (a t : Tag) : Bool := (a,t) == (.is 7,.is 0) || (a,t) == (.is 8,.is 1)
private def after (stack : List Tag) : List (List Tag) := ((start [[0,1],[0,1]] [0,1]).narrow open0 fits stack).slots
#guard after [.is 7,.is 8] == [[.is 0],[.is 1]]
-- One that is as it was is no word of the loop. What another one has says nothing.
#guard after [.word open0,.is 8] == [[.lit 0],[.is 1]]
#guard after [.word (open0+1),.is 8] == [[.is 0,.is 1,.lit 0],[.is 1]]
-- A node that no word comes round as leaves the slot with nothing.
#guard after [.is 9,.is 8] == [[],[.is 1]]
#guard after [.is 7] == [[.is 0,.is 1,.lit 0],[.is 0,.is 1,.lit 1]]

/-! ### A loop that has none

`n` words that all start as zero, over `n` slots, and STOP where the test of
the loop should be. Each order of the words is a head state, and none leads on. -/

private def stuck (n : Nat) : String :=
  let js := (List.range (n-1)).map (· + 6)
  let g : Nodes := [.num 0,.num 1,.num 3,.wvar 3,.op .add [3,1],.op .lt [3,2]] ++ js.map .wvar
  let tags : List Tag := [.lit 0,.lit 1,.lit 3,.is 3,.is 4,.is 5] ++ js.map .is
  let own := List.range g.length
  let w : Witness := ⟨g,own,g,own,(tags.zip g).mapIdx fun i (t,nd) =>
    .node ⟨i,t,match nd with | .op _ xs => xs | _ => []⟩,own⟩
  let h : Head := {i := 3,start := 0,test := 5,up := 4,count := 2,js,xs := js.map fun _ => 0}
  let body : Flow := .loop h (.next js js) (.finish [0])
  match discover ⟨g,body⟩ w (List.replicate n 0x5f ++ [0x5b,0x00]) (layout []) none body (cut 0 []) none with
  | .ok _ => "found"
  | .error e => e.said
-- Eight words have 40,320 orders. The STOP takes none of them, so that one try
-- is enough and nothing is said of a limit.
#guard (stuck 8).startsWith "loop test at PC 9, "
#guard (stuck 3).startsWith "loop test at PC 4, "

/-! ### A loop that shared code goes back to

Two words are written by one body, which lies behind everything else, and the
second call of it goes back to the head of a loop. So the loop starts at the
JUMP out of the body, and no JUMPDEST need be behind that. -/

private def marked : Tarn.Tx.DAG.Entry :=
  ⟨[.num 0,.num 1,.num 3,.num 5,.num 2,.wvar 5,.op .add [5,1],.op .lt [5,2]],
    .write false 1 3 (.write false 4 3 (.loop ⟨5,0,7,6,2,[],[],false⟩ (.next [] []) (.finish [0])))⟩
private def markedWitness : Witness :=
  let own := List.range marked.nodes.length
  let tags : List Tag := [.lit 0,.lit 1,.lit 3,.lit 5,.lit 2,.is 5,.is 6,.is 7]
  ⟨marked.nodes,own,marked.nodes,own,(tags.zip marked.nodes).mapIdx fun i (t,nd) =>
    .node ⟨i,t,match nd with | .op _ xs => xs | _ => []⟩,own⟩

/-- The counter, `[1] = 5`, `[2] = 5` and three turns, and then `end_`. The
    second call comes back at 20, the head is at 21 and the body at 43. -/
private def calls (back : Nat) (end_ : List Nat) : List Nat :=
  [0x5f,0x60,10,0x60,5,0x60,1,0x60,43,0x56,0x5b,0x60,back,0x60,5,0x60,2,0x60,43,0x56] ++
  [0x5b,0x5b,0x60,3,0x81,0x10,0x60,36,0x57,0x5f,0x5f,0x52,0x60,0x20,0x5f,0xf3] ++
  [0x5b,0x60,1,0x01,0x60,21,0x56] ++ [0x5b,0x55,0x56] ++ end_

private def follows (code : List Nat) : Bool :=
  let sites := [(9,0),(19,0),(43,2),(44,2),(45,0)]
  match discover marked markedWitness code (layout [] [] 0 sites) none marked.body (cut 0 []) none with
  | .ok d => accepts marked markedWitness (layout d.spans d.joins 0 sites) code
  | .error _ => false

-- The body is last, or a JUMPDEST that is no head lies behind it.
#guard follows (calls 20 [])
#guard follows (calls 20 [0x5b,0x5f,0x5f,0xfd])
-- The body goes back to the turn, or to no JUMPDEST.
#guard !follows (calls 36 []) && !follows (calls 22 [])

end Test.Tx.Heads
