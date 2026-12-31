/- Programs of blocks over codes written by hand: what the checker takes for
   each exit, what it refuses beside it, and what `Program.verified` then says
   of the code. `Follows` then ties programs to entries, and refuses those that
   an entry does not say, and `Regions` does so where a program has calls. -/
import Tarn.Surface.Read.Link
import Tarn.Tx.Generate
import Tarn.Tx.Regions

namespace Test.Tx.Cfg
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

-- Two paths into one parent, both of which call the same leaf.
private def nestedLayout := layout [] [] 0 [(12,0),(25,1)]
#guard nestedLayout.key ⟨12,[.lit 25,.lit 70],[]⟩ != nestedLayout.key ⟨12,[.lit 25,.lit 71],[]⟩
#guard nestedLayout.key ⟨12,[.lit 25,.lit 70],[]⟩ % 65536 == 12
#guard nestedLayout.key ⟨25,[.lit 9,.lit 70],[]⟩ == 70 * 65536 + 25

/-- What is proposed for each block, the first one first. -/
private def table (is : List Info) : Trie Info :=
  is.reverse.zipIdx.foldl (fun t (i,n) => t.put (n+1) n i) .nil

private def witness (g : Nodes) (tags : List Tag) : Witness :=
  let premises (i : Nat) := match g[i]? with | some (.op _ xs) => xs | _ => []
  ⟨g,List.range g.length,g,List.range g.length,tags.mapIdx fun i t => .node ⟨i,t,premises i⟩,List.range g.length⟩

private structure Case where
  p : Program
  w : Witness
  is : List Info
  code : List Nat
  l : Layout

private def Case.ok (c : Case) : Bool := c.p.accepts c.w c.l (table c.is) c.code

/-- A case with the spans that the search finds for each body by itself. A
    changed case keeps them, so it is not refused for want of a span. -/
private def case (p : Program) (tags : List Tag) (is : List Info) (code : List Nat) : Case :=
  let w := witness p.nodes tags
  ⟨p,w,is,code,layout <| (p.blocks.zip is).flatMap fun (b,i) =>
    match discover ⟨p.nodes,b.body⟩ w code (i.layout (layout [])) none b.body i.entry i.out none i.low with
    | .ok d => d.spans
    | .error _ => []⟩

private def Case.block (c : Case) (n : Nat) (f : Block → Block) : Case :=
  {c with p.blocks := c.p.blocks.modify (c.p.blocks.length-1-n) f}
private def Case.exit (c : Case) (n : Nat) (x : Exit) : Case := c.block n ({· with exit := x})
private def Case.info (c : Case) (n : Nat) (f : Info → Info) : Case := {c with is := c.is.modify (c.is.length-1-n) f}

/-- Each byte of the code one higher. -/
private def Case.bytes (c : Case) : List Case :=
  (List.range c.code.length).map fun i => {c with code := c.code.modify i fun b => (b+1) % 256}

/-- Each state that is proposed a byte further on, or with a word on top. -/
private def Case.states (c : Case) : List Case :=
  let off (s : CState) : List CState := [{s with pc := s.pc+1},{s with tags := .lit 0 :: s.tags}]
  (List.range c.is.length).flatMap fun n => match c.is[c.is.length-1-n]? with
    | none => []
    | some i => (off i.entry).map (fun s => c.info n ({· with entry := s})) ++
      (i.out.toList.flatMap off).map (fun s => c.info n ({· with out := some s})) ++
      i.goal.toList.map fun (ts,m) => c.info n ({· with goal := some (.lit 0 :: ts,m)})

/-- The labels whose blocks are refused. The others are taken as they are. -/
private def Case.refuses (c : Case) : List Nat :=
  let n := c.p.blocks.length
  (List.range n).filter fun k => !(c.p.blocks[n-1-k]?).any (blockOk c.p.nodes c.w c.l c.code (table c.is) k)

/-- The case is taken, and none that differs in a byte or a state is. -/
private def Case.tight (c : Case) : Bool := c.ok && (c.bytes ++ c.states).all (!·.ok)

private def ret := [0x5f,0x52,0x60,0x20,0x5f,0xf3]

/-! ### `stop`, `goto` and `branch` -/

/-- `y = if x then 5 else 7`, and `y` is returned. -/
private def nodes : Nodes := [.word 0,.num 5,.num 7,.wvar 3]
private def tags : List Tag := [.word 0,.lit 5,.lit 7,.is 3]
private def meeting : Program := ⟨nodes,[
  ⟨.pass,.branch 0 2 1⟩,
  ⟨.alias 1 3 .pass,.goto 0⟩,
  ⟨.alias 2 3 .pass,.goto 0⟩,
  ⟨.finish [3],.stop⟩]⟩
private def meetingCode := [0x5f,0x35,0x60,10,0x57] ++ [0x60,7,0x60,14,0x56] ++ [0x5b,0x60,5,0x5b] ++ [0x5b] ++ ret
private def meetingInfo : List Info := [
  {entry := cut 0 [], out := some (cut 4 [.lit 10,.word 0])},
  {entry := cut 10 [], out := some (cut 14 [.is 3])},
  {entry := cut 5 [], out := some (cut 14 [.is 3])},
  {entry := cut 14 [.is 3]}]
private def meet := case meeting tags meetingInfo meetingCode

#guard meet.tight
-- The ways of the branch change places, or are one.
#guard !(meet.exit 3 (.branch 0 1 2)).ok && !(meet.exit 3 (.branch 0 2 2)).ok && !(meet.exit 3 (.branch 0 1 1)).ok
-- Another word is tested.
#guard !(meet.exit 3 (.branch 1 2 1)).ok && !(meet.exit 3 (.branch 3 2 1)).ok
-- To another block, to itself, back to one before it, and to none.
#guard [1,2,3,4,9].all fun t => !(meet.exit 1 (.goto t)).ok
#guard [0,3,4].all fun t => !(meet.exit 3 (.branch 0 t 1)).ok && !(meet.exit 3 (.branch 0 2 t)).ok
-- The body goes on where the exit has it ended, and the other way round.
#guard !(meet.exit 1 .stop).ok && !(meet.exit 0 (.goto 0)).ok && !(meet.exit 0 .back).ok
#guard !(meet.info 1 ({· with out := none})).ok
-- Another word is returned, and another one is given the name.
#guard !(meet.block 0 ({· with body := .finish [1]})).ok && !(meet.block 1 ({· with body := .alias 1 3 .pass})).ok
-- No proposal for a label, no blocks, and a first block that is not the code's start.
#guard !{meet with is := meetingInfo.tail}.ok && !{meet with p.blocks := []}.ok
#guard !{meet with p.blocks := meeting.blocks.tail, is := meetingInfo.tail}.ok
-- The entry may assume nothing: no region, no fact.
#guard !(meet.info 3 ({· with goal := some ([],[])})).ok && !(meet.info 3 ({· with low := [0]})).ok
-- Code that goes on into an image has a check of its own.
#guard !{meet with l.image := 1}.ok
#guard meeting.acceptsWith meet.w {meet.l with image := 1} (table meetingInfo) meetingCode

/-! ### `call` and `back`

The return address of a region is a word like its parameters, here word 3. -/

private def places : Nodes := [.word 0,.num 5,.num 11,.wvar 3]
private def placeTags : List Tag := [.word 0,.lit 5,.lit 11,.is 3]

/-- Slot 5 becomes the argument in a region of two blocks, and 5 is returned. -/
private def region := case ⟨places,[
    ⟨.pass,.call 2 0 [3] [1]⟩,
    ⟨.write false 1 0 .pass,.goto 1⟩,
    ⟨.pass,.back⟩,
    ⟨.finish [1],.stop⟩]⟩ placeTags [
    {entry := cut 0 [], out := some (cut 4 [.lit 14,.lit 5]), deaf := true},
    {entry := cut 14 [.is 3], out := some (cut 21 [.is 3]), goal := some ([],[]), link := 3, params := [3], deaf := true},
    {entry := cut 21 [.is 3], out := some (cut 22 [.is 3]), goal := some ([],[]), link := 3, deaf := true},
    {entry := cut 5 [], deaf := true}]
  ([0x60,5,0x60,14,0x56] ++ [0x5b,0x60,5] ++ ret ++ [0x5b,0x5f,0x35,0x60,5,0x55,0x5b] ++ [0x5b,0x56])

#guard region.tight
-- The region and what follows it change places, and each is another block.
#guard [(0,2),(1,0),(2,1),(3,0),(4,0),(9,0),(2,3),(2,4),(2,9)].all fun (f,r) => !(region.exit 3 (.call f r [3] [1])).ok
-- The region is entered as if it were not one, or never goes back.
#guard !(region.exit 3 (.goto 2)).ok && !(region.exit 1 .stop).ok && !(region.exit 1 (.goto 0)).ok
-- Its blocks do not agree which word it goes back to, or do not say.
#guard [1,2].all fun n => !(region.info n ({· with goal := none})).ok && !(region.info n ({· with link := 0})).ok
-- What follows the region is taken for a part of it, and goes back where nothing called.
#guard !(region.info 0 ({· with goal := some ([],[]),link := 3})).ok && !(region.exit 3 .back).ok
-- After a region nothing is known of a word that the caller did not know.
#guard !(region.info 0 ({· with low := [1]})).ok

/-- Two calls of the same bytes at one depth, and one label for both. -/
private def twice := case ⟨places,[
    ⟨.pass,.call 1 2 [3] [1]⟩,
    ⟨.pass,.call 1 0 [3] [2]⟩,
    ⟨.write false 1 0 .pass,.back⟩,
    ⟨.finish [1],.stop⟩]⟩ placeTags [
    {entry := cut 0 [], out := some (cut 4 [.lit 20,.lit 5]), deaf := true},
    {entry := cut 5 [], out := some (cut 10 [.lit 20,.lit 11]), deaf := true},
    {entry := cut 20 [.is 3], out := some (cut 26 [.is 3]), goal := some ([],[]), link := 3, params := [3], deaf := true},
    {entry := cut 11 [], deaf := true}]
  ([0x60,5,0x60,20,0x56] ++ [0x5b,0x60,11,0x60,20,0x56] ++ [0x5b,0x60,5] ++ ret ++ [0x5b,0x5f,0x35,0x60,5,0x55,0x56])

#guard twice.tight
-- Each call goes on where the other does, or is given the other's address.
#guard !(twice.exit 3 (.call 1 0 [3] [1])).ok && !(twice.exit 2 (.call 1 2 [3] [2])).ok
#guard !(twice.exit 3 (.call 1 2 [3] [2])).ok && !(twice.exit 2 (.call 1 0 [3] [1])).ok
-- The label is that of one call, with the literal of its return address.
#guard [5,11].all fun r => !(twice.info 1 ({· with entry := cut 20 [.lit r],out := some (cut 26 [.lit r])})).ok

/-! ### The return buffer

A program goes on with the buffer from before the call, as a `Flow` does at a
join. So a block that follows a call has to be `deaf`. -/

-- 0 to 6 are a word, two numbers, the status, 0 and two words more.
private def calls : Nodes := [.word 0,.num 5,.num 7,.wvar 3,.num 0,.wvar 5,.wvar 6]
private def callTags : List Tag := [.word 0,.lit 5,.lit 7,.is 3,.lit 0,.is 5,.is 6]
private def dial := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,7,0x60,5,0xf1,0x5b]
private def size : Flow := .read .retSize 5 (.finish [5])

/-- A call and then `q` in a block of its own. -/
private def asked (q : Flow) (rest : List Nat) (deaf : Bool) := case ⟨calls,[
    ⟨.ask (.call 2 4 1) (.words []) 3 .pass,.goto 0⟩,
    ⟨q,.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut 11 [.is 3])},
    {entry := cut 11 [.is 3], deaf}] (dial ++ rest)
/-- The same with a block before `q` that makes no call. -/
private def quiet (rest : List Nat) (q : Flow) (deaf : Bool) := case ⟨calls,[
    ⟨.pass,.goto 0⟩,
    ⟨q,.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut 1 [])},
    {entry := cut 1 [], deaf}] (0x5b :: rest)

#guard (asked (.finish [3]) (0x5b::ret) true).tight
#guard !(asked (.finish [3]) (0x5b::ret) false).ok
-- The size of a reply is read in the block that has the call, or not at all.
#guard !(asked size (0x3d::ret) true).ok && !(asked size (0x3d::ret) false).ok
#guard (quiet (0x3d::ret) size false).tight && !(quiet (0x3d::ret) size true).ok
-- A block that goes on to one that reads it is not deaf either.
#guard !((quiet (0x3d::ret) size false).info 1 ({· with deaf := true})).ok
-- A branch after a call: each way has to be deaf.
private def ways (yes no : Bool) := case ⟨calls,[
    ⟨.ask (.call 2 4 1) (.words []) 3 .pass,.branch 3 1 0⟩,
    ⟨.finish [1],.stop⟩,
    ⟨.finish [2],.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut 13 [.lit 22,.is 3])},
    {entry := cut 22 [], deaf := yes},
    {entry := cut 14 [], deaf := no}] (dial ++ [0x60,22,0x57] ++ [0x60,7] ++ ret ++ [0x5b,0x60,5] ++ ret)
#guard (ways true true).tight && !(ways false true).ok && !(ways true false).ok

/-- A region that calls or does not, and then `q`. -/
private def after (call still deaf : Bool) (q : Flow) (rest : List Nat) :=
  let start := 5 + rest.length
  let body := if call then .ask (.call 2 4 1) (.words []) 6 .pass else .pass
  -- The status is dropped, and the return address is on top.
  let bytes := if call then 0x5b :: dial.dropLast ++ [0x50,0x56] else [0x5b,0x56]
  case ⟨calls,[⟨.pass,.call 1 0 [3] [1]⟩,⟨body,.back⟩,⟨q,.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut 4 [.lit start,.lit 5])},
    {entry := cut start [.is 3], out := some (cut (start+bytes.length-1) [.is 3]), goal := some ([],[]), link := 3,
     params := [3], binds := if call then [6] else [], still},
    {entry := cut 5 [], deaf}] ([0x60,5,0x60,start,0x56] ++ rest ++ bytes)
private def five := [0x5b,0x60,5] ++ ret
#guard (after true false true (.finish [1]) five).tight && (after false false true (.finish [1]) five).tight
-- A region that says it makes no call has to make none, and what follows may read the buffer from before.
#guard (after false true false size (0x5b::0x3d::ret)).tight && (after false true true (.finish [1]) five).tight
#guard !(after true true true (.finish [1]) five).ok && !(after true true false size (0x5b::0x3d::ret)).ok
#guard !(after false false false size (0x5b::0x3d::ret)).ok && !(after true false false size (0x5b::0x3d::ret)).ok
#guard !(after true false true size (0x5b::0x3d::ret)).ok && !(after true false false (.finish [1]) five).ok
-- It does not say that it binds the status, or says so of its return address.
#guard !((after true false true (.finish [1]) five).info 1 ({· with binds := []})).ok
#guard !((after true false true (.finish [1]) five).info 1 ({· with binds := [3,6]})).ok

/-! ### One region at two depths

`put x` writes slot 0 where `x` is not zero, and goes back with what was there.
The code calls it three times on its only path: with the stack one word deep,
and then twice with two words. So there are two labels over its bytes. Each has
the words below the return address as parameters, and the state where its own
two ways meet: the PC is the same for both, and the stack is not.

With `w` the word at 32, `a = put(first word)`, `b = put(a)`, `s = b + a`,
`c = put(s)`, and `c + s` and `w` are returned. At the third call the sum is an
argument and a word that is kept, and it is made of a word that this call binds
again. So the parameters have to be bound all at once. -/

-- 6 to 9 are the argument, the return address and two words of a caller, and
-- 10 is the word that was in the slot.
private def putNodes : Nodes := [.word 0,.word 32,.num 0,.num 10,.num 17,.num 25,.wvar 6,.wvar 7,.wvar 8,.wvar 9,.wvar 10,
  .op .add [10,8]]
private def putTags : List Tag := [.word 0,.word 32,.lit 0,.lit 10,.lit 17,.lit 25,.is 6,.is 7,.is 8,.is 9,.is 10,.is 11]
private def putCode :=
  [0x60,32,0x35,0x60,10,0x5f,0x35,0x60,36,0x56] ++      -- 0: w, and put(first word)
  [0x5b,0x60,17,0x81,0x60,36,0x56] ++                   -- 10: put(a)
  [0x5b,0x01,0x60,25,0x81,0x60,36,0x56] ++              -- 17: put(b + a)
  [0x5b,0x01,0x5f,0x52,0x60,32,0x52,0x60,64,0x5f,0xf3] ++ -- 25: return
  [0x5b,0x5f,0x54,0x90,0x80,0x60,47,0x57,0x60,54,0x56] ++ -- 36: the slot, and if x is not zero
  [0x5b,0x80,0x5f,0x55,0x60,54,0x56] ++                 -- 47: write it
  [0x5b,0x50,0x90,0x56]                                 -- 54: go back

private def putBody : Flow := .read (.slot 2) 10 (.branch 6 (.write false 2 6 .pass) .pass .pass)
/-- The label of `put` where its caller keeps the words `kept`. -/
private def putInfo (kept : List Nat) : Info :=
  let ts : List Tag := kept.map .is
  {entry := cut 36 (.is 6 :: .is 7 :: ts), out := some (cut 57 (.is 7 :: .is 10 :: ts)), goal := some (.is 10 :: ts,[]),
   link := 7, params := [6,7] ++ kept, binds := [10], still := true, deaf := true,
   joins := some (layout [] [(43,cut 54 (.is 6 :: .is 10 :: .is 7 :: ts))]).joins}
private def puts : Program := ⟨putNodes,[
  ⟨.pass,.call 1 4 [6,7,8] [0,3,1]⟩,
  ⟨.pass,.call 0 3 [6,7,8,9] [10,4,10,1]⟩,
  ⟨.pass,.call 0 2 [6,7,8,9] [11,5,11,1]⟩,
  ⟨.finish [11,1],.stop⟩,
  ⟨putBody,.back⟩,
  ⟨putBody,.back⟩]⟩
private def putInfos : List Info := [
  {entry := cut 0 [], out := some (cut 9 [.lit 36,.word 0,.lit 10,.word 32]), deaf := true},
  {entry := cut 10 [.is 10,.word 32], out := some (cut 16 [.lit 36,.is 10,.lit 17,.is 10,.word 32]), deaf := true},
  {entry := cut 17 [.is 10,.is 8,.word 32], out := some (cut 24 [.lit 36,.is 11,.lit 25,.is 11,.word 32]), deaf := true},
  {entry := cut 25 [.is 10,.is 8,.word 32], deaf := true},
  putInfo [8],putInfo [8,9]]
private def put := case puts putTags putInfos putCode

#guard put.tight

/-- The proposals for a label, each with one thing in it changed. -/
private def Case.says (c : Case) (n : Nat) (fs : List (Info → Info)) : Bool := fs.all fun f => !(c.info n f).ok
-- The depth: each call takes the label of the other, or both take one.
#guard !(put.exit 5 (.call 0 4 [6,7,8] [0,3,1])).ok && !(put.exit 5 (.call 0 4 [6,7,8,9] [0,3,1,1])).ok
#guard [(4,3,[10,4,10]),(3,2,[11,5,11])].all fun (n,r,xs) =>
  !(put.exit n (.call 1 r [6,7,8] xs)).ok && !(put.exit n (.call 1 r [6,7,8,9] (xs++[1]))).ok
-- Each label has its own joins: those of the other depth, or none, do not do.
#guard put.says 1 [({· with joins := none}),({· with joins := (putInfo [8,9]).joins})]
#guard put.says 0 [({· with joins := none}),({· with joins := (putInfo [8]).joins})]
#guard (put.info 0 ({· with joins := (putInfo [8]).joins})).refuses == [0]
-- The first call at the other depth is all that is refused, and so is the second.
#guard (put.exit 5 (.call 0 4 [6,7,8,9] [0,3,1,1])).refuses == [5] && (put.exit 4 (.call 1 3 [6,7,8] [10,4,10])).refuses == [4]
-- One table of joins for the whole code has room for one of the two depths.
#guard [[8],[8,9]].all fun ks =>
  let l := (putInfo ks).layout put.l
  !{put with l,is := putInfos.map fun (i : Info) => {i with joins := none}}.ok

/-! The return address. -/

private def putArgs (n r : Nat) (ps xs : List Nat) : Bool := (put.exit n (.call 0 r ps xs)).ok
#guard putArgs 4 3 [6,7,8,9] [10,4,10,1] && putArgs 3 2 [6,7,8,9] [11,5,11,1]
-- It is that of another call, no number, or a number that the code does not push.
#guard [3,5,2,1,10].all fun x => (put.exit 4 (.call 0 3 [6,7,8,9] [10,x,10,1])).refuses == [4]
-- The label after the call is not where it points.
#guard [0,1,2,4,5].all fun r => !putArgs 4 r [6,7,8,9] [10,4,10,1]
-- The word that a region goes back to is another one, is bound in it, or has no argument.
#guard [6,8,10,11].all fun x => put.says 1 [({· with link := x})] && put.says 0 [({· with link := x})]
#guard put.says 0 [({· with binds := [10,7]})] && !putArgs 4 3 [6,8,9] [10,10,1]

/-- A region is told to go back to `at_`, where 5 is returned, and the spans
    are those for this. -/
private def lands (at_ : Nat) (rest : List Nat) := case ⟨places.set 2 (.num at_),[
    ⟨.pass,.call 1 0 [3] [2]⟩,
    ⟨.write false 1 0 .pass,.back⟩,
    ⟨.finish [1],.stop⟩]⟩ (placeTags.set 2 (.lit at_)) [
    {entry := cut 0 [], out := some (cut 4 [.lit 15,.lit at_])},
    {entry := cut 15 [.is 3], out := some (cut 21 [.is 3]), goal := some ([],[]), link := 3, params := [3]},
    {entry := cut at_ [], deaf := true}] ([0x60,at_,0x60,15,0x56] ++ rest ++ [0x60,5] ++ ret ++ [0x5b,0x5f,0x35,0x60,5,0x55,0x56])
#guard (lands 6 [0x5b,0x5b]).ok && (lands 6 [0x5a,0x5b]).ok
-- The address is of the PUSH1 after the JUMPDEST, or of a byte 0x5b that is an
-- operand. From there the code does what it should, and only the call is refused.
#guard (lands 7 [0x5b,0x5b]).refuses == [2] && (lands 6 [0x60,0x5b]).refuses == [2]
-- The JUMPDEST of a place that is jumped to is another opcode.
#guard [10,17,25,36,47,54].all fun pc => [0x5a,0x00,0x50].all fun b => !{put with code := putCode.set pc b}.ok

/-! The parameters. -/

-- One is bound in the region, stands twice, or is left out.
#guard [6,8,9].all fun x => (put.info 0 ({· with binds := [10,x]})).refuses == [3,4]
#guard put.says 0 [({· with binds := []})] && put.says 1 [({· with binds := []})]
private def putParams (ps xs : List Nat) (f : Info → Info := id) : Bool :=
  ((put.exit 4 (.call 0 3 ps xs)).exit 3 (.call 0 2 ps (xs.map fun x => if x = 10 then 11 else if x = 4 then 5 else x))
    |>.info 0 fun i => f {i with params := ps}).ok
#guard putParams [6,7,8,9] [10,4,10,1] && putParams [9,8,7,6] [1,10,4,10]
#guard !putParams [6,7,8,9,9] [10,4,10,1,1] && !putParams [6,6,7,8,9] [10,10,4,10,1]
#guard !putParams [6,7,8,9,10] [10,4,10,1,10]
-- One that no node reads changes nothing: 11 is a sum, 1 a word of calldata and 99 nothing.
#guard [11,1,99].all fun p => putParams [6,7,8,9,p] [10,4,10,1,1]
#guard !putParams [6,7,8] [10,4,10] && !putParams [6,7,9] [10,4,1] && !putParams [7,8,9] [4,10,1] && !putParams [] []
#guard !putParams [6,7,8,9] [10,4,10] && !putParams [6,7,8] [10,4,10,1]
-- What the call and the label say of them is not the same.
#guard put.says 0 [({· with params := []}),({· with params := [7,6,8,9]}),({· with params := [6,7,8]})]
-- An argument is another word than the code has there.
#guard !putArgs 3 2 [6,7,8,9] [10,5,11,1] && !putArgs 3 2 [6,7,8,9] [11,5,8,1] && !putArgs 3 2 [6,7,8,9] [11,5,11,0]
#guard !putArgs 3 2 [6,7,8,9] [11,5,1,11] && !putArgs 3 2 [6,7,8,9] [11,5,99,1]

/-! What the entry of a region may not rest on. -/

/-- 5 is an argument and the caller writes no memory. The region returns 5 by
    `code`, and says that it finds `mem` when it is entered. -/
private def recalls (mem : List Kernel.Seg) (code : List Nat) := case ⟨places,[
    ⟨.pass,.call 1 0 [3] [1]⟩,
    ⟨.finish [1],.stop⟩,
    ⟨.finish [1],.stop⟩]⟩ placeTags [
    {entry := cut 0 [], out := some (cut 4 [.lit 14,.lit 5])},
    {entry := {cut 14 [.is 3] with mem}, goal := some ([],[]), link := 3, params := [3]},
    {entry := cut 5 [], deaf := true}] ([0x60,5,0x60,14,0x56] ++ [0x5b,0x60,5] ++ ret ++ code)
#guard (recalls [] ([0x5b,0x60,5] ++ ret)).tight
-- Memory. It returns the word at 0, which is not 5: with what it says of memory
-- its own check passes, and only the call is refused.
#guard (recalls [.word 0 (.lit 5)] [0x5b,0x60,0x20,0x5f,0xf3]).refuses == [2]
#guard (recalls [] [0x5b,0x60,0x20,0x5f,0xf3]).refuses == [1]
#guard (region.info 2 ({· with entry.mem := [.word 0 (.lit 5)]})).refuses == [3]

/-- One more node, which no block reads. In the code it is the word 5. -/
private def Case.adds (c : Case) (tags : List Tag) (n : Kernel.Node) : Case :=
  let nodes := c.p.nodes ++ [n]
  {c with p := {c.p with nodes}, w := {witness nodes (tags ++ [.lit 5]) with low := c.p.nodes ++ [.num 5]}}
-- A node that may be no word, here a constant of the modulus. The graph and
-- each block are taken, and the program is not, but where nothing is called.
#guard (region.adds placeTags (.num 5)).ok && (put.adds putTags (.num 5)).ok && (meet.adds tags (.const 5)).ok
#guard [region.adds placeTags (.const 5),put.adds putTags (.const 5)].all fun c =>
  upper c.p.nodes c.w && c.refuses == [] && !sound c.p.nodes c.p.blocks && !c.p.starts (table c.is) && !c.ok
-- The hash of parts is a word, and a number can be too large.
#guard let h := Kernel.Node.hash [0,1] [(0,52)]
  wordy h && !wordy (.num W) && sound (places ++ [h]) region.p.blocks && !sound (places ++ [.num W]) region.p.blocks

/-! What the caller has after a call. -/

-- `a` was word 10, which the second call bound again: its name is that of the parameter it was.
#guard put.says 3 [({· with entry := cut 17 [.is 10,.is 10,.word 32]}),
  ({· with entry := cut 17 [.is 8,.is 8,.word 32]})]
#guard put.says 2 [({· with entry := cut 25 [.is 10,.is 11,.word 32]}),({· with entry := cut 25 [.is 11,.is 8,.word 32]})]
-- The word at 32 can have either name, and no other.
#guard put.says 4 [({· with entry := cut 10 [.is 10,.word 0]}),({· with entry := cut 10 [.is 10,.lit 32]}),
  ({· with entry := cut 10 [.is 10,.is 9]})]
#guard !(put.info 2 ({· with entry := cut 25 [.is 10,.is 8,.is 9]})).ok
-- A word is too many or is missing, and memory is not as the region left it.
#guard put.says 4 [({· with entry := cut 10 [.is 10]}),({· with entry := cut 10 [.is 10,.word 32,.word 32]}),
  ({· with entry := {cut 10 [.is 10,.word 32] with mem := [Kernel.Seg.word 0 (.lit 0)]}})]

/-! ### A region that calls a region

`g x = put (put x)` keeps its own return address below that of `put`. The word
that has it stands before those that the calls bind, so it has its name back
after each. Then `g(first word)` and the word at 32 are returned. -/

-- 6 to 8 are the parameters of `g`, 9 to 12 those of `put`, and 13 is what `put` binds.
private def nestNodes : Nodes := [.word 0,.word 32,.num 0,.num 10,.num 27,.num 34,.wvar 6,.wvar 7,.wvar 8,
  .wvar 9,.wvar 10,.wvar 11,.wvar 12,.wvar 13]
private def nestTags : List Tag := [.word 0,.word 32,.lit 0,.lit 10,.lit 27,.lit 34,.is 6,.is 7,.is 8,
  .is 9,.is 10,.is 11,.is 12,.is 13]
private def inG (i : Info) : Info :=
  {i with goal := some ([.is 13,.is 8],[]),link := 7,still := true,deaf := true}
private def nest := case ⟨nestNodes,[
    ⟨.pass,.call 4 0 [6,7,8] [0,3,1]⟩,
    ⟨.pass,.call 1 3 [9,10,11,12] [6,4,7,8]⟩,
    ⟨.pass,.call 1 2 [9,10,11,12] [13,5,7,8]⟩,
    ⟨.pass,.back⟩,
    ⟨.read (.slot 2) 13 (.branch 9 (.write false 2 9 .pass) .pass .pass),.back⟩,
    ⟨.finish [13,1],.stop⟩]⟩ nestTags [
    {entry := cut 0 [], out := some (cut 9 [.lit 20,.word 0,.lit 10,.word 32]), deaf := true},
    inG {entry := cut 20 [.is 6,.is 7,.is 8], out := some (cut 26 [.lit 37,.is 6,.lit 27,.is 7,.is 8]),
         params := [6,7,8], binds := [9,10,11,12,13]},
    inG {entry := cut 27 [.is 13,.is 7,.is 8], out := some (cut 33 [.lit 37,.is 13,.lit 34,.is 7,.is 8]),
         binds := [9,10,11,12,13]},
    inG {entry := cut 34 [.is 13,.is 7,.is 8], out := some (cut 36 [.is 7,.is 13,.is 8])},
    {entry := cut 37 [.is 9,.is 10,.is 11,.is 12], out := some (cut 58 [.is 10,.is 13,.is 11,.is 12]),
     goal := some ([.is 13,.is 11,.is 12],[]), link := 10, params := [9,10,11,12], binds := [13], still := true,
     deaf := true, joins := some (layout [] [(44,cut 55 [.is 9,.is 13,.is 10,.is 11,.is 12])]).joins},
    {entry := cut 10 [.is 13,.word 32], deaf := true}]
  ([0x60,32,0x35,0x60,10,0x5f,0x35,0x60,20,0x56] ++          -- 0: w, and g(first word)
   [0x5b,0x5f,0x52,0x60,32,0x52,0x60,64,0x5f,0xf3] ++        -- 10: return
   [0x5b,0x60,27,0x90,0x60,37,0x56] ++                       -- 20: put(x)
   [0x5b,0x60,34,0x90,0x60,37,0x56] ++                       -- 27: put of that
   [0x5b,0x90,0x56] ++                                       -- 34: go back
   [0x5b,0x5f,0x54,0x90,0x80,0x60,48,0x57,0x60,55,0x56] ++   -- 37: put
   [0x5b,0x80,0x5f,0x55,0x60,55,0x56] ++ [0x5b,0x50,0x90,0x56])

#guard nest.tight
-- `g` does not say that it binds a parameter of `put`, or the word that `put` binds.
#guard [9,10,11,12,13].all fun x => nest.says 4 [({· with binds := [9,10,11,12,13].filter (· != x)})]
-- It says less of what is bound from a block on than the blocks before do.
#guard nest.says 3 [({· with binds := []}),({· with binds := [9,10,11,12,13,7]})]
#guard nest.says 2 [({· with binds := [6]})]
-- `put` goes back to where `g` does, and `g` to where `put` does.
#guard nest.says 1 [({· with link := 7})] && [4,3,2].all fun n => nest.says n [({· with link := 10})]
-- A block of `g` is taken for one of `put`, or for none of a region.
#guard !(nest.exit 1 (.goto 2)).ok
#guard [4,3,2].all fun n => nest.says n [({· with goal := none}),({· with goal := some ([.is 13,.is 11,.is 12],[])})]
-- The return buffer: one that may change where `g` says that it does not.
#guard nest.says 1 [({· with still := false})] && nest.says 3 [({· with still := false})]

/-! ### Regions and addresses -/

/-- The argument is called where it is below 2^160: in a region that is told so
    of its parameter, and after it. -/
private def told : Case := case ⟨
    [.word 0,.num (2^160),.op .lt [0,1],.num 5,.num 0,.num 43,.wvar 6,.wvar 7,.wvar 8,.wvar 9],[
    ⟨.pass,.branch 2 3 0⟩,
    ⟨.pass,.call 2 1 [6,7] [0,5]⟩,
    ⟨.ask (.call 6 4 3) (.words []) 8 .pass,.back⟩,
    ⟨.ask (.call 0 4 3) (.words []) 9 (.finish [9]),.stop⟩,
    ⟨.finish [4],.stop⟩]⟩ [.word 0,.lit (2^160),.is 2,.lit 5,.lit 0,.lit 43,.is 6,.is 7,.is 8,.is 9] [
    {entry := cut 0 [], out := some (cut 27 [.lit 35,.is 2]), deaf := true},
    {entry := cut 35 [], out := some (cut 42 [.lit 60,.word 0,.lit 43]), low := [0], deaf := true},
    {entry := cut 60 [.is 6,.is 7], out := some (cut 72 [.is 7]), goal := some ([],[]), link := 7, params := [6,7],
     binds := [8], low := [6], deaf := true},
    {entry := cut 43 [], low := [0], deaf := true},
    {entry := cut 28 [], deaf := true}]
  ([0x74,1] ++ List.replicate 20 0 ++ [0x5f,0x35,0x10] ++ [0x60,35,0x57] ++ (0x5f::ret) ++
    [0x5b,0x60,43,0x5f,0x35,0x60,60,0x56] ++
    [0x5b,0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,0x35,0x60,5,0xf1] ++ ret ++
    [0x5b,0x5f,0x5f,0x5f,0x5f,0x5f,0x85,0x60,5,0xf1,0x50,0x50,0x56])
#guard told.tight
-- The region or what follows needs it and does not say so, or nothing on the way there does.
#guard [3,2,1].all fun n => told.says n [({· with low := []})]
-- More is said than the caller knows: of the return address, of what the region
-- binds, and after it of its parameter.
#guard told.says 2 [({· with low := [6,7]}),({· with low := [6,8]})]
#guard told.says 1 [({· with low := [0,6]}),({· with low := [0,8]})]


/-! ### Addresses

`Info.low` says which nodes are below 2^160. A call needs that of its address
where the code does not cut it. -/

/-- The argument is called where it is below 2^160. Between the branch and the
    call a block binds another word. -/
private def bounds : Nodes := [.word 0,.num (2^160),.op .lt [0,1],.num 5,.num 0,.wvar 5,.wvar 6]
private def bounded (known yes no : List Nat) := case ⟨bounds,[
    ⟨.pass,.branch 2 2 0⟩,
    ⟨.read .gasprice 5 .pass,.goto 1⟩,
    ⟨.ask (.call 0 4 3) (.words []) 6 (.finish [6]),.stop⟩,
    ⟨.finish [4],.stop⟩]⟩ [.word 0,.lit (2^160),.is 2,.lit 5,.lit 0,.is 5,.is 6] [
    {entry := cut 0 [], out := some (cut 27 [.lit 35,.is 2])},
    {entry := cut 35 [], out := some (cut 38 [.is 5]), low := known},
    {entry := cut 38 [.is 5], low := yes},
    {entry := cut 28 [], low := no}]
  ([0x74,1] ++ List.replicate 20 0 ++ [0x5f,0x35,0x10] ++ [0x60,35,0x57] ++ (0x5f::ret) ++ [0x5b,0x3a,0x5b] ++
    [0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,0x35,0x60,5,0xf1] ++ ret)
#guard (bounded [0] [0] []).tight
-- The call does not say that it needs it, or a block on the way there does not.
#guard !(bounded [0] [] []).ok && !(bounded [] [0] []).ok
-- More is said than is known: on the other way, of another node, of a new word.
#guard !(bounded [0] [0] [0]).ok && !(bounded [0,2] [0] []).ok && !(bounded [0] [0,5] []).ok

/-- What the tests at the start of a body say passes its exit, less what it
    binds later. -/
private def tested (low : List Nat) := case ⟨bounds,[
    ⟨.require 2 [] (.read .gasprice 5 .pass),.goto 0⟩,
    ⟨.ask (.call 0 4 3) (.words []) 6 (.finish [6]),.stop⟩]⟩ [.word 0,.lit (2^160),.is 2,.lit 5,.lit 0,.is 5,.is 6] [
    {entry := cut 0 [], out := some (cut 34 [.is 5])},
    {entry := cut 34 [.is 5], low}]
  ([0x74,1] ++ List.replicate 20 0 ++ [0x5f,0x35,0x10] ++ [0x60,31,0x57] ++ [0x5f,0x5f,0xfd] ++ [0x5b,0x3a,0x5b] ++
    [0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,0x35,0x60,5,0xf1] ++ ret)
#guard (tested [0]).ok && !(tested []).ok
-- More is said than the test does: of its bound, or of the word that comes after it.
#guard !(tested [0,1]).ok && !(tested [0,5]).ok

/-- What a body learns later does not pass its exit: the caller is an address,
    and only the block that reads it knows. -/
private def caller (low : List Nat) := case ⟨calls,[
    ⟨.read .caller 3 .pass,.goto 0⟩,
    ⟨.ask (.call 3 4 1) (.words []) 5 (.finish [5]),.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut 2 [.is 3])},
    {entry := cut 2 [.is 3], low}] ([0x33,0x5b,0x5f,0x5f,0x5f,0x5f,0x5f,0x85,0x60,5,0xf1] ++ ret)
#guard !(caller [3]).ok && !(caller []).ok
#guard (case ⟨calls,[⟨.read .caller 3 (.ask (.call 3 4 1) (.words []) 5 (.finish [5])),.stop⟩]⟩ callTags
  [{entry := cut 0 []}] (caller []).code).ok

/-! ### In a witness

What the generator writes of a block is read back as it was: each exit, and an
`Info` with every field of its own. -/

private def written : List (List (Exit × Info)) :=
  [meet,region,twice,put,nest,told].map (fun c => (c.p.blocks.map (·.exit)).zip c.is) ++
  [[(.back,{entry := ⟨3,[.lit 7],[Kernel.Seg.word 0 (.is 2)]⟩, out := some (cut 9 [.word 32]),
            goal := some ([.is 4],[Kernel.Seg.word 32 (.lit 5)]), link := 6, params := [6,7], binds := [8],
            still := true, low := [7],
            deaf := true, joins := some (layout [] [(0,cut 1 []),(1,cut 2 [.is 6]),(2,cut 3 []),
              (43,cut 54 [.is 7]),(700,cut 5 [])]).joins})]]

open Lean Elab in
run_cmd Command.liftTermElabM do
  for i in [0:written.length] do
    let text := OrderedText.list ((written[i]?.getD []).map renderBlock)
    let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term text)
    let same ← Term.elabTermAndSynthesize (← `((some $(⟨stx⟩) : Option (List (Exit × DAG.Info))) = written[$(quote i)]?)) none
    let some (_,a,b) := same.eq? | throwError "no equation"
    unless ← Meta.isDefEq a b do throwError "read back as another: {text}"
-- What has no region is written as it was before there were any.
#guard renderBlock (.branch 2 1 0,{entry := cut 0 [], out := some (cut 4 [.is 2]), deaf := true}) ==
  "(.branch 2 1 0,{entry := ⟨0, [], []⟩, out := some ⟨4, [.is 2], []⟩, deaf := true})"

/-! ### What the code then does -/

/-- A literal, so that the kernel has no search to run. -/
private def spans : Layout := layout [(0,⟨3,[]⟩),(10,⟨2,[]⟩),(13,⟨1,[]⟩),(5,⟨2,[]⟩),(9,⟨0,[]⟩),(14,⟨5,[]⟩)]

/-- What `meeting` means, without a word of blocks. -/
def source : Tx (List Nat) := fun cd s => if value nodes cd Kernel.noEnv 0 = 0 then .pure [7] s else .pure [5] s

private theorem meeting_run : meeting.run = source := by
  funext cd s
  show (if value nodes cd Kernel.noEnv 0 = 0 then _ else _) = if value nodes cd Kernel.noEnv 0 = 0 then _ else _
  split <;> rfl

theorem runs (cd pre) : Runs cd pre meetingCode (source cd pre) := by
  rw [← meeting_run]
  exact Program.verified (w := witness nodes tags) (l := spans) (info := table meetingInfo) (by decide +kernel) cd pre

/-! Two checks of two blocks each, and the check of all four from them. A
    stretch does not start at the label before its own. -/

private abbrev checks := stretchOk nodes (witness nodes tags) spans meetingCode (table meetingInfo)
private theorem upperHalf : checks (meeting.blocks.take 2) 4 = true := by decide +kernel
private theorem lowerHalf : checks (meeting.blocks.drop 2) 2 = true := by decide +kernel
example : checks meeting.blocks 4 = true := stretch_join 2 upperHalf lowerHalf
#guard !checks (meeting.blocks.take 2) 3 && !checks (meeting.blocks.drop 2) 3 && !checks meeting.blocks 3

/-! ### The entry of a source

The bodies of a program are put together again, and have to be the entry. -/

/-- `meeting` with the last block in both ways, and a mark on one. -/
private def entry : DAG.Entry := ⟨nodes,.choose 0 (.method (.alias 1 3 (.finish [3]))) (.alias 2 3 (.finish [3]))⟩

#guard follows meeting.blocks entry
#guard follows entry.program.blocks entry && follows [⟨.pass,.goto 0⟩,⟨entry.body,.stop⟩] entry
-- The ways change places, another word is tested, a way or a word is another.
#guard [Exit.branch 0 1 2,.branch 1 2 1,.branch 0 2 2,.branch 0 2 0,.goto 2,.stop,.back].all fun x =>
  !follows (meet.exit 3 x).p.blocks entry
#guard !follows (meet.block 2 ({· with body := .alias 1 4 .pass})).p.blocks entry
#guard !follows (meet.block 0 ({· with body := .finish [1]})).p.blocks entry
-- A block is left out, or none is there.
#guard !follows meeting.blocks.tail entry && !follows [] entry
-- An exit to a block before it, to itself, or to none.
#guard [1,2,3,9].all fun t => !follows (meet.exit 1 (.goto t)).p.blocks entry
-- A region is no part of a `Flow`, whatever it does.
#guard !follows [⟨.pass,.call 1 0 [] []⟩,⟨.pass,.back⟩,⟨entry.body,.stop⟩] entry

/-- After a call the next block has the buffer from before it, and an entry has
    the reply. So a cut there needs that nothing reads it. -/
private def dialled (q : Flow) : Bool :=
  let ask : Flow → Flow := .ask (.call 2 4 1) (.words []) 3
  follows [⟨ask .pass,.goto 0⟩,⟨q,.stop⟩] ⟨calls,ask q⟩
#guard dialled (.finish [3]) && !dialled size
-- Before the call it may read it, and in one block both may stand.
#guard follows [⟨.read .retSize 5 .pass,.goto 0⟩,⟨.finish [5],.stop⟩] ⟨calls,size⟩
#guard follows [⟨.ask (.call 2 4 1) (.words []) 3 size,.stop⟩] ⟨calls,.ask (.call 2 4 1) (.words []) 3 size⟩
-- The turn of a loop ends in it, and nothing can stand after that.
#guard !follows [⟨.next [] [],.stop⟩] ⟨nodes,.next [] []⟩

/-! Bytes that end a call have a `pass` after them, and it never runs. So a
table with a fallback has the same meaning with the fallback in each place
where no method is meant, whatever bytes its methods end with. -/

private def handed (o : DAG.Out) (p : Flow := .pass) : Flow := .built 64 1 (.done 1) ⟨none,[3,0]⟩ o p
/-- One method, and a fallback for the other selectors. -/
private def answered (arm : Flow) : Flow := .branch 0 (.method arm) .pass (.finish [3])

#guard [DAG.Out.ret,.revert].all fun o => (handed o).splice (.finish [3]) = handed o &&
  (answered (handed o)).opens && (answered (handed o)).opened = .choose 0 (.method (handed o)) (.finish [3])
#guard (answered (handed (.log []) (.finish []))).opens
-- After a log, a hash or a call the method would go on with the fallback.
#guard [DAG.Out.log [],.hash 4,.ask (.call 2 4 1) 4].all fun o => (handed o).splice (.finish [3]) = handed o (.finish [3]) &&
  !(answered (handed o)).opens
#guard !(answered .pass).opens && !(answered (.choose 1 (handed .ret) .pass)).opens

/-! Where a block starts at a mark, `marks` has its place. -/

/-- A table of two methods, the first of which goes on in two ways. -/
private def marked : Flow :=
  .choose 0 (.method (.read .retSize 5 (.choose 1 (.method (.finish [3])) (.method (.finish [4])))))
    (.choose 2 (.method (.finish [5])) (.revert (.words [])))
private def cuts : List Exit := [.branch 0 5 2,.branch 1 4 3,.stop,.stop,.branch 2 1 0,.stop,.stop]

#guard marked.marks cuts == [(1,true),(2,true),(3,true),(5,true)]
#guard (marked.bodies cuts).1.length == 7 && (marked.bodies cuts).2.isEmpty
-- One block has all of them inside, and the first method has those of its two ways.
#guard marked.marks [.stop] == [(0,false),(0,false),(0,false),(0,false)]
#guard marked.marks [.branch 0 3 2,.stop,.branch 2 1 0,.stop,.stop] == [(1,true),(1,false),(1,false),(3,true)]
#guard (marked.methods.zip (marked.marks cuts)).all fun (p,k) =>
  let q := match p with | .read q j _ => .read q j .pass | _ => p
  (marked.bodies cuts).1[k.1]? == some q

/-! The generator takes the first proposal that is the entry. A wrong one is
passed over, and the entry as one block is always right. -/
private def one : List (Exit × Info) := [(.stop,{entry := ⟨0,[],[]⟩})]
private def proposal (xs : List Exit) : List (Exit × Info) := xs.map fun x => (x,{entry := ⟨0,[],[]⟩})
private def both : DAG.Entry := ⟨nodes,marked⟩
#guard (both.firstBlocks [proposal cuts,one]).any (·.length == 7)
#guard (both.firstBlocks [proposal (cuts.set 0 (.branch 0 2 5)),one]).any (·.length == 1)
#guard (both.firstBlocks [proposal (cuts ++ [.stop]),one]).any (·.length == 1)
#guard (both.firstBlocks [proposal cuts.dropLast]).isNone

private theorem follow : follows meeting.blocks entry = true := by decide +kernel

/-- The code does what the entry says, with a byte of image and any words after it. -/
theorem does : Does meetingCode 1 none entry :=
  Program.does (l := {spans with image := 1}) (info := table meetingInfo) (fun _ _ => rfl)
    (upper_ok (src := nodes) (w := witness nodes tags) (by decide +kernel)) follow (by decide +kernel) rfl
    (by decide +kernel)

/-! ### What a code with regions does

`Regions` puts the body of a region back in the place of each of its calls. -/

/-- What `twice` does: the body for each call, after an `alias` for the parameter. -/
private def twiceEntry : DAG.Entry :=
  ⟨places,.alias 1 3 (.write false 1 0 (.alias 2 3 (.write false 1 0 (.finish [1]))))⟩

/-- The second use is inline. The first still jumps and returns to pc 5. -/
private def mixed := case ⟨places,[
    ⟨.pass,.call 1 0 [3] [1]⟩,
    ⟨.write false 1 0 .pass,.back⟩,
    ⟨.alias 2 3 (.write false 1 0 (.finish [1])),.stop⟩]⟩ placeTags [
    {entry := cut 0 [], out := some (cut 4 [.lit 22,.lit 5]), deaf := true},
    {entry := cut 22 [.is 3], out := some (cut 28 [.is 3]), goal := some ([],[]), link := 3, params := [3], deaf := true},
    {entry := cut 5 [], deaf := true}]
  ([0x60,5,0x60,22,0x56] ++ [0x5b,0x60,11,0x50,0x5f,0x35,0x60,5,0x55,0x60,5] ++ ret ++ [0x5b,0x5f,0x35,0x60,5,0x55,0x56])

#guard mixed.ok
#guard !(mixed.exit 0 (.call 1 0 [3] [2])).ok
#guard !{mixed with code := mixed.code.set 4 0x50}.ok

theorem mixed_same : mixed.p.runWith = twice.p.runWith :=
  Program.selective (g := places) (a := mixed.p.blocks) (b := twice.p.blocks) rfl rfl rfl rfl

theorem inline_same : twiceEntry.program.runWith = mixed.p.runWith :=
  Program.selective (g := places) (a := twiceEntry.program.blocks) (b := mixed.p.blocks) rfl rfl rfl rfl

/-- info: 'Test.Tx.Cfg.inline_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inline_same

#guard DAG.recalls twice.p.blocks twiceEntry
-- An argument, the block after a call, the parameter or the region is another.
#guard [.call 1 0 [3] [1],.call 1 1 [3] [2],.call 1 2 [3] [2],.call 1 0 [2] [2],.call 1 0 [] [],.call 0 0 [3] [2],
  .goto 0,.goto 1,.stop].all fun x => !DAG.recalls (twice.exit 2 x).p.blocks twiceEntry
#guard [.write false 1 1 .pass,.write true 1 0 .pass,.pass].all fun q =>
  !DAG.recalls (twice.block 1 ({· with body := q})).p.blocks twiceEntry
#guard !DAG.recalls (twice.exit 1 .stop).p.blocks twiceEntry && !DAG.recalls [] twiceEntry
-- An argument reads a word that the call binds, so that the order of the aliases would matter.
#guard !DAG.recalls (twice.exit 2 (.call 1 0 [3] [3])).p.blocks
  ⟨places,.alias 1 3 (.write false 1 0 (.alias 3 3 (.write false 1 0 (.finish [1]))))⟩
-- A word that is no node of the graph gets no `alias`, and what a region does cannot rest on it.
#guard aliased 5 [3,7,4] [0,1,2] .pass == .alias 0 3 (.alias 2 4 .pass)
#guard DAG.recalls [⟨.pass,.call 1 0 [9] [1]⟩,⟨.pass,.back⟩,⟨.finish [1],.stop⟩] ⟨places,.finish [1]⟩

private def twiceSpans : Layout := layout [(0,⟨2,[]⟩),(5,⟨3,[]⟩),(11,⟨6,[]⟩),(20,⟨4,[]⟩),(26,⟨0,[]⟩)]
theorem twiceDoes : Does twice.code 0 none twiceEntry :=
  Program.does_calls (bs := twice.p.blocks) (l := twiceSpans) (info := table twice.is) (fun _ _ => rfl)
    (upper_ok (src := places) (w := witness places placeTags) (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

/-- info: 'Test.Tx.Cfg.twiceDoes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twiceDoes

/-- `putBody` for each call of `puts`. The arguments of a later call read what
    an earlier one bound, which `recalls` does not take, so that both run alike
    is proved here by unfolding. -/
private def putEntry : DAG.Entry :=
  let put (xs : List Nat) (p : Flow) : Flow :=
    aliased putNodes.length [6,7,8,9] xs (.read (.slot 2) 10 (.branch 6 (.write false 2 6 .pass) .pass p))
  ⟨putNodes,put [0,3,1] (put [10,4,10,1] (put [11,5,11,1] (.finish [11,1])))⟩
#guard !DAG.recalls puts.blocks putEntry

kernel_rfl putsRun : ∀ image args cd s, puts.runWith image args cd s = putEntry.runWith image args cd s

/-- A literal, as `spans` is. Its joins are not used: each label of `put` has its own. -/
private def putSpans : Layout := layout [(0,⟨6,[]⟩),(10,⟨4,[]⟩),(17,⟨5,[11]⟩),(25,⟨8,[11]⟩),(36,⟨2,[]⟩),(39,⟨3,[]⟩),
  (44,⟨1,[]⟩),(47,⟨3,[]⟩),(51,⟨1,[]⟩),(54,⟨3,[]⟩)]

/-- Three calls of one region at two depths, two of them on one path at the
    same depth, are what the entry says without any. -/
theorem putDoes : Does putCode 0 none putEntry :=
  Program.does_of (l := putSpans) (info := table putInfos)
    (funext fun i => funext fun a => funext fun cd => funext fun s => putsRun i a cd s)
    (upper_ok (src := putNodes) (w := witness putNodes putTags) (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- info: 'Test.Tx.Cfg.putDoes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms putDoes

/-- info: 'Test.Tx.Cfg.does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms does

/-- info: 'Tarn.Tx.DAG.Program.verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Program.verified
/-- info: 'Tarn.Tx.DAG.blocks_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.blocks_ok
/-- info: 'Test.Tx.Cfg.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runs

end Test.Tx.Cfg
