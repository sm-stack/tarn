/- Programs of blocks over codes written by hand: what the checker takes for
   each exit, what it refuses beside it, and what `Program.verified` then says
   of the code. `Follows` then ties programs to entries, and refuses those that
   an entry does not say. -/
import Tarn.Tx.Generate
import Tarn.Tx.Follows

namespace Test.Tx.Cfg
open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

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
    match discover ⟨p.nodes,b.body⟩ w code (layout []) b.body i.entry i.out none i.low with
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
      (i.goal.toList.flatMap off).map fun s => c.info n ({· with goal := some s})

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
#guard !(meet.info 3 ({· with goal := some (cut 14 [])})).ok && !(meet.info 3 ({· with low := [0]})).ok
-- Code that goes on into an image has a check of its own.
#guard !{meet with l.image := 1}.ok
#guard meeting.acceptsWith meet.w {meet.l with image := 1} (table meetingInfo) meetingCode

/-! ### `call` and `back` -/

/-- Slot 5 becomes the argument in a region of two blocks, and 5 is returned. -/
private def region := case ⟨nodes,[
    ⟨.pass,.call 2 0⟩,
    ⟨.write false 1 0 .pass,.goto 1⟩,
    ⟨.pass,.back⟩,
    ⟨.finish [1],.stop⟩]⟩ tags [
    {entry := cut 0 [], out := some (cut 14 [.lit 5]), deaf := true},
    {entry := cut 14 [.lit 5], out := some (cut 21 [.lit 5]), goal := some (cut 5 []), deaf := true},
    {entry := cut 21 [.lit 5], out := some (cut 5 []), goal := some (cut 5 []), deaf := true},
    {entry := cut 5 [], deaf := true}]
  ([0x60,5,0x60,14,0x56] ++ [0x5b,0x60,5] ++ ret ++ [0x5b,0x5f,0x35,0x60,5,0x55,0x5b] ++ [0x5b,0x56])

#guard region.tight
-- The region and what follows it change places, and each is another block.
#guard !(region.exit 3 (.call 0 2)).ok && !(region.exit 3 (.call 1 0)).ok && !(region.exit 3 (.call 2 1)).ok
#guard [3,4,9].all fun t => !(region.exit 3 (.call t 0)).ok && !(region.exit 3 (.call 2 t)).ok
-- The region is entered as if it were not one, or never goes back.
#guard !(region.exit 3 (.goto 2)).ok && !(region.exit 1 .stop).ok && !(region.exit 1 (.goto 0)).ok
-- Its blocks do not agree where it goes back to, or do not say.
#guard [1,2].all fun n => !(region.info n ({· with goal := none})).ok && !(region.info n ({· with goal := some (cut 21 [])})).ok
-- What follows the region is taken for a part of it, and goes back where nothing called.
#guard !(region.info 0 ({· with goal := some (cut 5 [])})).ok && !(region.exit 3 .back).ok
-- After a region nothing is known of a word, though this one is the caller.
#guard !(region.info 0 ({· with low := [1]})).ok

/-- Two calls of the same bytes. The return address is in the state, so each
    call has a label of its own for them. -/
private def twiceCode := [0x60,5,0x60,20,0x56] ++ [0x5b,0x60,11,0x60,20,0x56] ++ [0x5b,0x60,5] ++ ret ++
  [0x5b,0x5f,0x35,0x60,5,0x55,0x56]
private def shared (r : Nat) : Info := {entry := cut 20 [.lit r], out := some (cut r []), goal := some (cut r []), deaf := true}
private def twice := case ⟨nodes,[
    ⟨.pass,.call 3 2⟩,
    ⟨.write false 1 0 .pass,.back⟩,
    ⟨.pass,.call 1 0⟩,
    ⟨.write false 1 0 .pass,.back⟩,
    ⟨.finish [1],.stop⟩]⟩ tags [
    {entry := cut 0 [], out := some (cut 20 [.lit 5])},
    shared 5,
    {entry := cut 5 [], out := some (cut 20 [.lit 11]), deaf := true},
    shared 11,
    {entry := cut 11 [], deaf := true}] twiceCode
/-- One label for both, with either return address. -/
private def once (r : Nat) := case ⟨nodes,[
    ⟨.pass,.call 1 2⟩,
    ⟨.pass,.call 1 0⟩,
    ⟨.write false 1 0 .pass,.back⟩,
    ⟨.finish [1],.stop⟩]⟩ tags [
    {entry := cut 0 [], out := some (cut 20 [.lit 5])},
    {entry := cut 5 [], out := some (cut 20 [.lit 11]), deaf := true},
    shared r,
    {entry := cut 11 [], deaf := true}] twiceCode

#guard twice.tight
#guard !(twice.exit 4 (.call 1 2)).ok && !(twice.exit 4 (.call 3 0)).ok && !(twice.exit 2 (.call 3 0)).ok
#guard !(once 5).ok && !(once 11).ok

/-! ### The return buffer

A program goes on with the buffer from before the call, as a `Flow` does at a
join. So a block that follows a call has to be `deaf`. -/

-- 0 to 5 are a word, two numbers, the status, 0 and one word more.
private def calls : Nodes := [.word 0,.num 5,.num 7,.wvar 3,.num 0,.wvar 5]
private def callTags : List Tag := [.word 0,.lit 5,.lit 7,.is 3,.lit 0,.is 5]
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
private def after (call deaf : Bool) (q : Flow) (rest : List Nat) :=
  let start := 5 + rest.length
  let body := if call then .ask (.call 2 4 1) (.words []) 3 .pass else .pass
  -- The status is dropped, and the return address is on top.
  let bytes := if call then 0x5b :: dial.dropLast ++ [0x50,0x56] else [0x5b,0x56]
  case ⟨calls,[⟨.pass,.call 1 0⟩,⟨body,.back⟩,⟨q,.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut start [.lit 5])},
    {entry := cut start [.lit 5], out := some (cut 5 []), goal := some (cut 5 [])},
    {entry := cut 5 [], deaf}] ([0x60,5,0x60,start,0x56] ++ rest ++ bytes)
private def five := [0x5b,0x60,5] ++ ret
#guard (after true true (.finish [1]) five).tight && (after false true (.finish [1]) five).tight
#guard !(after true false (.finish [1]) five).ok
#guard !(after true true size (0x5b::0x3d::ret)).ok && !(after true false size (0x5b::0x3d::ret)).ok
-- Refused too where the region makes no call: its `Info` does not say so.
#guard !(after false false size (0x5b::0x3d::ret)).ok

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

/-- What a body learns by itself does not pass its exit: the caller is an
    address, and only the block that reads it knows. -/
private def caller (low : List Nat) := case ⟨calls,[
    ⟨.read .caller 3 .pass,.goto 0⟩,
    ⟨.ask (.call 3 4 1) (.words []) 5 (.finish [5]),.stop⟩]⟩ callTags [
    {entry := cut 0 [], out := some (cut 2 [.is 3])},
    {entry := cut 2 [.is 3], low}] ([0x33,0x5b,0x5f,0x5f,0x5f,0x5f,0x5f,0x85,0x60,5,0xf1] ++ ret)
#guard !(caller [3]).ok && !(caller []).ok
#guard (case ⟨calls,[⟨.read .caller 3 (.ask (.call 3 4 1) (.words []) 5 (.finish [5])),.stop⟩]⟩ callTags
  [{entry := cut 0 []}] (caller []).code).ok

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
#guard !follows [⟨.pass,.call 1 0⟩,⟨.pass,.back⟩,⟨entry.body,.stop⟩] entry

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
theorem does : Does meetingCode 1 entry :=
  Program.does (l := {spans with image := 1}) (info := table meetingInfo) (fun _ _ => rfl)
    (upper_ok (src := nodes) (w := witness nodes tags) (by decide +kernel)) follow (by decide +kernel) rfl
    (by decide +kernel)

/-- info: 'Test.Tx.Cfg.does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms does

/-- info: 'Tarn.Tx.DAG.Program.verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Program.verified
/-- info: 'Tarn.Tx.DAG.blocks_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.blocks_ok
/-- info: 'Test.Tx.Cfg.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runs

end Test.Tx.Cfg
