/- The search for the witness of a join in codes written by hand, for each
   place where the join can lie: after both arms or between them. What a
   source gives is in tests/join. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Generate

namespace Test.Tx.Join
open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

/-- `y = if x then 5 else 7`, and `y` is returned. -/
private def entry : DAG.Entry :=
  ⟨[.word 0,.num 5,.num 7,.wvar 3],.branch 0 (.alias 1 3 .pass) (.alias 2 3 .pass) (.finish [3])⟩
private def node (i : Nat) (tag : Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨entry.nodes,List.range 4,entry.nodes,List.range 4,[node 0 (.word 0),node 1 (.lit 5),node 2 (.lit 7),node 3 (.is 3)],List.range 4⟩

/-- Whether the search finds spans and joins that the checker takes. -/
private def found (code : List Nat) : Bool :=
  match discover entry witness code (layout []) none entry.body (cut 0 []) none with
  | .ok d => accepts entry witness (layout d.spans d.joins) code
  | .error _ => false

private def test (yes : Nat) := [0x5f,0x35,0x60,yes,0x57]
private def rest := [0x5b,0x5f,0x52,0x60,0x20,0x5f,0xf3]

-- The last arm falls into the join, or jumps back to it.
#guard found (test 10 ++ [0x60,7,0x60,14,0x56] ++ [0x5b,0x60,5,0x5b] ++ rest)
#guard found (test 17 ++ [0x60,7,0x60,10,0x56] ++ rest ++ [0x5b,0x60,5,0x60,10,0x56])
-- It goes to itself, or to the byte after the join.
#guard !found (test 17 ++ [0x60,7,0x60,10,0x56] ++ rest ++ [0x5b,0x60,5,0x60,17,0x56])
#guard !found (test 17 ++ [0x60,7,0x60,10,0x56] ++ rest ++ [0x5b,0x60,5,0x60,11,0x56])

/-! ### An arm that is at the join when it ends

Where the first word is zero the slot at 1 becomes 5, and then the word at 32
is returned. The JUMPI goes to the join itself. So the way that does nothing
has no span left there, and what the layout has at that PC is the span of what
follows the join. -/

private def skips : DAG.Entry :=
  ⟨[.word 0,.num 5,.num 1,.word 32],.branch 0 .pass (.write false 2 1 .pass) (.finish [3])⟩
private def skipsWitness : Witness :=
  ⟨skips.nodes,List.range 4,skips.nodes,List.range 4,
    [node 0 (.word 0),node 1 (.lit 5),node 2 (.lit 1),node 3 (.word 32)],List.range 4⟩
private def store := [0x60,5,0x60,1,0x55]
private def last := [0x5b,0x60,32,0x35,0x5f,0x52,0x60,0x20,0x5f,0xf3]
private def jumps := test 13 ++ store ++ [0x60,13,0x56] ++ last
/-- The other arm falls into the join, so its SSTORE leaves it there. -/
private def falls := test 10 ++ store ++ last
private def jumpsCuts (j := cut 13 []) := layout [(0,⟨3,[]⟩),(5,⟨2,[]⟩),(10,⟨1,[]⟩),(13,⟨7,[]⟩)] [(4,j)]
private def fallsCuts (j := cut 10 []) := layout [(0,⟨3,[]⟩),(5,⟨2,[]⟩),(10,⟨7,[]⟩)] [(4,j)]
private def takes := accepts skips skipsWitness

theorem jumps_ok : accepts skips skipsWitness jumpsCuts jumps = true := by decide +kernel
theorem falls_ok : accepts skips skipsWitness fallsCuts falls = true := by decide +kernel
theorem skips_run (cd pre) : Tarn.EVM.Runs cd pre jumps (skips.run cd pre) ∧ Tarn.EVM.Runs cd pre falls (skips.run cd pre) :=
  ⟨verified jumps_ok cd pre,verified falls_ok cd pre⟩
/-- info: 'Test.Tx.Join.skips_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms skips_run

-- The search finds the first one's spans.
#guard match discover skips skipsWitness jumps (layout []) none skips.body (cut 0 []) none with
  | .ok d => takes (layout d.spans d.joins) jumps
  | .error _ => false
-- The join is a byte before or after, has a word more, or says something of memory.
#guard [cut 12 [],cut 14 [],cut 13 [.lit 0],cut 13 [.word 0],⟨13,[],[.word 0 (.lit 0)]⟩].all fun j => !takes (jumpsCuts j) jumps
#guard [cut 9 [],cut 11 [],cut 10 [.lit 0],cut 10 [.word 0],⟨10,[],[.word 0 (.lit 0)]⟩].all fun j => !takes (fallsCuts j) falls
-- One way is not there: it jumps past the join or to what is no JUMPDEST, or a
-- word is left on its stack.
#guard !takes jumpsCuts (jumps.set 3 14) && !takes jumpsCuts (jumps.set 11 14) && !takes jumpsCuts (jumps.set 13 0x58)
#guard !takes fallsCuts (falls.set 3 11) && !takes fallsCuts (falls.set 10 0x58) && !takes fallsCuts (falls.set 9 0x50)
-- The way that does nothing is said to write as well.
#guard !accepts {skips with body := .branch 0 (.write false 2 1 .pass) (.write false 2 1 .pass) (.finish [3])} skipsWitness jumpsCuts jumps

/-! ### A side with an open buffer

`lands` lets a side bind the words from 10 on and before 20, and here it names
no word for the join. Whatever else it binds, what follows could tell which
side ran. -/

private def hashes (steps : Grow) (j : Nat) : Flow := .built 128 1 steps ⟨none,[]⟩ (.hash j) .pass
private def lands (p : Flow) : Bool := p.lands 10 20 [] []

#guard lands (hashes (.raw 2 3 4 (.done 4)) 10) && lands (hashes (.raw 2 3 4 (.done 4)) 19)
-- The word of the hash is one from before the `if`, or one past the side's own.
#guard !lands (hashes (.raw 2 3 4 (.done 4)) 9) && !lands (hashes (.raw 2 3 4 (.done 4)) 20)
-- The side ends with its buffer open.
#guard !lands (hashes (.raw 2 3 4 (.next [] [])) 10) && !lands (hashes (.next [10] [2]) 11)

/-- A word a turn. What the turn itself binds, 30 here, is gone when it ends, so
    it may be any word, and only the turn may end with `next`. -/
private def turns (js : List Nat) (rest : Grow) : Flow :=
  hashes (.loop ⟨10,1,2,3,4,js,js,false⟩ 5 (.words 6) (.read (.slot 7) 30 (.put 30 8 (.next js js))) rest) 12
#guard lands (turns [11] (.done 6))
#guard !lands (turns [9] (.done 6)) && !lands (turns [11] (.next [] [])) && !lands (turns [11] (.read (.slot 7) 20 (.done 6)))
-- And one way of a fork is enough to be refused.
#guard lands (hashes (.fork 2 (.done 4) (.done 5)) 10) && !lands (hashes (.fork 2 (.done 4) (.next [] [])) 10)

/-! ### A hash whose length stands for an earlier constant

The word at 0 picks a byte of 7, and the hash is of that byte and the word. A
BYTE of a constant is also one of a few values by its operand, which no word of
the source is. Node 1 is the length and where the buffer starts, so a search
from there meets that operand first. -/

private def picked : DAG.Entry :=
  ⟨[.word 0,.num 64,.num 7,.op .byte [0,2],.wvar 4],.built 64 1 (.done 1) ⟨none,[3,0]⟩ (.hash 4) (.finish [4])⟩
private def pickedWitness : Witness :=
  ⟨picked.nodes,List.range 5,picked.nodes,List.range 5,
    [node 0 (.word 0),node 1 (.lit 64),node 2 (.lit 7),.node ⟨3,.is 3,[0,2]⟩,node 4 (.is 4)],List.range 5⟩
private def picks := [0x60,7,0x5f,0x35,0x1a,0x5f,0x52,0x5f,0x35,0x60,32,0x52,0x60,64,0x5f,0x20,0x5f,0x52,0x60,32,0x5f,0xf3]
#guard match discover picked pickedWitness picks (layout []) none picked.body (cut 0 []) none with
  | .ok d => accepts picked pickedWitness (layout d.spans d.joins) picks
  | .error _ => false

end Test.Tx.Join

/-! ### What reads and links, with a join for each `if` and with none -/

namespace Test.Tx.Joined
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

storage! Kept {
  tick : I24,
  net : I128
}

/-- A signed word leaves both sides. -/
@[external "turn(bool)"]
def turn (back : Bool) : Tx Unit := do
  let net ← Kept.net.get
  let net ← if back then net.neg else pure net
  Kept.net.set net

/-- A loop from an argument, in a method that returns nothing. -/
@[external "walk(bool,int24)"]
def walk (back : Bool) (start : I24) : Tx Unit := do
  let mut tick := start
  for _ in [0:16] do
    if tick < 5 then break
    tick ← tick + (if back then .ofInt (-60) else 60 : I24)
  Kept.tick.set tick

tx_dispatch apart [Joined.turn, Joined.walk]
set_option tarn.joins 0 in
tx_dispatch met [Joined.turn, Joined.walk]

/-! ### Which methods have a join -/

/-- One word more after the `if`. -/
@[external "little(uint256)"]
def little (x : U256) : Tx Unit := do
  if x < 9 then sstore 0 1 else sstore 1 1
  sstore 2 x.val
  sstore 3 x.val

@[external "much(uint256)"]
def much (x : U256) : Tx Unit := do
  if x < 9 then sstore 0 1 else sstore 1 1
  sstore 2 x.val
  sstore 3 x.val
  sstore 4 x.val
  sstore 5 x.val
  sstore 6 x.val
  sstore 7 x.val

/-- How many joins a table has. -/
private def joins : DAG.Flow → Nat
  | .branch _ a b p => 1 + joins a + joins b + joins p
  | .choose _ a b | .loop _ a b => joins a + joins b
  | .method p | .require _ _ p | .read _ _ p | .arg _ _ p | .write _ _ _ p | .ask _ _ _ p | .reply _ _ p | .alias _ _ p
  | .built _ _ _ _ _ p => joins p
  | _ => 0

/-! The limit is of a method and not of the table: `much` alone repeats more
    than four steps. -/

tx_dispatch neither [little, much]
set_option tarn.joins 4 in
tx_dispatch one [little, much]
set_option tarn.joins 4 in
tx_dispatch alone [little]
set_option tarn.joins 0 in
tx_dispatch both [little, much]
#guard joins neither.specialized.read.body == 0
#guard joins one.specialized.read.body == 1 && joins alone.specialized.read.body == 0
#guard joins both.specialized.read.body == 2

/-! An `if` that gives a `Nat` meets again as one that gives a U256 does, by
    each end that is a literal or the value of a word. -/

def number (x : U256) : Tx Nat := do
  if x < 3 then if x = 1 then return 11 else return 22
  else if x = 3 then return 33 else return x.val
def value (x : U256) : Tx U256 := do
  if x < 3 then if x = 1 then return 11 else return 22
  else if x = 3 then return 33 else return x
/-- One end is the value of a word that was just read. The other is a number of
    which nothing is known, so what follows runs there on its own. -/
def loose (x : U256) : Tx Nat := do
  if x < 3 then if x = 1 then return 11 else return 22
  else if x = 3 then return (← readSlot 9).val else gas

@[external "numbers(uint256)"]
def numbers (x : U256) : Tx Unit := do
  let n ← number x
  sstore 0 n
  sstore n x.val
@[external "values(uint256)"]
def values (x : U256) : Tx Unit := do
  let n ← value x
  sstore 0 n.val
  sstore n.val x.val
@[external "looses(uint256)"]
def looses (x : U256) : Tx Unit := do
  let n ← loose x
  sstore 0 n
  sstore 1 x.val

/-- How many writes a table has. -/
private def writes : DAG.Flow → Nat
  | .branch _ a b p => writes a + writes b + writes p
  | .choose _ a b => writes a + writes b
  | .write _ _ _ p => 1 + writes p
  | .built _ _ _ _ _ p => writes p
  | .method p | .require _ _ p | .read _ _ p | .look _ _ p | .arg _ _ p | .alias _ _ p => writes p
  | _ => 0
set_option tarn.joins 0 in
tx_dispatch natural [numbers]
set_option tarn.joins 0 in
tx_dispatch valued [values]
set_option tarn.joins 0 in
tx_dispatch mixed [looses]
#guard writes natural.specialized.read.body == 2 && joins natural.specialized.read.body == joins valued.specialized.read.body
#guard writes valued.specialized.read.body == 2
#guard writes mixed.specialized.read.body == 4
/-- info: 'Test.Tx.Joined.mixed.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixed.stdCore

/-! Where no end is a literal or the value of a word, nothing leads to a join.
    Then none is left behind, and the table is that of what follows written out
    at each end. -/

def unknown (x : U256) : Tx Nat := do
  if x < 3 then if x = 1 then gas else hashBytes (wordsBytes [x.val])
  else if x = 3 then hashBytes (wordsBytes [7,x.val]) else gas
@[external "unknowns(uint256)"]
def unknowns (x : U256) : Tx Unit := do
  let n ← unknown x
  sstore 0 n
  sstore 1 x.val
@[external "unknowns(uint256)"]
def writtenOut (x : U256) : Tx Unit := do
  let rest (n : Nat) : Tx Unit := do
    sstore 0 n
    sstore 1 x.val
  if x < 3 then if x = 1 then rest (← gas) else rest (← hashBytes (wordsBytes [x.val]))
  else if x = 3 then rest (← hashBytes (wordsBytes [7,x.val])) else rest (← gas)
set_option tarn.joins 0 in
tx_dispatch unknowing [unknowns]
set_option tarn.joins 0 in
tx_dispatch writtenTable [writtenOut]
#guard joins unknowing.specialized.read.body == 0 && writes unknowing.specialized.read.body == 8
#guard unknowing.specialized.read.nodes == writtenTable.specialized.read.nodes
#guard unknowing.specialized.read.body == writtenTable.specialized.read.body

/-- One side hashes bytes of any length. -/
@[external "marks(bytes,uint256)"]
def marks (data : CallBytes) (x : U256) : Tx Unit := do
  if x < 9 then sstore 1 (← hashBytes (← data.bytes))
  sstore 0 x.val
set_option tarn.joins 0 in
tx_dispatch marked [marks]
#guard joins marked.specialized.read.body == 1

/-- What both sides of an `if` give is tested against a word of the loop. -/
@[external "climb(uint256[])(uint256)"]
def climb (xs : CallArray U256) : Tx U256 := do
  let mut last : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    let next ← if x = 0 then readSlot i else pure x
    Core.req (next > last && next ≠ 7) (stringPayload "order")
    last := next
  return last
set_option tarn.joins 0 in
tx_dispatch climbs [climb]
#guard joins climbs.specialized.read.body == 1

/-- What the search makes of the entry `a`, taken for it with node `n` more. A
    buffer rests on all nodes of an entry, which `tidyOk` asks about once. -/
private def with_ (a : DAG.Entry) (n : Kernel.Node) : Bool := match DAG.Tidying.find a with
  | .ok r => DAG.tidyOk ⟨a.nodes ++ [n],a.body⟩ r.entry r.tidy
  | .error _ => false
-- A number that is no word, an ADD of one word and an array.
#guard with_ marked.specialized.read (.num (W-1)) &&
  [.num W,.op .add [0],.alen 0].all fun n => !with_ marked.specialized.read n
-- With no buffer no other node matters.
#guard with_ neither.specialized.read (.num W)

/-! ### A list that a side writes -/

/-- The gas and a guard come between the loop and the hash. The side may also
    end the method. -/
@[external "listed(uint256[],uint256)(uint256)"]
def listed (xs : CallArray U256) (x : U256) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^64)) []
  let mut a := x
  if x < 9 then
    let mut out : List Nat := []
    for i in [0:xs.len] do
      let y ← xs.item i
      out := out ++ [y.val]
    let g ← gas
    let more ← readSlot 5
    Core.req (decide (more.val < 100)) []
    let h ← hashBytes (wordsBytes [g,more.val] ++ wordsBytes out)
    if h = 5 then return [7]
    a := Word256.ofNat h
  sstore 0 a.val
  sstore 1 x.val
  return [a.val]

/-- The list comes before the `if`. -/
@[external "ahead(uint256[],uint256)(uint256)"]
def ahead (xs : CallArray U256) (x : U256) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^64)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let y ← xs.item i
    out := out ++ [y.val]
  let h ← hashBytes (wordsBytes out)
  let mut a := x
  if x < 9 then a := Word256.ofNat h
  sstore 0 a.val
  sstore 1 x.val
  return [a.val]

tx_dispatch twice [listed, ahead]
set_option tarn.joins 0 in
tx_dispatch lists [listed, ahead]
#guard joins twice.specialized.read.body == 0
#guard joins lists.specialized.read.body == 2

/-- info: 'Test.Tx.Joined.lists.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lists.stdCore

/-! ### A reply from before a side that calls -/

/-- Only the side without a call reads it, so what follows is repeated. -/
@[external "first(address,uint256)(uint256)"]
def first (to : Address) (x : U256) : Tx (List Nat) := do
  let r ← Tx.call to.val 0 (W - 1) []
  succeed r
  let mut called : Bool := false
  if x < 9 then
    succeed (← Tx.call to.val 0 (W - 1) [])
    called := true
  sstore 0 x.val
  if called then return [0]
  return [(← replyWord r.2 0).val]
set_option tarn.joins 0 in
tx_dispatch reads [first]
#guard joins reads.specialized.read.body == 0

@[external "late(address,uint256)(uint256)"]
def late (to : Address) (x : U256) : Tx (List Nat) := do
  let r ← Tx.call to.val 0 (W - 1) []
  succeed r
  if x < 9 then succeed (← Tx.call to.val 0 (W - 1) [])
  sstore 0 x.val
  return [(← replyWord r.2 0).val]
/-- error: a reply is read after another call replaced it -/
#guard_msgs in tx_dispatch lates [late]
set_option tarn.joins 0 in
/-- error: a reply is read after another call replaced it -/
#guard_msgs in tx_dispatch later [late]

end Test.Tx.Joined
