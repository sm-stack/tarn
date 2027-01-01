/- What a check still knows of memory where a path forks, where a word is
   bound, where a loop starts and ends and after a call, and what it may not
   know. A test here is of the checker's parts and of codes written by hand. -/
import Tarn.Tx.Flow
import Tarn.Tx.NodeText

namespace Test.Tx.Memory
open Tarn.Tx.DAG Tarn.Kernel

private def plain (g : Nodes) : Witness := ⟨g,List.range g.length,g,List.range g.length,[],[]⟩

/-! ### Words bound again -/

-- The later write comes first. Word 1 is about to be bound again.
private def written : List Seg := [.word 0 (.is 1),.word 0 (.is 0),.word 32 (.is 0)]

example : wordTag none (remember (live 1) written) 0 = none := by decide +kernel
example : wordTag none (remember (live 1) written) 32 = some (.is 0) := by decide +kernel
-- Without its place the write below it would be found, which is not there.
example : wordTag none (written.filter fun s => live 1 s.tag) 0 = some (.is 0) := by decide +kernel
-- A byte of the word is gone with it.
example : byteTag none (remember (live 1) written) 5 = none := by decide +kernel

/-! ### A head -/

private def known : List Seg := [.word 0 (.word 32)]

example : keeps 4 known known = true := by decide +kernel
-- Less may be said than is so, and not more.
example : keeps 4 [] known = true ∧ keeps 4 known [] = false := by decide +kernel
-- A turn wrote over it, or over one byte of it.
example : keeps 4 known (.word 0 .any :: known) = false := by decide +kernel
example : keeps 4 known (⟨.lit 31,1,.word 0,31⟩ :: known) = false := by decide +kernel
-- Beside it a turn may write.
example : keeps 4 known (.word 32 .any :: known) = true := by decide +kernel
-- Node 4 is one that a turn binds, or is made of one.
example : keeps 4 [.word 0 (.is 4)] [.word 0 (.is 4)] = false := by decide +kernel
example : keeps 5 [.word 0 (.is 4)] [.word 0 (.is 4)] = true := by decide +kernel

-- The same field residue can arrive with a smaller proven bound. The
-- new bound may not shrink and must name the word actually carried.
private def lazyNodes : Nodes := [.num 1,.num 2,.wvar 2]

example : slot lazyNodes (plain lazyNodes) 0 [2] [1] (.val 1 9) (.val 2 11) = true := by decide +kernel
example : slot lazyNodes (plain lazyNodes) 0 [2] [1] (.val 1 9) (.val 2 8) = false := by decide +kernel
example : slot lazyNodes (plain lazyNodes) 0 [2] [1] (.val 0 9) (.val 2 11) = false := by decide +kernel
example : keeps 2 [.word 0 (.val 1 9)] [.word 0 (.val 1 9)] = true := by decide +kernel
example : keeps 1 [.word 0 (.val 1 9)] [.word 0 (.val 1 9)] = false := by decide +kernel

/-! ### A fork -/

private def two : Nodes := [.word 0,.word 32]

/-- The second word goes to memory, the first is tested, and either way
    returns what is in memory. -/
private def fork_ (other : List Nat) : List Nat :=
  [0x60,0x20,0x35,0x5f,0x52,0x5f,0x35,0x60,0x0e,0x57] ++ [0x60,0x20,0x5f,0xf3] ++ [0x5b] ++ other ++ [0x60,0x20,0x5f,0xf3]

private def forked (other : List Nat) (n : Nat) (says : Nat := 1) : Bool :=
  check two (plain two) (layout [(0,⟨7,[]⟩),(10,⟨2,[]⟩),(14,⟨3+n,[]⟩)]) (fork_ other)
    (.choose 0 (.finish [1]) (.finish [says])) (cut 0 []) none

example : forked [] 0 = true := by decide +kernel
-- Three instructions that leave memory as it is.
example : forked [0x5f,0x5f,0x50,0x50] 4 = true := by decide +kernel
-- Zero is stored over it, over the end of it, and beside it.
example : forked [0x5f,0x5f,0x52] 3 = false := by decide +kernel
example : forked [0x5f,0x60,0x1f,0x52] 3 = false := by decide +kernel
example : forked [0x5f,0x60,0x20,0x52] 3 = true := by decide +kernel
-- It is not the other word.
example : forked [] 0 0 = false := by decide +kernel

/-! ### A loop

`for i in [0:n]` logs `x`, and `x` is returned. The code stores `x` once. -/

private def nodes : Nodes := [.num 0,.num 1,.word 0,.word 32,.wvar 4,.op .lt [4,2],.op .add [4,1]]
private def head : Head := ⟨4,0,5,6,2,[],[],false⟩

private def loop_ (before turn : List Nat) : List Nat :=
  let h := before.length+3
  before ++ [0x5f,0x35,0x5f] ++ [0x5b,0x81,0x81,0x10,0x60,h+11,0x57] ++ [0x60,0x20,0x5f,0xf3] ++
    [0x5b] ++ turn ++ [0x60,0x20,0x5f,0xa0,0x60,0x01,0x01,0x60,h,0x56]

/-- `n` instructions before the loop and `m` more in a turn, and what is said
    of memory at the head. -/
private def looped (before : List Nat) (n : Nat) (turn : List Nat) (m : Nat) (mem : List Seg)
    (logs : Nat := 3) : Bool :=
  let h := before.length+3
  check nodes (plain nodes)
    (layout [(0,⟨n+3,[]⟩),(h,⟨5,[5]⟩),(h+7,⟨2,[]⟩),(h+11,⟨3+m,[]⟩),(h+16+turn.length,⟨3,[6]⟩)] [(h,⟨h,[.is 4,.word 0],mem⟩)])
    (loop_ before turn) (.loop head (.log [logs] [] (.next [] [])) (.finish [3])) (cut 0 []) none

private def store : List Nat := [0x60,0x20,0x35,0x5f,0x52]

example : looped store 4 [] 0 known = true := by decide +kernel
-- Nothing is said of memory at the head, so nothing is known in a turn.
example : looped store 4 [] 0 [] = false := by decide +kernel
/- Stored in the turn alone. Each turn is right, and with no turn at all
   memory has a zero where `x` is returned from. -/
example : looped [] 0 store 4 [] = false ∧ looped [] 0 store 4 known = false := by decide +kernel
-- A turn stores the index over it.
example : looped store 4 [0x80,0x5f,0x52] 3 known = false := by decide +kernel
example : looped store 4 [0x80,0x60,0x20,0x52] 3 known = true := by decide +kernel
/- The index is stored before the loop as if no turn changed it, and logged.
   That is right in the first turn only. -/
example : looped (store ++ [0x5f,0x60,0x20,0x52]) 7 [] 0 (.word 32 (.is 4) :: known) (logs := 4) = false := by
  decide +kernel

/-! ### A loop whose turns call

`for i in [0:n]` calls account 1, and `x` is returned. The code stores `x`
before the loop. The status of the call is word 7. -/

private def asked : Nodes := nodes ++ [.wvar 7]

/-- The call has no input, or the word 1 at `sends`. `m` instructions stand
    between it and the end of a turn. -/
private def called (turn : List Nat) (m : Nat) (mem : List Seg) (sends : Option Nat := none) (calls := true) : Bool :=
  let input := match sends with
    | none => [0x5f,0x5f,0x5f,0x5f]
    | some o => [0x60,0x01,0x60,o,0x52,0x5f,0x5f,0x60,0x20,0x60,o]
  let call := input ++ [0x5f,0x60,0x01,0x5f] ++ [cond calls 0xf1 0x5b]
  check asked (plain asked)
    (layout [(0,⟨7,[]⟩),(8,⟨5,[5]⟩),(15,⟨2,[]⟩),(19,⟨cond sends.isSome 11 8,[]⟩),(20+call.length,⟨4+m,[6]⟩)]
      [(8,⟨8,[.is 4,.word 0],mem⟩)])
    (store ++ [0x5f,0x35,0x5f] ++ [0x5b,0x81,0x81,0x10,0x60,0x13,0x57] ++ [0x60,0x20,0x5f,0xf3] ++
      [0x5b] ++ call ++ [0x50] ++ turn ++ [0x60,0x01,0x01,0x60,0x08,0x56])
    (.loop head (.ask (.call 1 0 0) (.words (cond sends.isSome [1] [])) 7 (.next [] [])) (.finish [3])) (cut 0 []) none

-- A call writes nothing, so `x` is there at the end of every turn.
example : called [] 0 known = true := by decide +kernel
-- To say nothing leaves the way out without it.
example : called [] 0 [] = false := by decide +kernel
/- The input goes over `x`, whole or by one byte. The turn that stores `x`
   again after the call is right, and so is one that sends a word from beside
   it. -/
example : called [] 0 known (sends := some 0) = false := by decide +kernel
example : called [] 0 known (sends := some 31) = false := by decide +kernel
example : called store 4 known (sends := some 0) = true := by decide +kernel
example : called [] 0 known (sends := some 32) = true := by decide +kernel
-- It is accepted for its call.
example : called [] 0 known (calls := false) = false := by decide +kernel

/-! ### What one rule leaves

Word 13 is the answer. Before the rule memory has a word of the calldata at
128 and one at 4096, and node 13 of an earlier turn at 8192. -/

private def sent : Nodes := [.num 0,.num 1,.word 0,.word 32,.num 32,.op .add [4,3],.num 31,.op .add [3,6],.num (Tarn.W-32),
  .op .and [7,8],.num 4,.op .add [10,9],.num 0xa9059cbb,.wvar 13,.size]

private def before_ (tags : List Tag) : CState :=
  ⟨0,tags,[.word 0 (.is 12),.word 128 (.word 0),.word 4096 (.word 32),.word 8192 (.is 13)]⟩

/-- What is known at 0, 128, 4096 and 8192. -/
private def left (t : Option CState) : Option (List (Option Tag)) :=
  t.map fun t => [0,128,4096,8192].map (wordTag none t.mem)

private def callTags (offset len : Tag) : List Tag := [.lit 0,.lit 1,.lit 0,offset,len,.lit 0,.lit 0]

-- Words and a selector: all but the word that is bound again.
example : left (ask sent (plain sent) [0xf1] (before_ (callTags (.lit 0) (.lit 32))) (.call 1 0 0) (.words [12]) 13) =
    some [some (.is 12),some (.word 0),some (.word 32),none] := by decide +kernel
example : left (ask sent (plain sent) [0xf1] (before_ (callTags (.lit 28) (.lit 4))) (.call 1 0 0) (.typed 12 []) 13) =
    some [some (.is 12),some (.word 0),some (.word 32),none] := by decide +kernel
-- The calldata may be as long as the caller says: nothing is left after a
-- `whole` or a `tail`.
example : left (ask sent (plain sent) [0x36,0x5f,0x5f,0x37,0xf1] (before_ (callTags (.lit 0) (.is 14)))
      (.call 1 0 0) (.whole 14) 13) = some [none,none,none,none] := by decide +kernel
example : left (ask sent (plain sent) [0x52,0x37,0xf1]
      (before_ ([.is 5,.lit 0,.lit 32,.word 0,.word 32] ++ callTags (.lit 28) (.is 11)))
      (.call 1 0 0) (.tail 12 [] 2 3 5 11) 13 fun _ => true) =
    some [none,none,none,none] := by decide +kernel
-- A word of the reply is known where it was copied to, and over what it hit.
example : left (copy sent (plain sent) [0x3e] (before_ [.lit 0,.lit 0,.lit 32]) 0 13) =
    some [some (.is 13),some (.word 0),some (.word 32),none] := by decide +kernel
example : left (copy sent (plain sent) [0x3e] (before_ [.lit 100,.lit 0,.lit 32]) 0 13) =
    some [some (.is 12),none,some (.word 32),none] := by decide +kernel
-- The answer of ecrecover lies at 128.
private def signed : CState := ⟨0,[],[.word 0 (.is 0),.word 32 (.is 0),.word 64 (.is 0),.word 96 (.is 0)] ++ (before_ []).mem⟩
/-- The code of the call up to its branch, which goes on at `d`, and the rest. -/
private def answered (d : Nat) (rest : List Nat) : Option (List (Option Tag)) :=
  left (checkClosed sent (plain sent)
    ([0x5f,0x60,0x80,0x52,0x60,0x20,0x60,0x80,0x60,0x80,0x5f,0x60,0x01,0x5f,0x19,0xfa,0x61,0x00,d,0x57] ++ rest) signed .ecRecover [0,0,0,0] 13)
example : answered 23 [0x5f,0x5f,0xfd,0x5b,0x60,0x80,0x51] =
    some [some (.is 0),some (.is 13),some (.word 32),none] := by decide +kernel
-- So it does with the room for a mark after the REVERT.
example : answered 26 [0x5f,0x5f,0xfd,0,0,0,0x5b,0x60,0x80,0x51] =
    some [some (.is 0),some (.is 13),some (.word 32),none] := by decide +kernel
-- A byte of the room that is no zero, each of the three in turn.
example : [[0x50,0,0],[0,0x50,0],[0,0,0x50],[1,0,0],[0,0,0x5b],[0xfd,0xfd,0xfd]].all (fun room =>
    (answered 26 ([0x5f,0x5f,0xfd] ++ room ++ [0x5b,0x60,0x80,0x51])).isNone) = true := by decide +kernel
/- Room of another size. A branch into the room, or past the JUMPDEST. A call
   that failed returns, stops or goes on, and the code with its mark, which has
   no proof of its own. -/
example : answered 25 [0x5f,0x5f,0xfd,0,0,0x5b,0x60,0x80,0x51] = none ∧
    answered 27 [0x5f,0x5f,0xfd,0,0,0,0,0x5b,0x60,0x80,0x51] = none := by decide +kernel
example : answered 23 [0x5f,0x5f,0xfd,0,0,0,0x5b,0x60,0x80,0x51] = none ∧
    answered 27 [0x5f,0x5f,0xfd,0,0,0,0x5b,0x60,0x80,0x51] = none := by decide +kernel
example : [0xf3,0x00,0x5b,0x50].all (fun op => (answered 26 [0x5f,0x5f,op,0,0,0,0x5b,0x60,0x80,0x51]).isNone) = true ∧
    answered 26 [0x5f,0x5f,0x61,0,9,0x56,0x5b,0x60,0x80,0x51] = none := by decide +kernel
-- All registered addresses, including the two-byte address. A status of
-- zero must take the empty REVERT, even for an infallible hash function.
private def accepts (p : Tarn.Precompile) (failed : Nat) : Bool :=
  let push (x : Nat) := if p.addr < 256 then [0x60,x] else [0x61,x / 256,x % 256]
  let off := push 128
  let dest := if p.addr < 256 then 23 else 27
  let code := [0x5f] ++ off ++ [0x52,0x60,32] ++ off ++ off ++ [0x5f] ++ push p.addr ++
    [0x5f,0x19,0xfa,0x61,0,dest,0x57,0x5f,0x5f,failed,0x5b] ++ off ++ [0x51]
  (checkClosed sent (plain sent) code signed p [0,0,0,0] 13).isSome

private def registered := (List.range 257).filterMap Tarn.Precompile.ofAddr

example : registered.length = 18 ∧ registered.all (fun p => accepts p 0xfd) = true := by decide +kernel
example : registered.all (fun p => !accepts p 0x50) = true := by decide +kernel

/-- info: 'Tarn.Tx.DAG.closed_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closed_ok

/-- info: 'Tarn.Tx.DAG.checkedCall_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkedCall_ok

-- A creation from words, and one from an image that is copied from 0 on.
example : left (make sent (plain sent) [0xf0] 0 (before_ [.lit 0,.lit 0,.lit 32]) 0 none (.plain (.words [12])) 13) =
    some [some (.is 12),some (.word 0),some (.word 32),none] := by decide +kernel
example : left (make sent (plain sent) [0x39,0xf0] 64 (before_ [.lit 0,.lit 2,.lit 64,.lit 0,.lit 0,.lit 64])
      0 none (.image []) 13) = some [none,none,none,none] := by decide +kernel
-- A word that follows the code.
example : left (arg (plain sent) [0x39,0x5f,0x51] (before_ [.lit 0,.lit 3,.lit 32]) 0 0 13) =
    some [some (.is 13),some (.word 0),some (.word 32),none] := by decide +kernel

/-! ### A check of a turn made before the loop

`for i in [0:n]` requires `x ≠ 0` and does nothing else. -/

private def inside : List Nat :=
  [0x5f,0x35,0x5f, 0x5b,0x81,0x81,0x10,0x60,0x0e,0x57, 0x00,0x5b,0x5b,0x5b,
   0x5b,0x60,0x20,0x35,0x60,0x18,0x57,0x5f,0x5f,0xfd, 0x5b,0x60,0x01,0x01,0x60,0x03,0x56]
private def ahead : List Nat :=
  [0x60,0x20,0x35,0x60,0x0a,0x57,0x5f,0x5f,0xfd,0x5b, 0x5b,0x5f,0x35,0x5f,
   0x5b,0x81,0x81,0x10,0x60,0x19,0x57, 0x00,0x5b,0x5b,0x5b, 0x5b,0x60,0x01,0x01,0x60,0x0e,0x56]

private def insideOk (p : Flow) : Bool :=
  check nodes (plain nodes)
    (layout [(0,⟨3,[]⟩),(3,⟨5,[5]⟩),(10,⟨0,[]⟩),(14,⟨4,[]⟩),(21,⟨2,[]⟩),(24,⟨4,[6]⟩)] [(3,⟨3,[.is 4,.word 0],[]⟩)])
    inside p (cut 0 []) none
private def aheadOk (p : Flow) : Bool :=
  check nodes (plain nodes)
    (layout [(0,⟨3,[]⟩),(6,⟨2,[]⟩),(10,⟨4,[]⟩),(14,⟨5,[5]⟩),(21,⟨0,[]⟩),(25,⟨4,[6]⟩)] [(14,⟨14,[.is 4,.word 0],[]⟩)])
    ahead p (cut 0 []) none

private def each : Flow := .loop head (.require 3 [] (.next [] [])) (.finish [])
private def once : Flow := .require 3 [] (.loop head (.next [] []) (.finish []))

/- Either code is right for one of the two sources. With no turn at all the
   first source does not revert and the second does. -/
example : insideOk each = true ∧ aheadOk once = true := by decide +kernel
example : aheadOk each = false ∧ insideOk once = false := by decide +kernel

end Test.Tx.Memory
