/- What a check still knows of memory where a path forks, where a word is
   bound and where a loop starts and ends, and what it may not know. A test
   here is of the checker's parts and of codes written by hand. What a creation
   leaves is in the Negative files of the projects. -/
import Tarn.Tx.Flow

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
private def head : Head := ⟨4,0,5,6,2,[],[]⟩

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

`for i in [0:n]` calls account 1 with no input, and `x` is returned. The code
stores `x` before the loop. The status of the call is word 7. -/

private def asked : Nodes := nodes ++ [.wvar 7]

/-- `m` instructions stand between the call and the end of a turn. -/
private def called (turn : List Nat) (m : Nat) (mem : List Seg) (calls := true) : Bool :=
  let call := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,0x01,0x5f] ++ [cond calls 0xf1 0x5b]
  check asked (plain asked)
    (layout [(0,⟨7,[]⟩),(8,⟨5,[5]⟩),(15,⟨2,[]⟩),(19,⟨8,[]⟩),(29,⟨4+m,[6]⟩)] [(8,⟨8,[.is 4,.word 0],mem⟩)])
    (store ++ [0x5f,0x35,0x5f] ++ [0x5b,0x81,0x81,0x10,0x60,0x13,0x57] ++ [0x60,0x20,0x5f,0xf3] ++
      [0x5b] ++ call ++ [0x50] ++ turn ++ [0x60,0x01,0x01,0x60,0x08,0x56])
    (.loop head (.ask (.call 1 0 0) (.words []) 7 (.next [] [])) (.finish [3])) (cut 0 []) none

-- Stored again after the call, `x` is there at the end of every turn.
example : called store 4 known = true := by decide +kernel
/- The head says that `x` is still there. The way in has it, and no turn may
   say so after a call. -/
example : called [] 0 known = false := by decide +kernel
-- To say nothing leaves the way out without it.
example : called [] 0 [] = false := by decide +kernel
-- The first is accepted for its call.
example : called store 4 known (calls := false) = false := by decide +kernel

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
