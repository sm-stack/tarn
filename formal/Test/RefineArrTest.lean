/-
Tests of `RefineArr.lean`: kernels that keep arrays written by hand,
each beside a copy as the optimizer would lower it, held to it by the
upper check, and the copies and certificates that check refuses. One has
a choice of arrays over a choice and an entry read twice, the other an
array read after a loop that only reads it by the name it had before.
A third, smaller, stores where its test is zero, and a fourth fills an
array from the call's data in a loop that its copy has as one node.

No code is here and no lower check: what is tested is that the rules
join into a theorem that the copy does what the kernel does, and that a
wrong copy or certificate is refused, not that the optimizer writes
either.
-/
import Adder.Gen.Gen
import Adder.Proof.RefineArr

namespace Adder.Kernel.RefineArrTest

noncomputable section

abbrev μ : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : Modulus μ := ⟨by decide, by decide⟩

def ctxOf (nodes : List Node) (outs : List Nat) : Ctx :=
  ⟨Gen.ofList nodes, nodes.length, (Gen.tableOf []).1, 0, [], outs⟩

/-- No loop is said to keep an array or to copy. -/
abbrev none_ : Keeps := ⟨[], [], 0⟩

/-- A map from the node of the copy each source node is, in order. -/
def mapOf (m : List (Option Nat)) : Trie Nat :=
  (m.zip (List.range m.length)).foldl (fun t (w, s) =>
    match w with
    | some w => Gen.set 64 t s w
    | none => t) .nil

/-! ### A choice over a choice -/

/-- Four zeros; entry 0 set to `cd 32` where that is below 4, unless
    `cd 0` is not zero; entry 0 read twice and added. -/
def srcNodes : List Node := [
  Node.num 4,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.word 32,
  Node.op .lt [4, 0],
  Node.aset 2 1 4,
  Node.aite 5 6 2,
  Node.aite 3 2 7,
  Node.aget 8 1,
  Node.aget 8 1,
  Node.op .add [9, 10]]

/-- The same with one choice, under both tests, and one read. -/
def lowNodes : List Node := [
  Node.num 4,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.word 32,
  Node.op .lt [4, 0],
  Node.aset 2 1 4,
  Node.op .iszero [3],
  Node.op .and [7, 5],
  Node.aite 8 6 2,
  Node.aget 9 1,
  Node.op .add [10, 10]]

abbrev src : Ctx := ctxOf srcNodes [11]
abbrev low : Ctx := ctxOf lowNodes [11]

def map : Trie Nat := mapOf [some 0, some 1, some 2, some 3, some 4, some 5, some 6, none, some 9, some 10, some 10, some 11]

theorem src_ok : CtxOk srcNodes src := ⟨by decide +kernel, by decide +kernel⟩
theorem low_ok : CtxOk lowNodes low := ⟨by decide +kernel, by decide +kernel⟩
theorem up : nodesOkA none_ src low map 1 0 12 = true := by decide +kernel
theorem outs_up : wordsOkA map 12 [11] [11] = true := by decide +kernel

/-- On every call the copy returns what the kernel returns. -/
theorem merged (cd : Call) :
    outcomeOf μ cd noLoops noEnv lowNodes [11] [] = outcomeOf μ cd noLoops noEnv srcNodes [11] [] :=
  arr_refine src_ok low_ok (loopsKeep_none cd none_) (covA_of up) outs_up [] [] rfl

/-- info: 'Adder.Kernel.RefineArrTest.merged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms merged

/-! Refused: the copy's test without the ISZERO of the outer test. -/

def lowPlain : List Node := (lowNodes.set 8 (Node.op .and [3, 5]))

example : nodeOkA none_ src (ctxOf lowPlain [11]) map 1 8 = false := by decide +kernel

/-! Refused: an inner test that is no bit joined as it is. With `cd 32`
for the test, 2 and the ISZERO of 0 have no bit in common, and the copy
would leave the entry unset where the kernel sets it. -/

def srcWord : List Node := (srcNodes.set 7 (Node.aite 4 6 2))
def lowWord : List Node := (lowNodes.set 8 (Node.op .and [7, 4]))

example : nodeOkA none_ (ctxOf srcWord [11]) (ctxOf lowWord [11]) map 1 8 = false := by decide +kernel

/-! Refused: a choice inside that ends in another array than the outer
choice keeps. -/

def srcOther : List Node := (srcNodes.set 7 (Node.aite 5 6 6))

example : nodeOkA none_ (ctxOf srcOther [11]) low map 1 8 = false := by decide +kernel

/-! Refused: the two reads said to be one where the copy reads another
array. -/

example : nodeOkA none_ src (ctxOf (lowNodes.set 10 (Node.aget 2 1)) [11]) map 1 9 = false := by decide +kernel

/-! ### An array a loop only reads -/

/-- A turn adds entry `r` of the array to the sum. Words: the sum. -/
def sumBody : List Node := [
  Node.wvar 0,
  Node.wvar 1,
  Node.avar 0,
  Node.aget 2 1,
  Node.op .add [0, 3]]

def sumB : Body := ⟨sumBody, [4], [2], [], none⟩

/-- Three zeros, entry 0 set to `cd 0`; the sum of three turns, and entry
    0 of the array as it is named before the loop. -/
def readSrc : List Node := [
  Node.num 3,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.aset 2 1 3,
  Node.loop 0 0 [1] [4] (.word 0),
  Node.aget 4 1,
  Node.op .add [5, 6]]

/-- The same, the entry read of what the loop left. -/
def readLow : List Node := [
  Node.num 3,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.aset 2 1 3,
  Node.loop 0 0 [1] [4] (.word 0),
  Node.loop 0 0 [1] [4] (.arr 0),
  Node.aget 6 1,
  Node.op .add [5, 7]]

abbrev rsrc : Ctx := ctxOf readSrc [7]
abbrev rlow : Ctx := ctxOf readLow [8]
abbrev inside : Ctx := ctxOf sumBody []

def rmap : Trie Nat := mapOf [some 0, some 1, some 2, some 3, some 4, some 5, some 7, some 8]
def same : Trie Nat := mapOf [some 0, some 1, some 2, some 3, some 4]
def keeps : Keeps := ⟨[[0]], [], 1⟩

theorem rsrc_ok : CtxOk readSrc rsrc := ⟨by decide +kernel, by decide +kernel⟩
theorem rlow_ok : CtxOk readLow rlow := ⟨by decide +kernel, by decide +kernel⟩
theorem inside_ok : CtxOk sumBody inside := ⟨by decide +kernel, by decide +kernel⟩
theorem rup : nodesOkA keeps rsrc rlow rmap 2 0 8 = true := by decide +kernel
theorem bup : nodesOkA (keeps.upTo 0) inside inside same 2 0 5 = true := by decide +kernel
theorem ends : endsOkA (keeps.upTo 0) inside same 2 5 sumB sumB = true := by decide +kernel
theorem keep : keepOkA (keeps.upTo 0) inside 2 sumB.anext (keptOf keeps 0) = true := by decide +kernel
theorem routs : wordsOkA rmap 8 [7] [8] = true := by decide +kernel

theorem entries (cd : Call) : EntriesA μ cd keeps [sumB] [sumB] 1 :=
  (EntriesA.zero μ cd keeps [sumB] [sumB]).succ (EntryA.of rfl rfl inside_ok inside_ok rfl rfl (covA_of bup) ends keep rfl)

/-- On every call the copy returns what the kernel returns. -/
theorem kept (cd : Call) :
    outcomeOf μ cd (loopsOf μ cd [sumB]) noEnv readLow [8] [] =
      outcomeOf μ cd (loopsOf μ cd [sumB]) noEnv readSrc [7] [] :=
  arr_refine rsrc_ok rlow_ok (loopsOf_same rfl (entries cd)).2 (covA_of rup) routs [] [] rfl

/-- info: 'Adder.Kernel.RefineArrTest.kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms kept

/-! Refused: the read after the loop, where the loop is not said to leave
its array as it was. -/

example : nodeOkA ⟨[[]], [], 1⟩ rsrc rlow rmap 2 6 = false := by decide +kernel

/-! Refused: a body that sets an entry said to leave its array as it was. -/

def setBody : List Node := sumBody ++ [Node.aset 2 1 4]

example : keepOkA keeps (ctxOf setBody []) 2 [5] (keptOf keeps 0) = false := by decide +kernel

/-! Refused: a copy whose body leaves another sum than the kernel's. -/

example : endsOkA keeps inside same 2 5 sumB ⟨sumBody, [3], [2], [], none⟩ = false := by decide +kernel

/-! Refused: the read of what another loop left, one with another start. -/

example : nodeOkA keeps rsrc (ctxOf (readLow.set 6 (Node.loop 0 0 [1] [2] (.arr 0))) [8]) rmap 2 6 = false := by
  decide +kernel

/-! ### A store where the test is zero -/

/-- Four zeros; entry 0 set to `cd 32` where `cd 0` is zero; entry 0. -/
def swapSrc : List Node := [
  Node.num 4,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.word 32,
  Node.aset 2 1 4,
  Node.aite 3 2 5,
  Node.aget 6 1]

/-- The same with the store on the side its test holds. -/
def swapLow : List Node := [
  Node.num 4,
  Node.num 0,
  Node.anew 0 1,
  Node.word 0,
  Node.word 32,
  Node.aset 2 1 4,
  Node.op .iszero [3],
  Node.aite 6 5 2,
  Node.aget 7 1]

abbrev ssrc : Ctx := ctxOf swapSrc [7]
abbrev slow : Ctx := ctxOf swapLow [8]

def smap : Trie Nat := mapOf [some 0, some 1, some 2, some 3, some 4, some 5, some 7, some 8]

theorem ssrc_ok : CtxOk swapSrc ssrc := ⟨by decide +kernel, by decide +kernel⟩
theorem slow_ok : CtxOk swapLow slow := ⟨by decide +kernel, by decide +kernel⟩
theorem sup : nodesOkA none_ ssrc slow smap 1 0 8 = true := by decide +kernel
theorem souts : wordsOkA smap 8 [7] [8] = true := by decide +kernel

/-- On every call the copy returns what the kernel returns. -/
theorem swapped (cd : Call) :
    outcomeOf μ cd noLoops noEnv swapLow [8] [] = outcomeOf μ cd noLoops noEnv swapSrc [7] [] :=
  arr_refine ssrc_ok slow_ok (loopsKeep_none cd none_) (covA_of sup) souts [] [] rfl

/-- info: 'Adder.Kernel.RefineArrTest.swapped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms swapped

/-! Refused: the sides exchanged under the source's own test. -/

example : nodeOkA none_ ssrc (ctxOf (swapLow.set 7 (Node.aite 3 5 2)) [8]) smap 1 6 = false := by decide +kernel

/-! Refused: the test that is zero where the source's is not, the sides
as the source has them. -/

example : nodeOkA none_ ssrc (ctxOf (swapLow.set 7 (Node.aite 6 2 5)) [8]) smap 1 6 = false := by decide +kernel

/-! ### A loop that copies the call's data -/

/-- A turn sets the entry at its place, the word of the state less the
    turns left, to the word of the call's data at 68 plus 32 times it. -/
def copyBody : List Node := [
  Node.wvar 0,
  Node.wvar 1,
  Node.avar 0,
  Node.op .sub [0, 1],
  Node.num 32,
  Node.op .mul [4, 3],
  Node.num 68,
  Node.op .add [6, 5],
  Node.read 7,
  Node.aset 2 3 8]

def copyB : Body := ⟨copyBody, [0], [9], [], none⟩

/-- As many zeros as `cd 36` says, filled by as many turns; entry 1. -/
def copySrc : List Node := [
  Node.word 36,
  Node.num 0,
  Node.anew 0 1,
  Node.loop 0 0 [0] [2] (.arr 0),
  Node.num 1,
  Node.aget 3 4]

/-- The same with the loop as one node. -/
def copyLow : List Node := [
  Node.word 36,
  Node.num 0,
  Node.anew 0 1,
  Node.num 68,
  Node.acopy 2 3,
  Node.num 1,
  Node.aget 4 5]

abbrev csrc : Ctx := ctxOf copySrc [5]
abbrev clow : Ctx := ctxOf copyLow [6]
abbrev cin : Ctx := ctxOf copyBody []

def cmap : Trie Nat := mapOf [some 0, some 1, some 2, some 4, some 5, some 6]
def csame : Trie Nat := mapOf [some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9]
def copies : Keeps := ⟨[[]], [(0, 68)], 1⟩

theorem csrc_ok : CtxOk copySrc csrc := ⟨by decide +kernel, by decide +kernel⟩
theorem clow_ok : CtxOk copyLow clow := ⟨by decide +kernel, by decide +kernel⟩
theorem cin_ok : CtxOk copyBody cin := ⟨by decide +kernel, by decide +kernel⟩
theorem cup : nodesOkA copies csrc clow cmap 2 0 6 = true := by decide +kernel
theorem cbup : nodesOkA (copies.upTo 0) cin cin csame 2 0 10 = true := by decide +kernel
theorem cends : endsOkA (copies.upTo 0) cin csame 2 10 copyB copyB = true := by decide +kernel
theorem ckeep : keepOkA (copies.upTo 0) cin 2 copyB.anext (keptOf copies 0) = true := by decide +kernel
theorem ccopies : copyOkB copies cin 0 copyB = true := by decide +kernel
theorem couts : wordsOkA cmap 6 [5] [6] = true := by decide +kernel

theorem centries (cd : Call) : EntriesA μ cd copies [copyB] [copyB] 1 :=
  (EntriesA.zero μ cd copies [copyB] [copyB]).succ
    (EntryA.of rfl rfl cin_ok cin_ok rfl rfl (covA_of cbup) cends ckeep ccopies)

/-- On every call the copy returns what the kernel returns. -/
theorem copiedOnce (cd : Call) :
    outcomeOf μ cd (loopsOf μ cd [copyB]) noEnv copyLow [6] [] =
      outcomeOf μ cd (loopsOf μ cd [copyB]) noEnv copySrc [5] [] :=
  arr_refine csrc_ok clow_ok (loopsOf_same rfl (centries cd)).2 (covA_of cup) couts [] [] rfl

/-- info: 'Adder.Kernel.RefineArrTest.copiedOnce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms copiedOnce

/-! Refused: a copy from offset 100, where the body copies from 68. -/

example : nodeOkA copies csrc (ctxOf (copyLow.set 3 (Node.num 100)) [6]) cmap 2 3 = false := by decide +kernel

/-! Refused: a copy over an array as long as another word says than the
count of the loop. -/

def copyLong : List Node := (copyLow.set 2 (Node.anew 1 1))

example : nodeOkA copies csrc (ctxOf copyLong [6]) cmap 2 3 = false := by decide +kernel

/-! Refused: the loop read as a copy by what sees no body, and where
the certificate names no body that copies. -/

example : nodeOkA (copies.upTo 0) csrc clow cmap 2 3 = false := by decide +kernel
example : nodeOkA ⟨[[]], [], 1⟩ csrc clow cmap 2 3 = false := by decide +kernel

/-! Refused: a loop whose state's word is not its count. -/

def copyOther : List Node := (copySrc.set 3 (Node.loop 0 0 [4] [2] (.arr 0)))

example : nodeOkA copies (ctxOf copyOther [5]) clow (mapOf [some 0, some 1, some 2, some 4, some 5, some 6]) 2 3 = false := by
  decide +kernel

/-! Refused as a body that copies: one that steps by 31, one that sets
the entry the turns left name, one that reads at the place and not at
68 past 32 times it, and one that stops. -/

example : copyBodyOk (ctxOf (copyBody.set 4 (Node.num 31)) []) copyB 68 = false := by decide +kernel
example : copyBodyOk (ctxOf (copyBody.set 9 (Node.aset 2 1 8)) []) copyB 68 = false := by decide +kernel
example : copyBodyOk (ctxOf (copyBody.set 8 (Node.read 3)) []) copyB 68 = false := by decide +kernel
example : copyBodyOk cin ⟨copyBody, [0], [9], [], some 1⟩ 68 = false := by decide +kernel
example : copyBodyOk cin copyB 100 = false := by decide +kernel

/-- The low byte survives a disjoint OR. A narrower mask, or an
    unshifted second operand, invalidates the same proposed answer. -/
def lanes : Ctx := Gen.bare [
  .word 4, .word 36, .num 255, .op .and [0,2], .num 8, .op .shl [4,1],
  .op .or [3,5], .op .or [3,1], .num 127, .op .mod [0,2], .op .mod [0,8],
  .op .addmod [0,1,2], .op .mulmod [0,1,2], .wvar 0, .num 0]

example : Simplify.step lanes none 3 .and [6,2] = true := by decide +kernel
example : Simplify.step lanes none 3 .and [6,8] = false := by decide +kernel
example : Simplify.step lanes none 3 .and [7,2] = false := by decide +kernel
example : Simplify.step lanes none 11 .addmod [9,1,2] = true := by decide +kernel
example : Simplify.step lanes none 11 .addmod [10,1,2] = false := by decide +kernel
example : Simplify.step lanes none 12 .mulmod [9,1,2] = true := by decide +kernel
example : Simplify.step lanes none 12 .mulmod [10,1,2] = false := by decide +kernel
example : Simplify.step lanes none 13 .add [13,14] = false := by decide +kernel
example : Simplify.step lanes (some 0) 13 .add [13,14] = true := by decide +kernel

end

end Adder.Kernel.RefineArrTest
