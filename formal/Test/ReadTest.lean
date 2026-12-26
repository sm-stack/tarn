/-
Tests of `Read.lean`: what the reader makes of a function, and what it
refuses. What it reads wrongly Lean's kernel refuses for it, in `f.link`;
these are the cases where it must say so itself, and say why.
-/
import Tarn.Prelude
import Tarn.Proof.Call
import Tarn.Proof.WideBlock
import Test.PrecompileTest

-- Stateless projects must not replay the stateful checker or reader.
open Lean in
run_meta do
  for name in (← getEnv).header.moduleNames do
    if (`Tarn.Tx).isPrefixOf name then
      throwError "unexpected stateful import {name}"

namespace Tarn.ReadTest

-- Keep the message-only regression cases independent of line numbers.
set_option tarn.provenance false

/-! ### Read -/

/-- Two requirements are asked in the order they are written, each with its
    bytes; a number named once is bound once. -/
def ordered (x y : Nat) : Outcome :=
  let sum := wadd x y
  .requireElse (wlt x sum) 0x12345678 <|
  .require sum [] <|
  .returns [sum, wmul sum sum]

plain_kernel ordered

example : ordered.expr =
    .let_ (.op2 .add (.arg 4) (.arg 36))
      (.let_ (.op2 .lt (.arg 4) (.var 0))
        (.req (.var 1) [0x12, 0x34, 0x56, 0x78]
          (.req (.var 0) [] (.ret [.var 0, .op2 .mul (.var 0) (.var 0)])))) := rfl

/-- The signed operations are `Lang.lean`'s, each the instruction of its
    name: a shift takes its amount first. -/
def signedOnes (a b : Nat) : List Nat := [sdivW a b, smodW a b, sltW a b, sarW b a]

plain_kernel signedOnes

example : signedOnes.expr =
    .ret [.op2 .sdiv (.arg 4) (.arg 36), .op2 .smod (.arg 4) (.arg 36), .op2 .slt (.arg 4) (.arg 36),
      .op2 .sar (.arg 36) (.arg 4)] := rfl

/-- One of known numbers is computed as the function is read: -7 by 2 is
    -3, rounded toward zero. -/
def signedKnown (x : Nat) : Nat := wadd x (sdivW (2 ^ 256 - 7) 2)

plain_kernel signedKnown

example : signedKnown.expr = .ret [.op2 .add (.num (2 ^ 256 - 3)) (.arg 4)] := rfl

/-- A helper that requires, then goes on with what it computed. -/
def checkedDiv (a b : Nat) (rest : Nat → Outcome) : Outcome :=
  .require (wlt 0 b) [1] <| rest (wdiv a b)

/-- A choice between outcomes, one side of which asks, through a helper
    too. What a side binds joins the body before the choice; the side
    keeps its requirements, in its order, each with its bytes. -/
def oneSide (a b : Nat) : Outcome :=
  .require (wlt a 100) [9] <|
  if wlt a b ≠ 0 then
    checkedDiv b a fun q =>
    .requireElse (wlt q 7) 0x12345678 <|
    .returns [q, wsub b a]
  else .returns [wsub a b, 0]

plain_kernel oneSide

example : oneSide.expr =
    .req (.op2 .lt (.arg 4) (.num 100)) [9]
      (.let_ (.op2 .lt (.arg 4) (.arg 36))
        (.let_ (.op2 .div (.arg 36) (.arg 4))
          (.let_ (.op2 .lt (.var 1) (.num 7))
            (.choice true (.var 0)
              (.req (.op2 .lt (.num 0) (.arg 4)) [1]
                (.req (.var 2) [0x12, 0x34, 0x56, 0x78] (.ret [.var 1, .op2 .sub (.arg 36) (.arg 4)])))
              (.ret [.op2 .sub (.arg 4) (.arg 36), .num 0]))))) := rfl

/-- The theorem states the function as written, its `if` and all. -/
example (cd : Call) : oneSide.kernel.outcome cd = oneSide (cd 4) (cd 36) := oneSide.outcome cd

/-- As nodes a side's requirement is asked only where the test takes the
    side: three requirements, and each result a choice. -/
example : oneSide.kernel.requires.length = 3 ∧ oneSide.kernel.outs.length = 2 := by decide

/-- A choice in a side, and both ways of writing one: the side where the
    number is not zero is the first of a `choice` either way. -/
def twoChoices (a b c : Nat) : Outcome :=
  if a = 0 then
    .require b [2] <| .returns [wadd b c]
  else if wlt b c ≠ 0 then
    .require c [3] <| .returns [wmul b c]
  else
    checkedDiv a b fun q => .returns [q]

plain_kernel twoChoices

example : twoChoices.expr =
    .let_ (.op2 .lt (.arg 36) (.arg 68))
      (.let_ (.op2 .div (.arg 4) (.arg 36))
        (.choice false (.arg 4)
          (.choice true (.var 0) (.req (.arg 68) [3] (.ret [.op2 .mul (.arg 36) (.arg 68)]))
            (.req (.op2 .lt (.num 0) (.arg 36)) [1] (.ret [.var 1])))
          (.req (.arg 36) [2] (.ret [.op2 .add (.arg 36) (.arg 68)])))) := rfl

/-- A choice by a number known as the function is read is no choice. -/
def choiceKnown (a : Nat) : Outcome :=
  if wadd 1 2 = 0 then .require a [] <| .returns [a] else .returns [wadd a 1]

plain_kernel choiceKnown

example : choiceKnown.expr = .ret [.op2 .add (.arg 4) (.num 1)] := rfl

/-- So is one by a flag the function is given as it is read, whatever
    the flag is: the side taken is read where it stands. -/
def flagged (up : Bool) (a : Nat) (rest : Nat → Outcome) : Outcome :=
  if up then .require a [] <| rest (wadd a 1) else rest a

def choiceFlag (a : Nat) : Outcome := flagged true a fun r => .returns [r]

plain_kernel choiceFlag

example : choiceFlag.expr = .req (.arg 4) [] (.let_ (.op2 .add (.arg 4) (.num 1)) (.ret [.var 0])) := rfl

/-- A pair, a function that takes one apart, and a fold over constants: the
    fold is three rounds, and what a round computes is bound once. -/
def round (s : Nat × Nat) (c : Nat) : Nat × Nat :=
  let (a, b) := s
  (fadd b c, fmul a a)

def folded (x y : Nat) : List Nat :=
  let (a, b) := [5, 6, 7].foldl round (x, y)
  [a, b]

plain_kernel folded

example : folded.expr =
    .let_ (.fadd true true (.arg 36) (.num 5))
      (.let_ (.fmul true true (.arg 4) (.arg 4))
        (.let_ (.fadd false true (.var 1) (.num 6))
          (.let_ (.fmul false false (.var 0) (.var 0))
            (.let_ (.fadd false true (.var 3) (.num 7))
              (.let_ (.fmul false false (.var 2) (.var 2)) (.ret [.var 4, .var 5])))))) := rfl

/-- A structure, and a function taken as an argument. -/
structure Point where
  x : Nat
  y : Nat

def twice (f : Point → Point) (p : Point) : Point := f (f p)

def moved (x y : Nat) : List Nat :=
  let p := twice (fun p => ⟨wadd p.x 1, wmul p.y p.x⟩) ⟨x, y⟩
  [p.x, p.y]

plain_kernel moved

example : moved.expr =
    .let_ (.op2 .add (.arg 4) (.num 1))
      (.let_ (.op2 .mul (.arg 36) (.arg 4))
        (.let_ (.op2 .add (.var 0) (.num 1))
          (.let_ (.op2 .mul (.var 1) (.var 0)) (.ret [.var 2, .var 3])))) := rfl

/-- The greatest word is a word, and Lean computes it as the function is read. -/
def edge (x : Nat) : Nat := wsub (2 ^ 256 - 1) x

plain_kernel edge

example : edge.expr = .ret [.op2 .sub (.num (2 ^ 256 - 1)) (.arg 4)] := rfl

/-! ### One modulus

A function names its modulus in each operation, and the kernel has it. -/

/-- Goldilocks: 2^64 - 2^32 + 1. -/
def gold : Nat := 0xffffffff00000001

def golden (x y : Nat) : Nat :=
  let s := Mod.add gold x y
  Mod.mul gold s (Mod.neg gold 7)

plain_kernel golden

example : golden.read.1 = gold := rfl

example : golden.kernel.modulus = gold := rfl

/-- What is known as the function is read is computed with its modulus: -7. -/
example : golden.expr =
    .let_ (.fadd true true (.arg 4) (.arg 36)) (.ret [.fmul false true (.var 0) (.num (gold - 7))]) := rfl

/-- A function with no field arithmetic has the modulus a kernel has by default. -/
example : edge.kernel.modulus = P := rfl

/-- p in one operation and another modulus in the next. -/
def twoModuli (x y : Nat) : Nat := Mod.add gold (fadd x y) y

plain_kernel twoModuli
example : twoModuli.kernel.modulus = gold := rfl

def mixedResidues (x y : Nat) : Nat :=
  let a := Mod.mul 17 x y
  Mod.add 17 a (Mod.neg 19 (Mod.of 19 y))

set_option tarn.deferKernel true in
plain_kernel mixedResidues

example : mixedResidues.kernel.modulus = 17 := rfl

def unknownModulus (x m : Nat) : Nat := Mod.add m x x

/-- error: the reader cannot read _: a modulus is a number known as the function is read -/
#guard_msgs in
plain_kernel unknownModulus

def zeroModulus (x : Nat) : Nat := Mod.add 0 x x

/-- error: the reader cannot read arithmetic modulo 0 -/
#guard_msgs in
plain_kernel zeroModulus

def wideModulus (x : Nat) : Nat := Mod.add (2 ^ 256) x x

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639936: a word is below 2^256 -/
#guard_msgs in
plain_kernel wideModulus

/-- A loop and the table it reads, modulo the same number. -/
def goldenLoop (x n : Nat) : Nat :=
  iterate n (Mod.of gold x) fun r acc => Mod.mul gold acc (Mod.add gold acc (Mod.entry gold [3, 5, 7] r))

plain_kernel goldenLoop

example : goldenLoop.kernel.modulus = gold := rfl

/-- With `Build`, `modulo` names the modulus, before any node. -/
example : (compile (do modulo gold; let x ← arg 0; return [x])).modulus = gold := rfl

/-- After a node it leaves the modulus 0: the node was written for another. -/
example : (compile (do let x ← arg 0; modulo gold; return [x])).modulus = 0 := rfl

/-- The same after a table was written, whose entries were reduced by the
    modulus of that moment, and inside a loop's body, even one with no state. -/
example : (compile (do
    let x ← arg 0
    let out ← loopWith (← argWord 1) [x] fun turn s => do
      let c ← turn.entry [gold + 3]
      return s.map fun _ => c
    modulo gold
    return out)).modulus = 0 := rfl

example : (compile (do
    modulo gold
    let _ ← loop (← argWord 1) [] fun s => do modulo 97; return s
    return [])).modulus = 0 := rfl

/-- Naming the kernel's own modulus again inside a body changes nothing. -/
example : (compile (do
    modulo gold
    let _ ← loop (← argWord 1) [] fun s => do modulo gold; return s
    return [])).modulus = gold := rfl

/-- No theorem is stated of a kernel whose modulus is 0: the soundness of
    the checks asks for a modulus above 0. -/
example : ¬ Modulus 0 := fun h => Nat.lt_irrefl 0 h.pos

/-! ### Refused: a number that is not a word

`wsub` and `wnot` are the EVM's SUB and NOT only on words. -/

def bigSub (x : Nat) : Nat := wsub (2 ^ 256 + 5) x

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639941: a word is below 2^256 -/
#guard_msgs in
plain_kernel bigSub

def bigNot (x : Nat) : Nat := wadd x (wnot (2 ^ 256))

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639936: a word is below 2^256 -/
#guard_msgs in
plain_kernel bigNot

/-- An operation Lean could compute as the function is read, 2 here, is
    refused all the same for what it takes. -/
def bigKnown (x : Nat) : Nat := wadd x (wsub (2 ^ 256 + 5) 3)

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639941: a word is below 2^256 -/
#guard_msgs in
plain_kernel bigKnown

/-- A signed operation takes words too. -/
def bigSigned (x : Nat) : Nat := wadd x (sarW 1 (2 ^ 256))

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639936: a word is below 2^256 -/
#guard_msgs in
plain_kernel bigSigned

def bigField (x : Nat) : Nat := fadd x (2 ^ 256)

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639936: a word is below 2^256 -/
#guard_msgs in
plain_kernel bigField

/-! ### Refused: what depends on a number not known as the function is read -/

def natAdd (x y : Nat) : Nat := wmul (x + y) 3

/-- error: the reader cannot read x + y: Nat's own arithmetic is read in a function that returns `May`. In any other write `wadd`, `wmul` or `wsub` -/
#guard_msgs in
plain_kernel natAdd

def onNumber (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | _ => wadd x 1

/-- error: the reader cannot read _: which arm of a match it takes is not known as the function is read -/
#guard_msgs in
plain_kernel onNumber

def count : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => count n (wadd acc 1)

def recurses (x : Nat) : Nat := count x 0

/-- error: the reader cannot read count _ 0: it recurses on what is not known -/
#guard_msgs in
plain_kernel recurses

/-- The same recursion on a number that is known is three bindings. -/
def three (x : Nat) : Nat := count 3 x

plain_kernel three

example : three.expr =
    .let_ (.op2 .add (.arg 4) (.num 1))
      (.let_ (.op2 .add (.var 0) (.num 1)) (.let_ (.op2 .add (.var 1) (.num 1)) (.ret [.var 2]))) := rfl

def bytesUnknown (x : Nat) : Outcome := .require x [x] <| .returns [x]

/-- error: the reader cannot read [_]: the bytes of a revert are fixed -/
#guard_msgs in
plain_kernel bytesUnknown

/-! ### Refused: what is not a function of words -/

def notNumber (x : Nat) (_b : Bool) : Nat := x

/-- error: the reader cannot read Tarn.ReadTest.notNumber: its parameter _b is not a number -/
#guard_msgs in
plain_kernel notNumber

def pair (x : Nat) : Nat × Nat := (x, x)

/-- error: the reader cannot read Tarn.ReadTest.pair: it returns neither a number, a list of numbers, an Outcome nor a `May (List Nat)` -/
#guard_msgs in
plain_kernel pair

/-- The sides of a choice between outcomes return as many numbers. -/
def uneven (a : Nat) : Outcome := if a = 0 then .returns [a] else .returns [a, a]

/-- error: the reader cannot read a choice between outcomes: one side returns 2 numbers and the other 1 -/
#guard_msgs in
plain_kernel uneven

/-- Such a choice is by a number, zero or not: a comparison is `wlt`. -/
def byOrder (a b : Nat) : Outcome := if a < b then .returns [a] else .returns [b]

/-- error: the reader cannot read _ < _: a choice between outcomes is by a number: `if t = 0` or `if t ≠ 0` -/
#guard_msgs in
plain_kernel byOrder

/-- A `match` on a number not known is refused between outcomes too. -/
def byMatch (a b : Nat) : Outcome :=
  match a with
  | 0 => .returns [b]
  | _ + 1 => .require b [] <| .returns [a]

/-- error: the reader cannot read _: which arm of a match it takes is not known as the function is read -/
#guard_msgs in
plain_kernel byMatch

def always (_x : Nat) : Outcome := .reverts [1]

/-- error: the reader cannot read Outcome.reverts [1]: a function that returns an Outcome ends in `.returns` -/
#guard_msgs in
plain_kernel always

/-! ### Loops, read -/

def table : List Nat := [3, 5, 7]

/-- A state of two written as a pair, a field element from before the loop
    in both the start and the step, and an argument in the step: the two
    from outside are what the kernel carries, after the state. Both are
    given to field arithmetic alone, so they are carried as residues. -/
def carries (a b n : Nat) : List Nat :=
  let s := fadd a b
  let (x, y) := iterate n (s, 1) fun _ (u, v) => (fmul u s, fadd v (fneg b))
  [x, y]

plain_kernel carries

example : carries.expr =
    .let_ (.fadd true true (.arg 4) (.arg 36))
      (.loop (.arg 68) [.var 0, .felt (.num 1)] [false, false] [] [.var 0, .arg 36]
        (.ret [.fmul false false (.var 0) (.var 2), .fadd false false (.var 1) (.fneg false (.var 3))])
        (.ret [.var 1, .var 2])) := rfl

/-- A table read by the turns left, and a body with a binding of its own,
    numbered after the state. -/
def reads (x n : Nat) : Nat :=
  iterate n (felt x) fun r acc =>
    let t := fadd acc (entryAt table r)
    fmul t t

plain_kernel reads

example : reads.expr =
    .loop (.arg 36) [.felt (.arg 4)] [false] [] []
      (.let_ (.fadd false false (.var 0) (.pick [3, 5, 7])) (.ret [.fmul false false (.var 1) (.var 1)]))
      (.ret [.var 0]) := rfl

/-- On a number of turns that is known the loop is written out: the first
    turn is told 3 and reads the third entry. -/
def fixed (x : Nat) : Nat := iterate 3 (felt x) fun r acc => fadd (fmul acc acc) (entryAt table r)

plain_kernel fixed

example : fixed.expr =
    .let_ (.felt (.arg 4))
      (.let_ (.fadd false true (.fmul false false (.var 0) (.var 0)) (.num 7))
        (.let_ (.fadd false true (.fmul false false (.var 1) (.var 1)) (.num 5))
          (.let_ (.fadd false true (.fmul false false (.var 2) (.var 2)) (.num 3)) (.ret [.var 3])))) := rfl

/-- A count that is computed. -/
def countComputed (x n : Nat) : Nat := iterate (wadd n 1) (felt x) fun _ acc => fmul acc acc

plain_kernel countComputed

example : countComputed.expr =
    .loop (.op2 .add (.arg 36) (.num 1)) [.felt (.arg 4)] [false] [] []
      (.ret [.fmul false false (.var 0) (.var 0)]) (.ret [.var 0]) := rfl

/-! ### Loops, read: a state that is not field elements all along

With no turn `iterate` returns the start as it is, and after a turn what
the step leaves. The kernel keeps a component as a residue only where both
are field arithmetic; anywhere else it keeps the word, and field arithmetic
on it reads its residue (the `true` of `fmul true true`). -/

/-- It starts from a word. -/
def wordStart (x n : Nat) : Nat := iterate n x fun _ acc => fmul acc acc

plain_kernel wordStart

example : wordStart.expr =
    .loop (.arg 36) [.arg 4] [true] [] [] (.ret [.fmul true true (.var 0) (.var 0)]) (.ret [.var 0]) := rfl

/-- It starts from a number that is not below the modulus: a word, and what
    is taken from outside still a residue. -/
def bigStart (x n : Nat) : Nat := iterate n (2 ^ 255) fun _ acc => fmul acc x

plain_kernel bigStart

example : bigStart.expr =
    .loop (.arg 36) [.num (2 ^ 255)] [true] [] [.arg 4]
      (.ret [.fmul true false (.var 0) (.var 1)]) (.ret [.var 0]) := rfl

/-- A choice between field elements is a field element, but no node of
    field arithmetic: kept as a word. -/
def chosenStart (x n : Nat) : Nat :=
  let s := choose x (felt x) (felt n)
  iterate n s fun _ acc => fmul acc acc

plain_kernel chosenStart

example : chosenStart.expr =
    .let_ (.ite (.arg 4) (.felt (.arg 4)) (.felt (.arg 36)))
      (.loop (.arg 36) [.var 0] [true] [] [] (.ret [.fmul true true (.var 0) (.var 0)]) (.ret [.var 1])) := rfl

/-- A turn leaves a word. -/
def wordNext (x n : Nat) : Nat := iterate n (felt x) fun _ acc => wadd acc 1

plain_kernel wordNext

example : wordNext.expr =
    .loop (.arg 36) [.felt (.arg 4)] [true] [] [] (.ret [.op2 .add (.var 0) (.num 1)]) (.ret [.var 0]) := rfl

/-- The body of a word's loop has `wvar` for its parameter, and the kernel
    `wloop` for its result. -/
example : wordNext.kernel.bodies.map (·.nodes.take 1) = [[.wvar 0]] := rfl

example : wordNext.kernel.nodes = [.word 36, .input 4, .loop 0 0 [1] [] (.word 0)] := rfl

/-- Two components of two kinds: a word that counts and a residue. -/
def mixed (x n : Nat) : Nat :=
  let (acc, _) := iterate n (felt x, 0) fun _ (acc, i) => (fadd (fmul acc acc) i, wadd i 1)
  acc

plain_kernel mixed

example : mixed.expr =
    .loop (.arg 36) [.felt (.arg 4), .num 0] [false, true] [] []
      (.ret [.fadd false true (.fmul false false (.var 0) (.var 0)) (.var 1), .op2 .add (.var 1) (.num 1)])
      (.ret [.var 0]) := rfl

/-- A turn that leaves another component as it is leaves what that one is:
    the first is a word because the second is. -/
def follows (x n : Nat) : Nat :=
  let (a, _) := iterate n (felt x, felt n) fun _ (_, b) => (b, wadd b 1)
  a

plain_kernel follows

example : follows.expr =
    .loop (.arg 36) [.felt (.arg 4), .felt (.arg 36)] [true, true] [] []
      (.ret [.var 1, .op2 .add (.var 1) (.num 1)]) (.ret [.var 0]) := rfl

/-- A word that counts down: `wsub` and `wnot` hold 2^256, and the link
    between the body and the function still ends at once. -/
def down (x n : Nat) : Nat := iterate n (wnot x) fun r acc => wsub (wnot acc) r

plain_kernel down

example : down.expr =
    .loop (.arg 36) [.op1 .not (.arg 4)] [true] [] []
      (.ret [.op2 .sub (.op1 .not (.var 0)) .turns]) (.ret [.var 0]) := rfl

/-! ### Loops, read: what is from outside, and the turns left

What the step gives to field arithmetic alone the kernel carries as a
residue. What it reads any other way the kernel carries as the word it is,
before the residues. -/

def outerWord (x n : Nat) : Nat := iterate n 0 fun _ acc => fadd acc (wlt x 5)

plain_kernel outerWord

example : outerWord.expr =
    .loop (.arg 36) [.felt (.num 0)] [false] [.arg 4] []
      (.ret [.fadd false true (.var 0) (.op2 .lt (.var 1) (.num 5))]) (.ret [.var 0]) := rfl

/-- A turn that leaves what is from outside: the word, in a state of words. -/
def outerNext (x n : Nat) : Nat := iterate n (felt x) fun _ _ => x

plain_kernel outerNext

example : outerNext.expr =
    .loop (.arg 36) [.felt (.arg 4)] [true] [.arg 4] [] (.ret [.var 1]) (.ret [.var 0]) := rfl

/-- One from outside read both ways is carried once, as a word. -/
def outerBoth (x n : Nat) : Nat := iterate n (felt x) fun _ acc => fadd (fmul acc x) (wlt x 5)

plain_kernel outerBoth

example : outerBoth.expr =
    .loop (.arg 36) [.felt (.arg 4)] [false] [.arg 4] []
      (.ret [.fadd false true (.fmul false true (.var 0) (.var 1)) (.op2 .lt (.var 1) (.num 5))])
      (.ret [.var 0]) := rfl

/-- The turns left are a word. -/
def turnsUsed (x n : Nat) : Nat := iterate n (felt x) fun r acc => fadd acc r

plain_kernel turnsUsed

example : turnsUsed.expr =
    .loop (.arg 36) [.felt (.arg 4)] [false] [] [] (.ret [.fadd false true (.var 0) .turns]) (.ret [.var 0]) := rfl

/-! ### The call

A function that takes the call first reads its data at an offset it
computes, and the call's two numbers. -/

/-- The sum of an array as Solidity's ABI lays it out: a count that is
    read, and a state of two words, the sum and where the next element is. -/
def sum (cd : Call) (off : Nat) : Nat :=
  let start := wadd off 4
  let (acc, _) := iterate (cd start) (0, wadd start 32) fun _ (acc, at_) => (wadd acc (cd at_), wadd at_ 32)
  acc

plain_kernel sum

example : sum.expr =
    .let_ (.op2 .add (.arg 4) (.num 4))
      (.loop (.read (.var 0)) [.num 0, .op2 .add (.var 0) (.num 32)] [true, true] [] []
        (.ret [.op2 .add (.var 0) (.read (.var 1)), .op2 .add (.var 1) (.num 32)]) (.ret [.var 1])) := rfl

/-- What `sum.denote` says: the call first, then the argument words. -/
example (cd : Call) : sum.kernel.denote cd = [sum cd (cd 4)] := sum.denote cd

/-- At an offset that is known the read is a calldata word like any argument. -/
def sized (cd : Call) (x : Nat) : Nat := wadd (wadd (wadd x (cd 36)) (dataSize cd)) (callValue cd)

plain_kernel sized

example : sized.expr = .ret [.op2 .add (.op2 .add (.op2 .add (.arg 4) (.arg 36)) .size) .value] := rfl

/-- The hash of words: of two in a loop's step, and of one. -/
def chain (cd : Call) (x n : Nat) : Nat := keccak cd [iterate n x fun r acc => keccak cd [acc, r]]

plain_kernel chain

example : chain.expr =
    .loop (.arg 36) [.arg 4] [true] [] [] (.ret [.hash2 (.var 0) .turns]) (.ret [.hash1 (.var 0)]) := rfl

/-- A hash of three words is not read yet. -/
def hashThree (cd : Call) (x : Nat) : Nat := keccak cd [x, x, x]

/-- error: the reader cannot read keccak _ [_, _, _]: a hash is of one word or of two -/
#guard_msgs in
plain_kernel hashThree

/-- The hash of bytes of words: the last 24 of one, the first 8 of
    another and the first 16 of a third, which is a byte of a word, an
    instruction. As many parts as are written. -/
def someBytes (cd : Call) (x y : Nat) : Nat := keccakOf cd [(x, 8, 24), (y, 0, 8), (wbyte 3 x, 0, 16)]

plain_kernel someBytes

example : someBytes.expr =
    .ret [.hashOf (.more (.arg 4) (.more (.arg 36) (.more (.op2 .byte (.num 3) (.arg 4)) .last)))
      [(8, 24), (0, 8), (0, 16)]] := rfl

/-- A byte of each of nine words, from a list built as the function is read. -/
def nineParts (cd : Call) (x : Nat) : Nat := keccakOf cd ((List.range 9).map fun i => (wadd x i, i, 1))

plain_kernel nineParts

example : (match nineParts.kernel.nodes.getLast? with
    | some (.hash args cuts) =>
      args.length == 9 && cuts == [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1)]
    | _ => false) = true := by
  decide +kernel

/-- Which bytes is known as the function is read, and they are bytes of the word. -/
def bytesByInput (cd : Call) (x n : Nat) : Nat := keccakOf cd [(x, 0, n)]

/-- error: the reader cannot read (_, 0, _): which bytes of a word a hash takes is not known as the function is read -/
#guard_msgs in
plain_kernel bytesByInput

def pastTheWord (cd : Call) (x : Nat) : Nat := keccakOf cd [(x, 20, 16)]

/-- error: the reader cannot read (_, 20, 16): a word has 32 bytes -/
#guard_msgs in
plain_kernel pastTheWord

/-! ### Loops, refused: what the kernel's loop is not -/

def listState (x n : Nat) : List Nat := iterate n [felt x] fun _ s => s

/-- error: the reader cannot read a loop: its state is neither a number nor a tuple of numbers -/
#guard_msgs in
plain_kernel listState

def nested (x n : Nat) : Nat := iterate n (felt x) fun _ acc => iterate n acc fun _ b => fmul b b

/-- error: the reader cannot read a loop: it is inside a loop's body: put it in a function the body calls (`internal`) -/
#guard_msgs in
plain_kernel nested

def tableByState (x n : Nat) : Nat := iterate n (felt x) fun _ acc => fadd acc (entryAt table acc)

/-- error: the reader cannot read entryAt table _: a table is read by the turns a loop has left -/
#guard_msgs in
plain_kernel tableByState

/-- A call that is not the one the function is given. -/
def otherCall (cd : Call) (x : Nat) : Nat := wadd x (({ cd with size := 0 } : Call) 4)

/--
error: the reader cannot read Call.word { data := Call.data _, size := 0, value := Call.value _, chain := Call.chain _ }
  4: it is not the call the function is given
-/
#guard_msgs in
plain_kernel otherCall

/-! ### Large literal operands -/

/-- Reorient the constants exposed by the literal fold before linking. -/
def constantSecond (x : Nat) : Nat := [2 ^ 200, 2 ^ 201].foldl (fun acc c => fadd (fmul acc x) c) 5

set_option tarn.kernelHeartbeats 20000 in
plain_kernel constantSecond

/-- The same with the constant first is read at once. -/
def constantFirst (x : Nat) : Nat := [2 ^ 200, 2 ^ 201].foldl (fun acc c => fadd c (fmul acc x)) 5

plain_kernel constantFirst

/-- A choice Lean takes, around a requirement on a `wsub`. The kernel,
    comparing the body's choice with the function's, takes the number
    required apart, and `wsub` holds 2^256: it has that constant first
    (`Plain.lean`), and this did not finish while it came second. -/
def subFlagged (up : Bool) (a b : Nat) (rest : Nat → Outcome) : Outcome :=
  if up then .require (wsub a b) [] <| rest (wadd a 1) else rest a

def subFlag (a b : Nat) : Outcome := subFlagged true a b fun r => .returns [r]

plain_kernel subFlag

/-- info: 'Tarn.ReadTest.subFlag.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms subFlag.outcome

/-- A large right operand under a requirement in a helper. -/
def addFlagged (up : Bool) (a : Nat) (rest : Nat → Outcome) : Outcome :=
  if up then .require (wadd a (2 ^ 255)) [] <| rest (wadd a 1) else rest a

def addFlag (a : Nat) : Outcome := addFlagged true a fun r => .returns [r]

set_option tarn.kernelHeartbeats 10000 in
plain_kernel addFlag

/-- With the literal first it is read. -/
def addFirstFlagged (up : Bool) (a : Nat) (rest : Nat → Outcome) : Outcome :=
  if up then .require (wadd (2 ^ 255) a) [] <| rest (wadd a 1) else rest a

def addFirstFlag (a : Nat) : Outcome := addFirstFlagged true a fun r => .returns [r]

plain_kernel addFirstFlag

/-- The sum with the literal second and no choice around the requirement
    is read too: both sides are then the same requirement. -/
def addAsk (a : Nat) : Outcome := .require (wadd a (2 ^ 255)) [] <| .returns [wadd a 1]

plain_kernel addAsk

/-! ### Functions kept as functions

A function marked `@[internal]` is read once, as a body of its own, and
each use of it is a call. -/

/-- A function of two numbers. -/
@[internal] def sq (x c : Nat) : Nat := fadd (fmul x x) c

/-- Called twice: one body, body 0 of the kernel, and two calls. Its
    arguments and its result are words, read as field elements where field
    arithmetic takes them. -/
def sqTwice (a b : Nat) : Nat := fmul (sq a 3) (sq b 5)

plain_kernel sqTwice

example : sqTwice.expr =
    .fn 0 2 (.ret [.fadd false true (.fmul true true (.var 0) (.var 0)) (.var 1)])
      (.call 0 [.arg 4, .num 3] 1
        (.call 0 [.arg 36, .num 5] 1 (.ret [.fmul true true (.var 0) (.var 1)]))) := rfl

/-- The same function has a second kernel with `sq` written out where it
    is called, as with no mark; both theorems state `sqTwice`. -/
example : sqTwice.placed.expr =
    .ret [.fmul false false (.fadd false true (.fmul true true (.arg 4) (.arg 4)) (.num 3))
      (.fadd false true (.fmul true true (.arg 36) (.arg 36)) (.num 5))] := rfl

example (cd : Call) : sqTwice.kernel.denote cd = [sqTwice (cd 4) (cd 36)] := sqTwice.denote cd
example (cd : Call) : sqTwice.placed.kernel.denote cd = [sqTwice (cd 4) (cd 36)] := sqTwice.placed.denote cd

/-- The same function once more, read with `called`: the kernel that calls
    `sq`, and nothing under `placed`. -/
def sqTwiceCalled (a b : Nat) : Nat := fmul (sq a 3) (sq b 5)

plain_kernel sqTwiceCalled called

example : sqTwiceCalled.expr = sqTwice.expr := rfl
example (cd : Call) : sqTwiceCalled.kernel.denote cd = [sqTwiceCalled (cd 4) (cd 36)] := sqTwiceCalled.denote cd

/-- error: Unknown constant `Tarn.ReadTest.sqTwiceCalled.placed.kernel` -/
#guard_msgs in
#check sqTwiceCalled.placed.kernel

/-- A function that holds a loop. Its body is body 1 of the kernel, after
    the body of its loop. -/
@[internal] def squares (acc n : Nat) : Nat := iterate n acc fun _ b => fmul b b

/-- A loop inside a loop, which `nested` below writes directly and is
    refused: here the inner loop is in a function the outer loop's body
    calls. The count is carried into the body as a word, an argument of the
    call. There is one kernel: with `squares` written out, a loop would
    lie inside a loop. -/
def nestedThrough (x n : Nat) : Nat := iterate n (felt x) fun _ acc => squares acc n

plain_kernel nestedThrough

example : nestedThrough.expr =
    .fn 1 2
      (.loop (.var 1) [.var 0] [true] [] [] (.ret [.fmul true true (.var 0) (.var 0)]) (.ret [.var 2]))
      (.loop (.arg 36) [.felt (.arg 4)] [true] [.arg 36] [] (.call 1 [.var 0, .var 1] 1 (.ret [.var 2]))
        (.ret [.var 0])) := rfl

/-- A function that returns a pair: a call binds both. -/
@[internal] def sumAnd (a b : Nat) : Nat × Nat := (fadd a b, a)

def usesPair (a b : Nat) : List Nat :=
  let (s, t) := sumAnd a b
  [s, t]

plain_kernel usesPair

example : usesPair.expr =
    .fn 0 2 (.ret [.fadd true true (.var 0) (.var 1), .var 0])
      (.call 0 [.arg 4, .arg 36] 2 (.ret [.var 0, .var 1])) := rfl

/-- A function that calls a function: each is read once, the one called
    first. -/
@[internal] def quad (x : Nat) : Nat := sq (sq x 1) 2

def usesQuad (x : Nat) : Nat := wadd (quad x) (sq x 7)

plain_kernel usesQuad

example : usesQuad.expr =
    .fn 0 2 (.ret [.fadd false true (.fmul true true (.var 0) (.var 0)) (.var 1)])
      (.fn 1 1 (.call 0 [.var 0, .num 1] 1 (.call 0 [.var 1, .num 2] 1 (.ret [.var 2])))
        (.call 1 [.arg 4] 1 (.call 0 [.arg 4, .num 7] 1 (.ret [.op2 .add (.var 0) (.var 1)])))) := rfl

/-- A function that takes the call: what it reads of it, the kernel's
    function reads of the same call. The call is no argument of the
    kernel's function: only the numbers are. -/
@[internal] def ofCall (cd : Call) (x : Nat) : Nat := wadd (cd 4) (keccakOf cd [(x, 0, 16)])

def usesCall (cd : Call) (x : Nat) : Nat := ofCall cd (wadd x 1)

plain_kernel usesCall

example : usesCall.expr =
    .fn 0 1 (.ret [.op2 .add (.arg 4) (.hashOf (.more (.var 0) .last) [(0, 16)])])
      (.call 0 [.op2 .add (.arg 4) (.num 1)] 1 (.ret [.var 0])) := rfl

/-! ### Functions kept as functions, refused -/

/-- Given a call that is not the kernel's own. -/
def usesOtherCall (cd : Call) (x : Nat) : Nat := ofCall { cd with size := 0 } x

/-- error: the reader cannot read a call of Tarn.ReadTest.ofCall, a function kept as one (`internal`): it is given a call that is not the one the function is given -/
#guard_msgs in
plain_kernel usesOtherCall

@[internal] def countDown : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => countDown n (fadd a 1)

def usesRecursion (x n : Nat) : Nat := countDown n x

/-- error: the reader cannot read a call of Tarn.ReadTest.countDown, a function kept as one (`internal`): it is defined by recursion -/
#guard_msgs in
plain_kernel usesRecursion

@[internal] def asks (x : Nat) : Outcome := .require x [] <| .returns [x]

def usesAsks (x : Nat) : Outcome := asks (wadd x 1)

/-- error: the reader cannot read a call of Tarn.ReadTest.asks, a function kept as one (`internal`): it returns neither a number nor a tuple of numbers -/
#guard_msgs in
plain_kernel usesAsks

/-! ### A loop taken several turns at a time

`plain_kernel f unrolled 4` reads `f` once more with each loop whose step
does not read the turns left taken four turns at a time, and then the
turns that remain: `f.by4`, whose theorem states `f` as it is written. -/

def addUp (cd : Call) (first n : Nat) : Nat :=
  (iterate n (0, first) fun _ ((acc, at_) : Nat × Nat) => (wadd acc (cd at_), wadd at_ 32)).1

plain_kernel addUp unrolled 4

/-- The function read is the function: the loop four turns at a time is the loop. -/
example : @addUp.by4 = @addUp := addUp.by4.same

/-- The kernel is another, of two loops, and its theorem states `addUp`. -/
example (cd : Call) : addUp.by4.kernel.denote cd = [addUp cd (cd 4) (cd 36)] := addUp.by4.denote cd

example : addUp.kernel.bodies.length = 1 ∧ addUp.by4.kernel.bodies.length = 2 := by decide

/-- A step that reads the turns left, here for a table's entry, is not
    taken several at a time: each turn is told another number. -/
def byTable (x n : Nat) : Nat := iterate n (felt x) fun r acc => fadd (entryAt [3, 5, 7] r) acc

/-- error: Tarn.ReadTest.byTable has no loop to unroll: none whose count is not written and whose step does not read the turns left -/
#guard_msgs in
plain_kernel byTable unrolled 4

/-- error: a loop is unrolled 2, 4, 8, ... turns at a time: 3 is no such number -/
#guard_msgs in
plain_kernel addUp unrolled 3

/-! ### A function written with `do`

A function that returns `May (List Nat)` is read as an `Ap` (`DoArr.lean`):
`throw` under an `if` is a requirement, an `if` that assigns is joined
before what follows it, and Nat's `+`, `*` and `-` are the word's where a
bound says so. Its theorem states `Outcome.of` of the function. -/

def guarded (cd : Call) (x y : Nat) : May (List Nat) := kernel_do
  if callValue cd ≠ 0 then throw []
  if x ≥ 2 ^ 64 then throw [1]
  let mut acc := x + 5
  if y < x then
    acc := acc * 2
  unless acc ≠ 7 do throw [2]
  return [acc, x - y]

plain_kernel guarded

example (cd : Call) : guarded.kernel.outcome cd = .of (guarded cd (cd 4) (cd 36)) := guarded.outcome cd

/-- info: 'Tarn.ReadTest.guarded.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms guarded.outcome

/-- Distinguish a range index (exact subtraction) from a saturating Nat subtraction. -/
def exacts : Ap → List Bool
  | .ret _ => []
  | .word _ (.idx _) b => true :: exacts b
  | .word _ (.nat .sub _ _) b => false :: exacts b
  | .word _ _ b | .arr _ _ b | .req _ _ _ _ b | .call _ _ _ _ b => exacts b
  | .loop _ _ _ _ _ _ body _ b => exacts body ++ exacts b
  | .join _ a b _ _ rest => exacts a ++ exacts b ++ exacts rest

def joins : Ap → Nat
  | .ret _ => 0
  | .word _ _ b | .arr _ _ b | .req _ _ _ _ b | .call _ _ _ _ b => joins b
  | .loop _ _ _ _ _ _ body _ b => joins body + joins b
  | .join _ a b _ _ rest => 1 + joins a + joins b + joins rest

-- With no requirement between them, `x - y` stops at 0 by a choice.
example : exacts guarded.raw = [false] ∧ joins guarded.raw = 1 := by decide

/-- The guard makes saturation unreachable. The reader still emits Nat subtraction. -/
def taken (x y : Nat) : May (List Nat) := kernel_do
  if x < y then throw [3]
  return [x - y]

plain_kernel taken

example : exacts taken.raw = [false] := by decide

/-- Both sides return, one after a requirement of its own; and an `if`
    inside a side. -/
def twoEnds (x y : Nat) : May (List Nat) := kernel_do
  if x = 0 then
    if y = 0 then throw [4]
    return [0]
  else
    let mut r := wmul x y
    if wand r 1 ≠ 0 then
      r := wadd r 1
    return [r]

plain_kernel twoEnds

example : joins twoEnds.raw = 2 := by decide

/-! ### Refused, of a `do` function: an operation no bound holds to a word -/

def looseSum (x y : Nat) : May (List Nat) := kernel_do
  return [x + y]

/-- error: the reader cannot read `x + y` in Tarn.ReadTest.looseSum: no bound says it is the word's operation. A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub` -/
#guard_msgs in
plain_kernel looseSum

def looseProduct (x n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 64 then throw []
  let size := n * 32
  return [size * x]

/-- error: the reader cannot read `size * x` in Tarn.ReadTest.looseProduct: no bound says it is the word's operation. A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub` -/
#guard_msgs in
plain_kernel looseProduct

/-- A bound a side of an `if` learns is not used on that side. -/
def boundOnSide (x y : Nat) : May (List Nat) := kernel_do
  let mut r := y
  if x < 100 then
    r := x * 3
  return [r]

/-- error: the reader cannot read `x * 3` in Tarn.ReadTest.boundOnSide: no bound says it is the word's operation. A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub` -/
#guard_msgs in
plain_kernel boundOnSide

/-! ### Refused, of a `do` function: its shape -/

/-- The two sides return lists of different lengths. -/
def twoLengths (x : Nat) : May (List Nat) := kernel_do
  let mut r := x
  if wlt x 5 ≠ 0 then
    return [7]
  else
    r := wadd r 1
  return [r, r]

/-- error: the reader cannot read an `if` of an imperative function: its sides do not give the same numbers and arrays to what follows -/
#guard_msgs in
plain_kernel twoLengths

/-- Boolean equality is read. Nat’s own remainder still needs a match on x. -/
def boolTest (x : Nat) : May (List Nat) := kernel_do
  if x % 2 == 0 then throw []
  return [x]

/-- error: the reader cannot read _: which arm of a match it takes is not known as the function is read -/
#guard_msgs (whitespace := lax) in
plain_kernel boolTest

def sumInLoop (n : Nat) : May (List Nat) := kernel_do
  return [iterate n 0 fun _ acc => acc + 1]

/-- error: the reader cannot read `s + 1` in Tarn.ReadTest.sumInLoop: no bound says it is the word's operation. A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub` -/
#guard_msgs (whitespace := lax) in
plain_kernel sumInLoop

/-! ### A `for` over a range

`for i in [0:n]` of a `do` function is `loopExc` of its body (`For.lean`),
and an `Ap.loop`: the state is what the body assigns, an `if` in it joins,
`i` is the count less the turns left, and `n - i` the turns left. What is
stated is the function as written. -/

/-- A sum of squareSum of `i`, and how many turns were left at the last odd
    `i`: an `if` that assigns, the index, and `n - i`. -/
def squareSum (n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw [1]
  let mut acc := 0
  let mut seen := 0
  for i in [0:n] do
    acc := wadd acc (wmul i i)
    if wand i 1 ≠ 0 then
      seen := n - i
  return [acc, seen]

plain_kernel squareSum

example (cd : Call) : squareSum.kernel.outcome cd = .of (squareSum (cd 4)) := squareSum.outcome cd

/-- info: 'Tarn.ReadTest.squareSum.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms squareSum.outcome

-- The index is a SUB with no choice each time it is read: the turns left
-- do not pass the count.
example : exacts squareSum.raw = [true, true, true] ∧ joins squareSum.raw = 1 := by decide

#guard (match squareSum 5 with | .ok v => v == [30, 2] | .error _ => false)
#guard (match squareSum (2 ^ 32) with | .ok _ => false | .error e => e == [1])

/-- The count with no bound: the index is not known to be the word's SUB. -/
def looseCount (n : Nat) : May (List Nat) := kernel_do
  let mut acc := 0
  for i in [0:n * n] do
    acc := wadd acc i
  return [acc]

/-- error: the reader cannot read `n * n` in Tarn.ReadTest.looseCount: no bound says it is the word's operation. A sum or a
product must be below 2^256 by what bounds its operands, and what is subtracted from must be: bound them with a
requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub` -/
#guard_msgs (whitespace := lax) in
plain_kernel looseCount

def breaks (n x : Nat) : May (List Nat) := kernel_do
  let mut acc := 0
  for _ in [0:n] do
    if acc > x then break
    acc := wadd acc 1
  return [acc]

-- A `break` ends the loop with the state it has: the turns after it change nothing.
plain_kernel breaks

#guard (match breaks 10 3 with | .ok l => l == [4] | .error _ => false)
#guard (match breaks 2 3 with | .ok l => l == [2] | .error _ => false)

/-- info: 'Tarn.ReadTest.breaks.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms breaks.outcome

def raisesIn (n x : Nat) : May (List Nat) := kernel_do
  let mut acc := 0
  for _ in [0:n] do
    if acc > x then throw [7]
    acc := wadd acc 1
  return [acc]

-- A `throw` in a turn: the call reverts with its bytes, whatever the turns after it would do.
plain_kernel raisesIn

#guard (match raisesIn 10 3 with | .ok _ => false | .error e => e == [7])
#guard (match raisesIn 3 3 with | .ok l => l == [3] | .error _ => false)

/-- info: 'Tarn.ReadTest.raisesIn.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms raisesIn.outcome

/-- Two errors, one of them on a side of an `if` after a binding, and a
    `break` after an assignment: the first that happens is what the call
    does. -/
def exitsBoth (n x y : Nat) : May (List Nat) := kernel_do
  let mut acc := 0
  let mut seen := 0
  for i in [0:n] do
    if acc > x then throw [7]
    if wand i 1 = 1 then
      let t := wadd acc y
      if t > 100 then throw [8, 9]
      acc := t
    else
      acc := wadd acc 1
    if acc = 50 then
      seen := wadd i 1
      break
  return [acc, seen]

plain_kernel exitsBoth

#guard (match exitsBoth 9 1000 7 with | .ok l => l == [33, 0] | .error _ => false)
#guard (match exitsBoth 200 1000 0 with | .ok l => l == [50, 99] | .error _ => false)
#guard (match exitsBoth 9 3 7 with | .error e => e == [7] | .ok _ => false)
#guard (match exitsBoth 40 1000 90 with | .error e => e == [8, 9] | .ok _ => false)
#guard (match exitsBoth 60 1000 49 with | .ok l => l == [50, 2] | .error _ => false)

/-- info: 'Tarn.ReadTest.exitsBoth.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exitsBoth.outcome

def nestedFor (n m : Nat) : May (List Nat) := kernel_do
  let mut acc := 0
  for _ in [0:n] do
    for _ in [0:m] do
      acc := wadd acc 1
  return [acc]

plain_kernel nestedFor

/-- info: 'Tarn.ReadTest.nestedFor.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nestedFor.outcome

def firstHit (x : Nat) : Nat := Id.run kernel_do
  let mut hit := false
  let mut sum := 0
  for i in [0:8] do
    if i = x then break
    if !hit then
      sum := wadd x i
      hit := true
    else
      sum := wadd sum i
  return sum

def firstResult (x : Nat) : May (List Nat) := kernel_do return [firstHit x]

plain_kernel firstResult
/-- info: 'Tarn.ReadTest.firstResult.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms firstResult.outcome

/-- A nested pure range, followed by another using its result. -/
def passes (x : Nat) : Nat := Id.run kernel_do
  let mut acc := 0
  for i in [0:4] do
    for j in [0:i] do
      acc := wadd (wadd i x) (wadd j acc)
  for _ in [0:x] do acc := wadd acc x
  return acc

def passesResult (x : Nat) : May (List Nat) := kernel_do return [passes x]

plain_kernel passesResult
/-- info: 'Tarn.ReadTest.passesResult.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms passesResult.outcome

def rows (n x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 4 x
  for i in [0:4] do
    for j in [0:4] do
      if j = n then break
      if a[i]! = 7 then throw [2]
      a := a.set! i (wadd a[i]! (wadd j x))
    if a[i]! = 3 then break
  return [a[0]!, a[3]!]

plain_kernel rows
/-- info: 'Tarn.ReadTest.rows.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rows.outcome

/-! ### A function that keeps an array -/

/-- The words of the call in an array, each but the first added to the
    one before it: the last, and the hash of them. -/
def sums (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut a := Array.replicate n 0
  let mut acc := 0
  for i in [0:n] do
    acc := wadd acc (cd (wadd 68 (wmul 32 i)))
    a := a.set! i acc
  return [acc, a[wsub n 1]!, a.size, keccakBytes cd (arrBytes a 0 a.size 32)]

plain_kernel sums

example (cd : Call) : sums.kernel.outcome cd = Outcome.of (sums cd (cd 4) (cd 36)) :=
  sums.outcome cd

/-- info: 'Tarn.ReadTest.sums.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sums.outcome

/-- A shift in a requirement and in what a function is called on: Lean's
    kernel holds the function to its body without unfolding either (it
    did, counting 2^32 down, while the requirement stood under a `cond`
    and a parameter was bound to a place in a list). -/
@[internal] def next (a : Nat) : May Nat := kernel_do
  return wadd a 1

def shifted (cd : Call) (_ n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut a := Array.replicate n 0
  a := a.set! 0 n
  if wshl 32 (cd 68) = 0 then throw [7]
  let x ← next (wshl 32 (cd 100))
  return [x, a.size]

set_option tarn.kernelHeartbeats 200000 in
plain_kernel shifted

/-- info: 'Tarn.ReadTest.shifted.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shifted.outcome

/-- A hash of bytes of words in a turn, a count that a shift makes, and
    a `for` whose count is written out, in a function. -/
@[internal] def spread (a : Array Nat) (word base : Nat) : May (Array Nat) := kernel_do
  let mut a := a
  for k in [0:8] do
    a := a.set! (wadd base k) (wand (wshr (wmul 32 k) word) 0xffffffff)
  return a

def drawn (cd : Call) (d n len : Nat) : May (List Nat) := kernel_do
  if len ≥ 2 ^ 32 then throw []
  let mut a := Array.replicate len 0
  for w in [0:wshr 3 (wadd len 7)] do
    a ← spread a (keccakOf cd [(d, 0, 32), (wadd n w, 28, 4), (0, 31, 1)]) (wmul 8 w)
  return [keccakBytes cd (arrBytes a 0 a.size 32)]

plain_kernel drawn

/-- info: 'Tarn.ReadTest.drawn.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms drawn.outcome

/-- A `throw` in a turn of a `for` of a function that keeps an array, at
    the turn's top and on a side of an `if`: each is a requirement of the
    loop's body, the one on a side asked only where the tests around it
    come out its way (`gcomp`), and the kernel asks that the loop ran. -/
def filled (cd : Call) (_ n lim : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut a := Array.replicate n 0
  let mut acc := 0
  for i in [0:n] do
    let w := cd (wadd 100 (wmul 32 i))
    if w = 0 then throw [1]
    if w < lim then
      acc := wadd acc w
    else
      if wand w 1 = 0 then throw [2, 3]
      acc := wadd acc 1
    a := a.set! i acc
  return [acc, a.size]

plain_kernel filled

example (cd : Call) : filled.kernel.outcome cd = Outcome.of (filled cd (cd 4) (cd 36) (cd 68)) :=
  filled.outcome cd

/-- info: 'Tarn.ReadTest.filled.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms filled.outcome

example : filled.kernel.bodies.map (·.requires) = [[.nonzero 10 [1] [], .nonzero 16 [2, 3] []]] ∧
    filled.kernel.requires = [.nonzero 4 [] [], .ran 8] := by decide

/-- A `for` whose turn raises runs only on the selected side of an `if`. -/
def filledIf (cd : Call) (_ n lim : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let mut a := Array.replicate n 0
  if lim < 5 then
    for i in [0:n] do
      if cd (wadd 100 (wmul 32 i)) = 0 then throw [1]
      a := a.set! i lim
  return [a.size]

plain_kernel filledIf

/-- info: 'Tarn.ReadTest.filledIf.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms filledIf.outcome

/-- Two independent roots already live when the branch runs. -/
def pickBuffer (i : Nat) : May (Array Nat) := kernel_do
  let a := Array.replicate 2 0
  let b := Array.replicate 3 0
  if i = 1 then return a else return b

def selectBuffer (cd : Call) (i : Nat) : May (List Nat) := kernel_do
  let a ← pickBuffer i
  return [keccakBytes cd (arrBytes a 0 a.size 32)]

plain_kernel selectBuffer

/-- info: 'Tarn.ReadTest.selectBuffer.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms selectBuffer.outcome

example : (selectBuffer.kernel.nodes.any fun n => match n with
    | .aite .. => true
    | _ => false) = false := by decide +kernel

/-- An array made in a loop. -/
def madeIn (_ : Call) (_ n : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate n 0
  for i in [0:n] do
    a := Array.replicate i 0
  return [a.size]

plain_kernel madeIn

/-- info: 'Tarn.ReadTest.madeIn.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms madeIn.outcome

/-- A dynamic loop is behind a bind in the caller. Its result cannot be
    computed while the caller is read. -/
def squareArray (n : Nat) : May (Array Nat) := kernel_do
  let mut a := Array.replicate n 0
  for i in [0:n] do a := a.set! i (wmul i i)
  return a

def squareCount (n : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  return [(← squareArray n).size]

plain_kernel squareCount
example (cd : Call) : squareCount.kernel.outcome cd = .of (squareCount (cd 4)) := squareCount.outcome cd
/-- info: 'Tarn.ReadTest.squareCount.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms squareCount.outcome

/-- The continuation consumes a single word, then a pair. -/
def price (x : Nat) : May Nat := kernel_do
  if x < 10 then return x else return 10

def bounds (x y : Nat) : May (Nat × Nat) := kernel_do
  if x < y then return (x, y) else return (y, x)

def priceSpread (x y : Nat) : May (List Nat) := kernel_do
  let (lo, hi) ← bounds (← price x) y
  return [wsub hi lo]

plain_kernel priceSpread
example (cd : Call) : priceSpread.kernel.outcome cd = .of (priceSpread (cd 4) (cd 36)) := priceSpread.outcome cd
/-- info: 'Tarn.ReadTest.priceSpread.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms priceSpread.outcome

@[internal] def endpoints (x : Nat) : Nat × Nat := (x, wadd x 1)

def bucket (a : Array Nat) (x : Nat) : May (Nat × Nat) := kernel_do
  if x = 0 then return (0, a.size) else return (a[0]!, x)

def sample (x : Nat) : May (List Nat) := kernel_do
  let a := Array.replicate 2 x
  let (i, j) ← bucket a x
  let (l, h) := endpoints i
  return [if j = 1 then l else h, if j = 0 then h else l]

plain_kernel sample
example (cd : Call) : sample.kernel.outcome cd = .of (sample (cd 4)) := sample.outcome cd
/-- info: 'Tarn.ReadTest.sample.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sample.outcome

/-- No mutable state. Failure in the loop precedes the caller's check. -/
def validate (a : Array Nat) (n : Nat) : May PUnit := kernel_do
  for i in [0:n] do
    if a[i]! ≥ 100 then throw [7]

def validated (n x : Nat) : May (List Nat) := kernel_do
  if n ≥ 2 ^ 32 then throw []
  let a := Array.replicate n x
  validate a n
  if x = 101 then throw [8]
  return [a.size]

plain_kernel validated
example (cd : Call) : validated.kernel.outcome cd = .of (validated (cd 4) (cd 36)) := validated.outcome cd
/-- info: 'Tarn.ReadTest.validated.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validated.outcome

/-- Neither an index nor a word is used by the turn. Its empty state still
    has a break flag, and the kernel must still ask that it ran. -/
def scan (a : Array Nat) : May PUnit := kernel_do
  for _ in [0:4] do
    if Nat.beq a[0]! 0 then throw [2]
    if a[0]! = 1 then break

def scanned (x : Nat) : May (List Nat) := kernel_do
  let a := Array.replicate 1 x
  scan a
  return [if x == 1 then 7 else a.size]

plain_kernel scanned
example (cd : Call) : scanned.kernel.outcome cd = .of (scanned (cd 4)) := scanned.outcome cd
/-- info: 'Tarn.ReadTest.scanned.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanned.outcome

example : scanned.kernel.requires = [.ran 5] := by decide +kernel

/-- A return exits the search with a pair. The exhausted loop raises. -/
def findPair (x n : Nat) : May (Nat × Nat) := kernel_do
  let mut a := x
  let mut hit := n
  for i in [0:n] do
    a := wadd a 3
    if a < 10 then
      hit := i
      break
  if hit == n then throw [9]
  return (hit, a)

def searchPair (x n : Nat) : May (List Nat) := kernel_do
  if n > 100 then throw [8]
  let (i, a) ← findPair x n
  return [i, a]

plain_kernel searchPair
/-- info: 'Tarn.ReadTest.searchPair.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms searchPair.outcome

def requireSmall (x : Nat) : May Unit := kernel_do
  if x ≥ 100 then throw [7]
  if x = 0 then return ()

def unitResult (x : Nat) : May (List Nat) := kernel_do
  requireSmall x
  return [x]

plain_kernel unitResult
/-- info: 'Tarn.ReadTest.unitResult.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unitResult.outcome

/-- Includes reversed and empty intervals, and a second, constant range. -/
def windowSum (lo hi : Nat) : May (List Nat) := kernel_do
  let mut a := 0
  for i in [lo:hi] do
    a := wadd a i
  for j in [4:11] do
    a := wadd a j
  return [a]

plain_kernel windowSum
/-- info: 'Tarn.ReadTest.windowSum.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms windowSum.outcome

def smallerOf (x y : Nat) := if x < y then x else y

def boundedSum (x y : Nat) : May (List Nat) := kernel_do
  if x ≥ 15 then throw [1]
  let z := Id.run kernel_do
    let mut n := 0
    for _ in [0:x] do
      n := wadd n (smallerOf x y)
    return n
  return [z, if x ≤ y then y else x]

plain_kernel boundedSum
/-- info: 'Tarn.ReadTest.boundedSum.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms boundedSum.outcome

def checkChoice (x : Nat) : May Nat := kernel_do
  if !(decide (x < 8 ∧ x ≠ 0)) then throw []
  return x

def accepted (x : Nat) : May (List Nat) := kernel_do
  let v ← checkChoice x
  return [v]

plain_kernel accepted
/-- info: 'Tarn.ReadTest.accepted.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms accepted.outcome

def runtimeTable (x i : Nat) : May (List Nat) := kernel_do
  let a := #[x, wadd x 3, 4]
  return [a[i]!, a.size]

plain_kernel runtimeTable
/-- info: 'Tarn.ReadTest.runtimeTable.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runtimeTable.outcome

def cleared (n : Nat) : Array Nat := Array.replicate n 0

def updateZero (x i : Nat) : May (List Nat) := kernel_do
  let a := (cleared 5).set! i x
  return [a[i]!]

plain_kernel updateZero
/-- info: 'Tarn.ReadTest.updateZero.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms updateZero.outcome

def prefixed (cd : Call) (x y : Nat) : May (List Nat) := kernel_do
  return [keccakBytes cd (wordBytes x ++ lowBytes 6 y)]

plain_kernel prefixed
/-- info: 'Tarn.ReadTest.prefixed.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prefixed.outcome

def roll (a times : Nat) : Nat := Id.run kernel_do
  let mut v := a
  for _ in [1:times] do v := wadd v v
  return v

def firstMatch (x n : Nat) : May Nat := kernel_do
  let mut hit := 0
  for i in [0:n] do
    if i ≠ 0 then
      if roll i 8 ≥ x then
        if roll x n = i then
          hit := i
          break
  return hit

def searchWord (x n : Nat) : May (List Nat) := kernel_do
  let w ← firstMatch x n
  return [w]

plain_kernel searchWord
/-- info: 'Tarn.ReadTest.searchWord.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms searchWord.outcome

def sizes (n : Nat) : May (List Nat) := kernel_do
  let a := Array.replicate (wand n 63) 0
  let m := min (wsub a.size 1) (wand n 31)
  let mut b := Array.replicate a.size 0
  for i in [0:m] do b := b.set! i i
  return [b.size, b[0]!]

plain_kernel sizes
/-- info: 'Tarn.ReadTest.sizes.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sizes.outcome

def countedSize (n : Nat) : May (List Nat) := kernel_do
  let mut count := 0
  for i in [0:wand n 31] do
    if i < 6 then count := wadd count 1
  let a := Array.replicate count 0
  return [a.size]

plain_kernel countedSize
/-- info: 'Tarn.ReadTest.countedSize.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms countedSize.outcome

def halves (n : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate (wand n 31) 0
  let mut size := a.size
  for _ in [0:3] do
    size := wshr 1 size
    for j in [0:size] do a := a.set! j size
  return [a[0]!]

plain_kernel halves
/-- info: 'Tarn.ReadTest.halves.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halves.outcome

def blocks (cd : Call) (x o n : Nat) : May (List Nat) := kernel_do
  let bytes := dataBytes cd o n
  return [keccakBytes cd bytes, keccakBytes cd (bytesAt cd.data o 48),
    keccakBytes cd (wordBytes x ++ dataBytes cd o n)]

plain_kernel blocks
/-- info: 'Tarn.ReadTest.blocks.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms blocks.outcome

-- A captured length crosses two turn frames. The unbounded accumulator
-- is deliberately stored alongside the bounded length.
def capturedLength (n x : Nat) : May (List Nat) := kernel_do
  let a := Array.replicate (wand 31 n) x
  let width := a.size
  let mut size := width
  let mut acc := a[0]!
  for _ in [0:4] do
    size := wshr 1 size
    for _ in [0:2] do
      for i in [0:width] do acc := wadd acc a[i]!
  let b := Array.replicate size 0
  return [acc,b.size]

plain_kernel capturedLength
/-- info: 'Tarn.ReadTest.capturedLength.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms capturedLength.outcome

def backwards (x y n : Nat) : May (List Nat) := kernel_do
  let a := #[x,y]
  let p := roll a[0]! n
  let q := roll a[1]! n
  return [wsub q p, p]

plain_kernel backwards
/-- info: 'Tarn.ReadTest.backwards.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms backwards.outcome

def rounds (a : Array Nat) (x : Nat) : Nat := Id.run kernel_do
  let mut s := x
  for i in [0:255] do
    s := wmulmod (wadd a[wand 1 i]! s) s 65537
  return s

def pipeline (x y : Nat) : May (List Nat) := kernel_do
  let a := #[x,y]
  let p := rounds a x
  let q := rounds a p
  let r := rounds a q
  return [rounds a r, r, q, p]

plain_kernel pipeline
/-- info: 'Tarn.ReadTest.pipeline.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pipeline.outcome

@[internal] def mixScalar (x y : Nat) := wadd (wmul x x) y

def sharedTurn (x y : Nat) : May (List Nat) := kernel_do
  let a := #[x,y]
  let mut acc := y
  for i in [0:4] do
    acc := mixScalar acc a[wand 1 i]!
  return [acc, a[0]!]

set_option tarn.scalarFrames true in
plain_kernel sharedTurn
example : sharedTurn.fns.map Prod.fst = [[false, false]] := by decide +kernel
/-- info: 'Tarn.ReadTest.sharedTurn.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sharedTurn.outcome

-- A retained scalar call consumes an expression that itself combines
-- two independently bound values. Reducing the list lookup after the
-- bit operation can expand the implementation of Nat.lor.
def sharedPacked (x y : Nat) : May (List Nat) := kernel_do
  let mut a := #[x,y]
  for i in [0:2] do
    let hi := wshl 128 (wmod a[i]! 65537)
    let lo := wmod (wadd y i) 65537
    a := a.set! i (mixScalar y (mixScalar (wor hi lo) x))
  return [a[0]!, a[1]!]

set_option tarn.scalarFrames true in
plain_kernel sharedPacked
/-- info: 'Tarn.ReadTest.sharedPacked.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sharedPacked.outcome

-- A mixed plan keeps the setup call shared and expands the loop site.
def mixedFrame (x y : Nat) : May (List Nat) := kernel_do
  let a := #[x,y]
  let mut acc := mixScalar y x
  for i in [0:4] do
    acc := mixScalar acc a[wand 1 i]!
  return [acc, a[0]!]

section
set_option tarn.scalarFrames true
set_option tarn.inlineFrames "Tarn.ReadTest.mixScalar@1"
plain_kernel mixedFrame
example : mixedFrame.fns.map Prod.fst = [[false, false]] := by decide +kernel
private def hasFrameCall (ns : List Kernel.Node) : Bool :=
  ns.any fun n => match n with | .call .. => true | _ => false
example : hasFrameCall mixedFrame.kernel.nodes = true ∧
    mixedFrame.kernel.bodies.any (fun b => hasFrameCall b.nodes) = false := by decide +kernel
/-- info: 'Tarn.ReadTest.mixedFrame.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixedFrame.outcome
end

section
open Tarn.Prelude

-- The inner return bypasses the outer continuation, including its revert.
def early (x y : Word) : May (List Word) := kernel_do
  let mut r := x
  if x == 0 then
    if y == 0 then return [7]
    r := y + 2
  else r := x + y
  require! r != 9 && ! (r == 0)
  return [r * 2]

plain_kernel early

-- Distinct delayed calls can also end opposite arms.
def twoTails (x y : Word) : May (List Word) := kernel_do
  let add := fun z => (pure [z + 4] : May (List Word))
  let mul := fun z => (pure [z * 2] : May (List Word))
  if x == 0 then
    if y == 0 then return [22]
    add y
  else mul x

plain_kernel twoTails

@[internal] def advance (stop _i acc : Word) : May Word := kernel_do
  if acc == stop then return acc + 10
  return acc + 1

def delegateTurn (stop i acc : Word) := advance stop i acc

def helperBreak (n stop : Word) : May (List Word) := kernel_do
  let mut acc := 0
  for i in [0:n] do
    let done := acc
    acc ← delegateTurn stop i acc
    if done == stop then break
  return [acc]

plain_kernel helperBreak

def localBreak (stop : Word) : May (List Word) := kernel_do
  let step := fun (x : Word) => x + 1
  let mut acc := 0
  for i in [0:5] do
    if i == stop then break
    acc := step acc
  return [acc]

plain_kernel localBreak

def stopNow (_i x : Word) : May Word := pure (x + 1)

def stopImmediately (n : Word) : May (List Word) := kernel_do
  let mut acc := 0
  for i in [0:n] do
    acc ← stopNow i acc
    break
  return [acc]

plain_kernel stopImmediately

def arrayThrow (x y : Word) : May (List Word) := kernel_do
  let mut a := zeros 2
  if x == 0 then
    let t := y + 1
    requireErr! t != 1 && t != 2, 0x12345678
    throw [7]
  else a[0] := y
  a[1] := x
  return [a[0],a[1]]

plain_kernel arrayThrow

def arrayTurnThrow (n stop : Word) : May (List Word) := kernel_do
  let mut a := zeros 1
  for i in [0:n] do
    if i != stop then a[0] := i
    else
      let t := a[0] + 1
      require! t < 5
      throw [9]
  return [a[0]]

plain_kernel arrayTurnThrow

-- Both tests are needed to justify ordinary Nat addition.
def bothBounds (x y : Word) : May (List Word) := kernel_do
  require! (x < 10 && !(y > 7))
  return [HAdd.hAdd x y]

plain_kernel bothBounds

def eitherBound (x y : Word) : May (List Word) := kernel_do
  require! x < 10 || y < 8
  return [HAdd.hAdd x y]

/-- error: the reader cannot read `x + y` in Tarn.ReadTest.eitherBound: no bound says it is the word's operation. A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub` -/
#guard_msgs in
plain_kernel eitherBound

end

private def checkResult (actual expected : May (List Nat)) : Bool :=
  match actual, expected with
  | .ok a, .ok b | .error a, .error b => a == b
  | _, _ => false

#guard checkResult (early 0 0) (.ok [7])
#guard checkResult (early 0 7) (.error [])
#guard checkResult (early 2 3) (.ok [10])
#guard checkResult (twoTails 0 0) (.ok [22])
#guard checkResult (twoTails 0 3) (.ok [7])
#guard checkResult (twoTails 3 0) (.ok [6])
#guard checkResult (helperBreak 0 0) (.ok [0])
#guard checkResult (helperBreak 8 0) (.ok [10])
#guard checkResult (helperBreak 8 2) (.ok [12])
#guard checkResult (helperBreak 2 2) (.ok [2])
#guard checkResult (localBreak 2) (.ok [2])
#guard checkResult (localBreak 6) (.ok [5])
#guard checkResult (stopImmediately 0) (.ok [0])
#guard checkResult (stopImmediately 5) (.ok [1])
#guard checkResult (arrayThrow 0 1) (.error [18,52,86,120])
#guard checkResult (arrayThrow 0 2) (.error [7])
#guard checkResult (arrayThrow 1 2) (.ok [2,1])
#guard checkResult (arrayTurnThrow 6 5) (.error [])
#guard checkResult (arrayTurnThrow 6 2) (.error [9])
#guard checkResult (arrayTurnThrow 6 6) (.ok [5])
#guard checkResult (bothBounds 9 7) (.ok [16])
#guard checkResult (bothBounds 9 8) (.error [])
#guard checkResult (bothBounds 10 7) (.error [])

open Lean in
run_cmd do
  for n in [``Read.pureStepIf, ``early.outcome, ``twoTails.outcome, ``helperBreak.outcome,
            ``localBreak.outcome, ``stopImmediately.outcome, ``arrayThrow.outcome,
            ``arrayTurnThrow.outcome, ``bothBounds.outcome] do
    for dep in ← collectAxioms n do
      unless dep == ``propext || dep == ``Quot.sound do throwError "{n} depends on {dep}"

set_option tarn.provenance true

def unsupportedSum (x : Nat) := x + 1
def viaSum (x : Nat) := unsupportedSum x
def delayedSum (x : Nat) : May (List Nat) := kernel_do return [viaSum x]

-- Test the actual exception reference, both immediately and when
-- Ap.checked discovers an unbounded operation after unfolding has finished.
open Lean Elab Command in
run_cmd do
  let some range ← findDeclarationRanges? ``unsupportedSum | throwError "missing range"
  for entry in [``viaSum, ``delayedSum] do
    try
      if entry == ``delayedSum then Read.declareArr entry
      else discard <| liftTermElabM (Read.readFunction entry)
      throwError "accepted unbounded arithmetic"
    catch e =>
      let .error ref msg := e | throw e
      let text ← msg.toString
      unless ref.getPos? == some ((← getFileMap).ofPosition range.selectionRange.pos) &&
          text.contains "viaSum → Tarn.ReadTest.unsupportedSum" &&
          text.contains s!"ReadTest.lean:{range.selectionRange.pos.line}:4" do throw e

def differentLengths (x : Nat) : May (List Nat) := kernel_do
  let a := if x = 0 then (Array.replicate 2 0).set! 0 x else (Array.replicate 3 0).set! 2 x
  let b := a.set! 1 55
  return [b.size,b[1]!]

plain_kernel differentLengths

-- A one-sided allocation must keep the other arm when a write follows.
def oneFreshArm (x : Nat) : May (List Nat) := kernel_do
  let a := (Array.replicate 3 0).set! 2 x
  let b := if x = 0 then a else Array.replicate 2 0
  let c := b.set! 1 55
  return [c.size,c[1]!]

plain_kernel oneFreshArm

def readOnlyChoice (x : Nat) : May (List Nat) := kernel_do
  let a := (Array.replicate 3 0).set! 2 x
  let b := (Array.replicate 2 0).set! 0 x
  let c := if x = 0 then a else b
  return [c.size,c[0]!,c[2]!]

plain_kernel readOnlyChoice
example : readOnlyChoice.kernel.nodes.any (fun n => n matches .aite ..) = true := by decide +kernel

open Lean in
run_cmd do
  for n in [``Read.arrayIf, ``differentLengths.outcome, ``oneFreshArm.outcome, ``readOnlyChoice.outcome] do
    for dep in ← collectAxioms n do
      unless dep == ``propext || dep == ``Quot.sound do throwError "{n} depends on {dep}"

end Tarn.ReadTest

-- As in a client project, exposeHelpers unfolds definitions outside Tarn.
namespace PlacementTest
open Tarn Tarn.ReadTest

-- The same leaf stays shared in the entry but is concrete inside a
-- kept array frame. Its equation must still link to the source table.
@[internal] def readMix (a : Array Nat) (x : Nat) := mixScalar x a[0]!

def placed (x y : Nat) : May (List Nat) := kernel_do
  let a := #[x,y]
  return [mixScalar y x, readMix a x]

section
set_option tarn.scalarFrames true
set_option tarn.inlineFrames "Tarn.ReadTest.mixScalar@PlacementTest.readMix"
plain_kernel placed
example : placed.fns.length = 2 ∧ hasFrameCall placed.kernel.nodes = true ∧
    placed.kernel.bodies.any (fun b => hasFrameCall b.nodes) = false := by decide +kernel
/-- info: 'PlacementTest.placed.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms placed.outcome
end

-- A closed frame used to try reflexivity on the Option match.
def power (cd : Call) : May (List Nat) := kernel_do
  match modexpWord cd (cd 0) 1 37 with
  | none => throw [42]
  | some w => return [w]

set_option tarn.scalarFrames true in
plain_kernel power

section
set_option tarn.scalarFrames true
open Tarn.Surface

@[internal] def loopMix (a : Array Nat) (x : Nat) : May Nat := kernel_do
  let mut acc := x
  for i in [0:4] do
    acc := mixScalar acc a[wand i 1]!
  return acc

def placedLoop (x y : Nat) : May (List Nat) := kernel_do
  return [mixScalar y x, ← loopMix #[x,y] x]

set_option tarn.inlineFrames "Tarn.ReadTest.mixScalar@PlacementTest.loopMix" in
plain_kernel placedLoop
example : placedLoop.fns.length = 2 ∧ hasFrameCall placedLoop.kernel.nodes = true ∧
    placedLoop.kernel.bodies.any (fun b => hasFrameCall b.nodes) = false := by decide +kernel

@[internal] def leftArm (x : Nat) : May Nat := kernel_do
  return wadd x 1

@[internal] def rightArm (x : Nat) : May Nat := kernel_do
  return wmul x 2

-- A word-only May entry also supports explicit helper placement.
def calledWord (x : Nat) : May (List Nat) := kernel_do
  return [← leftArm x]

plain_kernel calledWord called
plain_kernel calledWord placing leftArm
example : calledWord.rawFns.length = 1 ∧ calledWord.placing.leftArm.rawFns.length = 0 := by decide +kernel
example (cd : Call) : calledWord.placing.leftArm.kernel.outcome cd =
    Outcome.of (calledWord (cd 4)) := calledWord.placing.leftArm.outcome cd

@[internal] def dispatch (x : Nat) : Pure Nat := tarn_do
  if (← Pure.callValue) == 0 then fun _ => leftArm x else fun _ => rightArm x

def routed (x : Nat) : Pure (List Nat) := tarn_do
  return [← dispatch x]

plain_kernel routed
example : routed.fns.length = 3 := by decide +kernel
/-- info: 'PlacementTest.routed.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms routed.outcome
/-- info: 'PlacementTest.placedLoop.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms placedLoop.outcome
end

end PlacementTest

namespace LinkScalingTest
open Tarn Tarn.Prelude
set_option tarn.scalarFrames true
set_option tarn.kernelHeartbeats 30000

@[internal] def innerStage (a : Array Nat) (x : Nat) : May Nat := kernel_do
  require! x < 7
  return a[0]! + x

@[internal] def outerStage (a : Array Nat) (x : Nat) : May Nat := kernel_do
  let y ← innerStage a x
  require! y < 9
  return y + x

def staged (x : Nat) : May (List Nat) := kernel_do
  let a := #[x, x]
  let z ← outerStage a x
  return [z + 1]

plain_kernel staged
/-- info: 'LinkScalingTest.staged.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms staged.outcome

def bigP : Nat := 7 * 2^120 + 1
def wide (x : Nat) : May (List Nat) := kernel_do
  let a := if x = 0 then #[x + bigP, x]
           else if x = 1 then #[x, x + 2]
           else if x = 2 then #[x + 3, x]
           else if x = 3 then #[x + 4, x]
           else #[x + 5, x]
  return [a[0]!, a[1]!]

plain_kernel wide
/-- info: 'LinkScalingTest.wide.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wide.outcome

-- A retained callee changes the interpreter's continuation. Each
-- nested array choice must link beneath the caller's bind.
@[internal] def pickWide (x : Nat) : May Nat := kernel_do
  let a := if x = 0 then #[x, x + 28]
           else if x = 1 then #[x + 1, x]
           else if x = 2 then #[x, x * 28]
           else if x = 3 then #[x + 28, x]
           else #[x + bigP, x]
  return wxor a[0]! a[1]!

def viaFrame (x : Nat) : May (List Nat) := kernel_do
  require! x < 10
  let y ← pickWide x
  return [y + 1]

plain_kernel viaFrame
/-- info: 'LinkScalingTest.viaFrame.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms viaFrame.outcome

-- Array loads now have a word bound. Check the diagnostics separately
-- on bodies that actually lack a bound for the length or count.
#guard (Tarn.Read.explainApFailure [] (.arr 1 (.anew (.var 0) (.num 0)) (.ret []))).contains
  "[tarn-site entry anew 0] anew length (variable #0) is not known below 2^256"
#guard (Tarn.Read.explainApFailure [] (.loop (.var 0) [] [] [] true [] (.ret []) 1 (.ret []))).contains
  "[tarn-site entry loop 0] for loop (variable #0) needs a count below 2^256"

-- This callback is big enough to qualify for outlining by size.
def endpoint (f : Nat → Nat) (x : Nat) : Nat :=
  f (x + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16 + 17)
def dispatch (x : Nat) := endpoint (fun y => y + x) x

/-- info: auto frames: leaving LinkScalingTest.endpoint inline (unsupported frame signature) -/
#guard_msgs in
run_cmd Tarn.Read.discoverFrames ``dispatch
plain_kernel dispatch
end LinkScalingTest

-- With closed frames the first bind in a fallible stage can refer to a
-- retained helper. Its body stays abstract while the entry is checked.
namespace ClosedStageTest
open Tarn Tarn.Prelude
set_option tarn.scalarFrames true
set_option tarn.kernelHeartbeats 30000

@[internal] def prepare (a : Array Nat) (x : Nat) : May (Array Nat) := kernel_do
  return a.set! 0 (x + 1)

@[internal] def checkedStage (a : Array Nat) (x : Nat) : May (Array Nat) := kernel_do
  let b ← prepare a x
  require! b[0]! < 8
  return b

def entry (x : Nat) : May (List Nat) := kernel_do
  require! x < 10
  let b ← checkedStage #[x, x] x
  return [b[0]!]

plain_kernel entry
/-- info: 'ClosedStageTest.entry.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms entry.outcome

-- A retained call inside a branch has a genuine success continuation.
@[internal] def branch (a : Array Nat) (x : Nat) : May Nat := kernel_do
  if x = 0 then return x
  let b ← prepare a x
  require! b[0]! < 8
  return b[0]! + x

def viaBranch (x : Nat) : May (List Nat) := kernel_do
  return [← branch #[x] x]

plain_kernel viaBranch
example : viaBranch.fns.length = 2 := by decide +kernel
/-- info: 'ClosedStageTest.viaBranch.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms viaBranch.outcome

-- Exercise the simplified Except.bind form directly. The inner identity
-- needs bindPure, so reflexivity cannot prove the outer equation.
open Lean Elab Tactic in
example (x : Nat) (f g : Nat → May Nat) :
    (if x = 0 then Except.ok x else Except.bind (f x) (fun y => Except.bind (g y) Except.ok)) =
    (if x = 0 then Except.ok x else Except.bind (f x) g) := by
  run_tac
    let goal ← getMainGoal
    let some (_, lhs, rhs) := (← goal.getType).eq? | failure
    goal.assign (← Tarn.Read.linkPure lhs rhs)
end ClosedStageTest

-- After splitting an Option loop state, only the interpreter still tests
-- its tag. The next source test must match the inner branch before the bind.
open Lean Elab Tactic in
example (x : Nat) (k : Nat → Tarn.May Nat) :
    (if (some x).isSome.toNat = 0 then Except.error [1]
     else if x = 0 then (pure x >>= k) else Except.error [2]) =
    (if x = 0 then (pure x >>= k) else Except.error [2]) := by
  run_tac
    let goal ← getMainGoal
    let some (_, lhs, rhs) := (← goal.getType).eq? | failure
    goal.assign (← Tarn.Read.linkPure lhs rhs)

-- A guard ends before the next call. The array reader can keep the
-- fallible frame there, while the scalar reader must inline its checks.
namespace AfterGuardTest
open Tarn Tarn.Read

@[internal] def checked (x : Nat) : May Nat := kernel_do
  if x = 0 then throw [1]
  return wadd x 1

def entry (x : Nat) : May (List Nat) := kernel_do
  if x = 3 then throw [2]
  let y ← checked x
  return [y]

#guard (frame_names% entry) == "AfterGuardTest.checked"
plain_kernel entry
end AfterGuardTest

namespace Tarn.ReadTest
set_option tarn.provenance false

def oversizedLiteral : Nat :=
  115792089237316195423570985008687907853269984665640564039457584007913129639936

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639936: a word is below 2^256 -/
#guard_msgs in
plain_kernel oversizedLiteral

def runtimePow (x : Nat) : Nat := x ^ 2

/-- error: the reader cannot compile Nat.pow on runtime values. Use wexp for wrapping exponentiation -/
#guard_msgs in
plain_kernel runtimePow

def laneZero (cd : Call) : May (List Nat) := kernel_do
  return [← Precompiles.sliceLimb cd .identity 4 256 0]

/-- error: precompile output lane 0 is outside the supported range 1 to 8 -/
#guard_msgs in
plain_kernel laneZero

def laneNine (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  return [← Precompiles.limb cd .identity #[x] 9]

/-- error: precompile output lane 9 is outside the supported range 1 to 8 -/
#guard_msgs in
plain_kernel laneNine

def laneEight (cd : Call) : May (List Nat) := kernel_do
  return [← Precompiles.sliceLimb cd .identity 4 256 8]

plain_kernel laneEight

example (cd : Call) (a : Nat) (high : a ≥ 2^160) :
    execI cd [] .staticcall 1 ⟨0,[W-1,a,0,0,0,32],fun _ => 0⟩ = .fail := by
  simp [execI, high]

example : decode [0x61, 255, 256] = none := rfl
example : decode [0x61, 255, 255] = some (.push 65535, 3) := rfl

end Tarn.ReadTest

namespace Tarn.ReadTest
set_option maxRecDepth 4096
private def input (args : List Nat) : Call :=
  let bytes := selectorBytes 0x8a50fecb ++ args.flatMap wordBytes
  ⟨fun i => bytes.getD i 0, bytes.length, 0, { hash := fun _ => 0 }⟩

def standalone (owner : Address) (x : Fp 97) := (owner, x)
plain_kernel standalone

example : standalone.asWords (input [2^160 - 1,96]) = .ok [2^160 - 1,96] := rfl
example : standalone.asWords (input [2^160,96]) = .error [] := rfl
example : standalone.asWords (input [0,97]) = .error [] := rfl

def unusedPair (_ : Address × Fp 97) : May Nat := pure 1
plain_kernel unusedPair

example : unusedPair.asWords (input [0,0]) = .ok [1] := rfl
example : unusedPair.asWords (input [0,97]) = .error [] := rfl
example : unusedPair.asWords (input [2^160,0]) = .error [] := rfl
example : (Fp.ofWord 99 : Fp 97).val = 2 := rfl

/-- error: Nat parameters only support uint256 or bytes32. Use Address for address, Bool for bool, or a typed decoder for address -/
#guard_msgs in
@[external "dirty(address)(uint256)"] def dirty (x : Nat) := x

/-- error: Nat parameters only support uint256 or bytes32. Use Address for address, Bool for bool, or a typed decoder for bool -/
#guard_msgs in
@[external "flag(bool)(uint256)"] def flag (x : Nat) := x

/-- error: Nat parameters only support uint256 or bytes32. Use Address for address, Bool for bool, or a typed decoder for uint248 -/
#guard_msgs in
@[external "small(uint248)(uint256)"] def small (x : Nat) := x

/-- error: Use IntN 256 for int256 to preserve signed arithmetic -/
#guard_msgs in
@[external "signed(int256)(uint256)"] def signed (x : Nat) := x

/-- error: Nat parameters only support uint256 or bytes32. Use Address for address, Bool for bool, or a typed decoder for bytes31 -/
#guard_msgs in
@[external "fixedBytes(bytes31)(uint256)"] def fixedBytes (x : Nat) := x

/-- error: an ABI bool result requires a Lean Bool -/
#guard_msgs in
example : May (List Nat) := abi_words% "bad()(bool)" (2 : Nat)

example : (abi_words% "ok()(bool)" true) = .ok [1] := rfl
example : (abi_words% "ok()(bool)" false) = .ok [0] := rfl

@[external "combine(uint256,uint256)(uint256)"]
def combine (x y : Fp 97) : May (Fp 97) := pure (x * y + x - y)

@[external "raw(bytes32,uint256)(uint256)"]
def raw (x y : Nat) := wadd x y

run_cmd do discard <| Prelude.exportContract `Tarn.ReadTest.router
example : router.entry (input [2,5]) = .ok [7] := rfl
example : router.entry (input [97,5]) = .error [] := rfl
example : router.entry (input [2,99]) = .error [] := rfl
plain_kernel router.entry

end Tarn.ReadTest

namespace Tarn.ReadTest
-- Check bool results nested in static tuples too.
/-- error: an ABI bool result requires a Lean Bool -/
#guard_msgs in
example : May (List Nat) := abi_words% "bad()((uint256,bool))" ((1,2) : Nat × Nat)

def literalPow (x : Nat) : Nat := wadd x (2^160)
plain_kernel literalPow

def addressOutcome (a : Address) : Outcome := .returns [a.val]
plain_kernel addressOutcome

set_option maxRecDepth 4096 in
example : addressOutcome.asWords (input [2^160]) = .reverts [] := rfl

open Lean in
run_cmd do
  for n in [``standalone.outcome, ``unusedPair.outcome, ``router.entry.outcome, ``laneEight.outcome,
            ``Read.preWordAt_eq, ``Surface.checkedG2.outcome, ``Surface.variablePair.outcome] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"
end Tarn.ReadTest
