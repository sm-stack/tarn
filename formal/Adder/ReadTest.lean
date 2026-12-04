/-
Tests of `Read.lean`: what the reader makes of a function, and what it
refuses. What it reads wrongly Lean's kernel refuses for it, in `f.link`;
these are the cases where it must say so itself, and say why.
-/
import Adder.Read

namespace Adder.ReadTest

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

example : (compile golden.kernel).modulus = gold := rfl

/-- What is known as the function is read is computed with its modulus: -7. -/
example : golden.expr =
    .let_ (.fadd true true (.arg 4) (.arg 36)) (.ret [.fmul false true (.var 0) (.num (gold - 7))]) := rfl

/-- A function with no field arithmetic has the modulus a kernel has by default. -/
example : (compile edge.kernel).modulus = P := rfl

/-- p in one operation and another modulus in the next. -/
def twoModuli (x y : Nat) : Nat := Mod.add gold (fadd x y) y

/-- error: the reader cannot read a function with two moduli, 18446744069414584321 and 21888242871839275222246405745257275088548364400416034343698204186575808495617: a kernel has one, and `waddmod` and `wmulmod` take any -/
#guard_msgs in
plain_kernel twoModuli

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

example : (compile goldenLoop.kernel).modulus = gold := rfl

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

def bigField (x : Nat) : Nat := fadd x (2 ^ 256)

/-- error: the reader cannot read the number 115792089237316195423570985008687907853269984665640564039457584007913129639936: a word is below 2^256 -/
#guard_msgs in
plain_kernel bigField

/-! ### Refused: what depends on a number not known as the function is read -/

def natAdd (x y : Nat) : Nat := wmul (x + y) 3

/-- error: the reader cannot read Nat.add _ _: it recurses on what is not known -/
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

/-- error: the reader cannot read Adder.ReadTest.notNumber: its parameter _b is not a number -/
#guard_msgs in
plain_kernel notNumber

def pair (x : Nat) : Nat × Nat := (x, x)

/-- error: the reader cannot read Adder.ReadTest.pair: it returns neither a number, a list of numbers nor an Outcome -/
#guard_msgs in
plain_kernel pair

def always (_x : Nat) : Outcome := .reverts [1]

/-- error: the reader cannot read Outcome.reverts [1]: a function that returns an Outcome ends in `.returns` -/
#guard_msgs in
plain_kernel always

/-! ### Loops, read -/

def table : List Nat := [3, 5, 7]

/-- A state of two written as a pair, a field element from before the loop
    in both the start and the step, and an argument in the step: the two
    from outside are what the kernel carries, after the state. -/
def carries (a b n : Nat) : List Nat :=
  let s := fadd a b
  let (x, y) := iterate n (s, 1) fun _ (u, v) => (fmul u s, fadd v (fneg b))
  [x, y]

plain_kernel carries

example : carries.expr =
    .let_ (.fadd true true (.arg 4) (.arg 36))
      (.loop (.arg 68) [.var 0, .felt (.num 1)] [.var 0, .arg 36]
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
    .loop (.arg 36) [.felt (.arg 4)] []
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

/-! ### Loops, refused: a state that is not field elements all along

The kernel keeps the state as residues. With no turn `iterate` returns the
start as it is, so a start that is a word is not what the kernel returns. -/

def wordStart (x n : Nat) : Nat := iterate n x fun _ acc => fmul acc acc

/-- error: the reader cannot read a loop: it starts from a number that is not field arithmetic; `felt x` is the word `x` read as a field element -/
#guard_msgs in
plain_kernel wordStart

def bigStart (x n : Nat) : Nat := iterate n (2 ^ 255) fun _ acc => fmul acc x

/-- error: the reader cannot read a loop: its state holds the number 57896044618658097711785492504343953926634992332820282019728792003956564819968, which is not below the modulus 21888242871839275222246405745257275088548364400416034343698204186575808495617 -/
#guard_msgs in
plain_kernel bigStart

/-- A choice between field elements is a field element, but no node of
    field arithmetic: the check would not pass it. -/
def chosenStart (x n : Nat) : Nat :=
  let s := choose x (felt x) (felt n)
  iterate n s fun _ acc => fmul acc acc

/-- error: the reader cannot read a loop: it starts from a number that is not field arithmetic; `felt x` is the word `x` read as a field element -/
#guard_msgs in
plain_kernel chosenStart

def wordNext (x n : Nat) : Nat := iterate n (felt x) fun _ acc => wadd acc 1

/-- error: the reader cannot read a loop: a turn leaves a number that is not field arithmetic; `felt x` is the word `x` read as a field element -/
#guard_msgs in
plain_kernel wordNext

def listState (x n : Nat) : List Nat := iterate n [felt x] fun _ s => s

/-- error: the reader cannot read a loop: its state is neither a number nor a tuple of numbers -/
#guard_msgs in
plain_kernel listState

/-! ### Loops, refused: what is from outside, read as more than its residue

The body's `x` is the residue of the word outside. `fmul acc x` is the same
for both; `wlt x 5` is not. -/

def outerWord (x n : Nat) : Nat := iterate n 0 fun _ acc => fadd acc (wlt x 5)

/--
error: the reader cannot read wlt _
  5: the loop's body knows what is from outside by its residue alone, an operand of `fadd`, `fmul`, `fneg` or `felt`
-/
#guard_msgs in
plain_kernel outerWord

def outerNext (x n : Nat) : Nat := iterate n (felt x) fun _ _ => x

/-- error: the reader cannot read a loop: a turn leaves a number that is not field arithmetic; `felt x` is the word `x` read as a field element -/
#guard_msgs in
plain_kernel outerNext

/-! ### Loops, refused: what the kernel's loop is not -/

def countComputed (x n : Nat) : Nat := iterate (wadd n 1) (felt x) fun _ acc => fmul acc acc

/-- error: the reader cannot read a loop: its number of turns is not an argument of the function -/
#guard_msgs in
plain_kernel countComputed

def nested (x n : Nat) : Nat := iterate n (felt x) fun _ acc => iterate n acc fun _ b => fmul b b

/-- error: the reader cannot read a loop: it is inside a loop's body -/
#guard_msgs in
plain_kernel nested

def turnsUsed (x n : Nat) : Nat := iterate n (felt x) fun r acc => fadd acc r

/-- error: the reader cannot read fadd _ _: the turns a loop has left are read only by `entryAt` -/
#guard_msgs in
plain_kernel turnsUsed

def tableByState (x n : Nat) : Nat := iterate n (felt x) fun _ acc => fadd acc (entryAt table acc)

/-- error: the reader cannot read entryAt table _: a table is read by the turns a loop has left -/
#guard_msgs in
plain_kernel tableByState

end Adder.ReadTest
