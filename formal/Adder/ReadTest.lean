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

end Adder.ReadTest
