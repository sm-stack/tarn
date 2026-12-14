import Adder.Prelude
import Adder.PreludeSpans

namespace Adder.PreludeTest

example : wclz 0 = 256 := by decide +kernel
example : wclz 1 = 255 := by decide +kernel
example : wclz (2^255) = 0 := by decide +kernel
example : wclz (W-1) = 0 := by decide +kernel
example : wclz W = 256 := by decide +kernel
example : wclz (W+2) = 254 := by decide +kernel

-- Keccak domain padding shares a byte at 135 and adds a block at 136.
#guard ABI.keccak256 (List.replicate 135 0) ==
  0x29e3704feeca7fb9ba229f0fa04d9b36449cf3ad6e1d85d9cfff3a10df9abc3e
#guard ABI.keccak256 (List.replicate 136 0) ==
  0x3a5912a7c5faa06ee4fe906253e339467a9ce87d533c65be3c15cb231cdb25f9
#guard (ABI.route "add(uint256 a, uint256 b)(uint256)").toOption == some (0x771602f7, 2, #[])
#guard (ABI.route "f(uint256[2],bytes,bytes32[])").toOption.map Prod.snd == some (4, #[2,3])

-- The actual word flags emitted by require!, starting with no bound.
example : (learnB (.eq (.op2 .lt (.var 0) (.num 8)) (.num 0)) .nil 1).get 0 =
    some 7 := by decide +kernel
example : (learnB (.eq (.op1 .iszero (.op2 .lt (.num 8) (.var 0))) (.num 0)) .nil 1).get 0 =
    some 8 := by decide +kernel
example : (learnB (.eq (.op2 .lt (.var 0) (.num 8)) (.num 1)) .nil 1).get 0 =
    none := by decide +kernel
example : hi2 .or (some W) (some 1) = none := rfl
example : hi2 .xor none (some 1) = none := rfl
example : hi2 .mod none (some 7) = some 7 := rfl
example : hi2 .byte none none = some 255 := rfl
example : hi2 .slt none none = some 1 := rfl
example : hi1 .not = some (W - 1) := rfl

-- Only one of two word results fits. Neither a call nor a join may
-- transfer that fact to its sibling, or from only one branch.
private def pairBody (first : E) : Ap := .ret [.w first, .w (.num W)]
private def allocate (i : Nat) : Ap :=
  .arr 2 (.anew (.var i) (.num 0)) (.ret [.w (.num 0)])
private def viaCall (i : Nat) := Ap.checked [([], pairBody (.num 2))]
  (.call 0 [] [false, false] 0 (allocate i))
private def viaJoin (other : Nat) (i : Nat) := Ap.checked []
  (.join (.lt (.arg 0) (.num 1)) (pairBody (.num 2)) (pairBody (.num other))
    [false, false] 0 (allocate i))
example : viaCall 0 = true := by decide +kernel
example : viaCall 1 = false := by decide +kernel
example : viaJoin 3 0 = true := by decide +kernel
example : viaJoin 3 1 = false := by decide +kernel
example : viaJoin W 0 = false := by decide +kernel

-- A loop with a requirement is legal at the top, but not under a join.
private def checkingLoop : Ap :=
  .loop (.num 2) [false] [.w (.num 0)] [] false []
    (.req false (.eq (.var 0) (.num 1)) [] (.ret [.w (.num 0), .w (.var 0)]))
    0 (.ret [.w (.var 0)])
private def branchedLoop : Ap :=
  .join (.lt (.arg 0) (.num 1)) checkingLoop (.ret [.w (.num 0)])
    [false] 0 (.ret [.w (.var 0)])
#guard Ap.checked [] checkingLoop
#guard !(Ap.checked [] branchedLoop)
#guard (Read.explainApFailure [] branchedLoop).contains "move the loop outside the branch"

open Adder.Prelude

error! BadLength()
example : BadLength = 0x5aed9cff := rfl
example (a : List Nat) (i : Nat) (h : LT.lt i a.length) : a[i] = a[i]'h := rfl
example (a : ByteArray) (i : Nat) (h : LT.lt i a.size) : a[i] = a[i]'h := rfl
example (a : Array Nat) (i : Nat) : a[i] = a[i]! := rfl
example (i : Nat) : (zeros 3)[i] = (zeros 3)[i]! := rfl

def update (cd : Call) : May (List Word) := do
  let n := arg0 cd
  require! n < 4096
  let mut a := zeros n
  a[0] := 3
  return [a.size]

plain_kernel update

def operators (x y : Word) : List Word :=
  [x != y, x <= y, x > y, x >= y, x / y, x % y,
   if x != y then 1 else 0, if x <= y then 1 else 0,
   if x > y then 1 else 0, if x >= y then 1 else 0]

plain_kernel operators

example : operators 5 2 = [1,0,1,1,2,1,1,0,1,1] := by decide +kernel
example : operators 0 0 = [0,1,0,1,0,0,0,1,0,1] := by decide +kernel

def decode (cd : Call) : May (List Word) := do
  let (off, n) ← abiBytes cd 0
  require! n <= 256
  return [keccakBytes cd (calldataSlice cd off n)]

def routed (cd : Call) : May (List Word) :=
  dispatchMay! cd [
    ("digest(bytes,bytes32)(bytes32)", decode cd),
    ("add(uint256,uint256)(uint256)", (do return [arg0 cd + arg1 cd]))]

plain_kernel routed

/-- info: 'Adder.PreludeTest.routed.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms routed.outcome

def flags (x y : U256) : List Word :=
  [x + y * x - 1, x < y, x == y, x &&& y, x ||| y, x ^^^ y, x <<< 1, y >>> 2]

plain_kernel flags

example : flags 2 5 = [11, 1, 0, 0, 7, 7, 4, 1] := by decide +kernel
example : (0 - 1) = Nat.sub (2 ^ 256) 1 := by decide +kernel

def scan (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x11223344 2
  let n := arg0 cd
  if n ≥ 8 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    let x := arg1 cd
    a := a.set! i (x * 2 + (x &&& 1))
  return [a[0]!]

plain_kernel scan

def digest (cd : Call) : May (List Word) := do
  return [keccakBytes cd (calldataSlice cd 4 (arg0 cd &&& 31))]

plain_kernel digest

def router (cd : Call) : Outcome :=
  dispatch! cd [
    (0x771602f7, 2, [arg0 cd + arg1 cd]),
    (0xc8a4ac9c, 2, [arg0 cd * arg1 cd])]

plain_kernel router

def testEarly (cd : Call) : May (List Word) := do
  let n := arg0 cd
  if n == 0 then return [7]
  return [n + 2]

plain_kernel testEarly

def testFill (cd : Call) : May (List Word) := do
  let n := arg0 cd
  require! n < 8
  let a := Array.fill n 5
  if n == 0 then return [7]
  return [a[1]!]

plain_kernel testFill

/-- info: 'Adder.PreludeTest.scan.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan.outcome

structure Pair where
  x : Word
  y : Nat

def checkedPair (p : Pair) : May Pair := do
  require! p.x < 10
  return {p with x := p.x + p.y}

plain_kernel checkedPair

@[plain_fn] def small (x : Word) : May Word := do
  require! x < 5
  return x

def withRecord (cd : Call) : May (List Word) := do
  let mut s : Pair := ⟨0, 1⟩
  for i in [1:arg0 cd] do
    let x ← small i
    s := { x := s.x + x, y := s.y + 1 }
  return [s.x, s.y]

def withTuple (cd : Call) : May (List Word) := do
  let mut s := (0, 1)
  for i in [1:arg0 cd] do
    let x ← small i
    s := (s.1 + x, s.2 + 1)
  return [s.1, s.2]

plain_kernel withRecord
plain_kernel withTuple

-- No record allocation or projection survives in the compiled program.
example : withRecord.raw = withTuple.raw := rfl

/-- info: 'Adder.PreludeTest.withRecord.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms withRecord.outcome

end Adder.PreludeTest

-- Importing the Prelude alone must preserve Nat subtraction.
example : (0 : Nat) - 1 = 0 := rfl
