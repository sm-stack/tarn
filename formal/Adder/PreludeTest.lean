import Adder.Prelude
import Adder.PreludeSpans

namespace Adder.PreludeTest
-- Keccak domain padding shares a byte at 135 and adds a block at 136.
#guard ABI.keccak256 (List.replicate 135 0) ==
  0x29e3704feeca7fb9ba229f0fa04d9b36449cf3ad6e1d85d9cfff3a10df9abc3e
#guard ABI.keccak256 (List.replicate 136 0) ==
  0x3a5912a7c5faa06ee4fe906253e339467a9ce87d533c65be3c15cb231cdb25f9
#guard (ABI.route "add(uint256 a, uint256 b)(uint256)").toOption == some (0x771602f7, 2, #[])
#guard (ABI.route "f(uint256[2],bytes,bytes32[])").toOption.map Prod.snd == some (4, #[2,3])

open Adder.Prelude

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
