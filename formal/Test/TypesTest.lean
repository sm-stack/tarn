import Tarn.Prelude
open scoped Tarn.Surface.Unchecked
namespace Tarn.TypesTest
open Tarn.Surface

def readAt (xs : CallArray U256) (i : Nat) : View U256 := tarn_do
  let x ← xs.get i
  return x

example (xs : CallArray U256) (i : Nat) (cd : Call) (h : i < xs.len) :
    readAt xs i cd = .ok (Word256.read cd (wadd xs.off (wmul 32 i))) := by
  simp only [readAt, Core.seq, Core.ret, CallArray.get, h, ↓reduceIte]
  rfl

example (xs : CallArray U256) (cd : Call) :
    readAt xs xs.len cd = .error (panicPayload 0x32) := by
  simp only [readAt, Core.seq, Core.ret, CallArray.get, Nat.lt_irrefl, ↓reduceIte]
  rfl

def pairSingle (x y : U256) : May (U256 × U256) := kernel_do return (x + y, y - x)
plain_kernel pairSingle

def isLess (x y : U256) : May Bool := kernel_do return decide (x < y)
plain_kernel isLess

def isLe (x y : U256) : May Bool := kernel_do return decide (x ≤ y)
plain_kernel isLe

def isAddr (x y : Address) : May Bool := kernel_do return x == y
plain_kernel isAddr

def testWord (x y : U256) : May U256 := kernel_do
  if x ≤ y then throw []
  return (((x ||| y) &&& (x ^^^ y)) <<< 7) >>> 1
plain_kernel testWord

def optionTest (x : Nat) : Nat :=
  let v := if x < 3 then some (wadd x 2) else none
  match v with
  | some y => y
  | none => 0
plain_kernel optionTest

inductive Color | red | green | blue
def color (x : Nat) := if x = 0 then Color.red else if x = 1 then Color.green else Color.blue
def colorTest (x : Nat) : Nat :=
  match color x with
  | .red => 7
  | .green => 9
  | .blue => 12
plain_kernel colorTest

def colorCase (x : Nat) : Nat := Color.casesOn (motive := fun _ => Nat) (color x) 9 10 11
plain_kernel colorCase

-- Consuming a constructor choice should cost exactly the direct branches.
def optionDirect (x : Nat) : Nat := if x < 3 then wadd x 2 else 0
plain_kernel optionDirect
example : optionTest.kernel = optionDirect.kernel := rfl

def colorDirect (x : Nat) : Nat := if x = 0 then 7 else if x = 1 then 9 else 12
plain_kernel colorDirect
example : colorTest.kernel = colorDirect.kernel := rfl

inductive Payload
| empty
| one (x : U256)
| two (x y : U256)

def tagSingle (x : U256) : May Payload := kernel_do
  return if x < 2 then .empty else if x < 4 then .one x else .two x (x + 1)
plain_kernel tagSingle

def optSingle (x : U256) : May (Option U256) := kernel_do
  if x < 5 then return some x
  return none
plain_kernel optSingle

example : ((0 : U256) - 1).val = 2^256 - 1 := by decide +kernel
example : ((0xffff : U256) / 0).val = 0 := rfl
example : ((5 : Bytes32) % 0).val = 0 := rfl
example : ((1 : U256) <<< 256).val = 0 := rfl
example : ((2 : Fp 97) - 5).val = 94 := rfl
example : ((96 : Fp 97) * 96 + 96).val = 0 := rfl
example : (Address.ofWord (2^160 + 7)).val = 7 := by decide +kernel
example (_a : Nat) (_b : U256) : True := by
  fail_if_success have _ := _a + _b
  fail_if_success have _ := _b + (0 : Bytes32)
  trivial

def hashPayload [CallCtx] (x : Nat) : May Bytes32 := kernel_do
  let s : Prelude.BytesSlice := ⟨4, wand x 31⟩
  return s.hash
plain_kernel hashPayload

open Lean in
run_cmd do
  for n in [``pairSingle.outcome, ``isLess.outcome, ``isLe.outcome, ``isAddr.outcome,
            ``testWord.outcome, ``optionTest.denote, ``colorTest.denote, ``colorCase.denote,
            ``tagSingle.outcome, ``optSingle.outcome, ``hashPayload.outcome] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"

end Tarn.TypesTest
