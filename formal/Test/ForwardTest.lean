import Adder.Prelude

set_option adder.coreOnly true

namespace Adder.ForwardTest
open Adder.Surface
open Adder.Surface.View

/--
@ +3:11...12
error: adder_do: non-linear array alias, use indexing or update the original array
-/
#guard_msgs (positions := true) in
def alias : View Nat := adder_do
  let mut a := Array.replicate 3 (0 : Nat)
  let b := a
  a[0] := 1
  return b[0]

/-- error: adder_do: cannot assign to immutable variable 'n' -/
#guard_msgs in
def immutable (n : Nat) : View Nat := adder_do
  let n := n
  n := 1
  return n

/-- error: adder_do: unsupported statement 'while' -/
#guard_msgs in
def noWhile (n : Nat) : View Nat := adder_do
  while n > 0 do
    break
  return n

/-- error: adder_do: unsupported statement 'try' -/
#guard_msgs in
def noTry (n : Nat) : View Nat := adder_do
  try
    return n
  catch _ =>
    return 0

/-- error: adder_do: return inside a loop is unsupported, use break -/
#guard_msgs in
def noReturn (n : Nat) : View Nat := adder_do
  for i in [0:n] do
    return i
  return 0

/-- error: adder_do: unsupported pure helper 'Nat.succ', mark arithmetic definitions @[adder_pure] -/
#guard_msgs in
def noHelper (n : Nat) : View Nat := adder_do
  return Nat.succ n

def shadow (n : Nat) : View Nat := adder_do
  let mut z := 0
  for i in [0:n] do
    z := i
    let mut z := 10
    z := Adder.wadd z 1
  return z

def word (x : Surface.Word) : View Surface.Word := adder_do
  let v ← x + 1
  return v

def math (x : Nat) : View Nat := adder_do
  let n ← x + 1
  return n + 1

def wrap (x : U256) : View U256 := adder_do
  let n ← unchecked do return x + 1
  return n

def lazyAnd (x : Bool) : View Bool := adder_do
  return x && (← Adder.Core.fail (panicPayload 17))

def lazyOr (x : Bool) : View Bool := adder_do
  return x || (← Adder.Core.fail (panicPayload 17))

def lazyIf (x : Bool) : View Nat := adder_do
  return if x then (← Adder.Core.fail (panicPayload 17)) else 3

def checkedIf (x : U256) : View U256 := adder_do
  let y ← if x == 0 then x + 1 else x / (← Adder.Core.fail [7])
  return y

def mid (n : Nat) : View Nat := adder_do
  let mut a := 0
  for i in [0:n] do
    if i == 3 then break
    a := Adder.wadd a 1
  return a

def ordered (x y z : U256) : View U256 := adder_do
  let a ← (x * y) / z
  return a

def signed (x y : IntN 8) : View (IntN 8) := adder_do
  let z ← x + y
  return z

def breaksLocal (n : Nat) : View Nat := adder_do
  let mut sum := 0
  for i in [0:n] do
    let mut weight := 0
    if i == 2 then
      break
    else
      weight := 1
    sum := Adder.wadd sum weight
  return sum

def checkedNeg (x : IntN 8) : View (IntN 8) := adder_do
  let neg ← -x
  return neg

plain_kernel mid
plain_kernel breaksLocal

-- Check both boundaries. Normalization must leave the loop and the
-- mid-turn continuation intact, and the emitted program must loop.
open Lean Elab Command in
run_cmd do
  let .defnInfo d ← getConstInfo ``mid.asWords.lowered | throwError "missing normalized entry"
  let ops := d.value.getUsedConstants
  unless ops.contains ``Core.forLoop && ops.contains ``Core.seqStep &&
      ![``ForIn.forIn, ``Bind.bind, ``loopExc, ``loopId].any ops.contains do
    throwError "normalization lost direct Core control flow"

example : (match mid.raw with | .loop .. => true | _ => false) = true := by decide +kernel
end Adder.ForwardTest

namespace Adder.ForwardTest
open Adder.Surface
example (cd : Call) : checkedNeg (-128) cd = .error (panicPayload 17) := by
  unfold checkedNeg Core.seq Core.call
  rfl
example (cd : Call) : breaksLocal 8 cd = .ok 2 := by
  unfold breaksLocal Core.seq Core.forLoop Core.seqStep Core.ret Core.branch
  rfl
example (cd : Call) : shadow 4 cd = .ok 3 := by
  simp only [shadow, Ap.coreSeq, Ap.coreLoop, Ap.coreRet]
  rfl
example (cd : Call) : word ⟨2^256 - 1, by decide⟩ cd = .ok 0 := by
  unfold word Core.seq Core.ret Core.call
  rfl
example (cd : Call) : math W cd = .ok (W + 2) := by unfold math Core.seq Core.ret Core.call; rfl
example (cd : Call) : wrap U256.max cd = .ok 0 := by unfold wrap Core.ret; rfl
example (cd : Call) : lazyAnd false cd = .ok false := by unfold lazyAnd Core.seq Core.branch Core.ret; rfl
example (cd : Call) : lazyOr true cd = .ok true := by unfold lazyOr Core.seq Core.branch Core.ret; rfl
example (cd : Call) : lazyIf false cd = .ok 3 := by unfold lazyIf Core.seq Core.branch Core.ret; rfl
example (cd : Call) : checkedIf 0 cd = .ok 1 := by
  unfold checkedIf Core.seq Core.branch Core.ret Core.call
  rfl
example (cd : Call) : ordered U256.max 2 0 cd = .error (panicPayload 17) := by
  unfold ordered Core.seq Core.call; rfl
example (cd : Call) : signed 127 1 cd = .error (panicPayload 17) := by unfold signed Core.seq Core.call; rfl
example (cd : Call) : mid 8 cd = .ok 3 := by
  simp only [mid, Ap.coreSeq, Ap.coreLoop, Ap.coreRet, Ap.coreSeqStep, Ap.coreBranch]
  rfl
end Adder.ForwardTest
